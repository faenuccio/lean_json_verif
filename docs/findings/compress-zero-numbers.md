# `compress` can print a number that is not JSON, and that Lean itself rejects

*This concerns the earlier library `JsonLib`, last at commit 2bf5f23; file and theorem names are those of that commit.*

A defect of the Lean core library (`Lean.Data.Json`, toolchain v4.34.0-rc1), found on
17 September 2026 in the course of this verification by attempting to prove a theorem, failing,
and inspecting the obstruction. It is reproduced here against the *toolchain's own* code
(`Lean.Json`), not against `JsonLib`, whose printer derives from it.

**Status:** believed new; no matching report found in the Lean issue tracker.

A number that is zero and written with more than ten decimal places is printed as `0.e-N`, in
which the fraction part is empty. RFC 8259 requires at least one digit after the decimal point
(`frac = decimal-point 1*DIGIT`), so the output is not JSON, and Lean's own parser rejects it.
The round trip therefore fails on an input that Lean accepted:

```lean
import Lean.Data.Json
#eval (Lean.Json.parse "0.00000000000").map Lean.Json.compress
-- Except.ok "0.e-1"
#eval ((Lean.Json.parse "0.00000000000").map Lean.Json.compress).map Lean.Json.parse
-- ok: error: offset 2: expected digit
```

Other inputs reaching the same state: `-0.00000000000`, `0e-11`, `0.000000000000000`
(which prints `0.e-5`), and any datum containing one, for instance `{"a":0.00000000000}`
printing `{"a":0.e-1}`.

**Found again by the fuzzer** (`json_lib_fuzz/`, November 2026), against `JsonLib`. The
properties `compact_printer_writes_valid_json`, `compact_printing_then_parsing_keeps_the_value`,
`reprinting_a_printed_text_changes_nothing` and `pretty_printer_writes_json_with_the_same_value`
all fail on it, so the indented printer `pretty`, which no theorem covers, has the same defect.
Hypothesis shrinks random failures to inputs such as `0e-48` (printed `0.e-38`), `0E-309`,
`-0e-14` (printed `0.e-4`) and `0E-48`: a zero needs no long fraction, only a scale above ten,
however it is written.

**Cause.** `Lean.JsonNumber.toString ⟨m, e⟩` with `e ≠ 0` computes
`exp := 9 + countDigits m - e`, clamped above at `0`, and prints the fraction as the digits of
`m % 10^(e - |exp|)`, zero-padded and then stripped of trailing zeros. For `m = 0` we have
`countDigits 0 = 1`, so `exp = 10 - e`, which is negative as soon as `e > 10`. The remainder is
then `0`, the padded digits are all zeros, and stripping them leaves the empty string; but the
branch that prints `sign ++ left ++ "." ++ right ++ exp` is taken anyway, because it is guarded
by `m % e' = 0 && exp = 0` and the second conjunct is false. The zero case needs to be handled
before the exponent is computed.

**Fixed in JsonLib** (November 2026): `JsonNumber.toString` prints every zero as `0`. The printer
theorems therefore hold for every datum. Earlier they carried the hypothesis `PrintableNumbers`
(`n.mantissa ≠ 0 ∨ n.exponent ≤ 10`), and theorems in `Proofs/Printer/Number.lean` showed that the
hypothesis was necessary for the old printer. Lean core still had the defect (as of
November 2026).

**Update (1 December 2026, toolchain v4.37.0-rc1).** Lean core has fixed the defect in the same
way: `Lean.JsonNumber.toString` now begins with the case `| ⟨0, _⟩ => "0"`, so every zero
prints as `0`, and the examples above now print `0` (`{"a":0}` for the object). The observation
above, made against v4.34.0-rc1, is kept as history.
