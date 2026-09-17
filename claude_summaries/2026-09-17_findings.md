# Findings about `Lean.Data.Json`

Defects of the Lean core library found while verifying it. Both were found by trying to prove a
theorem, failing, and inspecting the obstruction; both are reproduced here against the
*toolchain's own* code (`Lean.Json`), not against the copy in `JsonImpl/`.

## 1. `compress` can print a number that is not JSON, and that Lean itself rejects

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

**Cause.** `Lean.JsonNumber.toString ⟨m, e⟩` with `e ≠ 0` computes
`exp := 9 + countDigits m - e`, clamped above at `0`, and prints the fraction as the digits of
`m % 10^(e - |exp|)`, zero-padded and then stripped of trailing zeros. For `m = 0` we have
`countDigits 0 = 1`, so `exp = 10 - e`, which is negative as soon as `e > 10`. The remainder is
then `0`, the padded digits are all zeros, and stripping them leaves the empty string; but the
branch that prints `sign ++ left ++ "." ++ right ++ exp` is taken anyway, because it is guarded
by `m % e' = 0 && exp = 0` and the second conjunct is false. The zero case needs to be handled
before the exponent is computed.

**Formalised** in `LeanJsonVerif/Printer/Number.lean`:

* `JsonNumber.toString_zero_of_ten_lt : 10 < e → JsonImpl.JsonNumber.toString ⟨0, e⟩ = "0.e-" ++ (e - 10).repr`
* `JsonNumber.toString_zero_not_numberText : 10 < e → ¬ NumberText L (JsonImpl.JsonNumber.toString ⟨0, e⟩).toList d`

Consequently the printer theorems of this project carry the hypothesis
`n.mantissa ≠ 0 ∨ n.exponent ≤ 10` (`Lean.Json.PrintableNumbers` for a whole datum), and that
hypothesis is proved necessary, not merely convenient.

## 2. `parse` diverges or panics on a large exponent

**Status:** already reported upstream as
[leanprover/lean4#13987](https://github.com/leanprover/lean4/issues/13987).

```lean
#eval (Lean.Json.parse "1e10000000000").map (fun _ => "parsed")
-- INTERNAL PANIC: Nat.pow exponent is too big
```

The parser bounds a non-negative exponent by `USize.size` (`2^64`) and then evaluates
`10 ^ n`, so every exponent below that bound is accepted and the power is computed eagerly.

**Effect on this verification.** None on the truth of the theorems: `Nat.pow` is a total
function in the logic, so `parse` is total as a mathematical function and the completeness
theorem holds as stated. The gap is between the logic and the compiled code, which runs out of
memory or panics. A reader should not take "the parser accepts every JSON text within
`implLimits`" to mean that the executable terminates on every such text.
