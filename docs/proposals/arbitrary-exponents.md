# Proposal: arbitrary exponents for `JsonNumber`

Superseded by [`library-design.md`](library-design.md), which has been carried out. `JsonLib` below is the earlier library, last
at commit 2bf5f23.

Done since, in PR #11: the `Decimal` of the specification is now coefficient · 10^exponent, with a
signed exponent and in lowest terms. `⟨mantissa, scale⟩` and `Decimal.Equiv` below are the former
definitions.

Status: proposal, 2026-12-01. Scope: TODO.md §5 "Arbitrary exponents" and the open questions
on numbers. Source read: `origin/master` (ccc5a5b). The grammar is called `JsonSpec` (package
`json_spec`, PR #4). Its current definitions are in `JsonLib/Grammar/{Value,Number,Basic,Decide}.lean`.

Since written (as of 2026-12-16): PR #4 is merged, so those definitions are now in
`json_spec/JsonSpec/`, and PR #6 corrected `JsonNumber.lt`. Line numbers below are those of
ccc5a5b.

**Recommendation in one paragraph.**
1. Give `JsonNumber` a signed exponent with the convention `mantissa · 10^exponent`, as Dafny,
   Python `decimal` and Haskell `Scientific` do.
2. Keep it normalised: a non-zero mantissa has no trailing zero, and zero is `⟨0, 0⟩`. Then
   structural equality is numeric equality, and `BEq`, `Hashable`, `DecidableEq` and `Ord`
   agree.
3. Never compute `10^n` with `n` taken from the exponent. Every remaining power is bounded by
   the number of digits in the input, or by an explicit conversion limit.
4. Give the grammar's `Decimal` the same signed exponent, so that `Decimal.ofParts` becomes
   `⟨±digits(I F), X − |F|⟩` with no case split and no power.
5. Bound the *absolute value* of the exponent (both signs, default 10^18, read with early
   exit) and the number of mantissa digits. Drop the 4300 cap.

---

## 1. The situation today

* `JsonNumber := ⟨mantissa : Int, exponent : Nat⟩` denotes `m · 10^(−e)` (`Basic.lean:24–28`).
  `DecidableEq` and `Hashable` are derived, so `⟨10, 1⟩ ≠ ⟨1, 0⟩` although both are 1, and
  `Json`'s `BEq` inherits this (`Basic.lean:201`).
* A positive exponent is applied eagerly: `exponent` calls `shiftl n`, which computes
  `m * 10^(n − e)` (`Parser.lean:194–197`, `Basic.lean:132–136`). Hence the cap
  `n ≤ maxExponent = 4300` (`Parser.lean:196`, `Basic.lean:41`), mirrored in `implLimits`
  (`json_lib_verif/JsonLibVerif/Json/Value.lean:29`). See `docs/findings/parse-large-exponent.md`.
* Negative exponents are not capped: `shiftr` adds (`Basic.lean:139`), so `1e-99999999999999999`
  parses. Its exponent becomes a `Nat` with 17 digits, built by `natCore`.
* `OfScientific` materialises `mantissa * 10^decimalExponent` for a positive exponent
  (`Basic.lean:152`), so `(1e100000000 : JsonNumber)` and `json% 1e100000000` build a
  hundred-million-digit number at elaboration time.
* Digit accumulation (`natCore`, `natCoreNumDigits`, `Parser.lean:95–119`) is `10*acc + d` on
  a `Nat`, so a run of n digits costs Θ(n²). Measured in the interpreter: 200 000 digits take
  9 s (TODO.md, Known issues).

## 2. Operation by operation

Notation: `⟨m, e⟩` denotes `m · 10^e` with `e : Int`, normalised. Write `d(m)` for the number
of decimal digits of `|m|`, and call `d(m) + e` the *magnitude*, so that
`10^(mag−1) ≤ |x| < 10^mag`.

| Operation | Today | Needs `10^n`? | With a signed exponent |
|---|---|---|---|
| Parsing | `shiftl` multiplies (`Parser.lean:197`); a fraction multiplies `whole * 10^d` (`:174`), bounded by the fraction length | only the fraction one, bounded by the input | Accumulate the digits of `I F` (the mantissa, bounded by the text) and the exponent value `X`. Result `⟨±digits, X − |F|⟩`, then normalise for free: drop trailing `'0'` characters *of the digit string* before converting, and add their count to the exponent. No division is needed. |
| `toString` | `10^(e − …)` with the exponent at most `d(m) + 9` (`Basic.lean:117–119`); never prints a positive exponent | bounded by digits | Print the digit string of `|m|` once, then place the point or write `e±X`. Cost is linear in `d(m)` plus the digits of `e`. No power. |
| Canonical scientific form (TODO §5) | does not exist | — | `D₁.D₂…Dₙe(mag−1)`. Plain notation when `−7 < mag ≤ 21`, the ECMAScript Number::toString rule that RFC 8785 (JSON Canonicalization Scheme, JCS) adopts for doubles, so short values print naturally. |
| `lt` / `Ord` | normalises by repeated `% 10` (quadratic in the trailing zeros), then aligns by `10^(digit difference)` (`Basic.lean:54–92`) | bounded by digits | Compare signs, then magnitudes (`d(m) + e`, integer comparison), then mantissas aligned by `10^(d(m₁) − d(m₂))`. That power is bounded by the digit counts. Give it a direct `compare`, then `lt := compare = .lt`. |
| `BEq` / `Hash` / `DecidableEq` | derived structural: `1.0 ≠ 1` | no | With the normalisation invariant, structural equality **is** numeric equality. Derive `DecidableEq`, hash `(m, e)`, and `BEq` is lawful. Without the invariant see §5. |
| `toFloat` | `Float.ofScientific m.natAbs true e` (`Basic.lean:160`) | core guards it | Core's model saturates before computing a power: `e > 2^11 → ∞`, `e < −(2^11 + log₂ m) → 0` (toolchain `Init/Data/Float/Model/Unpacked/Operations/OfScientific.lean:20–33`). Call `Float.ofScientific m.natAbs (e < 0) e.natAbs` and negate for negative `m`. Any power left is bounded by about 2^11 plus the digits. Safe. |
| `fromFloat?` | via `toString x` and `decodeScientificLitVal?` (`Basic.lean:165–181`) | bounded (|x| < 2^1024) | Unchanged in principle. Better: decompose the float exactly (`m · 2^k` → `m·5^(−k) · 10^k`, with `|k| ≤ 1074`) or use a shortest-round-trip algorithm. That is independent of this proposal. |
| `OfScientific` | materialises for a positive exponent (`Basic.lean:152`) | **yes**, unbounded | `ofScientific m s x := normalize ⟨m, if s then −x else x⟩`. No power. |
| `getNat?` / `getInt?` / `FromJson Nat/Int` | pattern `(n : Nat)` matches `⟨n, 0⟩` only (`Basic.lean:257–263`), so `1.0` and (after normalisation) `1e3` behave differently | after the change, **yes** | Integer iff `e ≥ 0` (normalised). Value `m · 10^e` must be materialised, so it needs a bound. Bounded targets (`UInt8 … UInt64`, `USize`, `Int64`) first check `mag ≤ digits(max)` and never build a big number. `Nat`/`Int` take a digit limit, default 4300 like CPython's `int` string limit, and report `outOfRange` (public-API proposal §4) above it. aeson rejects `|exp10| > 1024` for the same reason (advisory HSEC-2026-0007). |
| `Float.fromJson?` | `toFloat` | no | as `toFloat` |
| `Interop`: `toLean` | `⟨m, e⟩ ↦ ⟨m, e⟩` (`Interop.lean:30`) | after the change, **yes** for `e > 0` | `Lean.JsonNumber` has a `Nat` exponent (negative powers only). `e ≤ 0` maps to `⟨m, −e⟩`. `e > 0` needs `⟨m·10^e, 0⟩`: `1e1000000` becomes a 10⁶-digit `Nat`, about 0.4 MB and fast with GMP, but `1e10^18` is impossible. So `toLean? (maxDigits := 4300) : JsonNumber → Option Lean.JsonNumber` and `Json.toLean? : Json → Except String Lean.Json`. The bridge instance `instFromJsonOfLean` (`Interop.lean:74`) fails with `outOfRange` instead of hanging. `ofLean` is total: `⟨m, e⟩ ↦ normalize ⟨m, −e⟩`. |
| `Neg`, `fromInt`, `fromNat` | trivial | no | `fromInt n` normalises (strip trailing zeros by `% 10`/`/ 10`). That is quadratic in the number of trailing zeros, which is fine for program-supplied integers. A logarithmic version (divide by `10^(2^k)`) is available if needed. |
| `toValue` (verification) | `.number ⟨n.mantissa, n.exponent⟩` (`Json/Value.lean:44`) | no | the same, with the signed `Decimal` (§3) |

Conclusion: with a signed exponent, `10^n` is needed only by conversions out of the decimal
representation (to `Nat`/`Int`/core's `JsonNumber`) and by alignments bounded by the digit
counts. The conversions get explicit limits.

## 3. The grammar side (`JsonSpec`)

Today `Decimal := ⟨mantissa : Int, scale : Nat⟩` denotes `m · 10^(−scale)` (`Value.lean:97`),
and `Decimal.ofParts` (`Number.lean:59–65`) has three cases. The third multiplies by
`10^(X − |F|)`. Equivalence is cross-multiplication (`Value.lean:105`).

| Option | Definition | Effect |
|---|---|---|
| **G0** keep | as today | The library must convert `⟨m, e>0⟩` to `⟨m·10^e, 0⟩` in `toValue`. That is harmless in the logic, but `toValue` is no longer executable on large inputs, and the parser's correctness proof needs `10^e` lemmas. The grammar's checker also computes `10^(X−|F|)` (`Decide.lean:211`). It survives `decide` on `i_number_huge_exp` today only because the kernel never forces the mantissa (only `isSome` is demanded), which is fragile. |
| **G1** signed scale (recommended) | `Decimal := ⟨mantissa : Int, exp : Int⟩`, denoting `m · 10^exp`; `ofParts neg I F X := ⟨±digitsVal (I ++ F), X − |F|⟩`; `Equiv a b := a.m · 10^(a.exp − k) = b.m · 10^(b.exp − k)` with `k = min a.exp b.exp` | One-line `ofParts`, no power, so the checker is safe under `decide` for any exponent. `NumberText` remains "the graph of a partial function" with the representative whose mantissa is the digit string (`Number.lean:73–80` unchanged in spirit). `Equiv.trans` needs a new proof (about 30 lines). |
| **G2** rationals | `Value.number (q : Rat)` (core `Rat`, `Init/Data/Rat/Basic.lean:33`), `Equiv` on numbers is `=` | Mathematically cleanest: `Value.Equiv` for numbers becomes equality. But `Rat` normalises by gcd, so the checker forces `10^X` for every number, and `decide` on the JSONTestSuite huge-exponent files would blow up in the kernel. The "expression" reading of `NumberText` (`docs/documentation/numbers.md`) is lost. |
| **G1 + `toRat`** | G1, plus `Decimal.toRat` and the theorem `Equiv a b ↔ a.toRat = b.toRat` | Keeps G1's computational behaviour and gives the rational reading as a lemma. Recommended addition. |

Limits (`Basic.lean:45–48`): `maxExp : Option Nat` bounds the value of a non-negative exponent
only, and `maxFrac` bounds the fraction length. Proposed:

```lean
structure Limits where
  maxExp    : Option Nat   -- bound on |X|, both signs
  maxDigits : Option Nat   -- bound on |I| + |F|
  maxDepth  : Option Nat   -- nesting (public-API proposal §3.1)
```

`NumberText.mk`'s `hexpLimit` becomes `Limits.within L.maxExp exp.natAbs`, and `hfracLimit`
becomes `within L.maxDigits (int.length + frac.length)`. The parser enforces `|X| ≤ maxExp` by
accumulating the exponent with early exit once it exceeds the bound. At most
`digits(maxExp) + 1` significant digits are then processed, and leading zeros cost O(1) each,
so the exponent costs linear time whatever its spelling.

Effect on the theorems:

| Theorem / file | Change |
|---|---|
| `NumberText`, `Decimal.ofParts`, `checkNumber` (`Decide.lean:199–213`), grammar soundness and completeness (`JsonLibVerif/Grammar/{Sound,Complete}.lean`) | Small: the `ofParts` case split disappears; the limit hypotheses change shape. |
| `Value.Equiv`, `Decimal.Equiv.{refl,symm,trans}` (`Value.lean:105–125`) | Rewrite `Decimal.Equiv` and its transitivity. `Value.Equiv` is unchanged. |
| Number parser (`Parser/Number.lean`, 703 lines) | `applyExp`, `ofParts_{zero,neg,pos}`, `ofParts_applyExp`, `applyExp_shiftl/shiftr` (lines 335–497) collapse to `applyExp d X = ⟨d.m, d.exp + X⟩`. New: the trailing-zero normalisation lemma (stripping `k` zeros from the digit string gives an `Equiv` decimal) and the early-exit exponent reader. Net shrink. |
| T1 `parse_sound` | If `JsonNumber` is normalised, `j.toValue` is no longer the unique `NumberText` representative (`"1.0"` gives `⟨10, −1⟩` in the grammar and `⟨1, 0⟩` in the library). Restate as `∃ v, JsonText .liberal implLimits s.toList v ∧ Value.Equiv v j.toValue ∧ j.WF`, the same shape as T4. Alternatively keep T1 exact and make the grammar normalise in `ofParts` too. I advise against that, because the grammar should record the text's representative. |
| T2, T3 | unchanged statements; `implLimits` changes (`maxExp := some 10^18`, digits bound) |
| Number printer (`Printer/Number.lean`, 592 lines) | The printer is new, so its proof is largely rewritten. The UTF-8 byte-position layer (lines 147–325) and the digit lemmas are reusable. The interface `toString_numberText`, `toString_head` and `mem_toString` stays, so `Printer/Text.lean` and `Printer/Compress.lean` are untouched. |
| T4 `compress_jsonText` | The limits `⟨some 0, some len⟩` ("no positive exponent") become `⟨maxExp := some (|e| + d(m)), maxDigits := some len⟩`, since the printer now writes `e+X`. |
| T5 `parse_compress` | The hypothesis becomes "every number of `j` has `|exponent| + digits ≤ implLimits.maxExp`" (plus the length bound), or holds outright if T4's printed exponent is bounded by `implLimits`. |
| `toValue`, `WF` | unchanged in form |

## 4. What still needs a bound

* **The exponent's value**, `|X| ≤ maxExp`, default `10^18`. Python's `decimal` uses
  `MAX_EMAX = 999999999999999999` on 64-bit, and `Scientific`'s exponent is an `Int`. This
  bound exists for memory hygiene and for a cheap `Int` representation. It is not about time:
  time is linear anyway, given the early exit. Normalisation can make the stored exponent
  exceed `maxExp` by at most `d(m)`. The type is `Int`, so that is harmless.
* **The mantissa's digits**, `|I| + |F| ≤ maxDigits`. This bound is needed while digit
  conversion is quadratic. With linear-time conversion (TODO §5: blocks of 19 digits into
  `UInt64`, or divide and conquer, close to linear with GMP), it bounds memory only. A
  default between 10^5 and 10^6 is suggested.
* **Conversions** out of the representation: `toNat?`/`toInt?`/`toLean?` take a digit limit
  (default 4300), and bounded types check the magnitude first.
* **Printing** is linear in the stored digits plus the exponent's digits, so it needs no bound.

## 5. Normalisation

| | N0: as today | N1: unnormalised, numeric `BEq`/`Hash`/`Ord` | **N2: normalised invariant** |
|---|---|---|---|
| Representation | `⟨m, e⟩` with the text's digits | same | `m = 0 → e = 0`, `m ≠ 0 → m % 10 ≠ 0` |
| `=` vs numeric equality | differ (`1.0 ≠ 1`) | `=` structural, `==` numeric: not `LawfulBEq` | coincide |
| Equality cost | O(1) | magnitudes first, then a multiplication bounded by the digits: O(d) | O(d) structural |
| Hash | of `(m, e)` | must hash a normal form, which strips zeros on every call (O(d·z), no caching) | of `(m, e)` |
| Printing canonical form | strip zeros at print time | same | direct |
| Parsing cost | — | — | free (zeros are dropped from the digit string) |
| Constructing from arithmetic (`fromInt`, `OfScientific`) | free | free | strip trailing zeros: O(d·z), or O(d log d) |
| Keeps the spelling `1.50` vs `1.5` | partly (trailing zeros kept, exponent form lost) | partly | no |

N2 is recommended. The value model is already the documented design (`numbers.md`), and T3–T5
are already up to `Value.Equiv`. N2 makes `DecidableEq Json` (TODO §7) meaningful for numbers.
Python and `Scientific` pick N1 (numeric `==`, representation kept). Python additionally has
`compare_total`, which is representation-sensitive. Python and Haskell can do that because
equality there is not tied to a decidable-equality class.

Encoding the invariant:

```lean
/-- `mantissa · 10^exponent`, normalised: no trailing zero in a non-zero mantissa, and zero
is `⟨0, 0⟩`. -/
structure JsonNumber where
  private mk ::
  mantissa : Int
  exponent : Int
  normal : mantissa = 0 ∧ exponent = 0 ∨ mantissa % 10 ≠ 0
  deriving DecidableEq

namespace JsonNumber
/-- The number `m · 10^e`, normalised. -/
def make (m : Int) (e : Int) : JsonNumber
instance : Hashable JsonNumber := ⟨fun n => mixHash (hash n.mantissa) (hash n.exponent)⟩
instance : Ord JsonNumber       -- §2, no `10^exponent`
theorem make_equiv (m e) : Decimal.Equiv ⟨(make m e).mantissa, (make m e).exponent⟩ ⟨m, e⟩
theorem eq_iff_equiv (a b : JsonNumber) : a = b ↔ Decimal.Equiv ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
def toInt? (n : JsonNumber) (maxDigits : Nat := 4300) : Option Int
def toNat? (n : JsonNumber) (maxDigits : Nat := 4300) : Option Nat
end JsonNumber
```

Deriving `Hashable` on a structure with a `Prop` field may not work, which is why the instance
above is written by hand. The anonymous constructor `⟨m, e⟩` stops working for users either
way, because the sign convention of the exponent flips.

## 6. Other libraries

| Library | Representation | Equality / hash | Large exponents |
|---|---|---|---|
| Dafny `Std.JSON` | `datatype Decimal = Decimal(n: int, e10: int) // (n) * 10^(e10)` ([Values.dfy](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/src/Std/JSON/Values.dfy)) | structural (datatype) | unbounded `int`, never expanded |
| Python `decimal` | sign, coefficient digits, exponent; trailing zeros kept (`Decimal('3.00000')`) ([docs](https://docs.python.org/3/library/decimal.html)) | numeric `==` (`compare`); `compare_total` is representation-sensitive (`Decimal('12.0').compare_total(Decimal('12')) == -1`); `normalize()` strips trailing zeros | exponent bounded by `MAX_EMAX = 999999999999999999` (64-bit); construction beyond the C limits raises `InvalidOperation`; arithmetic is bounded by `Emax` (default 999999) |
| Rust `serde_json` | default: `PosInt(u64) / NegInt(i64) / Float(f64)`; with `arbitrary_precision`: `type N = String`, the literal text ([number.rs](https://github.com/serde-rs/json/blob/master/src/number.rs)) | with `arbitrary_precision`, derived on `String`: `1.0 ≠ 1.00` | kept as text; conversion on demand |
| Haskell `aeson` / `scientific` | `Scientific`: `coefficient :: Integer` (not normalised), `base10Exponent :: Int` ([Data.Scientific](https://hackage.haskell.org/package/scientific/docs/Data-Scientific.html)) | numeric; the docs state that `Eq`, `Ord` and `Hashable` do not compute `10^e` and are safe on untrusted input | the docs warn that `+`, `-`, `toRational` and unbounded `floatingOrInteger` compute `10^e`; they recommend `toBoundedInteger` and `toRealFloat` (which saturates); aeson bounds `|exp10| ≤ 1024` for bounded conversions, after a negative-exponent DoS was fixed (HSEC-2026-0007, [advisory](https://haskell.github.io/security-advisories/advisory/HSEC-2026-0007)) |
| Lean core `Lean.JsonNumber` | `⟨mantissa : Int, exponent : Nat⟩`, `m·10^(−e)`, derived `DecidableEq` | structural | `1e10000000000` panics (leanprover/lean4#13987) |

The proposal follows Dafny's representation (signed, unbounded `Int`) and `Scientific`'s
discipline (no `10^e` outside explicit, bounded conversions). It adds normalisation, which
neither of them does, to get a lawful decidable equality.

## 7. Concrete changes

**Types.** `JsonNumber` becomes `⟨mantissa : Int, exponent : Int, normal⟩` with a private
constructor and `make`. `JsonSpec.Decimal` becomes `⟨mantissa : Int, exp : Int⟩`.
`JsonSpec.Limits` becomes `⟨maxExp, maxDigits, maxDepth⟩`. `JsonLib.Limits` (public-API
proposal) gets the same fields.

**Library functions.**
* Remove `shiftl`, `shiftr`, `maxExponent` and `normalize`.
* Rewrite `numWithDecimals`/`exponent`/`num`: collect the digits, strip zeros, read the
  exponent with early exit.
* `toString`: new, canonical.
* `compare`: new, then `lt`, `Ord` and `LT` derive from it.
* `OfScientific`, `fromInt`, `fromNat`: normalising.
* `toFloat`: signed.
* `toInt?`/`toNat?`/bounded conversions: new. `getNat?`/`getInt?` and the `FromJson`
  instances use them.
* `Interop`: `JsonNumber.toLean?`, `Json.toLean?`, and the bridge instance fails cleanly.
* `Elab`: unchanged, since `json%` goes through `OfScientific`.

**Theorems.**
* `JsonSpec`: `ofParts`, `NumberText`, `checkNumber`, `Decimal.Equiv` (+`toRat` lemma), and the
  number parts of `Sound`/`Complete`.
* Verification: `Parser/Number.lean` (simplified, plus normalisation), `Printer/Number.lean`
  (rewritten), and `implLimits`.
* T1 restated up to `Equiv`. T4's limits and T5's hypothesis change.
* New: `JsonNumber.eq_iff_equiv` and `compare_iff` (lawfulness of `Ord` against
  `Decimal.toRat`).
* Optionally `toFloat` correct rounding through core's `Float.Model`.

**What breaks for users.**
* `⟨m, e⟩` literals and patterns: use `JsonNumber.make m e` and `n.mantissa`/`n.exponent`.
* The meaning of `exponent` flips sign: `⟨15, 1⟩` meant 1.5 and is now `make 15 (-1)`.
* `getNat?` on `1.0` now succeeds.
* `==` becomes numeric. `compress` output changes (`1e+100` instead of 101 digits, and the
  canonical form for small values).
* `toLean` becomes `toLean?`.
* `Examples/Numbers.lean` changes throughout, and `Examples/Interop.lean` partly.

**Effort, rough.**

| Part | Estimate |
|---|---|
| Grammar (`JsonSpec`) types, `ofParts`, limits, checker, `Equiv`, `Sound`/`Complete` number parts | 2–3 d |
| Library: type, parser, printer, comparison, conversions, interop | 2–3 d |
| Parser number proofs and the normalisation lemma | 2–3 d |
| Printer number proofs (rewrite) | 4–6 d |
| T1/T4/T5 restatement, examples, docs (`numbers.md`, findings) | 1–2 d |
| **Total** | **about 2–3 weeks**. Combining it with the linear-time digit conversion (TODO §5) and the canonical printer avoids touching the same proofs twice. |

## 8. Open decisions for the owner

1. N2 (normalised, lawful `=`) or N1 (spelling kept, numeric `==` only)?
2. G1 (signed `Decimal`) alone, or with the `toRat` reading? G2 (rationals) is not advised,
   because of kernel `decide` on huge exponents.
3. T1 up to `Value.Equiv`, or a normalising `ofParts` in the grammar to keep T1 exact.
4. The defaults: `maxExp` (10^18?), `maxDigits` (10^5–10^6?), and the conversion digit limit
   (4300?).
5. The canonical print format: the ECMAScript/JCS thresholds, or always scientific above some
   length.
6. Do it together with the linear-time digit conversion (recommended) or separately.
