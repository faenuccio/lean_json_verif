/-
# The numbers of IEEE 754 binary64, and rounding to them

IEEE 754 is the standard for floating-point arithmetic of the Institute of Electrical and Electronics Engineers. Its format
binary64 is the type `double` of most programming languages, and the type `Number` of ECMAScript. RFC 8259 names it in its
advice on numbers (§6, `JsonSpec.Related.Interoperability`). RFC 8785 (JSON Canonicalization Scheme) requires it: its
numbers are those of binary64, and they are written as ECMAScript writes them (`JsonSpec.Spec.Rfc8785`).

Only the finite numbers are defined here, as rational numbers. A binary64 number is not a bit pattern here, and the sign of
zero is not represented: RFC 8785 writes -0 as `0`, and JSON has no infinities and no NaN ("Not a Number").

* `IsBinary64`: the finite binary64 numbers.
* `IsNearestBinary64`, `IsEvenBinary64`: the nearest binary64 numbers to a number, and those whose last binary digit is 0.
* `RatRoundsToBinary64 q x`: the rational number `q` is rounded to `x`, as IEEE 754 does it by default: to the nearest
  binary64 number, and to the even one of two that are equally near. A number too large for the format is rounded to
  nothing. This is also what ECMAScript calls "the Number value for" `q` (ECMA-262, 10th edition, §6.1.6), wherever that
  is finite.
* `RoundsToBinary64 d d'`: the same for decimals.

The file was part of `JsonSpec.Related.Interoperability` before RFC 8785 needed it, and that file imports it.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec

/-- The rational number `x` is a finite number of the format IEEE 754 binary64: `m · 2^e` with an
integer `m` of at most 53 binary digits and -1074 ≤ e ≤ 971. Infinities and the sign of zero are not
represented. -/
def IsBinary64 (x : Rat) : Prop :=
  ∃ m e : Int, x = m * (2 : Rat) ^ e ∧ m.natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971

/-- The least positive number that rounding to the nearest binary64 number takes to infinity. It is
half-way between the largest finite number, 2^1024 - 2^971, and 2^1024. -/
def binary64Overflow : Nat := 2 ^ 1024 - 2 ^ 970

/-- The number is within the range of binary64: rounding it to the nearest binary64 number does not
give an infinity. A number too close to zero, which is rounded to zero, is within the range. -/
def Decimal.InBinary64Range (d : Decimal) : Prop :=
  -(binary64Overflow : Rat) < d.toRat ∧ d.toRat < (binary64Overflow : Rat)

/-- `x` is a finite binary64 number nearest to `q`. Half-way between two such numbers both are
nearest; which of them an implementation takes is left open. For `q` beyond the range of binary64
this is the largest finite number (or the smallest), where IEEE 754 prescribes an infinity. -/
def IsNearestBinary64 (x q : Rat) : Prop :=
  IsBinary64 x ∧ ∀ y, IsBinary64 y → (q - x).abs ≤ (q - y).abs

/-- `x` is a binary64 number whose last binary digit is 0: it has the form `m · 2^e` of `IsBinary64` with an even
`m`. Of two neighbouring binary64 numbers exactly one is even. -/
def IsEvenBinary64 (x : Rat) : Prop :=
  ∃ k e : Int, x = (2 * k : Int) * (2 : Rat) ^ e ∧ (2 * k).natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971

/-- The rational number `q` is rounded to `x`, as IEEE 754 prescribes unless another direction is chosen: `x` is the
nearest binary64 number, and the even one if two are equally near. A number beyond the range of binary64, which would be
rounded to an infinity, is related to nothing. Every other number is related to exactly one. -/
def RatRoundsToBinary64 (q x : Rat) : Prop :=
  (-(binary64Overflow : Rat) < q ∧ q < (binary64Overflow : Rat)) ∧ IsNearestBinary64 x q ∧
    ∀ y, IsNearestBinary64 y q → y = x ∨ IsEvenBinary64 x

/-- The decimal `d` is rounded to `d'`: `RatRoundsToBinary64` for the numbers that they denote. Every number within the
range of binary64 is related to exactly one (`RoundsToBinary64.unique`, `exists_roundsToBinary64`, in
`JsonSpec.Proofs.Binary64`). -/
def RoundsToBinary64 (d d' : Decimal) : Prop := RatRoundsToBinary64 d.toRat d'.toRat

end JsonSpec
