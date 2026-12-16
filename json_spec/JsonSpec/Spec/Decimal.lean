/-
# Decimal numbers

The number that a JSON text denotes is a rational number of the form c · 10^e, with integers c and
e. `Decimal` represents these numbers, each in exactly one way, as `Rat` (in Lean core) represents
the rational numbers by fractions in lowest terms. Of the pairs (c, e) with the same value it
admits the one in which c does not end in the digit 0, and for zero the pair (0, 0). Hence two
decimals are equal exactly when they are the same number (`Decimal.toRat_inj`, in
`JsonSpec.Proofs.Decimal`), and equality is decided by comparing two pairs of integers.

The type `Rat` itself would be simpler and would serve as well for every statement. It is not used
because the fraction that represents 1e10000000000 has ten thousand million digits, whereas the
decimal is the pair (1, 10000000000). Nothing in this package computes a power of ten whose exponent
is taken from a text; `toRat` occurs in statements and is not evaluated.
-/
module

@[expose] public section

namespace JsonSpec

/-- A decimal number `coefficient · 10^exponent`, in lowest terms: see the field `reduced`. Each
number of this form has exactly one representation (`Decimal.toRat_inj`). -/
structure Decimal where
  /-- The digits of the number, with its sign. -/
  coefficient : Int
  /-- The power of ten by which the coefficient is multiplied; it may be negative. -/
  exponent : Int
  /-- The coefficient does not end in the digit 0, unless the number is zero, which is represented
  by `0 · 10^0` only. -/
  reduced : coefficient % 10 ≠ 0 ∨ coefficient = 0 ∧ exponent = 0 := by decide
  deriving DecidableEq

namespace Decimal

/-- The number that a decimal denotes: `coefficient · 10^exponent`. -/
def toRat (d : Decimal) : Rat := (d.coefficient : Rat) * (10 : Rat) ^ d.exponent

instance : Repr Decimal where
  reprPrec d _ := repr d.coefficient ++ " * 10^" ++ reprArg d.exponent

instance : Inhabited Decimal := ⟨{ coefficient := 0, exponent := 0 }⟩

end Decimal

end JsonSpec
