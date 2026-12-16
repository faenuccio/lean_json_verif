/-
# Computing the decimal of a number text

A number text denotes a number, and `NumberText` (`JsonSpec.Relations.Number`) relates the text to the decimal
that represents it, without saying how to find that decimal. `Decimal.ofParts` computes it from the parts
of the text, and `Decimal.normalize` finds the representation in lowest terms of a number c · 10^e. No
power of ten is computed.

Nothing here has to be read in order to trust the specification: the two functions are characterised by
`Decimal.toRat_normalize` (`JsonSpec.Proofs.Decimal`) and `Decimal.toRat_ofParts`
(`JsonSpec.Proofs.Number`).
-/
module

public import JsonSpec.Spec.Decimal
public import JsonSpec.Relations.Number

@[expose] public section

namespace JsonSpec

namespace Decimal

/-- The loop of `normalize`: moves the final zeros of the nonzero coefficient `c` to the exponent,
one at a time. The fuel bounds the number of steps; it makes the recursion structural, so that the
kernel can evaluate it.
The cost is one division for each final zero, hence quadratic in the length of a very long number
that ends in zeros; this concerns only the checker, not what a text denotes. -/
def normalizeLoop : (fuel : Nat) → (c e : Int) → c ≠ 0 → c.natAbs ≤ fuel → Decimal
  | 0, _, _, h0, hf => absurd (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hf)) h0
  | fuel + 1, c, e, h0, hf =>
    if h : c % 10 = 0 then normalizeLoop fuel (c / 10) (e + 1) (by omega) (by omega)
    else { coefficient := c, exponent := e, reduced := .inl h }

/-- The decimal that denotes `c · 10^e` (`toRat_normalize`), for any integers `c` and `e`. It takes
as many steps as `c` has final zeros, whatever the size of `e`. -/
def normalize (c e : Int) : Decimal :=
  if h : c = 0 then { coefficient := 0, exponent := 0 }
  else normalizeLoop c.natAbs c e h (Nat.le_refl _)

end Decimal

/-- The decimal denoted by the parts of a number text: the digits of `I` followed by those of `F`,
with the sign, are the coefficient, and the exponent is X − |F|; final zeros are then moved from the
coefficient to the exponent. No power of ten is computed. -/
def Decimal.ofParts (neg : Bool) (int frac : List Char) (exp : Int) : Decimal :=
  Decimal.normalize (if neg then -(digitsVal (int ++ frac) : Int) else digitsVal (int ++ frac))
    (exp - frac.length)

end JsonSpec
