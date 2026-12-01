/-
# Numbers

A `JsonLib.JsonNumber` is an exact decimal: a pair `⟨mantissa, exponent⟩` standing for
`mantissa · 10^(−exponent)`, with an integer mantissa of unbounded size. Nothing is rounded
through a `Float`: `0.1` is stored as `⟨1, 1⟩`, and a sixty-digit integer keeps all its digits.
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace Examples.Numbers

/-- The number of a parsed text, or `none`. -/
def numberOf (s : String) : Option JsonNumber :=
  match Json.parse s with
  | .ok (.num n) => some n
  | _ => none

/-! ## The representation -/

#guard numberOf "0.1" == some ⟨1, 1⟩
#guard numberOf "-12.50" == some ⟨-1250, 2⟩
#guard numberOf "1e3" == some ⟨1000, 0⟩
#guard numberOf "15e-1" == some ⟨15, 1⟩

-- Large integers are exact.
#guard numberOf "123456789012345678901234567890123456789012345678901234567890"
  == some ⟨123456789012345678901234567890123456789012345678901234567890, 0⟩

/-! ## Printing

The printer writes the shortest decimal form of the stored value: trailing zeros of the fraction
are dropped, so `1.500` prints as `1.5`. Equal decimals may have different representations
(`⟨15, 1⟩` and `⟨150, 2⟩` are both 1.5) and then print the same. -/

#guard (Json.num ⟨1500, 3⟩).compress == "1.5"
#guard (Json.num ⟨15, 1⟩).compress == "1.5"
#guard (Json.num ⟨-7, 0⟩).compress == "-7"
#guard (Json.num ⟨1000, 0⟩).compress == "1000"

/-! ## Literals and conversions

`JsonNumber` has `OfNat`, `OfScientific` and `Neg` instances, so literals work directly; natural
numbers and integers coerce. -/

#guard (2.5 : JsonNumber) == ⟨25, 1⟩
#guard (-3 : JsonNumber) == ⟨-3, 0⟩
#guard ((42 : Nat) : JsonNumber) == ⟨42, 0⟩

-- Decoding into Lean number types checks the range: a fraction is not a `Nat`.
#guard (Json.num ⟨42, 0⟩).getNat?.toOption == some 42
#guard (Json.num ⟨-42, 0⟩).getInt?.toOption == some (-42)
#guard (Json.num ⟨15, 1⟩).getNat? matches .error _

-- A `Float` is obtained on request, with the usual rounding of floating point.
#guard (JsonNumber.toFloat ⟨15, 1⟩) == 1.5

/-! ## Comparison

`<` and `compare` order numbers by their value, whatever their representation. -/

#guard (⟨15, 1⟩ : JsonNumber) < ⟨2, 0⟩
#guard compare (⟨15, 1⟩ : JsonNumber) ⟨150, 2⟩ == .eq

-- Zero against positive and negative numbers, both ways.
#guard (0 : JsonNumber) < ⟨1, 3⟩
#guard ¬ ((⟨1, 3⟩ : JsonNumber) < 0)
#guard (-1 : JsonNumber) < 0
#guard ¬ ((0 : JsonNumber) < -1)
#guard (⟨-1, 3⟩ : JsonNumber) < 0
#guard ¬ ((0 : JsonNumber) < ⟨-1, 3⟩)
#guard ¬ ((0 : JsonNumber) < ⟨0, 5⟩)
#guard compare (-1 : JsonNumber) 0 == .lt
#guard compare (0 : JsonNumber) (-1) == .gt
#guard compare (0 : JsonNumber) ⟨1, 3⟩ == .lt
#guard compare (⟨1, 3⟩ : JsonNumber) 0 == .gt
#guard compare (0 : JsonNumber) ⟨0, 5⟩ == .eq

-- Equal values with different representations: `1.0` and `1`.
#guard ¬ ((⟨10, 1⟩ : JsonNumber) < 1)
#guard ¬ ((1 : JsonNumber) < ⟨10, 1⟩)
#guard compare (⟨10, 1⟩ : JsonNumber) 1 == .eq
#guard compare (⟨-10, 1⟩ : JsonNumber) (-1) == .eq

-- Negative against negative.
#guard (-2 : JsonNumber) < -1
#guard ¬ ((-1 : JsonNumber) < -2)
#guard (⟨-15, 1⟩ : JsonNumber) < ⟨-125, 2⟩
#guard compare (⟨-125, 2⟩ : JsonNumber) ⟨-15, 1⟩ == .gt
#guard compare (⟨-15, 1⟩ : JsonNumber) ⟨-150, 2⟩ == .eq
#guard (-10 : JsonNumber) < ⟨-95, 1⟩

-- Large exponents, positive and negative.
#guard (⟨1, 1000⟩ : JsonNumber) < ⟨1, 999⟩
#guard compare (⟨10, 1001⟩ : JsonNumber) ⟨1, 1000⟩ == .eq
#guard (0 : JsonNumber) < ⟨1, 100000⟩
#guard (⟨-1, 100000⟩ : JsonNumber) < 0
#guard (⟨-1, 999⟩ : JsonNumber) < ⟨-1, 1000⟩
#guard (⟨9 * 10 ^ 3999, 0⟩ : JsonNumber) < ⟨10 ^ 4000, 0⟩
#guard compare (⟨10 ^ 4000, 0⟩ : JsonNumber) (JsonNumber.shiftl ⟨10, 0⟩ 3999) == .eq
#guard (⟨1, 4300⟩ : JsonNumber) < ⟨10 ^ 4300, 0⟩

-- An exhaustive check on a small grid (mantissas -10..10, exponents 0..3): `compare` and `<`
-- agree with the exact comparison of `m₁ · 10^e₂` and `m₂ · 10^e₁` (cross-multiplication).
def grid : List JsonNumber := Id.run do
  let mut ns := []
  for m in [0:21] do
    for e in [0:4] do
      ns := ⟨(m : Int) - 10, e⟩ :: ns
  return ns

def exactCompare (a b : JsonNumber) : Ordering :=
  compare (a.mantissa * 10 ^ b.exponent) (b.mantissa * 10 ^ a.exponent)

#guard grid.all fun a => grid.all fun b =>
  compare a b == exactCompare a b && (decide (a < b) == (exactCompare a b == .lt))

end Examples.Numbers
