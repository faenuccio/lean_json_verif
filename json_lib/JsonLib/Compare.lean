/-
# The order of numbers

Two numbers are compared without writing out their zeros: `1e1000000000` and `2` are compared at once. A power of ten is
computed only if the numbers are about equally large, and then it has no more digits than the longer coefficient.
-/
module

public import JsonLib.Number

@[expose] public section

namespace JsonLib.JsonNumber

open Internal

/-- Compare `a · 10^d` with `b`. `10^d` is at least `2^(3 d)`. -/
def _root_.JsonLib.Internal.JsonNumber.compareScaled (a d b : Nat) : Ordering :=
  if a = 0 then compare 0 b
  else if log2 b < log2 a + 3 * d then .gt
  else compare (a * pow10 d) b

/-- Compare `a · 10^x` with `b · 10^y`. -/
def _root_.JsonLib.Internal.JsonNumber.compareAbs (a : Nat) (x : Int) (b : Nat) (y : Int) : Ordering :=
  if y ≤ x then Internal.JsonNumber.compareScaled a (x - y).toNat b else (Internal.JsonNumber.compareScaled b (y - x).toNat a).swap

/-- The order of the numbers. -/
protected def compare (m n : JsonNumber) : Ordering :=
  match m.neg, n.neg with
  | false, false => Internal.JsonNumber.compareAbs m.coeff m.exp n.coeff n.exp
  | true, true => Internal.JsonNumber.compareAbs n.coeff n.exp m.coeff m.exp
  | false, true => .gt
  | true, false => .lt

instance : Ord JsonNumber := ⟨JsonNumber.compare⟩
instance : LT JsonNumber := ltOfOrd
instance : LE JsonNumber := leOfOrd

end JsonLib.JsonNumber
