/-
# Numbers

A number is kept as sign, coefficient and exponent, as written, so that `1e1000000000` takes a few bytes.
Parsing needs no bound for it. A bound is needed only where a conversion writes the zeros out: to `Int`,
`Nat` and `Rat`. There it is the argument `maxZeros`. The fixed-size integers are decided without
computing a large power.
-/
module

@[expose] public section

namespace JsonLib

/-- The number `±coeff · 10^exp`, in lowest terms: equal numbers are equal terms. -/
structure JsonNumber where
  neg : Bool
  coeff : Nat
  exp : Int
  reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0
  deriving DecidableEq

/-- The default bound on the zeros that a conversion appends on account of an exponent. -/
def defaultMaxZeros : Nat := 4300

inductive ConvertError where
  | notInteger
  /-- an integer, asked for as `Nat` -/
  | negative
  /-- the number is of the type asked for, but needs more zeros than the bound -/
  | tooManyZeros (bound : Nat)
  deriving DecidableEq, Repr

namespace JsonNumber

/-- The coefficient with its sign. -/
def signed (n : JsonNumber) : Int := if n.neg then -n.coeff else n.coeff

/-- `v`, unless `zeros` is more than the bound. -/
@[inline] def bounded {α : Type} (maxZeros : Option Nat) (zeros : Nat) (v : Unit → α) : Except ConvertError α :=
  match maxZeros with
  | none => .ok (v ())
  | some z => if zeros ≤ z then .ok (v ()) else .error (.tooManyZeros z)

def toInt? (n : JsonNumber) (maxZeros : Option Nat := some defaultMaxZeros) : Except ConvertError Int :=
  if n.exp < 0 then .error .notInteger
  else bounded maxZeros n.exp.toNat fun _ => n.signed * 10 ^ n.exp.toNat

def toNat? (n : JsonNumber) (maxZeros : Option Nat := some defaultMaxZeros) : Except ConvertError Nat :=
  if n.exp < 0 then .error .notInteger
  else if n.neg then .error .negative
  else bounded maxZeros n.exp.toNat fun _ => n.coeff * 10 ^ n.exp.toNat

def toRat? (n : JsonNumber) (maxZeros : Option Nat := some defaultMaxZeros) : Except ConvertError Rat :=
  bounded maxZeros n.exp.natAbs fun _ => n.signed * (10 : Rat) ^ n.exp

/-- The number as an integer in the range `-2^bits ≤ i < 2^bits`. A number other than 0 with an exponent
over `bits` is outside, so no larger power is computed. -/
def toIntWithin? (n : JsonNumber) (bits : Nat) : Option Int :=
  if n.exp < 0 ∨ (bits : Int) < n.exp then none
  else
    let i := n.signed * 10 ^ n.exp.toNat
    if -2 ^ bits ≤ i ∧ i < 2 ^ bits then some i else none

def toUInt64? (n : JsonNumber) : Option UInt64 :=
  match n.toIntWithin? 64 with
  | some (.ofNat k) => some (.ofNat k)
  | _ => none

def toInt64? (n : JsonNumber) : Option Int64 := (n.toIntWithin? 63).map .ofInt

end JsonNumber

end JsonLib
