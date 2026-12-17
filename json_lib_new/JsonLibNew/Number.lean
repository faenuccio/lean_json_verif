/-
# Numbers

A number is kept as sign, coefficient and exponent, as written, so that `1e1000000000` takes a few bytes.
Parsing sets no limit. The conversions to `Int`, `Nat` and `Rat` write the zeros out, and can use much
memory. The plain forms (`toInt?`, `toNat?`, `toRat`) have no limit; in the forms beside them
(`toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`) the caller sets one. The fixed-size integers are decided
without computing a large power.
-/
module

@[expose] public section

namespace JsonLib

/-- The number `±coeff · 10^exp`, in lowest terms: equal numbers are equal terms. -/
structure JsonNumber where
  /-- whether it is negative; 0 is not -/
  neg : Bool
  /-- the digits, without zeros at the end -/
  coeff : Nat
  /-- the exponent of ten -/
  exp : Int
  /-- lowest terms: the last digit is not 0, and there is only one 0 -/
  reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0
  deriving DecidableEq

/-- Why a number is not turned into an integer or a fraction. -/
inductive ConvertError where
  /-- not an integer, as 1.5 -/
  | notInteger
  /-- an integer, asked for as `Nat` -/
  | negative
  /-- The number is of the type asked for, but needs more zeros than the limit that the caller has set. -/
  | tooManyZeros (bound : Nat)
  deriving DecidableEq, Repr

namespace JsonNumber

/-- 0 -/
def zero : JsonNumber := ⟨false, 0, 0, .inr ⟨rfl, rfl, rfl⟩⟩
instance : Inhabited JsonNumber := ⟨zero⟩

/-- Drop the final zeros one by one. -/
def stripOne (neg : Bool) (c : Nat) (x : Int) (h : c ≠ 0) : JsonNumber :=
  if h' : c % 10 ≠ 0 then ⟨neg, c, x, .inl h'⟩ else stripOne neg (c / 10) (x + 1) (by omega)
termination_by c

/-- Drop `2^k` zeros, then `2^(k-1)`, …, then 1, each if there are as many. -/
def stripPowers (c : Nat) (x : Int) : Nat → Nat × Int
  | 0 => if c % 10 = 0 then (c / 10, x + 1) else (c, x)
  | k + 1 =>
    let p := 10 ^ 2 ^ (k + 1)
    if c % p = 0 then stripPowers (c / p) (x + (2 ^ (k + 1) : Nat)) k else stripPowers c x k

/-- `make` for a coefficient that ends in the digit 0. -/
def makeSlow (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if c = 0 then zero
  else
    let (c, x) := stripPowers c x c.log2.log2
    if h : c ≠ 0 then stripOne neg c x h else zero

/-- The number `±c · 10^x`. -/
@[inline] def make (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if h : c % 10 ≠ 0 then ⟨neg, c, x, .inl h⟩ else makeSlow neg c x

/-- An integer. -/
def ofInt (i : Int) : JsonNumber := make (decide (i < 0)) i.natAbs 0

/-- `10^0`, …, `10^250`. -/
def powersOfTen : Array Nat := Array.ofFn (n := 251) fun i => 10 ^ i.val

/-- The float nearest to `q · 2^(-k)`, where `q` has 63 or 64 bits, or to a number slightly above it if `rest` is
true. The conversion of `q` rounds once; a lowest bit that is set stands for the rest. The multiplication is
exact, for `k` between -900 and 900. -/
@[inline] def scaled (q : Nat) (rest : Bool) (k : Int) : Float :=
  let q := q.toUInt64
  (if rest then q ||| 1 else q).toFloat * Float.ofBits ((1023 - k).toNat.toUInt64 <<< 52)

/-- The float nearest to `c · 10^x`, for `c ≠ 0` below 2^64 and `x` between -250 and 250. The same as
`Float.ofScientific`, but faster. -/
def nearestFloat (c : Nat) (x : Int) : Float :=
  let p := powersOfTen[x.natAbs]?.getD 1
  if x < 0 then
    let k := 63 + p.log2 - c.log2
    let a := c <<< k
    let q := a / p
    scaled q (q * p != a) k
  else
    let a := c * p
    let b := a.log2
    if b ≤ 63 then scaled a false 0
    else
      let k := b - 63
      let q := a >>> k
      scaled q (q <<< k != a) (-(k : Int))

/-- The float nearest to `q · 2^(-k)`, or to a number slightly above it if `rest` is true. Here `q` can be of any size from
2^62 on, or smaller if `k` is 0 and `rest` false: it is cut to 64 bits at once. -/
def cutFloat (q : Nat) (rest : Bool) (k : Int) : Float :=
  let s := q.log2 - 63
  let r := q >>> s
  let rest := rest || r <<< s != q
  let k := k - s
  if -900 ≤ k ∧ k ≤ 900 then scaled r rest k
  else
    -- near the ends of the range, where `scaled` would round twice
    open Float.Model in
    .ofModel (.pack (.roundWithAccuracy .binary64 .positive (if rest then r ||| 1 else r) (-k) .exact))

/-- The float nearest to `c · 10^x`, for `c ≠ 0` of any size. The same as `Float.ofScientific`, which needs time that grows with
the square of the number of digits. -/
def anyFloat (c : Nat) (x : Int) : Float :=
  if 308 < x then Float.inf
  else if 0 ≤ x then cutFloat (c * 10 ^ x.toNat) false 0
  else if x < -(2048 + c.log2 : Int) then Float.ofScientific c true x.natAbs     -- 0, at once
  else
    let p := 10 ^ x.natAbs
    let k := 63 + p.log2 - c.log2
    let a := c <<< k
    let q := a / p
    cutFloat q (q * p != a) k

/-- The nearest floating-point number. The time grows little faster than the number of digits, whatever the exponent. -/
def toFloat (n : JsonNumber) : Float :=
  let e := n.exp.natAbs
  let x :=
    if n.coeff < 9007199254740992 && e ≤ 22 then Float.ofScientific n.coeff (decide (n.exp < 0)) e
    else if n.coeff < 18446744073709551616 && e ≤ 250 then nearestFloat n.coeff n.exp
    else anyFloat n.coeff n.exp
  if n.neg then -x else x

/-- The coefficient with its sign. -/
def signed (n : JsonNumber) : Int := if n.neg then -n.coeff else n.coeff

/-- `v`, unless `zeros` is more than the limit. -/
@[inline] def limited {α : Type} (maxZeros : Option Nat) (zeros : Nat) (v : Unit → α) : Except ConvertError α :=
  match maxZeros with
  | none => .ok (v ())
  | some z => if zeros ≤ z then .ok (v ()) else .error (.tooManyZeros z)

/-- The number as an integer, if it is one and needs at most `maxZeros` zeros after its coefficient; `none` is no
limit. -/
def toIntUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Int :=
  if n.exp < 0 then .error .notInteger
  else limited maxZeros n.exp.toNat fun _ => n.signed * 10 ^ n.exp.toNat

/-- The number as an integer, whatever its size; the only error is that it is none.

**Untrusted input**: `1e1000000000` has 12 characters and becomes an integer of about 400 MB; larger exponents
exhaust the memory. The theorems do not cover this. Set a limit with `toIntUpTo?` there. -/
def toInt? (n : JsonNumber) : Except ConvertError Int := n.toIntUpTo? none

/-- The number as a natural number, if it is one and needs at most `maxZeros` zeros after its coefficient; `none`
is no limit. -/
def toNatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Nat :=
  if n.exp < 0 then .error .notInteger
  else if n.neg then .error .negative
  else limited maxZeros n.exp.toNat fun _ => n.coeff * 10 ^ n.exp.toNat

/-- The number as a natural number, whatever its size; the only errors are that it is no integer, or
negative.

**Untrusted input**: `1e1000000000` has 12 characters and becomes an integer of about 400 MB; larger exponents
exhaust the memory. The theorems do not cover this. Set a limit with `toNatUpTo?` there. -/
def toNat? (n : JsonNumber) : Except ConvertError Nat := n.toNatUpTo? none

/-- The number as a fraction, if its exponent is at most `maxZeros` in absolute value; `none` is no limit. -/
def toRatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Rat :=
  limited maxZeros n.exp.natAbs fun _ => n.signed * (10 : Rat) ^ n.exp

/-- The number as a fraction, whatever its size.

**Untrusted input**: `1e1000000000` and `1e-1000000000` become fractions of about 400 MB; larger exponents exhaust the
memory. The theorems do not cover this. Set a limit with `toRatUpTo?` there. -/
def toRat (n : JsonNumber) : Rat := n.signed * (10 : Rat) ^ n.exp

/-- The number as an integer in the range `-2^bits ≤ i < 2^bits`. A number other than 0 with an exponent
over `bits` is outside, so no larger power is computed. -/
def toIntOfBits? (n : JsonNumber) (bits : Nat) : Option Int :=
  if n.exp < 0 ∨ (bits : Int) < n.exp then none
  else
    let i := n.signed * 10 ^ n.exp.toNat
    if -2 ^ bits ≤ i ∧ i < 2 ^ bits then some i else none

/-- The number as a natural number under `2^bits`. No large power is computed. -/
def toNatOfBits? (n : JsonNumber) (bits : Nat) : Option Nat :=
  match n.toIntOfBits? bits with
  | some (.ofNat k) => some k
  | _ => none

/-! The fixed-size integers: the number, if it is an integer in the range of the type. No large power is computed, so no
limit is needed. -/

/-- The number as a `UInt8`, if it is an integer from 0 to 2^8 - 1. -/
def toUInt8? (n : JsonNumber) : Option UInt8 := (n.toNatOfBits? 8).map .ofNat

/-- The number as a `UInt16`, if it is an integer from 0 to 2^16 - 1. -/
def toUInt16? (n : JsonNumber) : Option UInt16 := (n.toNatOfBits? 16).map .ofNat

/-- The number as a `UInt32`, if it is an integer from 0 to 2^32 - 1. -/
def toUInt32? (n : JsonNumber) : Option UInt32 := (n.toNatOfBits? 32).map .ofNat

/-- The number as a `UInt64`, if it is an integer from 0 to 2^64 - 1. -/
def toUInt64? (n : JsonNumber) : Option UInt64 := (n.toNatOfBits? 64).map .ofNat

/-- The number as a `USize`, if it is an integer in its range, which depends on the machine. -/
def toUSize? (n : JsonNumber) : Option USize := (n.toNatOfBits? System.Platform.numBits).map .ofNat

/-- The number as an `Int8`, if it is an integer from -2^7 to 2^7 - 1. -/
def toInt8? (n : JsonNumber) : Option Int8 := (n.toIntOfBits? 7).map .ofInt

/-- The number as an `Int16`, if it is an integer from -2^15 to 2^15 - 1. -/
def toInt16? (n : JsonNumber) : Option Int16 := (n.toIntOfBits? 15).map .ofInt

/-- The number as an `Int32`, if it is an integer from -2^31 to 2^31 - 1. -/
def toInt32? (n : JsonNumber) : Option Int32 := (n.toIntOfBits? 31).map .ofInt

/-- The number as an `Int64`, if it is an integer from -2^63 to 2^63 - 1. -/
def toInt64? (n : JsonNumber) : Option Int64 := (n.toIntOfBits? 63).map .ofInt

/-- The number as an `ISize`, if it is an integer in its range, which depends on the machine. -/
def toISize? (n : JsonNumber) : Option ISize := (n.toIntOfBits? (System.Platform.numBits - 1)).map .ofInt

end JsonNumber

end JsonLib
