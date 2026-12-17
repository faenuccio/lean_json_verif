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

namespace Internal

/-! ## Powers and logarithms

`10 ^ k` and `2 ^ k` are computed by the library for large integers (GMP) even if the result is 1, which costs about 400
instructions, and `Nat.log2` goes through the bits one by one. The conversions of numbers need them all the time. -/

/-- `10^0`, …, `10^250`. -/
def powersOfTen : Array Nat := Array.ofFn (n := 251) fun i => 10 ^ i.val
/-- `2^0`, …, `2^64`. -/
def powersOfTwo : Array Nat := Array.ofFn (n := 65) fun i => 2 ^ i.val

/-- `10^k`. Irreducible, since a proof that unfolds it goes through the table. -/
@[inline, irreducible] def pow10 (k : Nat) : Nat := if h : k < powersOfTen.size then powersOfTen[k] else 10 ^ k
/-- `2^k`. Irreducible as `pow10`. -/
@[inline, irreducible] def pow2 (k : Nat) : Nat := if h : k < powersOfTwo.size then powersOfTwo[k] else 2 ^ k

@[simp] theorem pow10_eq (k : Nat) : pow10 k = 10 ^ k := by unfold pow10 powersOfTen; split <;> simp
@[simp] theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := by unfold pow2 powersOfTwo; split <;> simp

/-- `k` if `n` has more than `k` bits, else 0. -/
@[inline] def halfWidth (n k : UInt64) : UInt64 := if n >>> k = 0 then 0 else k

/-- `Nat.log2` of a word, by halves. -/
def logWord (n : UInt64) : Nat :=
  let a := halfWidth n 32
  let n := n >>> a
  let b := halfWidth n 16
  let n := n >>> b
  let c := halfWidth n 8
  let n := n >>> c
  let d := halfWidth n 4
  let n := n >>> d
  let e := halfWidth n 2
  let n := n >>> e
  let f := halfWidth n 1
  (a + b + c + d + e + f).toNat

/-- `a * b / 2^64`, from the products of the halves. -/
def mulHigh (a b : UInt64) : UInt64 :=
  let a1 := a >>> 32
  let a0 := a &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let u := a1 * b0 + (a0 * b0) >>> 32
  let v := a0 * b1 + (u &&& 0xFFFFFFFF)
  a1 * b1 + u >>> 32 + v >>> 32

/-- `n.log2`. -/
@[inline] def log2 (n : Nat) : Nat := if n < 18446744073709551616 then logWord n.toUInt64 else n.log2

end Internal

open Internal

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
    let p := pow10 (pow2 (k + 1))
    if c % p = 0 then stripPowers (c / p) (x + pow2 (k + 1)) k else stripPowers c x k

/-- `make` for a coefficient that ends in the digit 0. In a number below 2^64 the zeros are dropped one by one, as no power is needed
for this. -/
def makeSlow (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if h : c = 0 then zero
  else if c < 18446744073709551616 then stripOne neg c x h
  else
    let (c, x) := stripPowers c x (log2 (log2 c))
    if h : c ≠ 0 then stripOne neg c x h else zero

/-- The number `±c · 10^x`. -/
@[inline] def make (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if h : c % 10 ≠ 0 then ⟨neg, c, x, .inl h⟩ else makeSlow neg c x

/-- An integer. -/
def ofInt (i : Int) : JsonNumber := make (decide (i < 0)) i.natAbs 0

/-- The float nearest to `q · 2^(-k)`, where `q` has 63 or 64 bits, or to a number slightly above it if `rest` is
true. The conversion of `q` rounds once; a lowest bit that is set stands for the rest. The multiplication is
exact, for `k` between -900 and 900. -/
@[inline] def scaled (q : Nat) (rest : Bool) (k : Int) : Float :=
  let q := q.toUInt64
  (if rest then q ||| 1 else q).toFloat * Float.ofBits ((1023 - k).toNat.toUInt64 <<< 52)

/-- The float nearest to `c · 10^x`, for `c ≠ 0` below 2^64 and `x` between -250 and 250. The same as
`Float.ofScientific`, but faster. -/
def nearestFloat (c : Nat) (x : Int) : Float :=
  let p := pow10 x.natAbs
  if x < 0 then
    let k := 63 + log2 p - log2 c
    let a := c <<< k
    let q := a / p
    scaled q (q * p != a) k
  else
    let a := c * p
    let b := log2 a
    if b ≤ 63 then scaled a false 0
    else
      let k := b - 63
      let q := a >>> k
      scaled q (q <<< k != a) (-(k : Int))

/-- The float nearest to `q · 2^(-k)`, or to a number slightly above it if `rest` is true. Here `q` can be of any size from
2^62 on, or smaller if `k` is 0 and `rest` false: it is cut to 64 bits at once. -/
def cutFloat (q : Nat) (rest : Bool) (k : Int) : Float :=
  let s := log2 q - 63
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
  else if 0 ≤ x then cutFloat (c * pow10 x.toNat) false 0
  else if x < -(2048 + c.log2 : Int) then Float.ofScientific c true x.natAbs     -- 0, at once
  else
    let p := pow10 x.natAbs
    let k := 63 + log2 p - log2 c
    let a := c <<< k
    let q := a / p
    cutFloat q (q * p != a) k

/-- The float nearest to `±c · 10^x`, for `c ≠ 0`. -/
def floatOf (neg : Bool) (c : Nat) (x : Int) : Float :=
  let e := x.natAbs
  let y :=
    if c < 9007199254740992 && e ≤ 22 then Float.ofScientific c (decide (x < 0)) e
    else if c < 18446744073709551616 && e ≤ 250 then nearestFloat c x
    else anyFloat c x
  if neg then -y else y

/-- The nearest floating-point number. The time grows little faster than the number of digits, whatever the exponent. -/
def toFloat (n : JsonNumber) : Float := floatOf n.neg n.coeff n.exp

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
  else limited maxZeros n.exp.toNat fun _ => n.signed * pow10 n.exp.toNat

/-- The number as an integer, whatever its size; the only error is that it is none.

**Untrusted input**: `1e1000000000` has 12 characters and becomes an integer of about 400 MB; larger exponents
exhaust the memory. The theorems do not cover this. Set a limit with `toIntUpTo?` there. -/
def toInt? (n : JsonNumber) : Except ConvertError Int := n.toIntUpTo? none

/-- The number as a natural number, if it is one and needs at most `maxZeros` zeros after its coefficient; `none`
is no limit. -/
def toNatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Nat :=
  if n.exp < 0 then .error .notInteger
  else if n.neg then .error .negative
  else limited maxZeros n.exp.toNat fun _ => n.coeff * pow10 n.exp.toNat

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
    let k := n.coeff * pow10 n.exp.toNat
    if n.neg then if k ≤ pow2 bits then some (-k) else none
    else if k < pow2 bits then some k else none

/-- The number as a natural number under `2^bits`. No large power is computed. -/
def toNatOfBits? (n : JsonNumber) (bits : Nat) : Option Nat :=
  if n.neg ∨ n.exp < 0 ∨ (bits : Int) < n.exp then none
  else
    let k := n.coeff * pow10 n.exp.toNat
    if k < pow2 bits then some k else none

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
