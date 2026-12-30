/-
# Numbers

A number is kept as sign, coefficient and exponent, as written, so that `1e1000000000` takes a few bytes. The form follows the
`Decimal` of Dafny's `Std.JSON`, and the rule that no power of ten is computed from an exponent outside a bounded conversion
follows Haskell's `scientific` (see `CREDITS.md`).
Parsing sets no limit. The conversions to `Int`, `Nat` and `Rat` write the zeros out, and can use much
memory. The plain forms (`toInt?`, `toNat?`, `toRat`) have no limit; in the forms beside them
(`toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`) the caller sets one. The fixed-size integers are decided
without computing a large power.
-/
module

public import JsonLib.Internal.Words
public meta import JsonLib.Internal.Tag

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

open Internal

namespace JsonNumber

/-- 0 -/
def zero : JsonNumber := ⟨false, 0, 0, .inr ⟨rfl, rfl, rfl⟩⟩
instance : Inhabited JsonNumber := ⟨zero⟩

/-- Drop the final zeros one by one. -/
def _root_.JsonLib.Internal.JsonNumber.stripOne (neg : Bool) (c : Nat) (x : Int) (h : c ≠ 0) : JsonNumber :=
  if h' : c % 10 ≠ 0 then ⟨neg, c, x, .inl h'⟩ else Internal.JsonNumber.stripOne neg (c / 10) (x + 1) (by omega)
termination_by c

/-- Drop `2^k` zeros, then `2^(k-1)`, …, then 1, each if there are as many. -/
def _root_.JsonLib.Internal.JsonNumber.stripPowers (c : Nat) (x : Int) : Nat → Nat × Int
  | 0 => if c % 10 = 0 then (c / 10, x + 1) else (c, x)
  | k + 1 =>
    let p := pow10 (pow2 (k + 1))
    if c % p = 0 then Internal.JsonNumber.stripPowers (c / p) (x + pow2 (k + 1)) k else Internal.JsonNumber.stripPowers c x k

/-- `make` for a coefficient that ends in the digit 0. In a number below 2^64 the zeros are dropped one by one, as no power is needed
for this. -/
def _root_.JsonLib.Internal.JsonNumber.makeSlow (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if h : c = 0 then zero
  else if isWord c then Internal.JsonNumber.stripOne neg c x h
  else
    let (c, x) := Internal.JsonNumber.stripPowers c x (log2 (log2 c))
    if h : c ≠ 0 then Internal.JsonNumber.stripOne neg c x h else zero

/-- The number `±c · 10^x`. -/
@[inline] def make (neg : Bool) (c : Nat) (x : Int) : JsonNumber :=
  if h : c % 10 ≠ 0 then ⟨neg, c, x, .inl h⟩ else Internal.JsonNumber.makeSlow neg c x

/-- An integer. -/
def ofInt (i : Int) : JsonNumber := make (decide (i < 0)) i.natAbs 0

/-! Lean keeps an `Int` outside the 32-bit range as a large integer, also where a `Nat` or an `Int64` is none. So the
compiled program goes around `Int` for the other types. -/

/-- A natural number. -/
@[json_internal] def ofNat (n : Nat) : JsonNumber := ofInt n
/-- `ofNat`, as it is compiled. -/
def _root_.JsonLib.Internal.JsonNumber.ofNatFast (n : Nat) : JsonNumber := make false n 0
@[json_internal, csimp] theorem ofNat_fast : @ofNat = @Internal.JsonNumber.ofNatFast := by
  funext n; simp only [ofNat, ofInt, Internal.JsonNumber.ofNatFast, Int.natAbs_natCast]; congr 1

/-- An integer of 64 bits. -/
def _root_.JsonLib.Internal.JsonNumber.ofInt64 (n : Int64) : JsonNumber := ofInt n.toInt
/-- `ofInt64`, as it is compiled. -/
def _root_.JsonLib.Internal.JsonNumber.ofInt64Fast (n : Int64) : JsonNumber := make (decide (n < 0)) (magnitude n).toNat 0
@[csimp] theorem _root_.JsonLib.Internal.JsonNumber.ofInt64_fast : @Internal.JsonNumber.ofInt64 = @Internal.JsonNumber.ofInt64Fast := by
  funext n; simp only [Internal.JsonNumber.ofInt64, ofInt, Internal.JsonNumber.ofInt64Fast, magnitude_toNat, Int64.lt_iff_toInt_lt, Int64.toInt_zero]

/-- The float nearest to `q · 2^(-k)`, where `q` has 63 or 64 bits, or to a number slightly above it if `rest` is
true. The conversion of `q` rounds once; a lowest bit that is set stands for the rest. The multiplication is
exact, for `k` between -900 and 900. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.scaled (q : Nat) (rest : Bool) (k : Int) : Float :=
  let q := q.toUInt64
  (if rest then q ||| 1 else q).toFloat * Float.ofBits ((1023 - k).toNat.toUInt64 <<< 52)

/-- The float nearest to `c · 10^x`, for `c ≠ 0` below 2^64 and `x` between -250 and 250. The same as
`Float.ofScientific`, but faster. -/
def _root_.JsonLib.Internal.JsonNumber.nearestFloat (c : Nat) (x : Int) : Float :=
  let p := pow10 x.natAbs
  if x < 0 then
    let k := 63 + log2 p - log2 c
    let a := c <<< k
    let q := a / p
    Internal.JsonNumber.scaled q (q * p != a) k
  else
    let a := c * p
    let b := log2 a
    if b ≤ 63 then Internal.JsonNumber.scaled a false 0
    else
      let k := b - 63
      let q := a >>> k
      Internal.JsonNumber.scaled q (q <<< k != a) (-(k : Int))

/-- The first 64 binary digits of `10^(i - 250)`. The digits after them are cut off. -/
def _root_.JsonLib.Internal.JsonNumber.powerWord (i : Nat) : UInt64 :=
  let p := 10 ^ (i - 250 + (250 - i))
  if 250 ≤ i then (p <<< 63 >>> p.log2).toUInt64 else (1 <<< (64 + p.log2) / p).toUInt64

/-- `961 + e`, where `2^e` is the greatest power of two up to `10^(i - 250)`. -/
def _root_.JsonLib.Internal.JsonNumber.powerExponent (i : Nat) : Nat :=
  let p := 10 ^ (i - 250 + (250 - i))
  if 250 ≤ i then 961 + p.log2 else 960 - p.log2

/-! The compiled program takes both from tables. In the logic the tables do not occur, so that a proof by computation computes only
the one power that it needs. -/

/-- The words for `10^(-250)`, …, `10^250`. -/
def _root_.JsonLib.Internal.JsonNumber.powerWords : Array UInt64 := Array.ofFn (n := 501) fun i => Internal.JsonNumber.powerWord i.val
/-- The exponents for `10^(-250)`, …, `10^250`. -/
def _root_.JsonLib.Internal.JsonNumber.powerExponents : Array Nat := Array.ofFn (n := 501) fun i => Internal.JsonNumber.powerExponent i.val

/-- `powerWord`, as it is compiled. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.powerWordFast (i : Nat) : UInt64 := if h : i < Internal.JsonNumber.powerWords.size then Internal.JsonNumber.powerWords[i] else Internal.JsonNumber.powerWord i
/-- `powerExponent`, as it is compiled. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.powerExponentFast (i : Nat) : Nat := if h : i < Internal.JsonNumber.powerExponents.size then Internal.JsonNumber.powerExponents[i] else Internal.JsonNumber.powerExponent i

@[csimp] theorem _root_.JsonLib.Internal.JsonNumber.powerWord_fast : @Internal.JsonNumber.powerWord = @Internal.JsonNumber.powerWordFast := by
  funext i; unfold Internal.JsonNumber.powerWordFast Internal.JsonNumber.powerWords; split <;> simp
@[csimp] theorem _root_.JsonLib.Internal.JsonNumber.powerExponent_fast : @Internal.JsonNumber.powerExponent = @Internal.JsonNumber.powerExponentFast := by
  funext i; unfold Internal.JsonNumber.powerExponentFast Internal.JsonNumber.powerExponents; split <;> simp

-- After the method of Eisel and Lemire (D. Lemire, "Number Parsing at a Gigabyte per Second", https://arxiv.org/abs/2101.11408),
-- with powers of 64 bits in place of 128: where these do not decide, `nearestFloat` does. See CREDITS.md.
/-- The same float as `nearestFloat`, mostly by one product of words.

`q` is the upper half of the product of two words: `c`, shifted until its highest bit is set, and the word for `10^x`. Two things
are lost: the lower half of the product, which is less than 1 in units of `q`, and what the digits cut off from the power would
have added, less than 1 too. So the exact number, Internal.JsonNumber.scaled by a power of two, is at least `q` and less than `q + 2`.

A float has 53 binary digits and `q` has 63 or 64. So the numbers at which rounding changes, half-way between two floats, are
multiples of 2^9, and so are the floats themselves. If no multiple of 2^9 lies from `q` to `q + 2`, with `q + 2` itself allowed,
then `q ||| 1` and the exact number lie between the same two multiples and have the same nearest float. This is the test on the
last nine bits. For numbers that are spread evenly it fails for about one in 250, and always if the exact number is half-way between
two floats; then `nearestFloat` decides.

For `x = 0` the conversion of the word rounds already. Without this case the test would fail for all integers from 2^53 to 2^54. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.wordFloat (c : Nat) (x : Int) : Float :=
  let w := c.toUInt64
  if x = 0 then w.toFloat else
  let i := (x + 250).toNat
  let l := logWord w
  let q := mulHigh (w <<< (63 - l).toUInt64) (Internal.JsonNumber.powerWord i)
  if 2 ≤ (q + 1) &&& 511 then (q ||| 1).toFloat * Float.ofBits ((Internal.JsonNumber.powerExponent i + l).toUInt64 <<< 52)
  else Internal.JsonNumber.nearestFloat c x

/-- The float nearest to `q · 2^(-k)`, or to a number slightly above it if `rest` is true. Here `q` can be of any size from
2^62 on, or smaller if `k` is 0 and `rest` false: it is cut to 64 bits at once. -/
def _root_.JsonLib.Internal.JsonNumber.cutFloat (q : Nat) (rest : Bool) (k : Int) : Float :=
  let s := log2 q - 63
  let r := q >>> s
  let rest := rest || r <<< s != q
  let k := k - s
  if -900 ≤ k ∧ k ≤ 900 then Internal.JsonNumber.scaled r rest k
  else
    -- near the ends of the range, where `scaled` would round twice
    open Float.Model in
    .ofModel (.pack (.roundWithAccuracy .binary64 .positive (if rest then r ||| 1 else r) (-k) .exact))

/-- The float nearest to `c · 10^x`, for `c ≠ 0` of any size. The same as `Float.ofScientific`, which needs time that grows with
the square of the number of digits. -/
def _root_.JsonLib.Internal.JsonNumber.anyFloat (c : Nat) (x : Int) : Float :=
  if 308 < x then Float.inf
  else if 0 ≤ x then Internal.JsonNumber.cutFloat (c * pow10 x.toNat) false 0
  else if x < -(2048 + c.log2 : Int) then Float.ofScientific c true x.natAbs     -- 0, at once
  else
    let p := pow10 x.natAbs
    let k := 63 + log2 p - log2 c
    let a := c <<< k
    let q := a / p
    Internal.JsonNumber.cutFloat q (q * p != a) k

/-- The float nearest to `±c · 10^x`, for `c ≠ 0`. -/
def _root_.JsonLib.Internal.JsonNumber.floatOf (neg : Bool) (c : Nat) (x : Int) : Float :=
  let e := x.natAbs
  let y :=
    if c < 9007199254740992 && e ≤ 22 then Float.ofScientific c (decide (x < 0)) e
    else if isWord c && e ≤ 250 then Internal.JsonNumber.wordFloat c x
    else Internal.JsonNumber.anyFloat c x
  if neg then -y else y

/-- The nearest floating-point number. The time grows little faster than the number of digits, whatever the exponent. -/
def toFloat (n : JsonNumber) : Float := Internal.JsonNumber.floatOf n.neg n.coeff n.exp

/-- The coefficient with its sign. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.signed (n : JsonNumber) : Int := if n.neg then -n.coeff else n.coeff

/-- `v`, unless `zeros` is more than the limit. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.limited {α : Type} (maxZeros : Option Nat) (zeros : Nat) (v : Unit → α) : Except ConvertError α :=
  match maxZeros with
  | none => .ok (v ())
  | some z => if zeros ≤ z then .ok (v ()) else .error (.tooManyZeros z)

/-- The number as an integer, if it is one and needs at most `maxZeros` zeros after its coefficient; `none` is no
limit. -/
def toIntUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Int :=
  if n.exp < 0 then .error .notInteger
  else Internal.JsonNumber.limited maxZeros n.exp.toNat fun _ => (Internal.JsonNumber.signed n) * pow10 n.exp.toNat

/-- The number as an integer, whatever its size, without a limit; the only error is that it is none. For texts from others
use `toIntUpTo? (some 5000)`, the limit that `ReadOptions` sets by default.

**Untrusted input**: `1e1000000000` has 12 characters and becomes an integer of about 400 MB; larger exponents
exhaust the memory or stop the program
(an exponent of 2^32 or more on a coefficient other than 0 makes `Nat.pow` panic, which cannot be caught and ends
the program). The theorems do not cover this. -/
def toInt? (n : JsonNumber) : Except ConvertError Int := n.toIntUpTo? none

/-- The number as a natural number, if it is one and needs at most `maxZeros` zeros after its coefficient; `none`
is no limit. -/
def toNatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Nat :=
  if n.exp < 0 then .error .notInteger
  else if n.neg then .error .negative
  else Internal.JsonNumber.limited maxZeros n.exp.toNat fun _ => n.coeff * pow10 n.exp.toNat

/-- The number as a natural number, whatever its size, without a limit; the only errors are that it is no integer, or
negative. For texts from others use `toNatUpTo? (some 5000)`, the limit that `ReadOptions` sets by default.

**Untrusted input**: `1e1000000000` has 12 characters and becomes an integer of about 400 MB; larger exponents
exhaust the memory or stop the program
(an exponent of 2^32 or more on a coefficient other than 0 makes `Nat.pow` panic, which cannot be caught and ends
the program). The theorems do not cover this. -/
def toNat? (n : JsonNumber) : Except ConvertError Nat := n.toNatUpTo? none

/-- The number as a fraction, if its exponent is at most `maxZeros` in absolute value; `none` is no limit. -/
def toRatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Rat :=
  Internal.JsonNumber.limited maxZeros n.exp.natAbs fun _ => (Internal.JsonNumber.signed n) * (10 : Rat) ^ n.exp

/-- The number as a fraction, whatever its size, without a limit. For texts from others use `toRatUpTo? (some 5000)`.

**Untrusted input**: `1e1000000000` and `1e-1000000000` become fractions of about 400 MB; larger exponents exhaust the
memory or stop the program
(an exponent of 2^32 or more on a coefficient other than 0 makes `Nat.pow` panic, which cannot be caught and ends
the program). The theorems do not cover this. -/
def toRat (n : JsonNumber) : Rat := (Internal.JsonNumber.signed n) * (10 : Rat) ^ n.exp

/-- The least `d` from `k` on with `c < 10^d`. -/
def _root_.JsonLib.Internal.JsonNumber.digitsFrom (c k : Nat) : Nat :=
  if c < pow10 k then k else Internal.JsonNumber.digitsFrom c (k + 1)
termination_by c - k
decreasing_by
  have : k < 10 ^ k := Nat.lt_pow_self (by decide)
  simp only [pow10_eq] at *
  omega

/-- The number of decimal digits of `c`, 0 for 0. The search begins at `log2 c · 1233 / 4096`, less than the number of
digits; if `c` were below `10` to that power, it would begin at 0. -/
def _root_.JsonLib.Internal.JsonNumber.digitCount (c : Nat) : Nat :=
  let s := (c.log2 * 1233) >>> 12
  if c < pow10 s then Internal.JsonNumber.digitsFrom c 0 else Internal.JsonNumber.digitsFrom c s

/-- Whether the number is an integer, such as `5`, `-12`, `1e3` or `1.50e2`, but not `1.5`. -/
def isInteger (n : JsonNumber) : Bool := decide (0 ≤ n.exp)

/-- The place of the first digit: the digits of the coefficient and the exponent added, so that `10^(d-1) ≤ |n| < 10^d` for
`d = integerDigits n` and `n` other than 0; 0 has 0. For a number whose value is an integer, however it is written (`1e3`,
`-125`, `1.50e2`), it is the number of its digits, which `toIntUpTo?` writes out (4, 3, 3); this is `integerDigits_spec` in
`JsonLibVerif/Number.lean`. For a number that is not an integer it is the number of digits before the point if `1 ≤ |n|`
(`1.5`: 1), and otherwise 0 less the zeros between the point and the first digit (`0.5`: 0, `0.05`: -1); no theorem is about
these. Without a conversion, it tells how large a number is: a limit on it is a limit on the memory that `toInt?` would need,
about `integerDigits · 0.42` bytes. -/
def integerDigits (n : JsonNumber) : Int := (Internal.JsonNumber.digitCount n.coeff : Int) + n.exp

/-- The number as an integer in the range `-2^bits ≤ i < 2^bits`. A number other than 0 with an exponent
over `bits` is outside, so no larger power is computed. -/
def _root_.JsonLib.Internal.JsonNumber.toIntOfBits? (n : JsonNumber) (bits : Nat) : Option Int :=
  if n.exp < 0 ∨ (bits : Int) < n.exp then none
  else
    let k := n.coeff * pow10 n.exp.toNat
    if n.neg then if atMostPow2 k bits then some (-k) else none
    else if belowPow2 k bits then some k else none

/-- The number as a natural number under `2^bits`. No large power is computed. -/
def _root_.JsonLib.Internal.JsonNumber.toNatOfBits? (n : JsonNumber) (bits : Nat) : Option Nat :=
  if n.neg ∨ n.exp < 0 ∨ (bits : Int) < n.exp then none
  else
    let k := n.coeff * pow10 n.exp.toNat
    if belowPow2 k bits then some k else none

/-! The fixed-size integers: the number, if it is an integer in the range of the type. No large power is computed, so no
limit is needed. -/

/-- The number as a `UInt8`, if it is an integer from 0 to 2^8 - 1. -/
def toUInt8? (n : JsonNumber) : Option UInt8 := ((Internal.JsonNumber.toNatOfBits? n) 8).map .ofNat

/-- The number as a `UInt16`, if it is an integer from 0 to 2^16 - 1. -/
def toUInt16? (n : JsonNumber) : Option UInt16 := ((Internal.JsonNumber.toNatOfBits? n) 16).map .ofNat

/-- The number as a `UInt32`, if it is an integer from 0 to 2^32 - 1. -/
def toUInt32? (n : JsonNumber) : Option UInt32 := ((Internal.JsonNumber.toNatOfBits? n) 32).map .ofNat

/-- The number as a `UInt64`, if it is an integer from 0 to 2^64 - 1. -/
def toUInt64? (n : JsonNumber) : Option UInt64 := ((Internal.JsonNumber.toNatOfBits? n) 64).map .ofNat

/-- The number as a `USize`, if it is an integer in its range, which depends on the machine. -/
def toUSize? (n : JsonNumber) : Option USize := ((Internal.JsonNumber.toNatOfBits? n) System.Platform.numBits).map .ofNat

/-- The number as an `Int8`, if it is an integer from -2^7 to 2^7 - 1. -/
def toInt8? (n : JsonNumber) : Option Int8 := ((Internal.JsonNumber.toIntOfBits? n) 7).map .ofInt

/-- The number as an `Int16`, if it is an integer from -2^15 to 2^15 - 1. -/
def toInt16? (n : JsonNumber) : Option Int16 := ((Internal.JsonNumber.toIntOfBits? n) 15).map .ofInt

/-- The number as an `Int32`, if it is an integer from -2^31 to 2^31 - 1. -/
def toInt32? (n : JsonNumber) : Option Int32 := ((Internal.JsonNumber.toIntOfBits? n) 31).map .ofInt

/-- The number as an `Int64`, if it is an integer from -2^63 to 2^63 - 1. -/
def toInt64? (n : JsonNumber) : Option Int64 := ((Internal.JsonNumber.toIntOfBits? n) 63).map .ofInt

/-- `toInt64?`, as it is compiled: without an `Int`, which would be a large integer. -/
def _root_.JsonLib.Internal.JsonNumber.toInt64Fast? (n : JsonNumber) : Option Int64 :=
  if n.exp < 0 ∨ ((63 : Nat) : Int) < n.exp then none
  else
    let k := n.coeff * pow10 n.exp.toNat
    if n.neg then if atMostPow2 k 63 then some (-.ofNat k) else none
    else if belowPow2 k 63 then some (.ofNat k) else none
@[json_internal, csimp] theorem toInt64?_fast : @toInt64? = @Internal.JsonNumber.toInt64Fast? := by
  funext n
  simp only [toInt64?, Internal.JsonNumber.toIntOfBits?, Internal.JsonNumber.toInt64Fast?]
  generalize n.coeff * pow10 n.exp.toNat = k
  split
  · rfl
  repeat' split
  all_goals simp [Int64.ofInt_neg, Int64.ofInt_eq_ofNat]

/-- The number as an `ISize`, if it is an integer in its range, which depends on the machine. -/
def toISize? (n : JsonNumber) : Option ISize := ((Internal.JsonNumber.toIntOfBits? n) (System.Platform.numBits - 1)).map .ofInt

end JsonNumber

end JsonLib
