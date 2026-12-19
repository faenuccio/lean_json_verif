/-
# The shortest number for a float

`JsonNumber.ofFloat?` gives, of the numbers that `toFloat` turns into this float, one with the fewest digits, and of these
the nearest to the exact value. For `n` digits only the two neighbours of the exact value need to be tried, the one
below and the one above; and what `n` digits achieve, `n + 1` do, so the least `n` is found by bisection.

For floats from 2^(-37) to 2^52, most that occur, the search is not needed: `shortestWord` computes the interval of the numbers that
`toFloat` turns into the float, exactly and with one product of words.
-/
module

public import JsonLib.Number

@[expose] public section

namespace JsonLib

open Float.Model Float.Model.UnpackedFloat in
/-- A float taken apart: a sign, a mantissa below 2^53 and an exponent of 2; or a zero, an infinity, NaN. The same as
`UnpackedFloat.unpack` gives, but with operations on words. -/
def Internal.unpackFloat (x : Float) : UnpackedFloat :=
  let b := x.toBits
  let s : Sign := if b >>> 63 = 0 then .positive else .negative
  let e := (b >>> 52) &&& 0x7FF
  let m := b &&& 0xFFFFFFFFFFFFF
  if e = 0x7FF then if m = 0 then .infinity s else .notANumber
  else if e = 0 then
    if h : 0 < m.toNat then .finite s m.toNat (-1074) h else .zero s
  else .finite s (m.toNat + 4503599627370496) (e.toNat - 1075) (Nat.add_pos_right _ (by decide))

/-- What `t` gives for the least `n` with `lo ≤ n < hi` for which it gives something, or else `found`. Where `t` gives
something, it must do so for all greater `n`. -/
@[specialize] def Internal.leastFound {α : Type} (t : Nat → Option α) (lo hi : Nat) (found : Option α) : Option α :=
  if lo < hi then
    let n := (lo + hi) / 2
    match t n with
    | some y => leastFound t lo n (some y)
    | none => leastFound t (n + 1) hi found
  else found
termination_by hi - lo

/-! ## The usual floats, with words -/

/-- `5^j`, for `j ≤ 27`. -/
def Internal.powerOfFive (j : UInt64) : UInt64 := (5 ^ j.toNat).toUInt64
/-- `5^0`, …, `5^27`. -/
def Internal.powersOfFive : Array UInt64 := Array.ofFn (n := 28) fun i => (5 ^ i.val).toUInt64
/-- `powerOfFive`, as it is compiled: from a table. -/
@[inline] def Internal.powerOfFiveFast (j : UInt64) : UInt64 :=
  if h : j.toNat < powersOfFive.size then powersOfFive[j.toNat] else (5 ^ j.toNat).toUInt64
@[csimp] theorem Internal.powerOfFive_fast : @powerOfFive = @powerOfFiveFast := by
  funext j; unfold powerOfFive powerOfFiveFast powersOfFive; split <;> simp

/-- `c` and `f` in one word, for `c < 2^59` and `f < 32`. -/
@[inline] def Internal.packDecimal (c f : UInt64) : UInt64 := c <<< 5 ||| f

/-- `c · 10^(-f)`, packed, without the zeros at the end of `c`, of which at most `f` and at most 15 are dropped. -/
def Internal.stripZeros (c f : UInt64) : UInt64 :=
  if c % 10 ≠ 0 then packDecimal c f else
  let t := (8 : UInt64) ≤ f && c % 100000000 = 0
  let c := if t then c / 100000000 else c
  let f := if t then f - 8 else f
  let t := (4 : UInt64) ≤ f && c % 10000 = 0
  let c := if t then c / 10000 else c
  let f := if t then f - 4 else f
  let t := (2 : UInt64) ≤ f && c % 100 = 0
  let c := if t then c / 100 else c
  let f := if t then f - 2 else f
  let t := (1 : UInt64) ≤ f && c % 10 = 0
  packDecimal (if t then c / 10 else c) (if t then f - 1 else f)

-- That the multiple of `10^(1-j)` is tried first is also how zmij (https://github.com/vitaut/zmij) proceeds; no text or code
-- comes from there. See CREDITS.md.
/-- The shortest number `c · 10^(-f)` for the absolute value of the float with the bits `b`, packed; 0 if the float is not one from
2^(-37) up to 2^52, 2^52 excluded, and for 2^(-24).

The float is `m · 2^(-w)`, and `j` is the least number with `2^w ≤ 10^j`, so that `10^(-j)` is at most the distance `2^(-w)` of two
neighbouring floats, and `10^(1-j)` is more. In units of `10^(-j) · 2^(-s)`, with `s = w - j + 1`, everything is an integer: the
float is `2 * m * 5^j = c * 2^s + r`, and the numbers that `toFloat` turns into it are those less than `5^j` away, or below a power
of two only half of this. At most one multiple of `10^(1-j)` is among them, and if one is, it is the shortest. If not, the result
is the nearest multiple of `10^(-j)`; for 2^(-24) this one is not among them. -/
def Internal.shortestWord (b : UInt64) : UInt64 :=
  let w := (1075 : UInt64) - ((b >>> 52) &&& 0x7FF)
  if 88 < w - 1 then 0 else
  let m := b &&& 0xFFFFFFFFFFFFF
  let a := (m ||| 0x10000000000000) <<< 1
  let j := ((w * 78913) >>> 18) + 1        -- 78913 / 2^18 is a little less than the logarithm of 2 to the base 10
  let above := powerOfFive j
  let below := if m = 0 then above >>> 1 else above
  let s := w - j + 1
  let low := a * above
  let c := mulHigh a above <<< (64 - s) + low >>> s
  let r := low &&& ((1 <<< s) - 1)
  let d := c % 10
  if r ≤ below && d ≤ (below - r) >>> s then stripZeros (c / 10) (j - 1)
  else if 10 - d ≤ (above + r) >>> s then stripZeros (c / 10 + 1) (j - 1)
  else
    let half := (1 : UInt64) <<< (s - 1)
    if r < half || (r = half && c % 2 = 0) then if r ≤ below then packDecimal c j else 0
    else packDecimal (c + 1) j

/-! ## The other floats, with a table of powers of ten -/

/-- `⌊2^n / 10^(K-324)⌋` for the `n` that puts it between 2^127 and 2^128; `n` is found from `⌊i · log₂ 10⌋ = (i · 1741647) / 2^19`. -/
def Internal.powerOfTen128 (K : Nat) : Nat :=
  if K ≤ 324 then (10 ^ (324 - K) <<< 127) >>> (((324 - K) * 1741647) >>> 19)
  else (1 <<< (128 + (((K - 324) * 1741647) >>> 19))) / 10 ^ (K - 324)
/-- The upper words of `powerOfTen128 0`, …, `powerOfTen128 616`. -/
def Internal.powersOfTenHigh : Array UInt64 := Array.ofFn (n := 617) fun i => (powerOfTen128 i.val >>> 64).toUInt64
/-- The lower words. -/
def Internal.powersOfTenLow : Array UInt64 := Array.ofFn (n := 617) fun i => (powerOfTen128 i.val).toUInt64
/-- An element of a table, or 0. -/
@[inline] def Internal.tableWord (t : @& Array UInt64) (i : UInt64) : UInt64 := if h : i.toNat < t.size then t[i.toNat] else 0

/-- `(c, r)` for the product of `m < 2^56` and `P1 · 2^64 + P0`: it is `(c · 2^59 + r) · 2^68` up to less than `2^68 (m + 1)`, and
`r < 2^59`. -/
@[inline] def Internal.zmijProduct (m P1 P0 : UInt64) : UInt64 × UInt64 :=
  let mid0 := m * P1
  let mid := mid0 + mulHigh m P0
  let hi := mulHigh m P1 + (if mid < mid0 then 1 else 0)
  ((hi <<< 1) ||| (mid >>> 63), (mid >>> 4) &&& 0x7FFFFFFFFFFFFFF)

/-- The choice of `zmijFloat?`: `c + r / 2^59` is the float in units of `10^k`, up to less than `2 / 2^59` above it, and `H`
and `B` are, up to less than `1 / 2^59` below them, half the distance to the next float and to the one before. -/
@[inline] def Internal.zmijChoose (neg : Bool) (k : Int) (c r H B : UInt64) : Option JsonNumber :=
  let d := c % 10
  if d * 0x800000000000000 + r + 2 ≤ B then some (JsonNumber.make neg (c / 10).toNat (k + 1))
  else if (10 - d) * 0x800000000000000 - r < H then some (JsonNumber.make neg (c / 10 + 1).toNat (k + 1))
  else if B + 1 < d * 0x800000000000000 + r && H + 3 < (10 - d) * 0x800000000000000 - r then
    if r + 2 ≤ 0x400000000000000 then
      if r + 2 ≤ B then some (JsonNumber.make neg c.toNat k) else none
    else if 0x400000000000000 < r && 0x800000000000000 - r < H then some (JsonNumber.make neg (c + 1).toNat k)
    else none
  else none

/-- For the biased exponent `be` of a float: the place `K = k + 324` in the table, where `10^k ≤ 2^e < 10^(k+1)`, and the shift `h`. -/
@[inline] def Internal.zmijExponents (be : UInt64) : UInt64 × UInt64 :=
  if be < 1075 then
    let w : UInt64 := 1075 - (if be = 0 then 1 else be)
    let j : UInt64 := ((w * 315653) >>> 20) + 1
    (324 - j, (4 : UInt64) + w - ((j * 1741647) >>> 19))
  else
    let e : UInt64 := be - 1075
    let t : UInt64 := (e * 315653) >>> 20
    (324 + t, if t = 0 then 4 - e else (5 : UInt64) + ((t * 1741647) >>> 19) - e)

-- The way of zmij (https://github.com/vitaut/zmij): the value is multiplied by a power of ten of 128 bits from a table, and a
-- multiple of ten in the interval is tried first. The code is written anew; see CREDITS.md.
/-- The shortest number for a float with the bits `b`, or `none` where it does not decide. The float is `m · 2^e`, and
`10^k ≤ 2^e < 10^(k+1)`. In units of `10^k` the float is `X = 4 m Z` and half the distance to its neighbours is `2 Z`, where
`Z = 2^(e-2) / 10^k`, and the table gives `Z · 2^(125 + h)` for some `h` from 1 to 4. `X` is known up to `2^(-58)`, and where
a comparison is closer than that, or `m < 128`, the result is `none`. -/
def Internal.zmijFloat? (b : UInt64) : Option JsonNumber :=
  let be := (b >>> 52) &&& 0x7FF
  let f := b &&& 0xFFFFFFFFFFFFF
  if 2046 ≤ be then none else
  let m := if be = 0 then f else f ||| 0x10000000000000
  if m < 128 then none else
  let kh := zmijExponents be
  let K := kh.1
  let h := kh.2
  let P1 := tableWord powersOfTenHigh K
  let q := zmijProduct (m <<< (4 - h)) P1 (tableWord powersOfTenLow K)
  if 0x800000000000000 < q.2 + 2 then none else
  let H := P1 >>> (h + 1)
  zmijChoose (b >>> 63 ≠ 0) ((K.toNat : Int) - 324) q.1 q.2 H (if f = 0 && 1 < be then H >>> 1 else H)

open Internal

namespace JsonNumber

/-! ## The search -/

/-- The first digits of a positive number: it is `(digits + r) · 10^exp` with `0 ≤ r < 1`, and `rest` says whether
`r ≠ 0`. -/
structure _root_.JsonLib.Internal.JsonNumber.Leading where
  /-- The first digits. -/
  digits : Nat
  /-- Whether more digits follow that are not all zero. -/
  rest : Bool
  /-- The power of ten. -/
  exp : Int

/-- `(q + r) · 10^x`, where `q` has 18 or 19 digits and `rest` says whether `r ≠ 0`, with 18 digits. -/
@[inline] def _root_.JsonLib.Internal.JsonNumber.leadingOf (q : Nat) (rest : Bool) (x : Int) : Internal.JsonNumber.Leading :=
  if q < 1000000000000000000 then ⟨q, rest, x⟩ else ⟨q / 10, rest || q % 10 != 0, x + 1⟩

/-- `leading`, where `x` is the exponent of ten, for numbers of any size. -/
def _root_.JsonLib.Internal.JsonNumber.leadingBig (m : Nat) (e x : Int) : Internal.JsonNumber.Leading :=
  let a := m * pow2 e.toNat * pow10 (-x).toNat
  let b := pow2 (-e).toNat * pow10 x.toNat
  Internal.JsonNumber.leadingOf (a / b) (a % b != 0) x

/-- The first 18 digits of `m · 2^e`. -/
def _root_.JsonLib.Internal.JsonNumber.leading (m : Nat) (e : Int) : Internal.JsonNumber.Leading :=
  -- 78913 / 2^18 is a little less than the logarithm of 2; so there are 18 or 19 digits before the point
  let x := (log2 m + e) * 78913 / 262144 - 17
  if m < 9007199254740992 ∧ -20 < x ∧ x ≤ 0 ∧ -64 < e ∧ e < 0 then
    -- the usual case: the product of two words, shifted to the right
    let a := m.toUInt64
    let b := (pow10 (-x).toNat).toUInt64
    let s := (-e).toNat.toUInt64
    let high := mulHigh a b
    let low := a * b
    let r := low >>> s
    if high >>> s = 0 then Internal.JsonNumber.leadingOf (high <<< (64 - s) + r).toNat (r <<< s != low) x else Internal.JsonNumber.leadingBig m e x
  else Internal.JsonNumber.leadingBig m e x

/-- A number of at most `n` digits that gives the float `x`, where `l` is the exact value without its sign: the
neighbour below or above, whichever is nearer, and the even one if both are equally near; the other if this one gives
another float. For `n ≤ 17`. -/
def _root_.JsonLib.Internal.JsonNumber.ofDigits? (x : Float) (neg : Bool) (l : Internal.JsonNumber.Leading) (n : Nat) : Option JsonNumber :=
  let p := pow10 (18 - n)
  let c := l.digits / p
  let r := l.digits % p
  let e := l.exp + (18 - n : Nat)
  if 2 * r < p ∨ 2 * r = p ∧ l.rest = false ∧ c % 2 = 0 then
    if (Internal.JsonNumber.floatOf neg c e).toBits = x.toBits then some (make neg c e)
    else if (Internal.JsonNumber.floatOf neg (c + 1) e).toBits = x.toBits then some (make neg (c + 1) e) else none
  else
    if (Internal.JsonNumber.floatOf neg (c + 1) e).toBits = x.toBits then some (make neg (c + 1) e)
    else if (Internal.JsonNumber.floatOf neg c e).toBits = x.toBits then some (make neg c e) else none

/-- The exact value of `m · 2^e`. -/
def _root_.JsonLib.Internal.JsonNumber.ofBinary (neg : Bool) (m : Nat) (e : Int) : JsonNumber :=
  make neg (m * 2 ^ e.toNat * 5 ^ (-e).toNat) (min e 0)

/-- `ofFloat?`, for every float. -/
def _root_.JsonLib.Internal.JsonNumber.searchFloat? (x : Float) : Option JsonNumber :=
  match Internal.unpackFloat x with
  | .finite s m e _ =>
    let neg := s = .negative
    let l := Internal.JsonNumber.leading m e
    match Internal.leastFound (Internal.JsonNumber.ofDigits? x neg l) 1 18 none with
    | some n => some n
    | none => some (Internal.JsonNumber.ofBinary neg m e) -- does not occur: 17 digits are always enough
  | .zero _ => some zero
  | _ => none

/-- `ofFloat?` for the floats that `shortestWord` does not take: out of line, so that the usual floats do not carry it. -/
@[noinline] def _root_.JsonLib.Internal.JsonNumber.otherFloat? (x : Float) : Option JsonNumber :=
  match Internal.zmijFloat? x.toBits with
  | some n => some n
  | none => Internal.JsonNumber.searchFloat? x

/-- The shortest number that `toFloat` turns into `x`; `none` for the infinities and NaN. Both zeros give 0. -/
def ofFloat? (x : Float) : Option JsonNumber :=
  let q := shortestWord x.toBits
  if q = 0 then Internal.JsonNumber.otherFloat? x else some (make (x.toBits >>> 63 ≠ 0) (q >>> 5).toNat (-((q &&& 31).toNat : Int)))

end JsonNumber

end JsonLib
