/-
# The shortest number for a float

`JsonNumber.ofFloat?` gives, of the numbers that `toFloat` turns into this float, one with the fewest digits, and of these
the nearest to the exact value. For `n` digits only the two neighbours of the exact value need to be tried, the one
below and the one above; and what `n` digits achieve, `n + 1` do, so the least `n` is found by bisection.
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

open Internal

namespace JsonNumber

/-- The first digits of a positive number: it is `(digits + r) · 10^exp` with `0 ≤ r < 1`, and `rest` says whether
`r ≠ 0`. -/
structure Leading where
  digits : Nat
  rest : Bool
  exp : Int

/-- `(q + r) · 10^x`, where `q` has 18 or 19 digits and `rest` says whether `r ≠ 0`, with 18 digits. -/
@[inline] def leadingOf (q : Nat) (rest : Bool) (x : Int) : Leading :=
  if q < 1000000000000000000 then ⟨q, rest, x⟩ else ⟨q / 10, rest || q % 10 != 0, x + 1⟩

/-- `leading`, where `x` is the exponent of ten, for numbers of any size. -/
def leadingBig (m : Nat) (e x : Int) : Leading :=
  let a := m * pow2 e.toNat * pow10 (-x).toNat
  let b := pow2 (-e).toNat * pow10 x.toNat
  leadingOf (a / b) (a % b != 0) x

/-- The first 18 digits of `m · 2^e`. -/
def leading (m : Nat) (e : Int) : Leading :=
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
    if high >>> s = 0 then leadingOf (high <<< (64 - s) + r).toNat (r <<< s != low) x else leadingBig m e x
  else leadingBig m e x

/-- A number of at most `n` digits that gives the float `x`, where `l` is the exact value without its sign: the
neighbour below or above, whichever is nearer, and the even one if both are equally near; the other if this one gives
another float. For `n ≤ 17`. -/
def ofDigits? (x : Float) (neg : Bool) (l : Leading) (n : Nat) : Option JsonNumber :=
  let p := pow10 (18 - n)
  let c := l.digits / p
  let r := l.digits % p
  let e := l.exp + (18 - n : Nat)
  if 2 * r < p ∨ 2 * r = p ∧ l.rest = false ∧ c % 2 = 0 then
    if (floatOf neg c e).toBits = x.toBits then some (make neg c e)
    else if (floatOf neg (c + 1) e).toBits = x.toBits then some (make neg (c + 1) e) else none
  else
    if (floatOf neg (c + 1) e).toBits = x.toBits then some (make neg (c + 1) e)
    else if (floatOf neg c e).toBits = x.toBits then some (make neg c e) else none

/-- The exact value of `m · 2^e`. -/
def ofBinary (neg : Bool) (m : Nat) (e : Int) : JsonNumber :=
  make neg (m * 2 ^ e.toNat * 5 ^ (-e).toNat) (min e 0)

/-- The shortest number that `toFloat` turns into `x`; `none` for the infinities and NaN. Both zeros give 0. -/
def ofFloat? (x : Float) : Option JsonNumber :=
  match Internal.unpackFloat x with
  | .finite s m e _ =>
    let neg := s = .negative
    let l := leading m e
    match Internal.leastFound (ofDigits? x neg l) 1 18 none with
    | some n => some n
    | none => some (ofBinary neg m e) -- does not occur: 17 digits are always enough
  | .zero _ => some zero
  | _ => none

end JsonNumber

end JsonLib
