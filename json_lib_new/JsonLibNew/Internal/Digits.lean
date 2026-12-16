/-
# Numbers of the text

The digits from `i` to `j` as a number, and the number between two positions in lowest terms. Final zeros
are dropped before the digits are converted, so nothing is divided. Long numbers are converted by halves.
-/
module

public import JsonLibNew.Internal.Text
public import JsonLibNew.Number

@[expose] public section

namespace JsonLib.Internal

/-- The digits from `i` to `j`, after `acc`; a decimal point is passed over. At most 19 digits. -/
def digits64 (a : @& ByteArray) (i j : USize) (acc : UInt64) : UInt64 :=
  if h : i < a.usize then
    if i < j then
      let b := a.uget i (lt_size h)
      digits64 a (i + 1) j (if b = 0x2E then acc else acc * 10 + (b - 0x30).toUInt64)
    else acc
  else acc
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The powers `10^(18 · 2^k)`, …, `10^36`, `10^18`, and the width `w = 18 · 2^k` of the first, the
least such that two pieces of `w` digits suffice for `n`. -/
def powers (n : Nat) (w : Nat) (p : Nat) (ps : List Nat) : Nat → List Nat × Nat
  | 0 => (p :: ps, w)
  | fuel + 1 => if n ≤ 2 * w then (p :: ps, w) else powers n (2 * w) (p * p) (p :: ps) fuel

/-- The digits from `i` to `j`, at most `2 * w`, where `ps` begins with `10^w`. -/
def halves (a : @& ByteArray) (i j w : Nat) : List Nat → Nat
  | [] => (digits64 a i.toUSize j.toUSize 0).toNat
  | p :: ps =>
    if j - i ≤ w then halves a i j (w / 2) ps
    else halves a i (j - w) (w / 2) ps * p + halves a (j - w) j (w / 2) ps

/-- More than 18 digits. -/
def longDigits (a : @& ByteArray) (i j : Nat) : Nat :=
  let (ps, w) := powers (j - i) 18 (10 ^ 18) [] (j - i).log2
  halves a i j w ps

/-- The digits from `i` to `j`. -/
@[inline] def digits (a : @& ByteArray) (i j : USize) : Nat :=
  if j - i ≤ 18 then (digits64 a i j 0).toNat else longDigits a i.toNat j.toNat

/-- The first position from `i` with the decimal point, `e` or `E`, or `j`. -/
def pointEnd (a : @& ByteArray) (i j : USize) : USize :=
  if h : i < a.usize then
    if i < j then
      let b := a.uget i (lt_size h)
      if b = 0x2E ∨ b = 0x65 ∨ b = 0x45 then i else pointEnd a (i + 1) j
    else j
  else j
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- Back from `j`, not beyond `i`, over zeros and the decimal point: the position after the last digit
that is not zero. -/
def zerosStart (a : @& ByteArray) (i : USize) (j : USize) : USize :=
  if h : i < j then
    let b := byteAt a (j - 1)
    if b = 0x30 ∨ b = 0x2E then zerosStart a i (j - 1) else j
  else i
termination_by j.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have h1 : (1 : USize) ≤ j := USize.le_iff_toNat_le.2 (by rw [USize.toNat_one]; omega)
  rw [USize.toNat_sub_of_le _ _ h1, USize.toNat_one]; omega

/-- The exponent from `i`, after `e`, to `j`. -/
@[inline] def exponent (a : @& ByteArray) (i j : USize) : Int :=
  let b := byteAt a i
  if b = 0x2D then -(digits a (i + 1) j : Int)
  else if b = 0x2B then digits a (i + 1) j
  else digits a i j

/-- The number from `i` to `e`. -/
def number (a : @& ByteArray) (i e : USize) : JsonNumber :=
  let neg := byteAt a i == 0x2D
  let i := if neg then i + 1 else i
  -- the end of the integer digits, and of all digits
  let p := pointEnd a i e
  let m := if byteAt a p = 0x2E ∧ p < e then pointEnd a (p + 1) e else p
  let x : Int := if m < e then exponent a (m + 1) e else 0
  let q := zerosStart a i m
  if q = i then JsonNumber.zero
  else if q ≤ p then JsonNumber.make neg (digits a i q) (x + (p - q).toNat)
  else
    -- `f` digits after the point
    let f := q - p - 1
    let c := if q - i ≤ 19 then (digits64 a i q 0).toNat
      else digits a i p * 10 ^ f.toNat + digits a (p + 1) q
    JsonNumber.make neg c (x - f.toNat)

end JsonLib.Internal
