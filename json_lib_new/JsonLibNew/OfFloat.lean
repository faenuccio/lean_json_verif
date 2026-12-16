/-
# The shortest number for a float

`JsonNumber.ofFloat?` gives, of the numbers that `toFloat` turns into this float, one with the fewest digits, and of these
the nearest to the exact value. For `n` digits only the two neighbours of the exact value need to be tried, the one
below and the one above; and what `n` digits achieve, `n + 1` do, so the least `n` is found by bisection.
-/
module

public import JsonLibNew.Number

@[expose] public section

namespace JsonLib

open Float.Model in
/-- A float taken apart: a sign, a mantissa below 2^53 and an exponent of 2; or a zero, an infinity, NaN. -/
def Internal.unpackFloat (x : Float) : UnpackedFloat :=
  UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec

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

namespace JsonNumber

/-- The first digits of a positive number: it is `(digits + r) · 10^exp` with `0 ≤ r < 1`, and `rest` says whether
`r ≠ 0`. -/
structure Leading where
  digits : Nat
  rest : Bool
  exp : Int

/-- The first 18 digits of `m · 2^e`. -/
def leading (m : Nat) (e : Int) : Leading :=
  -- 78913 / 2^18 is a little less than the logarithm of 2; so there are 18 or 19 digits before the point
  let x := (m.log2 + e) * 78913 / 262144 - 17
  let a := m * 2 ^ e.toNat * 10 ^ (-x).toNat
  let b := 2 ^ (-e).toNat * 10 ^ x.toNat
  let q := a / b
  let rest := a % b != 0
  if q < 10 ^ 18 then ⟨q, rest, x⟩ else ⟨q / 10, rest || q % 10 != 0, x + 1⟩

/-- A number of at most `n` digits that gives the float `x`, where `l` is the exact value without its sign: the
neighbour below or above, whichever is nearer, and the even one if both are equally near; the other if this one gives
another float. For `n ≤ 17`. -/
def ofDigits? (x : Float) (neg : Bool) (l : Leading) (n : Nat) : Option JsonNumber :=
  let p := 10 ^ (18 - n)
  let c := l.digits / p
  let r := l.digits % p
  let below := make neg c (l.exp + (18 - n : Nat))
  let above := make neg (c + 1) (l.exp + (18 - n : Nat))
  if 2 * r < p ∨ 2 * r = p ∧ l.rest = false ∧ c % 2 = 0 then
    if below.toFloat.toBits = x.toBits then some below
    else if above.toFloat.toBits = x.toBits then some above else none
  else
    if above.toFloat.toBits = x.toBits then some above
    else if below.toFloat.toBits = x.toBits then some below else none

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
