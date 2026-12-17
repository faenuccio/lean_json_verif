/-
# Numbers of the text

The digits from `i` to `j` as a number, and the number between two positions in lowest terms. Final zeros
are dropped before the digits are converted, so none have to be divided away. Whether the last digit is 0 is asked of a word, except
for numbers with a point and more than 19 digits. Long numbers are converted by halves.
-/
module

public import JsonLib.Internal.Text
public import JsonLib.Number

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
  let (ps, w) := powers (j - i) 18 (10 ^ 18) [] (log2 (j - i))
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

/-! ## Integers of more than 18 digits

A large number is made in lowest terms without a division: the last 18 digits are a word, and they say whether the last digit is 0.
The theorem `wholeNumber_fast` holds for all bytes, also for those that are no digits. -/

/-- The number `±c · 10^x`, where `c` is given by the digits from `i` to `j`. -/
def wholeNumber (neg : Bool) (a : @& ByteArray) (i j : USize) (x : Int) : JsonNumber := JsonNumber.make neg (digits a i j) x

/-- The number `±(high · 10^18 + low) · 10^x`. The second case does not occur in a text that has been indexed, since zeros at the end are
dropped before; it is there because the theorem is about all bytes. -/
def joined (neg : Bool) (high low : Nat) (x : Int) : JsonNumber :=
  if h : low % 10 ≠ 0 then ⟨neg, high * 1000000000000000000 + low, x, .inl (by omega)⟩
  else JsonNumber.make neg (high * 1000000000000000000 + low) x

/-- `wholeNumber` for more than 18 digits. A function of its own, so that the code for short numbers stays small. -/
@[noinline] def longNumber (neg : Bool) (a : @& ByteArray) (i j : USize) (x : Int) : JsonNumber :=
  if i < j ∧ 18 < j - i then joined neg (digits a i (j - 18)) (digits64 a (j - 18) j 0).toNat x
  else JsonNumber.make neg (digits a i j) x

/-- `wholeNumber`, as it is compiled. -/
@[inline] def wholeNumberFast (neg : Bool) (a : @& ByteArray) (i j : USize) (x : Int) : JsonNumber :=
  if j - i ≤ 18 then JsonNumber.make neg (digits64 a i j 0).toNat x else longNumber neg a i j x

/-- The powers that `halves` uses: the first is `10^w`, the last `10^18`. -/
inductive Powers : List Nat → Nat → Prop
  | one : Powers [10 ^ 18] 18
  | double {ps w} : Powers ps w → Powers (10 ^ (2 * w) :: ps) (2 * w)

theorem powers_spec {n : Nat} : ∀ (fuel : Nat) {w p : Nat} {ps : List Nat}, Powers (p :: ps) w → p = 10 ^ w →
    n ≤ 2 * w * 2 ^ fuel → ∀ {r : List Nat × Nat}, powers n w p ps fuel = r → Powers r.1 r.2 ∧ n ≤ 2 * r.2 := by
  intro fuel
  induction fuel with
  | zero => intro w p ps h _ hn r hr; subst hr; exact ⟨h, by simpa [powers] using hn⟩
  | succ fuel ih =>
    intro w p ps h hp hn r hr
    rw [powers] at hr
    split at hr
    · next h' => subst hr; exact ⟨h, h'⟩
    · have e : p * p = 10 ^ (2 * w) := by rw [hp, ← Nat.pow_add]; congr 1; omega
      rw [e] at hr
      exact ih h.double rfl (by rw [Nat.pow_succ] at hn; grind) hr

/-- The same number as `halves`, from pieces of 18 digits one after the other, counted from the end. -/
def pieces (a : ByteArray) (i j : Nat) : Nat :=
  if j - i ≤ 18 then (digits64 a i.toUSize j.toUSize 0).toNat
  else pieces a i (j - 18) * 10 ^ 18 + (digits64 a (j - 18).toUSize j.toUSize 0).toNat
termination_by j - i

theorem pieces_split {a : ByteArray} {i : Nat} : ∀ (n : Nat) {j : Nat}, 18 * (n + 1) < j - i →
    pieces a i j = pieces a i (j - 18 * (n + 1)) * 10 ^ (18 * (n + 1)) + pieces a (j - 18 * (n + 1)) j := by
  intro n
  induction n with
  | zero =>
    intro j h
    rw [pieces, ite_eq_right (by omega), pieces.eq_1 a (j - 18 * (0 + 1)) j, ite_eq_left (by omega)]
  | succ n ih =>
    intro j h
    have e : j - 18 - 18 * (n + 1) = j - 18 * (n + 1 + 1) := by omega
    rw [pieces, ite_eq_right (by omega), ih (by omega), e, pieces.eq_1 a (j - 18 * (n + 1 + 1)) j, ite_eq_right (by omega),
      show 18 * (n + 1 + 1) = 18 * (n + 1) + 18 by omega, Nat.pow_add]
    generalize 10 ^ (18 * (n + 1)) = p
    grind

theorem Powers.width {ps : List Nat} {w : Nat} (h : Powers ps w) : ∃ n, w = 18 * (n + 1) := by
  induction h with
  | one => exact ⟨0, rfl⟩
  | double _ ih => obtain ⟨n, rfl⟩ := ih; exact ⟨2 * n + 1, by omega⟩

theorem halves_pieces {a : ByteArray} {ps : List Nat} {w : Nat} (h : Powers ps w) : ∀ {i j : Nat}, j - i ≤ 2 * w →
    halves a i j w ps = pieces a i j := by
  induction h with
  | one =>
    intro i j hl
    rw [halves, pieces]
    split
    · rw [halves]
    · rw [halves, halves, pieces, ite_eq_left (by omega)]
  | @double ps w h ih =>
    intro i j hl
    obtain ⟨n, hn⟩ := h.double.width
    rw [halves, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    split
    · exact ih (by omega)
    · rw [ih (by omega), ih (by omega), hn, ← pieces_split n (by omega)]

theorem longDigits_pieces (a : ByteArray) (i j : Nat) : longDigits a i j = pieces a i j := by
  have hb : j - i ≤ 2 * 18 * 2 ^ (j - i).log2 := by
    have := Nat.lt_log2_self (n := j - i)
    rw [Nat.pow_succ] at this
    omega
  rw [longDigits, log2_eq]
  obtain ⟨h1, h2⟩ := powers_spec _ .one rfl hb rfl
  exact halves_pieces h1 h2

theorem toNat_18 : (18 : USize).toNat = 18 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem digits_pieces {a : ByteArray} {i j : USize} (h : i ≤ j) : digits a i j = pieces a i.toNat j.toNat := by
  have e : ∀ k : USize, k.toNat.toUSize = k := fun k => USize.ofNat_toNat
  rw [digits]
  split
  · next hl =>
    rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ h, toNat_18] at hl
    rw [pieces, ite_eq_left hl, e, e]
  · exact longDigits_pieces a _ _

theorem longNumber_eq (neg : Bool) (a : ByteArray) (i j : USize) (x : Int) : longNumber neg a i j x = wholeNumber neg a i j x := by
  have e : ∀ k : USize, k.toNat.toUSize = k := fun k => USize.ofNat_toNat
  unfold wholeNumber longNumber
  split
  · next h =>
    have h1 := USize.le_of_lt h.1
    have h2 := USize.lt_iff_toNat_lt.1 h.2
    rw [USize.toNat_sub_of_le _ _ h1, toNat_18] at h2
    have h3 : (j - 18).toNat = j.toNat - 18 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [toNat_18]; omega)), toNat_18]
    have h4 : digits a i j = digits a i (j - 18) * 1000000000000000000 + (digits64 a (j - 18) j 0).toNat := by
      rw [digits_pieces h1, digits_pieces (USize.le_iff_toNat_le.2 (by omega)), h3, pieces, ite_eq_right (by omega), e, ← h3, e]
    rw [h4, joined]
    split
    · next h5 => rw [JsonNumber.make, dite_eq_left (by omega)]
    · rfl
  · rfl

@[csimp] theorem wholeNumber_fast : @wholeNumber = @wholeNumberFast := by
  funext neg a i j x
  unfold wholeNumberFast
  split
  · next h => rw [wholeNumber, digits, ite_eq_left h]
  · exact (longNumber_eq neg a i j x).symm

/-! ## The number -/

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
  else if q ≤ p then wholeNumber neg a i q (x + (p - q).toNat)
  else
    -- `f` digits after the point
    let f := q - p - 1
    let c := if q - i ≤ 19 then (digits64 a i q 0).toNat
      else digits a i p * pow10 f.toNat + digits a (p + 1) q
    JsonNumber.make neg c (x - f.toNat)

end JsonLib.Internal
