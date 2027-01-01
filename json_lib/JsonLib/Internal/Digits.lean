/-
# Numbers of the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The digits from `i` to `j` as a number, and the number between two positions in lowest terms. Final zeros
are dropped before the digits are converted, so none have to be divided away. Whether the last digit is 0 is asked of a word, except
for numbers with a point and more than 19 digits. Long numbers are converted by halves.
-/
module

public import JsonLib.Internal.Text
public import JsonLib.Number
public import JsonLib.OfFloat
import JsonLib.Internal.CRoutine

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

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

/-- The number from `i` to `e`. An end beyond the array is taken as its size, so that the work is bounded by the size of the array
whatever `e` is; the readers never give such an end. -/
def number (a : @& ByteArray) (i e : USize) : JsonNumber :=
  let e := if e ≤ a.usize then e else a.usize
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

/-- `f` of the parts of `number a i e`. The compiled program makes no `JsonNumber` for it. -/
@[inline] def numberWith {α : Type} (f : (neg : Bool) → (c : Nat) → (x : Int) → (c % 10 ≠ 0 ∨ neg = false ∧ c = 0 ∧ x = 0) → α)
    (a : @& ByteArray) (i e : USize) : α :=
  match inline (number a i e) with
  | ⟨neg, c, x, h⟩ => f neg c x h

/-! ## Straight to a word or a float

A typed reader needs the number only for a moment. So the compiled program makes no `JsonNumber` for it: where `number` stands in
`inline`, only its three parts are computed. -/

/-- The float nearest to the number from `i` to `e`: `(number a i e).toFloat`. -/
def floatAt (a : @& ByteArray) (i e : USize) : Float :=
  match inline (number a i e) with
  | ⟨neg, c, x, _⟩ => Internal.JsonNumber.floatOf neg c x

/-! In C (`c/routines.c`), as yyjson reads numbers: the digits into one word, then one operation of the processor where the word and
the power of ten are exact as floats, otherwise the method of Eisel and Lemire with the table `powersOfTenHigh`, `powersOfTenLow`,
which the routine is given. Where these do not decide, it calls `floatAtLean`, compiled from `floatAt` before the `csimp` lemma. -/

c_routine @[export json_lib_float_at_lean] def floatAtLean (a : ByteArray) (i e : USize) : Float := floatAt a i e
c_routine @[extern "json_lib_float_at"]
def floatAtC (_high _low : @& Array UInt64) (a : @& ByteArray) (i e : USize) : Float := floatAt a i e
c_routine def floatAtWithC (a : @& ByteArray) (i e : USize) : Float := floatAtC powersOfTenHigh powersOfTenLow a i e
c_routine @[csimp] theorem floatAt_c : @floatAt = @floatAtWithC := rfl

/-- Stands for "no word", see `wordOf`. -/
abbrev noWord : UInt64 := 0x8000000000000000

/-- The number `±c · 10^x` if it is an integer and its amount is below 2^63, a negative one as 64 bits with a sign; otherwise
`noWord`, the 64 bits of -2^63. -/
@[inline] def wordOf (neg : Bool) (c : Nat) (x : Int) : UInt64 :=
  if x < 0 ∨ 18 < x then noWord
  else
    let k := c * pow10 x.toNat
    if k ≤ 9223372036854775807 then if neg then -k.toUInt64 else k.toUInt64 else noWord

/-- `wordOf` for the number from `i` to `e`. -/
def wordAt (a : @& ByteArray) (i e : USize) : UInt64 :=
  match inline (number a i e) with
  | ⟨neg, c, x, _⟩ => wordOf neg c x

/-- The digits from `i` to `e`, after `acc`; `noWord` if there is another character. -/
def plainDigits (a : @& ByteArray) (i e : USize) (acc : UInt64) : UInt64 :=
  if i < e then
    if h : i < a.usize then
      let b := a.uget i (lt_size h)
      if isDigit b then plainDigits a (i + 1) e (acc * 10 + (b - 0x30).toUInt64) else noWord
    else noWord
  else acc
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- `wordAt`, as it is compiled: most integers are at most 18 digits and nothing else, and need one pass. -/
def wordAtFast (a : @& ByteArray) (i e : USize) : UInt64 :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 18 then plainDigits a j e 0 else noWord
  if w = noWord then wordAt a i e else if neg then -w else w

theorem usize_succ {i e : USize} (h : i < e) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.1 h
  have := e.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)

theorem usize_pred {i j : USize} (h : i < j) : (j - 1).toNat = j.toNat - 1 := by
  have := USize.lt_iff_toNat_lt.1 h
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [USize.toNat_one]; omega)), USize.toNat_one]

/-- From `i` to `e` there are only digits. -/
def OnlyDigits (a : ByteArray) (i e : USize) : Prop :=
  ∀ k : USize, i.toNat ≤ k.toNat → k.toNat < e.toNat → k < a.usize ∧ isDigit (byteAt a k) = true

theorem isDigit_le {b : UInt8} (h : isDigit b = true) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simpa [isDigit, UInt8.le_iff_toNat_le] using h

theorem plainDigits_spec {a : ByteArray} {e : USize} : ∀ {i : USize} {acc : UInt64}, plainDigits a i e acc ≠ noWord →
    OnlyDigits a i e ∧ plainDigits a i e acc = digits64 a i e acc := by
  intro i
  induction hn : e.toNat - i.toNat generalizing i with
  | zero =>
    intro acc _
    have h : ¬ i < e := by rw [USize.lt_iff_toNat_lt]; omega
    refine ⟨fun k _ _ => by omega, ?_⟩
    rw [plainDigits, digits64, ite_eq_right h]
    simp [h]
  | succ n ih =>
    intro acc h0
    have h : i < e := by rw [USize.lt_iff_toNat_lt]; omega
    rw [plainDigits, ite_eq_left h] at h0 ⊢
    split at h0
    · next h1 =>
      rw [dite_eq_left h1]
      simp only at h0 ⊢
      split at h0
      · next h2 =>
        have hb : byteAt a i = a.uget i (lt_size h1) := by rw [byteAt, dite_eq_left h1]
        obtain ⟨h3, h4⟩ := ih (by rw [usize_succ h]; omega) h0
        refine ⟨fun k hk hk' => ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; exact ⟨h1, hb ▸ h2⟩
          · have : k.toNat ≠ i.toNat := fun h => hki (USize.toNat_inj.1 h)
            exact h3 k (by rw [usize_succ h]; omega) hk'
        · rw [ite_eq_left h2, h4, digits64.eq_1 a i, dite_eq_left h1, ite_eq_left h]
          have : a.uget i (lt_size h1) ≠ 0x2E := by
            intro e; rw [e] at h2; exact absurd h2 (by decide)
          simp only [ite_eq_right this]
      · exact absurd rfl h0
    · exact absurd rfl h0

theorem pointEnd_digits {a : ByteArray} {e : USize} : ∀ {i : USize}, OnlyDigits a i e → pointEnd a i e = e := by
  intro i
  induction hn : e.toNat - i.toNat generalizing i with
  | zero =>
    intro _
    have h : ¬ i < e := by rw [USize.lt_iff_toNat_lt]; omega
    rw [pointEnd]; simp [h]
  | succ n ih =>
    intro hd
    have h : i < e := by rw [USize.lt_iff_toNat_lt]; omega
    obtain ⟨h1, h2⟩ := hd i (Nat.le_refl _) (by omega)
    rw [byteAt, dite_eq_left h1] at h2
    rw [pointEnd, dite_eq_left h1, ite_eq_left h]
    have : ¬ (a.uget i (lt_size h1) = 0x2E ∨ a.uget i (lt_size h1) = 0x65 ∨ a.uget i (lt_size h1) = 0x45) := by
      rintro (e | e | e) <;> rw [e] at h2 <;> exact absurd h2 (by decide)
    simp only [ite_eq_right this]
    exact ih (by rw [usize_succ h]; omega) fun k hk => hd k (by rw [usize_succ h] at hk; omega)

/-- One more digit at the end. -/
theorem digits64_last {a : ByteArray} {j : USize} : ∀ {i : USize} {acc : UInt64}, i < j → OnlyDigits a i j →
    digits64 a i j acc = digits64 a i (j - 1) acc * 10 + (byteAt a (j - 1) - 0x30).toUInt64 := by
  intro i
  induction hn : j.toNat - i.toNat generalizing i with
  | zero => intro _ h; have := USize.lt_iff_toNat_lt.1 h; omega
  | succ n ih =>
    intro acc h hd
    obtain ⟨h1, h2⟩ := hd i (Nat.le_refl _) (by omega)
    have hb : byteAt a i = a.uget i (lt_size h1) := by rw [byteAt, dite_eq_left h1]
    have hp : a.uget i (lt_size h1) ≠ 0x2E := by rw [← hb]; intro e; rw [e] at h2; exact absurd h2 (by decide)
    have hj := usize_pred h
    rw [digits64, dite_eq_left h1, ite_eq_left h]
    simp only [ite_eq_right hp]
    by_cases hl : i + 1 < j
    · have hl' := USize.lt_iff_toNat_lt.1 hl
      rw [usize_succ h] at hl'
      rw [ih (by rw [usize_succ h]; omega) hl fun k hk => hd k (by rw [usize_succ h] at hk; omega), digits64.eq_1 a i (j - 1),
        dite_eq_left h1, ite_eq_left (USize.lt_iff_toNat_lt.2 (by omega))]
      simp only [ite_eq_right hp]
    · have e : j - 1 = i := by
        rw [USize.lt_iff_toNat_lt, usize_succ h] at hl
        rw [← USize.toNat_inj]; omega
      rw [digits64, digits64.eq_1 a i (j - 1), e, hb]
      simp [hl]

theorem digits64_lt {a : ByteArray} {i : USize} : ∀ (n : Nat) {j : USize}, j.toNat - i.toNat = n → n ≤ 18 → OnlyDigits a i j →
    (digits64 a i j 0).toNat < 10 ^ n ∧ (i < j → (digits64 a i j 0).toNat =
      (digits64 a i (j - 1) 0).toNat * 10 + ((byteAt a (j - 1)).toNat - 48)) := by
  intro n
  induction n with
  | zero =>
    intro j hn _ _
    have h : ¬ i < j := by rw [USize.lt_iff_toNat_lt]; omega
    rw [digits64]; simp [h]
  | succ n ih =>
    intro j hn hl hd
    have h : i < j := by rw [USize.lt_iff_toNat_lt]; omega
    have hj := usize_pred h
    obtain ⟨h1, -⟩ := ih (j := j - 1) (by omega) (by omega) fun k hk hk' => hd k hk (by omega)
    have h2 := isDigit_le (hd (j - 1) (by omega) (by omega)).2
    have h3 : (byteAt a (j - 1) - 0x30).toNat = (byteAt a (j - 1)).toNat - 48 :=
      UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 h2.1)
    have h4 : (10 : Nat) ^ (n + 1) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hl
    rw [Nat.pow_succ] at h4 ⊢
    have key : (digits64 a i j 0).toNat = (digits64 a i (j - 1) 0).toNat * 10 + ((byteAt a (j - 1)).toNat - 48) := by
      rw [digits64_last h hd, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h3]
      simp only [UInt64.reduceToNat]
      omega
    exact ⟨by omega, fun _ => key⟩

/-- The zeros at the end of digits are a power of ten. -/
theorem zerosStart_digits {a : ByteArray} {i : USize} : ∀ (n : Nat) {j : USize}, j.toNat - i.toNat = n → n ≤ 18 → OnlyDigits a i j →
    (digits64 a i j 0).toNat = (digits64 a i (zerosStart a i j) 0).toNat * 10 ^ (j.toNat - (zerosStart a i j).toNat) ∧
    (zerosStart a i j = i ∨ i < zerosStart a i j ∧ (zerosStart a i j).toNat ≤ j.toNat ∧
      (digits64 a i (zerosStart a i j) 0).toNat % 10 ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro j hn _ _
    have h : ¬ i < j := by rw [USize.lt_iff_toNat_lt]; omega
    have e : zerosStart a i j = i := by rw [zerosStart, dite_eq_right h]
    have h' : ∀ k, ¬ i < k → digits64 a i k 0 = 0 := fun _ h => by rw [digits64]; simp [h]
    rw [e, h' j h, h' i (USize.lt_irrefl i)]
    simp
  | succ n ih =>
    intro j hn hl hd
    have h : i < j := by rw [USize.lt_iff_toNat_lt]; omega
    have hj := usize_pred h
    have h2 := (hd (j - 1) (by omega) (by omega)).2
    have h3 := (digits64_lt _ hn hl hd).2 h
    rw [zerosStart, dite_eq_left h]
    simp only
    split
    · next hz =>
      have hz : byteAt a (j - 1) = 0x30 := hz.resolve_right fun e => by rw [e] at h2; exact absurd h2 (by decide)
      obtain ⟨h5, h6⟩ := ih (j := j - 1) (by omega) (by omega) fun k hk hk' => hd k hk (by omega)
      have h4 : (zerosStart a i (j - 1)).toNat ≤ (j - 1).toNat := by
        rcases h6 with h6 | h6
        · rw [h6]; omega
        · exact h6.2.1
      refine ⟨?_, h6.imp_right fun h => ⟨h.1, by omega, h.2.2⟩⟩
      rw [h3, hz, h5, show j.toNat - (zerosStart a i (j - 1)).toNat = (j - 1).toNat - (zerosStart a i (j - 1)).toNat + 1 by omega,
        Nat.pow_succ, Nat.mul_assoc]
      rfl
    · next hz =>
      refine ⟨by simp, .inr ⟨h, Nat.le_refl _, ?_⟩⟩
      have h7 : (byteAt a (j - 1)).toNat ≠ 48 := fun e => hz (.inl (UInt8.toNat_inj.1 e))
      have := isDigit_le h2
      omega

/-- `number` for at most 18 digits and nothing else: the digits before the zeros at the end, and as many zeros in the exponent. -/
theorem number_plain {a : ByteArray} {i e j : USize} {neg : Bool} (hn : (byteAt a i == 0x2D) = neg)
    (hj : (if neg then i + 1 else i) = j) (hd : OnlyDigits a j e) (hl : e.toNat - j.toNat ≤ 18) :
    number a i e = if zerosStart a j e = j then JsonNumber.zero
      else JsonNumber.make neg (digits64 a j (zerosStart a j e) 0).toNat (e.toNat - (zerosStart a j e).toNat : Nat) := by
  obtain ⟨-, h3⟩ := zerosStart_digits _ rfl hl hd
  by_cases he : e ≤ a.usize
  case neg =>
    -- then nothing is from `j` to `e`, and the end taken is the size of the array
    have hje : ¬ j < e := fun h => he (USize.le_iff_toNat_le.2 (by
      have h1 := USize.lt_iff_toNat_lt.1 h
      have h2 := usize_pred h
      have := USize.lt_iff_toNat_lt.1 (hd (e - 1) (by omega) (by omega)).1
      omega))
    have hja : ¬ j < a.usize := by
      rw [USize.le_iff_toNat_le] at he; rw [USize.lt_iff_toNat_lt] at hje ⊢; omega
    have hz : zerosStart a j e = j := by rw [zerosStart, dite_eq_right hje]
    have hz' : zerosStart a j a.usize = j := by rw [zerosStart, dite_eq_right hja]
    have hp : pointEnd a j a.usize = a.usize := by rw [pointEnd, dite_eq_right hja]
    unfold number
    simp only [he, hn, hj, hp, hz, hz', USize.lt_irrefl, and_false, ite_false, ite_true]
  unfold number
  simp only [he, ite_true, hn, hj, pointEnd_digits hd, USize.lt_irrefl, and_false, ite_false]
  generalize zerosStart a j e = q at *
  rcases h3 with rfl | ⟨h3, h6, -⟩
  · simp
  · have h3' := USize.lt_iff_toNat_lt.1 h3
    have hq := USize.le_iff_toNat_le.2 h6
    have hs : q - j ≤ 18 := by
      rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_of_lt h3), toNat_18]; omega
    have hqj : q ≠ j := fun h => by rw [h] at h3; exact USize.lt_irrefl _ h3
    rw [ite_eq_right hqj, ite_eq_right hqj, ite_eq_left hq, wholeNumber, digits, ite_eq_left hs, USize.toNat_sub_of_le _ _ hq,
      Int.zero_add]

@[csimp] theorem wordAt_fast : @wordAt = @wordAtFast := by
  funext a i e
  unfold wordAtFast
  generalize hg : (byteAt a i == 0x2D) = neg
  generalize hj : (if neg then i + 1 else i) = j
  simp only [hj]
  by_cases hl : e - j ≤ 18
  case neg => rw [ite_eq_right hl, ite_eq_left rfl]
  rw [ite_eq_left hl]
  split
  · rfl
  next hw =>
  obtain ⟨hd, hv⟩ := plainDigits_spec hw
  rw [hv]
  have hn : e.toNat - j.toNat ≤ 18 := by
    by_cases h : j ≤ e
    · rwa [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ h, toNat_18] at hl
    · rw [USize.le_iff_toNat_le] at h; omega
  obtain ⟨h2, h3⟩ := zerosStart_digits _ rfl hn hd
  have h4 := (digits64_lt _ rfl hn hd).1
  have h5 : (10 : Nat) ^ (e.toNat - j.toNat) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hn
  unfold wordAt
  rw [show inline (number a i e) = number a i e from rfl, number_plain hg hj hd hn]
  generalize zerosStart a j e = q at *
  rcases h3 with rfl | ⟨h3, h6, h7⟩
  · have e0 : digits64 a q e 0 = 0 := by
      rw [← UInt64.toNat_inj, h2, digits64]; simp [USize.lt_irrefl]
    rw [e0, ite_eq_left rfl]
    cases neg <;> simp [wordOf, JsonNumber.zero]
  · have h3' := USize.lt_iff_toNat_lt.1 h3
    rw [ite_eq_right (fun h => by rw [h] at h3; exact USize.lt_irrefl _ h3), JsonNumber.make, dite_eq_left h7]
    simp only [wordOf]
    rw [ite_eq_right (by omega), pow10_eq, Int.toNat_natCast, ← h2, ite_eq_left (by omega), Nat.toUInt64, UInt64.ofNat_toNat]

/-! ## Integers in plain digits

With the option `integers := .plain`, the readers of integers take only a number written `-?(0|[1-9][0-9]*)` and not `-0`.
For the text of a number, which has no zero in front of other digits, this is: an optional minus sign, then digits only, and
not the minus sign with the single digit 0. -/

/-- From `i` to `e` there are only digits. -/
def allDigits (a : @& ByteArray) (i e : USize) : Bool :=
  if i < e then
    if h : i < a.usize then isDigit (a.uget i (lt_size h)) && allDigits a (i + 1) e else false
  else true
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The number from `i` to `e` is written in plain digits: a minus sign or none, then one digit or more and nothing else, and
it is not `-0`. -/
def plainAt (a : @& ByteArray) (i e : USize) : Bool :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  decide (j < e) && allDigits a j e && !(neg && e - j == 1 && byteAt a j == 0x30)

/-- The word of a number in plain digits, of at most 18 digits after the sign; `noWord` for every other. -/
def plainWordAt (a : @& ByteArray) (i e : USize) : UInt64 :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  if j < e ∧ e - j ≤ 18 then
    let w := plainDigits a j e 0
    if w = noWord then noWord else if neg then (if w = 0 then noWord else -w) else w
  else noWord

theorem allDigits_of_only {a : ByteArray} {e : USize} : ∀ {i : USize}, OnlyDigits a i e → allDigits a i e = true := by
  intro i
  induction hn : e.toNat - i.toNat generalizing i with
  | zero =>
    intro _
    have h : ¬ i < e := by rw [USize.lt_iff_toNat_lt]; omega
    rw [allDigits, ite_eq_right h]
  | succ n ih =>
    intro hd
    have h : i < e := by rw [USize.lt_iff_toNat_lt]; omega
    obtain ⟨h1, h2⟩ := hd i (Nat.le_refl _) (by omega)
    rw [byteAt, dite_eq_left h1] at h2
    rw [allDigits, ite_eq_left h, dite_eq_left h1, h2, Bool.true_and]
    exact ih (by rw [usize_succ h]; omega) fun k hk => hd k (by rw [usize_succ h] at hk; omega)

theorem only_of_allDigits {a : ByteArray} {e : USize} : ∀ {i : USize}, allDigits a i e = true → OnlyDigits a i e := by
  intro i
  induction hn : e.toNat - i.toNat generalizing i with
  | zero => intro _ k _ _; omega
  | succ n ih =>
    intro hd
    have h : i < e := by rw [USize.lt_iff_toNat_lt]; omega
    rw [allDigits, ite_eq_left h] at hd
    split at hd
    · next h1 =>
      rw [Bool.and_eq_true] at hd
      have h3 := ih (by rw [usize_succ h]; omega) hd.2
      intro k hk hk'
      by_cases hki : k = i
      · subst hki; exact ⟨h1, by rw [byteAt, dite_eq_left h1]; exact hd.1⟩
      · have : k.toNat ≠ i.toNat := fun h => hki (USize.toNat_inj.1 h)
        exact h3 k (by rw [usize_succ h]; omega) hk'
    · cases hd

/-- The single digit 0 is the number 0. -/
theorem digits64_zero {a : ByteArray} {j e : USize} (hj : j < e) (h1 : e - j = 1) (hd : OnlyDigits a j e) (h0 : byteAt a j = 0x30) :
    digits64 a j e 0 = 0 := by
  have hj' := USize.lt_iff_toNat_lt.1 hj
  have e1 : e.toNat = j.toNat + 1 := by
    have := congrArg USize.toNat h1
    rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt hj), USize.toNat_one] at this; omega
  have e2 : e - 1 = j := by rw [← USize.toNat_inj, usize_pred hj]; omega
  rw [digits64_last hj hd, e2, h0, digits64, dite_eq_left (hd j (Nat.le_refl _) hj').1]
  simp [USize.lt_irrefl]

/-- A word of `plainWordAt` is that of a number in plain digits, the same as `wordAt`. -/
theorem plainWordAt_spec {a : ByteArray} {i e : USize} (h : plainWordAt a i e ≠ noWord) :
    plainAt a i e = true ∧ wordAt a i e = plainWordAt a i e := by
  unfold plainWordAt at h ⊢
  dsimp only at h ⊢
  generalize hg : (byteAt a i == 0x2D) = neg at h ⊢
  generalize hj : (if neg then i + 1 else i) = j at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hl =>
  rw [ite_eq_left hl]
  split at h
  · exact absurd rfl h
  next hw =>
  obtain ⟨hd, -⟩ := plainDigits_spec hw
  refine ⟨?_, ?_⟩
  · unfold plainAt
    simp only [hg, hj, decide_eq_true hl.1, allDigits_of_only hd, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff]
    cases neg with
    | false => exact .inl (.inl rfl)
    | true =>
      simp only [ite_true] at h
      by_cases h1 : e - j = 1
      · by_cases h0 : byteAt a j = 0x30
        · obtain ⟨-, hv⟩ := plainDigits_spec hw
          rw [hv, digits64_zero hl.1 h1 hd h0] at h
          exact absurd rfl h
        · exact .inr (by simp [h0])
      · exact .inl (.inr (by simp [h1]))
  · rw [wordAt_fast]
    unfold wordAtFast
    simp only [hg, hj, ite_eq_left hl.2, ite_eq_right hw]
    cases neg with
    | false => rfl
    | true =>
      simp only [ite_true] at h ⊢
      split at h
      · exact absurd rfl h
      · next h0 => rw [ite_eq_right h0]

theorem toInt_of_word {w : UInt64} (h : w.toNat < 2 ^ 63) : w.toInt64.toInt = w.toNat := by
  rw [UInt64.toInt64, Int64.toInt]
  simp only [BitVec.toInt]
  have : ({ toUInt64 := w } : Int64).toBitVec.toNat = w.toNat := rfl
  simp only [this]
  omega

theorem toInt_of_neg_word {w : UInt64} (h : w.toNat < 2 ^ 63) (h0 : 0 < w.toNat) : (-w).toInt64.toInt = -(w.toNat : Int) := by
  rw [UInt64.toInt64, Int64.toInt]
  simp only [BitVec.toInt]
  have : ({ toUInt64 := -w } : Int64).toBitVec.toNat = (-w).toNat := rfl
  simp only [this, UInt64.toNat_neg]
  rw [show UInt64.size = 18446744073709551616 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The value of a word of `plainWordAt`: that of the digits. -/
theorem plainWordAt_value {a : ByteArray} {i e : USize} (h : plainWordAt a i e ≠ noWord) :
    (plainWordAt a i e).toInt64.toInt =
      (if byteAt a i = 0x2D then -(digits a (i + 1) e : Int) else (digits a i e : Int)) ∧
    (byteAt a i ≠ 0x2D → (plainWordAt a i e).toNat = digits a i e ∧ plainWordAt a i e < 0x8000000000000000) ∧
    (byteAt a i = 0x2D → ¬ plainWordAt a i e < 0x8000000000000000) := by
  unfold plainWordAt at h ⊢
  dsimp only at h ⊢
  have key : ∀ j, j < e ∧ e - j ≤ 18 → plainDigits a j e 0 ≠ noWord →
      (plainDigits a j e 0).toNat = digits a j e ∧ (plainDigits a j e 0).toNat < 10 ^ 18 := by
    intro j hl hw
    obtain ⟨hd, hv⟩ := plainDigits_spec hw
    have hn : e.toNat - j.toNat ≤ 18 := by
      rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_of_lt hl.1), toNat_18] at hl; exact hl.2
    have h4 := (digits64_lt _ rfl hn hd).1
    have h5 : (10 : Nat) ^ (e.toNat - j.toNat) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hn
    rw [hv, digits, ite_eq_left hl.2]
    exact ⟨rfl, by omega⟩
  by_cases hg : byteAt a i = 0x2D
  · have hg' : (byteAt a i == 0x2D) = true := by simp [hg]
    simp only [hg', ite_true] at h ⊢
    split at h
    case isFalse => exact absurd rfl h
    next hl =>
    rw [ite_eq_left hl]
    split at h
    · exact absurd rfl h
    next hw =>
    rw [ite_eq_right hw]
    split at h
    · exact absurd rfl h
    next h0 =>
    rw [ite_eq_right h0]
    obtain ⟨k1, k2⟩ := key _ hl hw
    have : 0 < (plainDigits a (i + 1) e 0).toNat := by
      rcases Nat.eq_zero_or_pos (plainDigits a (i + 1) e 0).toNat with e0 | e0
      · exact absurd (UInt64.toNat_inj.1 (by rw [e0]; rfl)) h0
      · exact e0
    refine ⟨?_, fun h => absurd hg h, fun _ hlt => ?_⟩
    · rw [toInt_of_neg_word (by omega) this, k1, ite_eq_left hg]
    · have := UInt64.lt_iff_toNat_lt.1 hlt
      rw [UInt64.toNat_neg, show UInt64.size = 18446744073709551616 from rfl, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
  · have hg' : (byteAt a i == 0x2D) = false := by simp [hg]
    simp only [hg', Bool.false_eq_true, ite_false] at h ⊢
    split at h
    case isFalse => exact absurd rfl h
    next hl =>
    rw [ite_eq_left hl]
    split at h
    · exact absurd rfl h
    next hw =>
    rw [ite_eq_right hw]
    obtain ⟨k1, k2⟩ := key _ hl hw
    refine ⟨by rw [toInt_of_word (by omega), k1, ite_eq_right hg], fun _ => ⟨k1, UInt64.lt_iff_toNat_lt.2 (by simp; omega)⟩,
      fun h => absurd h hg⟩

/-! What a word says about the number. -/

theorem wordOf_spec {neg : Bool} {c : Nat} {x : Int} (h : wordOf neg c x ≠ noWord) :
    0 ≤ x ∧ x ≤ 18 ∧ c * 10 ^ x.toNat ≤ 9223372036854775807 ∧
      wordOf neg c x = if neg then -(c * 10 ^ x.toNat).toUInt64 else (c * 10 ^ x.toNat).toUInt64 := by
  unfold wordOf at h ⊢
  split at h
  · exact absurd rfl h
  · next hx =>
    simp only [pow10_eq] at h ⊢
    split at h
    · next hk => exact ⟨by omega, by omega, hk, by rw [ite_eq_right hx, ite_eq_left hk]⟩
    · exact absurd rfl h

theorem toUInt64_small {k : Nat} (h : k ≤ 9223372036854775807) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (by decide))

variable {n : JsonNumber}

/-- A word below 2^63 is the number itself, which is not negative. -/
theorem word_natural {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w < 0x8000000000000000) :
    n.neg = false ∧ 0 ≤ n.exp ∧ n.exp ≤ 18 ∧ n.coeff * 10 ^ n.exp.toNat = w.toNat := by
  subst hw
  have h' := UInt64.lt_iff_toNat_lt.1 h
  obtain ⟨h1, h2, h3, h4⟩ := wordOf_spec (neg := n.neg) (c := n.coeff) (x := n.exp) fun e => by rw [e] at h; exact absurd h (by decide)
  rw [h4] at h' ⊢
  cases hn : n.neg with
  | false => exact ⟨rfl, h1, h2, (toUInt64_small h3).symm⟩
  | true =>
    have hc : 0 < n.coeff := by
      rcases n.reduced with h | h
      · omega
      · rw [hn] at h; exact absurd h.1 (by decide)
    have hk := Nat.mul_pos hc (Nat.pow_pos (n := n.exp.toNat) (by decide : 0 < 10))
    simp only [hn, ite_true, UInt64.toNat_neg, toUInt64_small h3, UInt64.reduceToNat] at h'
    rw [show UInt64.size = 18446744073709551616 from rfl] at h'
    omega

/-- Whether the limit `b` on the zeros allows every number that is a word: such a number has at most 18 zeros. (9e18 < 2^63
< 1e19, so 18 is tight.) -/
@[inline] def wordZeros (b : Option Nat) : Bool :=
  match b with
  | none => true
  | some z => decide (18 ≤ z)

theorem limited_word {α : Type} {b : Option Nat} (hb : wordZeros b = true) {k : Nat} (hk : k ≤ 18) (v : Unit → α) :
    Internal.JsonNumber.limited b k v = .ok (v ()) := by
  unfold Internal.JsonNumber.limited Internal.JsonNumber.zeroBound
  cases b with
  | none => rw [ite_eq_left (by unfold Internal.JsonNumber.zeroCap; dsimp only; omega)]
  | some z =>
    have : 18 ≤ z := by simpa [wordZeros] using hb
    rw [ite_eq_left (by unfold Internal.JsonNumber.zeroCap; dsimp only; omega)]

theorem toNat?_word {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w < 0x8000000000000000) {b : Option Nat}
    (hb : wordZeros b = true) : n.toNatUpTo? b = .ok w.toNat := by
  obtain ⟨h1, h2, h3, h4⟩ := word_natural hw h
  rw [JsonNumber.toNatUpTo?, ite_eq_right (by omega), h1, limited_word hb (by omega)]
  simp [h4]

theorem toUInt64?_word {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w < 0x8000000000000000) : n.toUInt64? = some w := by
  obtain ⟨h1, h2, h3, h4⟩ := word_natural hw h
  rw [JsonNumber.toUInt64?, Internal.JsonNumber.toNatOfBits?, ite_eq_right (by rw [h1]; simp; omega)]
  simp only [pow10_eq, h4, belowPow2_iff]
  rw [ite_eq_left (UInt64.toNat_lt _)]
  simp

/-- The same for all words but `noWord`, with the sign. -/
theorem word_integer {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w ≠ noWord) :
    0 ≤ n.exp ∧ n.exp ≤ 18 ∧ n.coeff * 10 ^ n.exp.toNat ≤ 9223372036854775807 ∧
      w.toInt64 = if n.neg then -.ofNat (n.coeff * 10 ^ n.exp.toNat) else .ofNat (n.coeff * 10 ^ n.exp.toNat) := by
  subst hw
  obtain ⟨h1, h2, h3, h4⟩ := wordOf_spec h
  exact ⟨h1, h2, h3, by rw [h4]; split <;> rfl⟩

theorem toInt64?_word {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w ≠ noWord) : n.toInt64? = some w.toInt64 := by
  obtain ⟨h1, h2, h3, h4⟩ := word_integer hw h
  rw [h4, JsonNumber.toInt64?_fast, Internal.JsonNumber.toInt64Fast?, ite_eq_right (by omega)]
  simp only [pow10_eq, belowPow2_iff, atMostPow2_iff]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega)]

theorem toInt?_word {w : UInt64} (hw : wordOf n.neg n.coeff n.exp = w) (h : w ≠ noWord) {b : Option Nat}
    (hb : wordZeros b = true) : n.toIntUpTo? b = .ok w.toInt64.toInt := by
  obtain ⟨h1, h2, h3, h4⟩ := word_integer hw h
  rw [h4, JsonNumber.toIntUpTo?, ite_eq_right (by omega), limited_word hb (by omega)]
  simp only [Internal.JsonNumber.signed, pow10_eq]
  split
  · rw [Int64.toInt_neg_ofNat_of_le (by omega)]; simp [Int.neg_mul]
  · rw [Int64.toInt_ofNat_of_lt (by omega)]; simp

end JsonLib.Internal
