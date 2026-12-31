/-
# A number of the text in one pass

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`number` finds the point, the exponent and the zeros at the end in passes of their own, then reads the digits once more. For a
tree, `numberScan` reads the digits and finds the point and the exponent in one pass, and makes the value at once. It gives the
same value as `number` for all bytes (`numberScan_eq`). Where the digits end in 0 (`12.50`, `10e3`, `0.00`) the scan has found the
point and the end of the digits, and `numberTail` makes the value as `number` does from there: `zerosStart` goes back over the
zeros, and the digits before them are read again, so the point and the exponent are not looked for a second time. An integer that
ends in 0 (`1000`) is made in the one pass, through `makeSlow`. Where it cannot tell the value cheaply it goes the way of `number`
(`numberWith numberOf`): for more than 18 digits; for no digit before the point, the exponent or the end; for a point with no
digit after it; for a second point; for a byte of the integer part that is not a digit, a point, `e` or `E`; and where the end
lies beyond the array. Bytes of the fraction and the
exponent are not checked: the scan computes from them what `number` computes. So on bytes that are not a JSON number, which the
reader never gives it, `numberScan` either falls back to `number` (for example for a second point, or a byte of the integer part
that is not a digit, a point, `e` or `E`) or computes what `number` computes; `numberScan_eq` has no hypothesis on the bytes.
-/
module

public import JsonLib.Types
public import JsonLib.Internal.Digits

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- The number 0, made once. -/
def jsonZero : Json := .num JsonNumber.zero

/-- The number with these parts; 0 is not made again. -/
@[inline] def numberOf (neg : Bool) (c : Nat) (x : Int) (h : c % 10 ≠ 0 ∨ neg = false ∧ c = 0 ∧ x = 0) : Json :=
  if c = 0 then jsonZero else .number neg c x h

theorem numberWith_numberOf (a : ByteArray) (i e : USize) : numberWith numberOf a i e = .num (number a i e) := by
  unfold numberWith inline
  generalize number a i e = n
  obtain ⟨neg, c, x, h⟩ := n
  show (if c = 0 then jsonZero else .number neg c x h) = _
  by_cases hc : c = 0
  · subst hc
    rcases h with h | ⟨rfl, -, rfl⟩
    · exact absurd rfl h
    · rfl
  · simp only [hc, ↓reduceIte]; rfl

/-- The value `±c · 10^x`, without making a `JsonNumber` where the last digit is not 0; 0 is not made again. Where `c` ends in 0
(an integer from `scanInteger` such as `1000`) the value is made in lowest terms by `makeSlow`, which allocates. -/
@[inline] def numberMade (neg : Bool) (c : Nat) (x : Int) : Json :=
  if h : c % 10 ≠ 0 then .number neg c x (.inl h)
  else if c = 0 then jsonZero
  else .num (Internal.JsonNumber.makeSlow neg c x)

/-- The number from `i` to `e`, where `numberScan` cannot make it. -/
@[noinline] def numberSlow (a : @& ByteArray) (i e : USize) : Json := numberWith numberOf a i e

/-- The number with the digits from `j` to `m`, the point at `p` (or `p = m` if there is none) and the exponent `x`, made as
`number` makes it: the zeros at the end are found by `zerosStart`, and the digits before them are read again. For digits that end
in 0 (`12.50`, `10e3`, `0.00`). `@[noinline]`, as `numberSlow`: it is called from three places, two of them in `scanExponent`,
which is inlined, and is kept out of the loops of the scan. -/
@[noinline] def numberTail (a : @& ByteArray) (neg : Bool) (j p m : USize) (x : Int) : Json :=
  let q := zerosStart a j m
  if q = j then jsonZero
  else if q ≤ p then numberMade neg (digits64 a j q 0).toNat (x + (p - q).toNat)
  else numberMade neg (digits64 a j q 0).toNat (x - (q - p - 1).toNat)

/-- After `e` or `E` at `m`; the point is at `p`, or `p = m` if there is none. The byte before `m` is never a point: it is a
digit of `scanInteger`, or a byte after the point that `scanFraction` passed, and `scanFraction` stops at a second point. So
only a 0 there leaves zeros at the end of the digits for `numberTail`. -/
@[inline] def scanExponent (a : @& ByteArray) (i e : USize) (neg : Bool) (j p m : USize) (w : UInt64) : Json :=
  let b := byteAt a (m - 1)
  if p = m then
    if j < m ∧ m - j ≤ 18 then
      if b = 0x30 then numberTail a neg j p m (exponent a (m + 1) e)
      else numberMade neg w.toNat (exponent a (m + 1) e)
    else numberSlow a i e
  else if j < p ∧ p + 1 < m ∧ m - j ≤ 19 then
    if b = 0x30 then numberTail a neg j p m (exponent a (m + 1) e)
    else numberMade neg w.toNat (exponent a (m + 1) e - (m.toNat - p.toNat - 1 : Nat))
  else numberSlow a i e

/-- The digits after the point at `p`, from `k`; `w` holds the digits from `j` to `k`. No byte after the point is a point, as
`scanExponent` uses. -/
def scanFraction (a : @& ByteArray) (i e : USize) (neg : Bool) (j p k : USize) (w : UInt64) : Json :=
  if h : k < e then
    let b := byteAt a k
    if b = 0x65 ∨ b = 0x45 then scanExponent a i e neg j p k w
    else if b = 0x2E then numberSlow a i e
    else scanFraction a i e neg j p (k + 1) (w * 10 + (b - 0x30).toUInt64)
  else
    if j < p ∧ p + 1 < e ∧ e - j ≤ 19 then
      let b := byteAt a (e - 1)
      if b = 0x30 then numberTail a neg j p e 0
      else numberMade neg w.toNat (-(e.toNat - p.toNat - 1 : Nat))
    else numberSlow a i e
termination_by e.toNat - k.toNat
decreasing_by have := usize_succ h; have := USize.lt_iff_toNat_lt.1 h; omega

/-- The digits before the point, from `k`; `w` holds the digits from `j` to `k`. -/
def scanInteger (a : @& ByteArray) (i e : USize) (neg : Bool) (j k : USize) (w : UInt64) : Json :=
  if h : k < e then
    let b := byteAt a k
    if isDigit b then scanInteger a i e neg j (k + 1) (w * 10 + (b - 0x30).toUInt64)
    else if b = 0x2E then scanFraction a i e neg j k (k + 1) w
    else if b = 0x65 ∨ b = 0x45 then scanExponent a i e neg j k k w
    else numberSlow a i e
  else if j < e ∧ e - j ≤ 18 then numberMade neg w.toNat 0
  else numberSlow a i e
termination_by e.toNat - k.toNat
decreasing_by have := usize_succ h; have := USize.lt_iff_toNat_lt.1 h; omega

/-- The number from `i` to `e`, as `number` gives it (`numberScan_eq`), for all bytes: where they are not a JSON number, it
falls back to `number` (`numberSlow`) or computes what `number` computes. -/
def numberScan (a : @& ByteArray) (i e : USize) : Json :=
  if e ≤ a.usize then
    let neg := byteAt a i == 0x2D
    let j := if neg then i + 1 else i
    scanInteger a i e neg j j 0
  else numberSlow a i e

/-! ## The proof -/

theorem make_zero (neg : Bool) (x : Int) : JsonNumber.make neg 0 x = JsonNumber.zero := by
  rw [JsonNumber.make, dite_eq_right (by decide), Internal.JsonNumber.makeSlow, dite_eq_left rfl]

theorem numberMade_eq (neg : Bool) (c : Nat) (x : Int) : numberMade neg c x = .num (JsonNumber.make neg c x) := by
  unfold numberMade
  split
  · next h => rw [JsonNumber.make, dite_eq_left h]; rfl
  split
  · next h0 => subst h0; rw [make_zero]; rfl
  · next h _ => rw [JsonNumber.make, dite_eq_right h]

theorem numberSlow_eq (a : ByteArray) (i e : USize) : numberSlow a i e = .num (number a i e) := numberWith_numberOf a i e

theorem stripOne_shift {neg : Bool} {c : Nat} (hc : c % 10 ≠ 0) :
    ∀ (k : Nat) (x : Int) (h : c * 10 ^ k ≠ 0),
      Internal.JsonNumber.stripOne neg (c * 10 ^ k) x h = ⟨neg, c, x + k, .inl hc⟩ := by
  intro k
  induction k with
  | zero => intro x h; rw [Internal.JsonNumber.stripOne]; simp [hc]
  | succ k ih =>
    intro x h
    have h1 : c * 10 ^ (k + 1) % 10 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    have h2 : c * 10 ^ (k + 1) / 10 = c * 10 ^ k := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    rw [Internal.JsonNumber.stripOne, dite_eq_right (by omega)]
    simp only [h2]
    rw [ih (x + 1) (by rw [← h2]; omega)]
    congr 1
    push_cast
    omega

/-- Zeros at the end of a coefficient below 2^64 go to the exponent. -/
theorem make_shift {neg : Bool} {c : Nat} {x : Int} (k : Nat) (hc : c % 10 ≠ 0) (hw : c * 10 ^ k < 18446744073709551616) :
    JsonNumber.make neg (c * 10 ^ k) x = JsonNumber.make neg c (x + k) := by
  have hc0 : c ≠ 0 := fun h => hc (by rw [h])
  have hk0 : c * 10 ^ k ≠ 0 := Nat.mul_ne_zero hc0 (Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide)))
  have rhs : JsonNumber.make neg c (x + k) = ⟨neg, c, x + k, .inl hc⟩ := by rw [JsonNumber.make, dite_eq_left hc]
  rw [rhs]
  cases k with
  | zero => rw [JsonNumber.make, dite_eq_left (by simpa using hc)]; simp
  | succ k =>
    have h1 : c * 10 ^ (k + 1) % 10 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    rw [JsonNumber.make, dite_eq_right (by omega), Internal.JsonNumber.makeSlow, dite_eq_right hk0,
      ite_eq_left (isWord_iff.2 hw)]
    exact stripOne_shift hc _ _ _

/-- From `i` to `k` there is no point, `e` or `E`. -/
def NoStop (a : ByteArray) (i k : USize) : Prop :=
  ∀ t : USize, i.toNat ≤ t.toNat → t.toNat < k.toNat →
    t < a.usize ∧ byteAt a t ≠ 0x2E ∧ byteAt a t ≠ 0x65 ∧ byteAt a t ≠ 0x45

theorem OnlyDigits.noStop {a : ByteArray} {i k : USize} (h : OnlyDigits a i k) : NoStop a i k := by
  intro t h1 h2
  obtain ⟨h3, h4⟩ := h t h1 h2
  refine ⟨h3, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at h4 <;> exact absurd h4 (by decide)

/-- One byte more at the end. -/
theorem digits64_snoc {a : ByteArray} {k : USize} (hk : k < a.usize) : ∀ {i : USize} {acc : UInt64}, i.toNat ≤ k.toNat →
    digits64 a i (k + 1) acc =
      if byteAt a k = 0x2E then digits64 a i k acc else digits64 a i k acc * 10 + (byteAt a k - 0x30).toUInt64 := by
  have hs := toNat_succ hk
  have hk' := USize.lt_iff_toNat_lt.1 hk
  intro i
  induction hn : k.toNat - i.toNat generalizing i with
  | zero =>
    intro acc hi
    have e : i = k := USize.toNat_inj.1 (by omega)
    subst e
    have h1 : i < i + 1 := USize.lt_iff_toNat_lt.2 (by omega)
    rw [digits64, dite_eq_left hk, ite_eq_left h1, digits64.eq_1 a (i + 1), digits64.eq_1 a i i, byteAt_of_lt hk]
    simp [USize.lt_irrefl]
  | succ n ih =>
    intro acc hi
    have hik : i < k := USize.lt_iff_toNat_lt.2 (by omega)
    have hia : i < a.usize := USize.lt_trans hik hk
    have h1 : i < k + 1 := USize.lt_iff_toNat_lt.2 (by omega)
    have hi1 := toNat_succ hia
    rw [digits64, dite_eq_left hia, ite_eq_left h1, ih (by omega) (by omega), digits64.eq_1 a i k, dite_eq_left hia,
      ite_eq_left hik]

/-- `pointEnd` stops at the first point, `e` or `E`. -/
theorem pointEnd_stop {a : ByteArray} {e p : USize} (hp : p = e ∨ p < e ∧ p < a.usize ∧
    (byteAt a p = 0x2E ∨ byteAt a p = 0x65 ∨ byteAt a p = 0x45)) :
    ∀ {i : USize}, i.toNat ≤ p.toNat → NoStop a i p → pointEnd a i e = p := by
  have hpe : p.toNat ≤ e.toNat := by
    rcases hp with rfl | ⟨h, -⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h)
  intro i
  induction hn : p.toNat - i.toNat generalizing i with
  | zero =>
    intro hi _
    have e' : i = p := USize.toNat_inj.1 (by omega)
    subst e'
    rcases hp with rfl | ⟨h1, h2, h3⟩
    · rw [pointEnd]; simp [USize.lt_irrefl]
    · rw [pointEnd, dite_eq_left h2, ite_eq_left h1, ← byteAt_of_lt h2, ite_eq_left h3]
  | succ n ih =>
    intro hi hd
    obtain ⟨h1, h2, h3, h4⟩ := hd i (Nat.le_refl _) (by omega)
    have hie : i < e := USize.lt_iff_toNat_lt.2 (by omega)
    have hs := toNat_succ h1
    rw [pointEnd, dite_eq_left h1, ite_eq_left hie, ← byteAt_of_lt h1,
      ite_eq_right (fun h => by rcases h with h | h | h <;> contradiction)]
    exact ih (by omega) (by omega) fun t ht ht' => hd t (by omega) ht'

/-- `zerosStart` stops at once after a digit that is not 0. -/
theorem zerosStart_stop {a : ByteArray} {j m : USize} (h : j < m)
    (hb : ¬ (byteAt a (m - 1) = 0x30 ∨ byteAt a (m - 1) = 0x2E)) :
    zerosStart a j m = m := by
  rw [zerosStart, dite_eq_left h]
  simp only [hb, ite_false]

variable {a : ByteArray} {i e j : USize} {neg : Bool}

/-- An integer of at most 18 digits. -/
theorem number_integer (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) (hd : OnlyDigits a j e)
    (hje : j < e) (hl : e - j ≤ 18) : number a i e = JsonNumber.make neg (digits64 a j e 0).toNat 0 := by
  have hje' := USize.lt_iff_toNat_lt.1 hje
  have hn' : e.toNat - j.toNat ≤ 18 := by
    rwa [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_of_lt hje), toNat_18] at hl
  obtain ⟨h2, h3⟩ := zerosStart_digits _ rfl hn' hd
  have h4 := (digits64_lt _ rfl hn' hd).1
  have h5 : (10 : Nat) ^ (e.toNat - j.toNat) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hn'
  rw [number_plain hn hj hd hn']
  generalize zerosStart a j e = q at *
  rcases h3 with rfl | ⟨h3, h6, h7⟩
  · have e0 : (digits64 a q e 0).toNat = 0 := by
      rw [h2, digits64]; simp [USize.lt_irrefl]
    rw [e0, make_zero, ite_eq_left rfl]
  · rw [ite_eq_right (fun h => by rw [h] at h3; exact USize.lt_irrefl _ h3), h2, make_shift _ h7 (by omega), Int.zero_add]

/-- At most 18 digits, then an exponent. -/
theorem number_exponent (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {m : USize}
    (hd : OnlyDigits a j m) (hjm : j < m) (hme : m < e) (he : e ≤ a.usize) (hE : byteAt a m = 0x65 ∨ byteAt a m = 0x45)
    (hlast : byteAt a (m - 1) ≠ 0x30) (hl : m - j ≤ 18) :
    number a i e = JsonNumber.make neg (digits64 a j m 0).toNat (exponent a (m + 1) e) := by
  have hma : m < a.usize := USize.lt_of_lt_of_le hme he
  have hlast : ¬ (byteAt a (m - 1) = 0x30 ∨ byteAt a (m - 1) = 0x2E) := by
    have hm1 := usize_pred hjm
    have := USize.lt_iff_toNat_lt.1 hjm
    have hdig := (hd (m - 1) (by omega) (by omega)).2
    exact fun h => h.elim hlast fun h' => by rw [h'] at hdig; exact absurd hdig (by decide)
  have hp : pointEnd a j e = m :=
    pointEnd_stop (.inr ⟨hme, hma, .inr hE⟩) (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 hjm)) hd.noStop
  have hb : byteAt a m ≠ 0x2E := by
    intro h; rcases hE with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  have hqj : ¬ m = j := fun h => by rw [h] at hjm; exact USize.lt_irrefl _ hjm
  unfold number
  simp only [he, hn, hj, hp, hb, false_and, ite_false, hme, ite_true, zerosStart_stop hjm hlast, hqj, USize.le_refl]
  rw [wholeNumber, digits, ite_eq_left hl]
  simp

/-- Digits, a point, digits, perhaps an exponent: at most 19 bytes before the exponent. -/
theorem number_fraction (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {p m : USize}
    (hd : OnlyDigits a j p) (hjp : j < p) (hdot : byteAt a p = 0x2E) (hpa : p < a.usize) (hpm : (p + 1).toNat < m.toNat)
    (hf : NoStop a (p + 1) m)
    (hm : m = e ∨ m < e ∧ (byteAt a m = 0x65 ∨ byteAt a m = 0x45)) (he : e ≤ a.usize)
    (hlast : byteAt a (m - 1) ≠ 0x30) (hl : m - j ≤ 19) :
    number a i e = JsonNumber.make neg (digits64 a j m 0).toNat
      ((if m < e then exponent a (m + 1) e else 0) - (m.toNat - p.toNat - 1 : Nat)) := by
  have hlast : ¬ (byteAt a (m - 1) = 0x30 ∨ byteAt a (m - 1) = 0x2E) := by
    have hm1 := usize_pred (USize.lt_iff_toNat_lt.2 hpm)
    exact fun h => h.elim hlast (hf (m - 1) (by omega) (by omega)).2.1
  have hme : m.toNat ≤ e.toNat := by
    rcases hm with rfl | ⟨h, -⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h)
  have hea := USize.le_iff_toNat_le.1 he
  have hp1 := toNat_succ hpa
  have hpe : p < e := USize.lt_iff_toNat_lt.2 (by omega)
  have hp : pointEnd a j e = p :=
    pointEnd_stop (.inr ⟨hpe, hpa, .inl hdot⟩) (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 hjp)) hd.noStop
  have hm' : pointEnd a (p + 1) e = m := by
    refine pointEnd_stop ?_ (by omega) hf
    rcases hm with rfl | ⟨h1, h2⟩
    · exact .inl rfl
    · exact .inr ⟨h1, USize.lt_of_lt_of_le h1 he, .inr h2⟩
  have hjm : j < m := USize.lt_iff_toNat_lt.2 (by have := USize.lt_iff_toNat_lt.1 hjp; omega)
  have hqj : ¬ m = j := fun h => by rw [h] at hjm; exact USize.lt_irrefl _ hjm
  have hqp : ¬ m ≤ p := fun h => by have := USize.le_iff_toNat_le.1 h; omega
  have h1 : (m - p).toNat = m.toNat - p.toNat := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega))
  have hk : (m - p - 1).toNat = m.toNat - p.toNat - 1 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [h1, USize.toNat_one]; omega)), h1, USize.toNat_one]
  unfold number
  simp only [he, hn, hj, hp, hdot, hpe, and_self, ite_true, hm', zerosStart_stop hjm hlast, hqj, hqp, ite_false, hl, hk]

theorem toNat_19 : (19 : USize).toNat = 19 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)

/-- `zerosStart` stays between its bounds. -/
theorem zerosStart_bounds {a : ByteArray} {i : USize} : ∀ (n : Nat) {j : USize}, j.toNat = n → i.toNat ≤ j.toNat →
    i.toNat ≤ (zerosStart a i j).toNat ∧ (zerosStart a i j).toNat ≤ j.toNat := by
  intro n
  induction n with
  | zero =>
    intro j hn hij
    have h : ¬ i < j := by rw [USize.lt_iff_toNat_lt]; omega
    rw [zerosStart, dite_eq_right h]
    omega
  | succ n ih =>
    intro j hn hij
    rw [zerosStart]
    split
    · next h =>
      have hj := usize_pred h
      have hl := USize.lt_iff_toNat_lt.1 h
      simp only
      split
      · have := ih (j := j - 1) (by omega) (by omega)
        omega
      · omega
    · omega

/-- The value of `number` where the integer part ends at `p` and the digits at `m`: `numberTail`. -/
theorem number_tail (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {p m : USize}
    (he : e ≤ a.usize) (hp : pointEnd a j e = p) (hm : (if byteAt a p = 0x2E ∧ p < e then pointEnd a (p + 1) e else p) = m)
    (hjm : j.toNat ≤ m.toNat) (hl : m.toNat - j.toNat ≤ 19) (hpl : p.toNat - j.toNat ≤ 18) :
    .num (number a i e) = numberTail a neg j p m (if m < e then exponent a (m + 1) e else 0) := by
  obtain ⟨h1, h2⟩ := zerosStart_bounds (a := a) _ rfl hjm
  unfold number numberTail
  simp only [he, ite_true, hn, hj, hp, hm]
  generalize zerosStart a j m = q at *
  generalize (if m < e then exponent a (m + 1) e else 0) = x
  have hjq : j ≤ q := USize.le_iff_toNat_le.2 h1
  have hq : (q - j).toNat = q.toNat - j.toNat := USize.toNat_sub_of_le _ _ hjq
  split
  · rfl
  split
  · next hqp =>
    have hqp' := USize.le_iff_toNat_le.1 hqp
    have hs : q - j ≤ 18 := by rw [USize.le_iff_toNat_le, hq, toNat_18]; omega
    rw [numberMade_eq, wholeNumber, digits, ite_eq_left hs]
  · have hs : q - j ≤ 19 := by
      rw [USize.le_iff_toNat_le, hq, toNat_19]; omega
    rw [numberMade_eq, ite_eq_left hs]

/-- At most 18 digits, then an exponent, as `numberTail` gives it. -/
theorem number_exponent_tail (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {m : USize}
    (hd : OnlyDigits a j m) (hjm : j < m) (hme : m < e) (he : e ≤ a.usize) (hE : byteAt a m = 0x65 ∨ byteAt a m = 0x45)
    (hl : m - j ≤ 18) :
    .num (number a i e) = numberTail a neg j m m (exponent a (m + 1) e) := by
  have hma : m < a.usize := USize.lt_of_lt_of_le hme he
  have hp : pointEnd a j e = m :=
    pointEnd_stop (.inr ⟨hme, hma, .inr hE⟩) (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 hjm)) hd.noStop
  have hb : byteAt a m ≠ 0x2E := by
    intro h; rcases hE with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  have hjm' := USize.lt_iff_toNat_lt.1 hjm
  have hl' : m.toNat - j.toNat ≤ 18 := by
    rwa [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_of_lt hjm), toNat_18] at hl
  rw [number_tail (m := m) hn hj he hp (by simp [hb]) (by omega) (by omega) (by omega), ite_eq_left hme]

/-- Digits, a point, digits, perhaps an exponent, as `numberTail` gives it. -/
theorem number_fraction_tail (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {p m : USize}
    (hd : OnlyDigits a j p) (hjp : j < p) (hdot : byteAt a p = 0x2E) (hpa : p < a.usize) (hpm : (p + 1).toNat < m.toNat)
    (hf : NoStop a (p + 1) m)
    (hm : m = e ∨ m < e ∧ (byteAt a m = 0x65 ∨ byteAt a m = 0x45)) (he : e ≤ a.usize) (hl : m - j ≤ 19) :
    .num (number a i e) = numberTail a neg j p m (if m < e then exponent a (m + 1) e else 0) := by
  have hme : m.toNat ≤ e.toNat := by
    rcases hm with rfl | ⟨h, -⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h)
  have hp1 := toNat_succ hpa
  have hpe : p < e := USize.lt_iff_toNat_lt.2 (by omega)
  have hp : pointEnd a j e = p :=
    pointEnd_stop (.inr ⟨hpe, hpa, .inl hdot⟩) (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 hjp)) hd.noStop
  have hm' : pointEnd a (p + 1) e = m := by
    refine pointEnd_stop ?_ (by omega) hf
    rcases hm with rfl | ⟨h1, h2⟩
    · exact .inl rfl
    · exact .inr ⟨h1, USize.lt_of_lt_of_le h1 he, .inr h2⟩
  have hjp' := USize.lt_iff_toNat_lt.1 hjp
  have hjm : j ≤ m := USize.le_iff_toNat_le.2 (by omega)
  have hl' : m.toNat - j.toNat ≤ 19 := by
    rwa [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ hjm,
      toNat_19] at hl
  exact number_tail hn hj he hp (by rw [ite_eq_left ⟨hdot, hpe⟩, hm']) (by omega) hl' (by omega)

/-! The scanner, step by step. -/

theorem scanExponent_eq (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {p m : USize} {w : UInt64}
    (he : e ≤ a.usize) (hme : m < e) (hE : byteAt a m = 0x65 ∨ byteAt a m = 0x45) (hw : w = digits64 a j m 0)
    (hpm : p = m ∧ OnlyDigits a j m ∨
      OnlyDigits a j p ∧ byteAt a p = 0x2E ∧ p < a.usize ∧ (p + 1).toNat ≤ m.toNat ∧ NoStop a (p + 1) m) :
    scanExponent a i e neg j p m w = .num (number a i e) := by
  unfold scanExponent
  simp only
  split
  · next hp =>
    subst hp
    have hd : OnlyDigits a j p := by
      rcases hpm with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact h
    split
    · next h =>
      split
      · exact (number_exponent_tail hn hj hd h.1 hme he hE h.2).symm
      · next hlast => rw [numberMade_eq, hw, number_exponent hn hj hd h.1 hme he hE hlast h.2]
    · exact numberSlow_eq _ _ _
  · next hp =>
    rcases hpm with ⟨h, -⟩ | ⟨hd, hdot, hpa, -, hf⟩
    · exact absurd h hp
    split
    · next h =>
      have h2 : (p + 1).toNat < m.toNat := USize.lt_iff_toNat_lt.1 h.2.1
      split
      · rw [number_fraction_tail hn hj hd h.1 hdot hpa h2 hf (.inr ⟨hme, hE⟩) he h.2.2, ite_eq_left hme]
      · next hlast =>
        rw [numberMade_eq, hw, number_fraction hn hj hd h.1 hdot hpa h2 hf (.inr ⟨hme, hE⟩) he hlast h.2.2,
          ite_eq_left hme]
    · exact numberSlow_eq _ _ _

theorem scanFraction_eq (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) {p : USize} (he : e ≤ a.usize)
    (hd : OnlyDigits a j p) (hdot : byteAt a p = 0x2E) (hpa : p < a.usize) (hjp : j.toNat ≤ p.toNat) :
    ∀ {k : USize} {w : UInt64}, (p + 1).toNat ≤ k.toNat → k.toNat ≤ e.toNat → NoStop a (p + 1) k →
      w = digits64 a j k 0 →
      scanFraction a i e neg j p k w = .num (number a i e) := by
  have hp1 := toNat_succ hpa
  intro k
  induction hn' : e.toNat - k.toNat generalizing k with
  | zero =>
    intro w hk hke hf hw
    have hke' : k = e := USize.toNat_inj.1 (by omega)
    subst hke'
    rw [scanFraction, dite_eq_right (USize.lt_irrefl _)]
    simp only
    split
    · next h =>
      have h2 := USize.lt_iff_toNat_lt.1 h.2.1
      split
      · rw [number_fraction_tail hn hj hd h.1 hdot hpa h2 hf (.inl rfl) he h.2.2, ite_eq_right (USize.lt_irrefl _)]
      · next hlast =>
        rw [numberMade_eq, hw, number_fraction hn hj hd h.1 hdot hpa h2 hf (.inl rfl) he hlast h.2.2,
          ite_eq_right (USize.lt_irrefl _)]
        congr 2
        omega
    · exact numberSlow_eq _ _ _
  | succ n ih =>
    intro w hk hke hf hw
    have hke' : k < e := USize.lt_iff_toNat_lt.2 (by omega)
    have hka : k < a.usize := USize.lt_of_lt_of_le hke' he
    have hk1 := toNat_succ hka
    rw [scanFraction, dite_eq_left hke']
    simp only
    split
    · next hE => exact scanExponent_eq hn hj he hke' hE hw (.inr ⟨hd, hdot, hpa, hk, hf⟩)
    split
    · exact numberSlow_eq _ _ _
    next hE hdot' =>
    refine ih (by omega) (by omega) (by omega) (fun t ht ht' => ?_) ?_
    · by_cases htk : t.toNat < k.toNat
      · exact hf t ht htk
      · have e' : t = k := USize.toNat_inj.1 (by omega)
        subst e'
        exact ⟨hka, hdot', fun h => hE (.inl h), fun h => hE (.inr h)⟩
    · rw [digits64_snoc hka (by omega), ite_eq_right hdot', hw]

theorem scanInteger_eq (hn : (byteAt a i == 0x2D) = neg) (hj : (if neg then i + 1 else i) = j) (he : e ≤ a.usize) :
    ∀ {k : USize} {w : UInt64}, j.toNat ≤ k.toNat → k.toNat ≤ e.toNat → OnlyDigits a j k → w = digits64 a j k 0 →
      scanInteger a i e neg j k w = .num (number a i e) := by
  intro k
  induction hn' : e.toNat - k.toNat generalizing k with
  | zero =>
    intro w hk hke hd hw
    have hke' : k = e := USize.toNat_inj.1 (by omega)
    subst hke'
    rw [scanInteger, dite_eq_right (USize.lt_irrefl _)]
    split
    · next h => rw [numberMade_eq, hw, number_integer hn hj hd h.1 h.2]
    · exact numberSlow_eq _ _ _
  | succ n ih =>
    intro w hk hke hd hw
    have hke' : k < e := USize.lt_iff_toNat_lt.2 (by omega)
    have hka : k < a.usize := USize.lt_of_lt_of_le hke' he
    have hk1 := toNat_succ hka
    rw [scanInteger, dite_eq_left hke']
    simp only
    split
    · next hdig =>
      have hdot : byteAt a k ≠ 0x2E := fun h => by rw [h] at hdig; exact absurd hdig (by decide)
      refine ih (by omega) (by omega) (by omega) (fun t ht ht' => ?_) ?_
      · by_cases htk : t.toNat < k.toNat
        · exact hd t ht htk
        · have e' : t = k := USize.toNat_inj.1 (by omega)
          subst e'
          exact ⟨hka, hdig⟩
      · rw [digits64_snoc hka hk, ite_eq_right hdot, hw]
    split
    · next hdot =>
      refine scanFraction_eq hn hj he hd hdot hka hk (Nat.le_refl _) (by omega) (fun t h1 h2 => by omega) ?_
      rw [digits64_snoc hka hk, ite_eq_left hdot, hw]
    split
    · next hE => exact scanExponent_eq hn hj he hke' hE hw (.inl ⟨rfl, hd⟩)
    · exact numberSlow_eq _ _ _

theorem numberScan_eq (a : ByteArray) (i e : USize) : numberScan a i e = .num (number a i e) := by
  unfold numberScan
  split
  · next he =>
    have hj0 : digits64 a (if (byteAt a i == 0x2D) then i + 1 else i) (if (byteAt a i == 0x2D) then i + 1 else i) 0 = 0 := by
      rw [digits64]; simp [USize.lt_irrefl]
    by_cases hje : (if (byteAt a i == 0x2D) then i + 1 else i).toNat ≤ e.toNat
    · exact scanInteger_eq rfl rfl he (Nat.le_refl _) hje (fun t h1 h2 => by omega) hj0.symm
    · rw [scanInteger, dite_eq_right (fun h => hje (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h))),
        ite_eq_right (fun h => hje (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h.1)))]
      exact numberSlow_eq _ _ _
  · exact numberSlow_eq _ _ _

end JsonLib.Internal
