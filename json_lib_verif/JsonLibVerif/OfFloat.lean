/-
# The shortest number for a float

`ofFloat?_toFloat`: the number that `ofFloat?` gives for a float is turned into the same float by `toFloat`.
`ofFloat?_shortest`, `ofFloat?_nearest`: no number with fewer digits is, and none that is no longer is nearer to the
exact value. `ofFloat?_digits`: at most 17 digits are needed.

The numbers that are rounded to a float form an interval around its value (`RoundsTo.between`). So if one of `n` digits
is in it, one of the two neighbours of the value is (`neighbours`); and with 17 digits the nearer one always is
(`roundsTo_close`).
-/
module

public import JsonLibVerif.Float
public import JsonLibVerif.Numbers
public import JsonLib.OfFloat

public section

namespace JsonLib.Internal

open JsonSpec Float.Model Float.Model.UnpackedFloat

/-! ## Rounding -/

/-- `q` is within the range and is rounded to `v`. -/
@[expose] def RoundsTo (q v : Rat) : Prop :=
  (-(binary64Overflow : Rat) < q ∧ q < binary64Overflow) ∧ IsNearestBinary64 v q ∧
    ∀ y, IsNearestBinary64 y q → y = v ∨ IsEvenBinary64 v

theorem IsBinary64.range {v : Rat} (h : IsBinary64 v) : -(binary64Overflow : Rat) < v ∧ v < binary64Overflow := by
  obtain ⟨d, rfl⟩ := h.exists_decimal
  exact (roundsToBinary64_self_iff.2 h).1

/-- **The numbers rounded to `v` form an interval.** -/
theorem RoundsTo.between {q D v : Rat} (h : RoundsTo q v) (hD : q ≤ D ∧ D ≤ v ∨ v ≤ D ∧ D ≤ q) : RoundsTo D v := by
  obtain ⟨⟨r1, r2⟩, ⟨hb, hn⟩, hu⟩ := h
  have hr := IsBinary64.range hb
  have key : ∀ z, IsBinary64 z → (D - v).abs ≤ (D - z).abs ∧ ((D - z).abs ≤ (D - v).abs → z = v ∨ D = q) := by
    intro z hz
    have := hn z hz
    simp only [Rat.abs] at this ⊢
    constructor <;> grind
  refine ⟨by constructor <;> grind, ⟨hb, fun z hz => (key z hz).1⟩, fun y hy => ?_⟩
  rcases (key y hy.1).2 (hy.2 v hb) with h | rfl
  · exact .inl h
  · exact hu y hy

theorem RoundsTo.neg {q v : Rat} (h : RoundsTo q v) : RoundsTo (-q) (-v) := by
  obtain ⟨⟨r1, r2⟩, hn, hu⟩ := h
  refine ⟨by constructor <;> grind, JsonNumber.neg_nearest hn, fun y hy => ?_⟩
  have := JsonNumber.neg_nearest hy
  rw [Rat.neg_neg] at this
  rcases hu _ this with h | h
  · left; rw [← h, Rat.neg_neg]
  · exact .inr (JsonNumber.neg_even h)

/-- What is rounded to a positive float is positive. -/
theorem RoundsTo.pos {q v : Rat} (h : RoundsTo q v) (hv : 0 < v) : 0 < q := by
  have := h.2.1.2 0 ⟨0, 0, by simp, by decide, by decide, by decide⟩
  simp only [Rat.abs] at this
  grind

/-! ## Floats and their values -/

/-- The mantissa and the exponent are those of the format. -/
@[expose] def Canonical (m : Nat) (e : Int) : Prop :=
  0 < m ∧ m < 2 ^ 53 ∧ (2 ^ 52 ≤ m ∨ e = -1074) ∧ -1074 ≤ e ∧ e ≤ 971

theorem packComponents_unpack (b : BitVec Format.binary64.numBits) :
    packComponents Format.binary64 (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  have hs : ∀ c : BitVec 1, (Sign.ofBitVec c).toBitVec = c := by decide
  unfold packComponents
  rw [hs]
  unfold unpackSign unpackExponent unpackMantissa
  have h : ∀ b : BitVec 64, b.extractLsb' (52 + 11) 1 ++ b.extractLsb' 52 11 ++ b.extractLsb' 0 52 = b := by
    intro b; ext i hi; simp; grind
  exact h b

theorem unpack_finite_aux {E : BitVec 11} {M : BitVec 52} {sg s : Sign} {m : Nat} {e : Int} {h : 0 < m}
    {pf : M ≠ 0#52 → 0 < M.toNat} {pf' : 0 < (1#1 ++ M).toNat}
    (hf : (if E = -1#11 then if M = 0#52 then .infinity sg else .notANumber
      else if E = 0#11 then
        if h : M = 0#52 then .zero sg else .finite sg M.toNat ((E.toNat : Int) - ((1023 : Nat) + (52 : Nat)) + 1) (pf h)
      else .finite sg (1#1 ++ M).toNat ((E.toNat : Int) - ((1023 : Nat) + (52 : Nat))) pf') =
        UnpackedFloat.finite s m e h) :
    UnpackedFloat.pack Format.binary64 (.finite s m e h) = packComponents Format.binary64 sg E M ∧ Canonical m e := by
  have hb : Format.binary64.exponentBias = 1023 := by decide
  have hmb : Format.binary64.mantissaBits = 53 := by decide
  have hc : Format.binary64.mantissaBitsWithoutImplicit = 52 := rfl
  have hx : Format.binary64.exponentBits = 11 := rfl
  have e1 : E.toNat < 2 ^ 11 := E.isLt
  have e2 : M.toNat < 2 ^ 52 := M.isLt
  split at hf
  · split at hf <;> cases hf
  · next h1 =>
    have h1' : E.toNat ≠ 2047 := fun h => h1 (by rw [← BitVec.toNat_inj, h]; decide)
    split at hf
    · next h2 =>
      split at hf
      · cases hf
      · next h3 =>
        have h3' : M.toNat ≠ 0 := fun h => h3 (by rw [← BitVec.toNat_inj, h]; rfl)
        cases hf
        subst h2
        have z : (0#11).toNat = 0 := rfl
        have hl : M.toNat.log2 < 52 := (Nat.log2_lt h3').2 e2
        refine ⟨?_, by omega, by omega, .inr (by rw [z]; decide), by rw [z]; decide, by rw [z]; decide⟩
        unfold UnpackedFloat.pack
        simp only [hb, hmb]
        rw [ite_eq_right (by rw [z]; decide), ite_eq_right (by omega)]
        congr 1
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt e2
    · next h2 =>
      have h2' : E.toNat ≠ 0 := fun h => h2 (by rw [← BitVec.toNat_inj, h]; rfl)
      cases hf
      have hm : (1#1 ++ M).toNat = 2 ^ 52 + M.toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt e2]; rfl
      have hl : (1#1 ++ M).toNat.log2 = 52 := by
        rw [hm]; exact (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      refine ⟨?_, by omega, by omega, .inl (by omega), by omega, by omega⟩
      unfold UnpackedFloat.pack
      simp only [hb, hmb]
      rw [ite_eq_right (by omega), ite_eq_left (by rw [hl])]
      congr 1
      · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega
      · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, hm]
        omega

theorem unpack_finite {f : Float.Model} {s : Sign} {m : Nat} {e : Int} {h : 0 < m}
    (hf : f.unpack = .finite s m e h) : f = Float.Model.pack (.finite s m e h) ∧ Canonical m e := by
  obtain ⟨h1, h2⟩ := unpack_finite_aux hf
  refine ⟨?_, h2⟩
  obtain ⟨bits, hv⟩ := f
  unfold Float.Model.pack
  congr 1
  rw [h1, packComponents_unpack]

/-- The others have one form each. -/
theorem unpack_special {f : Float.Model} (hf : ∀ s m e h, f.unpack ≠ .finite s m e h) :
    f = Float.Model.pack f.unpack := by
  obtain ⟨bits, hv⟩ := f
  have hp := packComponents_unpack bits.toBitVec
  have mk : ∀ u : UnpackedFloat, UnpackedFloat.pack Format.binary64 u = bits.toBitVec →
      (⟨bits, hv⟩ : Float.Model) = Float.Model.pack u := by
    intro u hu
    unfold Float.Model.pack
    congr 1
    rw [hu]
  refine mk _ ?_
  unfold Float.Model.unpack UnpackedFloat.unpack at hf ⊢
  simp only at hf ⊢
  split at hf
  · next h1 =>
    rw [ite_eq_left h1]
    split at hf
    · next h2 =>
      rw [ite_eq_left h2]
      rw [h1, h2] at hp; exact hp
    · next h2 =>
      rw [ite_eq_right h2]
      exact (hv.eq_packedNaN h1 h2).symm
  · next h1 =>
    rw [ite_eq_right h1]
    split at hf
    · next h2 =>
      rw [ite_eq_left h2]
      split at hf
      · next h3 => rw [dite_eq_left h3]; rw [h2, h3] at hp; exact hp
      · exact absurd rfl (hf _ _ _ _)
    · exact absurd rfl (hf _ _ _ _)

theorem Canonical.pos {m : Nat} {e : Int} (h : Canonical m e) : (0 : Rat) < m * 2 ^ e :=
  Rat.mul_pos (natCast_lt.2 h.1) (two_zpow_pos e)

theorem Canonical.unique_aux {m m' : Nat} {e e' : Int} (h : Canonical m e) (h' : Canonical m' e') (hle : e ≤ e')
    (hv : (m : Rat) * 2 ^ e = m' * 2 ^ e') : m = m' ∧ e = e' := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, e' = e + j := ⟨(e' - e).toNat, by omega⟩
  rw [two_zpow_add_nat, ← Rat.mul_assoc] at hv
  have p := two_zpow_pos e
  have hv : (m : Rat) = m' * 2 ^ j := by
    have h1 := mul_le_mul_iff (a := (m : Rat)) (b := m' * 2 ^ j) p
    have h2 := mul_le_mul_iff (a := (m' : Rat) * 2 ^ j) (b := m) p
    grind
  rw [← natCast_two_pow, ← Rat.natCast_mul, Rat.natCast_inj] at hv
  obtain ⟨_, h1, _, _, _⟩ := h
  obtain ⟨_, _, h2, _, _⟩ := h'
  cases j with
  | zero => simp at hv; omega
  | succ j =>
    have := Nat.two_pow_pos j
    have : m' ≤ m' * 2 ^ j := Nat.le_mul_of_pos_right _ this
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hv
    omega

theorem Canonical.unique {m m' : Nat} {e e' : Int} (h : Canonical m e) (h' : Canonical m' e')
    (hv : (m : Rat) * 2 ^ e = m' * 2 ^ e') : m = m' ∧ e = e' := by
  rcases Int.le_total e e' with hle | hle
  · exact h.unique_aux h' hle hv
  · have := h'.unique_aux h hle hv.symm; omega

/-! ## Taking a float apart -/

theorem finite_ext {s s' : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'} (hs : s = s') (hm : m = m')
    (he : e = e') : UnpackedFloat.finite s m e h = .finite s' m' e' h' := by subst hs hm he; rfl

theorem unpackFloat_aux {E : BitVec 11} {M : BitVec 52} {sg : Sign} {e m : UInt64} (he : e.toNat = E.toNat)
    (hm : m.toNat = M.toNat) {p1 : ∀ _ : 0 < m.toNat, 0 < m.toNat} {p2 : 0 < m.toNat + 4503599627370496}
    {p3 : M ≠ 0#52 → 0 < M.toNat} {p4 : 0 < (1#1 ++ M).toNat} :
    (if e = 0x7FF then if m = 0 then .infinity sg else .notANumber
      else if e = 0 then if h : 0 < m.toNat then .finite sg m.toNat (-1074) (p1 h) else .zero sg
      else .finite sg (m.toNat + 4503599627370496) (e.toNat - 1075) p2) =
    (if E = -1#11 then if M = 0#52 then .infinity sg else .notANumber
      else if E = 0#11 then
        if h : M = 0#52 then .zero sg else .finite sg M.toNat ((E.toNat : Int) - ((1023 : Nat) + (52 : Nat)) + 1) (p3 h)
      else UnpackedFloat.finite sg (1#1 ++ M).toNat ((E.toNat : Int) - ((1023 : Nat) + (52 : Nat))) p4) := by
  have a1 : e = 0x7FF ↔ E = -1#11 := by
    rw [← UInt64.toNat_inj, ← BitVec.toNat_inj, he]; exact Iff.rfl
  have a2 : e = 0 ↔ E = 0#11 := by rw [← UInt64.toNat_inj, ← BitVec.toNat_inj, he]; exact Iff.rfl
  have a3 : m = 0 ↔ M = 0#52 := by rw [← UInt64.toNat_inj, ← BitVec.toNat_inj, hm]; exact Iff.rfl
  have a4 : m.toNat = 0 ↔ M = 0#52 := by rw [← BitVec.toNat_inj, hm]; exact Iff.rfl
  simp only [a1, a2, a3]
  split
  · rfl
  split
  · next h2 =>
    by_cases h3 : M = 0#52
    · rw [dite_eq_left h3, dite_eq_right (by have := a4.2 h3; omega)]
    · rw [dite_eq_right h3, dite_eq_left (by have := mt a4.1 h3; omega)]
      exact finite_ext rfl hm (by rw [h2]; rfl)
  · refine finite_ext rfl ?_ (by omega)
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt M.isLt, hm, Nat.add_comm]; rfl

/-- The operations on words give the same as core's on bit vectors. -/
theorem unpackFloat_eq (x : Float) : unpackFloat x = x.toModel.unpack := by
  show _ = UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec
  unfold unpackFloat
  simp only
  have hs : (if x.toBits >>> 63 = 0 then Sign.positive else .negative) =
      Sign.ofBitVec (unpackSign (spec := Format.binary64) x.toBits.toBitVec) := by
    have : x.toBits >>> 63 = 0 ↔ unpackSign (spec := Format.binary64) x.toBits.toBitVec = 0#1 := by
      rw [← UInt64.toNat_inj, ← BitVec.toNat_inj, shiftRight_toNat (by decide)]
      show x.toBits.toNat / 2 ^ 63 = 0 ↔ (x.toBits.toBitVec.extractLsb' 63 1).toNat = 0
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      show x.toBits.toNat / 2 ^ 63 = 0 ↔ x.toBits.toNat / 2 ^ 63 % 2 ^ 1 = 0
      have := x.toBits.toNat_lt
      omega
    unfold Sign.ofBitVec
    simp only [this]
  have he : ((x.toBits >>> 52) &&& 0x7FF).toNat = (unpackExponent (spec := Format.binary64) x.toBits.toBitVec).toNat := by
    show _ = (x.toBits.toBitVec.extractLsb' 52 11).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt64.toNat_and, shiftRight_toNat (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 11
  have hm : (x.toBits &&& 0xFFFFFFFFFFFFF).toNat = (unpackMantissa (spec := Format.binary64) x.toBits.toBitVec).toNat := by
    show _ = (x.toBits.toBitVec.extractLsb' 0 52).toNat
    rw [BitVec.extractLsb'_toNat, UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 52
  simp only [hs]
  exact unpackFloat_aux he hm

/-- `x` has the sign `neg` and the absolute value `v > 0`. -/
theorem value_finite {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hx : unpackFloat x = .finite s m e h) :
    floatValue x = some (JsonNumber.sign (decide (s = .negative)) * (m * 2 ^ e)) := by
  have hx : x.toModel.unpack = .finite s m e h := unpackFloat_eq x ▸ hx
  unfold floatValue
  rw [hx]
  cases s with
  | positive => show some ((m : Rat) * 2 ^ e) = some (1 * _); rw [Rat.one_mul]
  | negative => show some (((-(m : Int) : Int) : Rat) * 2 ^ e) = some (-1 * _); rw [Rat.intCast_neg]; congr 1; grind

theorem sign_inj {a b : Bool} {p q : Rat} (hp : 0 ≤ p) (hq : 0 < q) (h : JsonNumber.sign a * p = JsonNumber.sign b * q) : a = b ∧ p = q := by
  unfold JsonNumber.sign at h
  cases a <;> cases b <;> simp at h ⊢ <;> grind

theorem eq_of_value {x y : Float} {v : Rat} (hx : floatValue x = some v) (hy : floatValue y = some v) (hv : v ≠ 0) :
    x = y := by
  have key : ∀ {x : Float}, floatValue x = some v → ∃ s m e, ∃ h : 0 < m, unpackFloat x = .finite s m e h := by
    intro x hx
    unfold floatValue at hx
    rw [unpackFloat_eq]
    split at hx
    · cases hx; exact absurd rfl hv
    · next s m e h hu => exact ⟨s, m, e, h, hu⟩
    · cases hx
    · cases hx
  obtain ⟨s, m, e, h, h1⟩ := key hx
  obtain ⟨s', m', e', h', h2⟩ := key hy
  have v1 := (value_finite h1).symm.trans hx
  have v2 := (value_finite h2).symm.trans hy
  obtain ⟨p1, c1⟩ := unpack_finite (unpackFloat_eq x ▸ h1)
  obtain ⟨p2, c2⟩ := unpack_finite (unpackFloat_eq y ▸ h2)
  obtain ⟨hs, hw⟩ := sign_inj (Rat.le_of_lt c1.pos) c2.pos (Option.some.inj (v1.trans v2.symm))
  obtain ⟨rfl, rfl⟩ := c1.unique c2 hw
  have : s = s' := by cases s <;> cases s' <;> first | rfl | cases hs
  subst this
  show Float.ofModel x.toModel = Float.ofModel y.toModel
  rw [p1, p2]

/-! ## Which numbers give a float -/

/-- The absolute value. -/
@[expose] def mag (n : JsonNumber) : Rat := n.coeff * (10 : Rat) ^ n.exp

theorem ten_zpow_pos (k : Int) : (0 : Rat) < 10 ^ k := Rat.zpow_pos (by decide)

theorem mag_nonneg (n : JsonNumber) : 0 ≤ mag n :=
  Rat.mul_nonneg (natCast_le.2 (Nat.zero_le _)) (Rat.le_of_lt (ten_zpow_pos _))

/-- Exactly the numbers with the same sign whose absolute value is rounded to that of `x` give the float `x`. -/
theorem toFloat_eq_iff {x : Float} {neg : Bool} {v : Rat} (hx : floatValue x = some (JsonNumber.sign neg * v)) (hv : 0 < v)
    {n : JsonNumber} : n.toFloat = x ↔ n.neg = neg ∧ RoundsTo (mag n) v := by
  have hr : n.decimal.toRat = JsonNumber.sign n.neg * mag n := JsonNumber.toRat_sign n
  have flip : ∀ {a b : Rat}, RoundsTo (JsonNumber.sign neg * a) (JsonNumber.sign neg * b) ↔ RoundsTo a b := by
    intro a b
    cases neg with
    | false => show RoundsTo (1 * a) (1 * b) ↔ _; rw [Rat.one_mul, Rat.one_mul]
    | true =>
      have e : ∀ c : Rat, JsonNumber.sign true * c = -c := fun c => by show -1 * c = -c; grind
      rw [e, e]
      exact ⟨fun h => by have := h.neg; rwa [Rat.neg_neg, Rat.neg_neg] at this, (·.neg)⟩
  constructor
  · intro h
    by_cases hi : n.decimal.InBinary64Range
    · obtain ⟨d, ⟨_, h1, h2⟩, h3⟩ := JsonNumber.toFloat_rounds hi
      rw [h, hx] at h3
      rw [← Option.some.inj h3] at h1 h2
      have h4 : RoundsTo (JsonNumber.sign n.neg * mag n) (JsonNumber.sign neg * v) := by rw [← hr]; exact ⟨hi, h1, h2⟩
      have h5 : n.neg = neg := by
        have e : JsonNumber.sign n.neg * mag n = JsonNumber.sign neg * (JsonNumber.sign neg * (JsonNumber.sign n.neg * mag n)) := by
          cases neg <;> simp [JsonNumber.sign] <;> grind
        rw [e, flip] at h4
        have h6 := h4.pos hv
        have h7 := mag_nonneg n
        revert h6
        cases neg <;> cases n.neg <;> simp [JsonNumber.sign] <;> grind
      rw [h5, flip] at h4
      exact ⟨h5, h4⟩
    · rw [JsonNumber.toFloat_overflow hi] at h
      have : floatValue x = none := by rw [← h]; cases n.neg <;> decide +kernel
      rw [this] at hx; cases hx
  · rintro ⟨h1, h2⟩
    have h3 := flip.2 h2
    rw [← h1, ← hr, h1] at h3
    obtain ⟨d, h4, h5⟩ := JsonNumber.toFloat_rounds (n := n) h3.1
    refine eq_of_value h5 ?_ ?_
    · obtain ⟨d', hd'⟩ := h3.2.1.1.exists_decimal
      have h6 : RoundsToBinary64 n.decimal d' := ⟨h3.1, by rw [hd']; exact h3.2⟩
      rw [h4.unique h6, hd']; exact hx
    · obtain ⟨d', hd'⟩ := h3.2.1.1.exists_decimal
      have h6 : RoundsToBinary64 n.decimal d' := ⟨h3.1, by rw [hd']; exact h3.2⟩
      rw [h4.unique h6, hd']
      cases neg <;> simp [JsonNumber.sign] <;> grind

/-! ## Numbers with few digits -/

/-- Two powers of ten. -/
theorem ten_zpow_add (k : Int) (j : Nat) : (10 : Rat) ^ (k + j) = 10 ^ j * 10 ^ k := by
  rw [Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.mul_comm]

/-- No number of `n` digits is between two neighbours. -/
theorem neighbours {a c n : Nat} {i j : Int} (ha : a < 10 ^ n) (hc : 10 ^ (n - 1) ≤ c) (hn : 0 < n) :
    (a : Rat) * 10 ^ i ≤ c * 10 ^ j ∨ ((c : Rat) + 1) * 10 ^ j ≤ a * 10 ^ i := by
  rcases Int.lt_or_le i j with h | h
  · left
    obtain ⟨d, rfl⟩ : ∃ d : Nat, j = i + (d + 1 : Nat) := ⟨(j - i - 1).toNat, by omega⟩
    rw [ten_zpow_add, ← Rat.mul_assoc, mul_le_mul_iff (ten_zpow_pos i), ← natCast_ten_pow, ← Rat.natCast_mul, natCast_le]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : 10 ^ n * 10 ^ (d + 1) ≤ c * 10 ^ (d + 1) := Nat.mul_le_mul_right _ hc
    have h2 : 10 ^ n * 10 ≤ 10 ^ n * 10 ^ (d + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 10)
    rw [Nat.pow_succ] at ha; omega
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, i = j + d := ⟨(i - j).toNat, by omega⟩
    rw [ten_zpow_add, ← Rat.mul_assoc, mul_le_mul_iff (ten_zpow_pos j), mul_le_mul_iff (ten_zpow_pos j),
      ← natCast_ten_pow, ← Rat.natCast_mul, natCast_le]
    have e : ((c + 1 : Nat) : Rat) = c + 1 := by rw [Rat.natCast_add]; rfl
    rw [← e, natCast_le]; omega

/-- What `make` gives, for a positive coefficient. -/
theorem make_spec {neg : Bool} {c : Nat} {j : Int} (hc : 0 < c) :
    (JsonNumber.make neg c j).neg = neg ∧ mag (JsonNumber.make neg c j) = c * 10 ^ j := by
  have h := JsonNumber.make_toRat neg c j
  rw [JsonNumber.toRat_sign] at h
  exact sign_inj (mag_nonneg _) (Rat.mul_pos (natCast_lt.2 hc) (ten_zpow_pos j)) h

theorem Encodes.unique {f g : Float.Model} {s : Sign} {x : Rat} (h : Encodes f s x) (h' : Encodes g s x) (hx : x < 2 ^ 1024) :
    f = g := by
  have pos : ∀ {m : Nat} (e : Int), 0 < m → (m : Rat) * 2 ^ e ≠ 0 := fun e hm =>
    Rat.ne_of_gt (Rat.mul_pos (natCast_lt.2 hm) (two_zpow_pos e))
  rcases h with ⟨h0, h⟩ | ⟨h, _⟩ | ⟨m, e, hm, h, h1, h2, h3, h4, h5⟩
  · rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨m', e', hm', _, _, _, _, _, h5'⟩
    · rw [h, h']
    · exact absurd hx (Rat.not_lt.2 h')
    · exact absurd (h5'.symm.trans h0) (pos e' hm')
  · exact absurd hx (Rat.not_lt.2 h)
  · rcases h' with ⟨h0, _⟩ | ⟨h', _⟩ | ⟨m', e', hm', h', h1', h2', h3', h4', h5'⟩
    · exact absurd (h5.symm.trans h0) (pos e hm)
    · exact absurd hx (Rat.not_lt.2 h')
    · obtain ⟨rfl, rfl⟩ := Canonical.unique ⟨hm, h1, h2, h3, h4⟩ ⟨hm', h1', h2', h3', h4'⟩ (h5.symm.trans h5')
      rw [h, h']

/-- Only one float is the right one for a number. -/
theorem Good.unique {f g : Float.Model} {s : Sign} {d : Decimal} (h0 : 0 ≤ d.toRat) (h : Good f s d.toRat)
    (h' : Good g s d.toRat) : f = g := by
  rcases h with ⟨h1, h⟩ | ⟨h1, x, h2, h3, h4, h5⟩ <;> rcases h' with ⟨h1', h'⟩ | ⟨h1', x', h2', h3', h4', h5'⟩
  · rw [h, h']
  · exact absurd h1' (Rat.not_lt.2 h1)
  · exact absurd h1 (Rat.not_lt.2 h1')
  · have hr : d.InBinary64Range := by
      have hO : (0 : Rat) < binary64Overflow := by decide +kernel
      refine ⟨?_, h1⟩
      generalize (binary64Overflow : Rat) = z at *
      grind
    obtain ⟨a, rfl⟩ := h4.1.exists_decimal
    obtain ⟨b, rfl⟩ := h4'.1.exists_decimal
    have : a = b := RoundsToBinary64.unique (d := d) ⟨hr, h4, h5⟩ ⟨hr, h4', h5'⟩
    subst this
    exact h2.unique h2' h3

/-- For the float it does not matter whether the number is in lowest terms. -/
theorem floatOf_eq {neg : Bool} {c : Nat} {j : Int} (hc : 0 < c) :
    JsonNumber.floatOf neg c j = (JsonNumber.make neg c j).toFloat := by
  obtain ⟨h1, h2⟩ := make_spec (neg := neg) (j := j) hc
  have pos := Rat.mul_pos (natCast_lt.2 hc) (ten_zpow_pos j)
  have h0 : (JsonNumber.make neg c j).coeff ≠ 0 := by
    intro h
    have e0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [mag, h, e0, Rat.zero_mul] at h2
    rw [← h2] at pos
    exact absurd pos (by decide)
  have g1 := JsonNumber.good_floatOf neg (Nat.ne_of_gt hc) j
  have g2 := JsonNumber.good_toFloat _ h0
  have hd : (JsonNumber.make false c j).decimal.toRat = c * (10 : Rat) ^ j := by
    rw [JsonNumber.make_toRat]; simp only [Bool.false_eq_true, ite_false]; exact Rat.one_mul _
  rw [h1, show _ * _ = _ from h2, ← hd] at g2
  rw [← hd] at g1 pos
  exact congrArg Float.ofModel (g1.unique (Rat.le_of_lt pos) g2)

/-- The coefficient is `c` without its final zeros. -/
theorem make_coeff {neg : Bool} {c : Nat} {j : Int} (hc : 0 < c) :
    ∃ d : Nat, c = (JsonNumber.make neg c j).coeff * 10 ^ d := by
  have h := (make_spec (neg := neg) (j := j) hc).2
  generalize JsonNumber.make neg c j = y at h
  have hr := y.reduced
  have h0 : y.coeff ≠ 0 := by
    intro h0
    unfold mag at h
    rw [h0] at h
    have := Rat.mul_pos (natCast_lt.2 hc) (ten_zpow_pos j)
    have e : ((0 : Nat) : Rat) = 0 := rfl
    grind
  unfold mag at h
  rcases Int.lt_or_le y.exp j with hl | hl
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, j = y.exp + (d + 1 : Nat) := ⟨(j - y.exp - 1).toNat, by omega⟩
    rw [ten_zpow_add, ← Rat.mul_assoc] at h
    have h1 := mul_le_mul_iff (a := (y.coeff : Rat)) (b := c * 10 ^ (d + 1)) (ten_zpow_pos y.exp)
    have h2 := mul_le_mul_iff (a := (c : Rat) * 10 ^ (d + 1)) (b := y.coeff) (ten_zpow_pos y.exp)
    have h3 : (y.coeff : Rat) = c * 10 ^ (d + 1) := by grind
    rw [← natCast_ten_pow, ← Rat.natCast_mul, Rat.natCast_inj, Nat.pow_succ, ← Nat.mul_assoc] at h3
    omega
  · obtain ⟨d, hd⟩ : ∃ d : Nat, y.exp = j + d := ⟨(y.exp - j).toNat, by omega⟩
    rw [hd, ten_zpow_add, ← Rat.mul_assoc] at h
    have h1 := mul_le_mul_iff (a := (y.coeff : Rat) * 10 ^ d) (b := c) (ten_zpow_pos j)
    have h2 := mul_le_mul_iff (a := (c : Rat)) (b := y.coeff * 10 ^ d) (ten_zpow_pos j)
    have h3 : (c : Rat) = y.coeff * 10 ^ d := by grind
    rw [← natCast_ten_pow, ← Rat.natCast_mul, Rat.natCast_inj] at h3
    exact ⟨d, h3⟩

theorem make_digits {neg : Bool} {c n : Nat} {j : Int} (hc : 0 < c) (h : c ≤ 10 ^ n) (hn : 0 < n) :
    (JsonNumber.make neg c j).coeff < 10 ^ n := by
  obtain ⟨d, hd⟩ := make_coeff (neg := neg) (j := j) hc
  have hr := (JsonNumber.make neg c j).reduced
  generalize (JsonNumber.make neg c j).coeff = a at hd hr
  have : a * 1 ≤ a * 10 ^ d := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
  refine Nat.lt_of_le_of_ne (by omega) fun he => ?_
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ] at he
  omega

/-! ## The first digits -/

open JsonNumber (Leading leading leadingOf leadingBig ofDigits?)

/-- The number `v` begins as `l` says. -/
structure Leads (l : Leading) (v : Rat) : Prop where
  low : 10 ^ 17 ≤ l.digits
  high : l.digits < 10 ^ 18
  value : ∃ f : Rat, v = (l.digits + f) * 10 ^ l.exp ∧ 0 ≤ f ∧ f < 1 ∧ (l.rest = false ↔ f = 0)

theorem zpow_split {b : Rat} (hb : b ≠ 0) (e : Int) : b ^ e * b ^ (-e).toNat = b ^ e.toNat := by
  rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add hb]
  congr 1; omega

/-- Powers with integers as exponents are compared as natural numbers. -/
theorem zpow_le_zpow_of {a b p q i k : Nat} {x y : Int} (ha : 0 < a) (hb : 0 < b) (hx : x + p = i) (hy : y + q = k)
    (h : a ^ i * b ^ q ≤ b ^ k * a ^ p) : (a : Rat) ^ x ≤ (b : Rat) ^ y := by
  have up : ∀ {a p i : Nat} {x : Int}, 0 < a → x + p = i → (a : Rat) ^ x * (a : Rat) ^ p = (a : Rat) ^ i := by
    intro a p i x ha e
    have : (a : Rat) ≠ 0 := by have : (0 : Rat) < a := Rat.natCast_pos.2 ha; grind
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add this, e]
  have pos : ∀ {a : Nat} (n : Nat), 0 < a → (0 : Rat) < (a : Rat) ^ n := fun n ha => Rat.pow_pos (Rat.natCast_pos.2 ha)
  have h : ((a ^ i * b ^ q : Nat) : Rat) ≤ ((b ^ k * a ^ p : Nat) : Rat) := Rat.natCast_le_natCast.2 h
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_pow, ← up ha hx,
    ← up hb hy] at h
  refine Rat.le_of_mul_le_mul_right (c := (a : Rat) ^ p * (b : Rat) ^ q) ?_ (Rat.mul_pos (pos p ha) (pos q hb))
  grind

set_option exponentiation.threshold 1100 in
/-- `x * 78913 / 262144` is about the logarithm of `2 ^ x` to the base 10, here for `x = i - 1074` and multiplied by
`2 ^ 1074 * 10 ^ 324`, so that the exponents are natural numbers. -/
theorem estimate_nat : ∀ m : Fin 66, ∀ n : Fin 32, let i := m.val * 32 + n.val
    10 ^ ((i * 78913 + 182094) / 262144) * 2 ^ 1074 ≤ 2 ^ i * 10 ^ 324 ∧
      2 ^ (i + 1) * 10 ^ 324 ≤ 10 ^ ((i * 78913 + 182094) / 262144 + 2) * 2 ^ 1074 := by
  decide +kernel

/-- The estimate of the logarithm. -/
theorem estimate {x : Int} (h1 : -1074 ≤ x) (h2 : x ≤ 1023) :
    (10 : Rat) ^ (x * 78913 / 262144) ≤ 2 ^ x ∧ (2 : Rat) ^ (x + 1) ≤ 10 ^ (x * 78913 / 262144 + 2) := by
  have h := estimate_nat ⟨(x + 1074).toNat / 32, by omega⟩ ⟨(x + 1074).toNat % 32, by omega⟩
  have e : (x + 1074).toNat / 32 * 32 + (x + 1074).toNat % 32 = (x + 1074).toNat := by omega
  simp only [e] at h
  exact ⟨zpow_le_zpow_of (a := 10) (b := 2) (by decide) (by decide) (by omega) (by omega) h.1,
    zpow_le_zpow_of (a := 2) (b := 10) (by decide) (by decide) (by omega) (by omega) h.2⟩
theorem tenth_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a + b) / 10 = 0) : a = 0 ∧ b = 0 := by
  have : a + b = 10 * ((a + b) / 10) := by grind
  rw [h] at this
  constructor <;> grind

theorem leadingBig_eq (m : Nat) (e x : Int) : leadingBig m e x =
    leadingOf (m * 2 ^ e.toNat * 10 ^ (-x).toNat / (2 ^ (-e).toNat * 10 ^ x.toNat))
      (m * 2 ^ e.toNat * 10 ^ (-x).toNat % (2 ^ (-e).toNat * 10 ^ x.toNat) != 0) x := by
  simp only [leadingBig, pow10_eq, pow2_eq]

/-- A product of two words is divided by `2^s`. -/
theorem product_shift {a b : UInt64} {s : Nat} (h0 : 0 < s) (h1 : s < 64)
    (h : mulHigh a b >>> s.toUInt64 = 0) :
    (mulHigh a b <<< (64 - s.toUInt64) + (a * b) >>> s.toUInt64).toNat = a.toNat * b.toNat / 2 ^ s ∧
      ((a * b) >>> s.toUInt64 <<< s.toUInt64 != a * b) = (a.toNat * b.toNat % 2 ^ s != 0) := by
  have hs : s.toUInt64.toNat = s := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h1 (by decide))
  have hs' : (64 - s.toUInt64).toNat = 64 - s := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; exact Nat.le_of_lt h1), hs]; rfl
  have h := congrArg UInt64.toNat h
  rw [shiftRight_toNat (by omega), hs, mulHigh_eq, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)] at h
  have hl : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := UInt64.toNat_mul a b
  have e64 : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hp := Nat.two_pow_pos s
  have hp' := Nat.two_pow_pos (64 - s)
  have hr : (a * b).toNat / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← e64]; exact (a * b).toNat_lt
  have hmod : (a * b).toNat % 2 ^ s = a.toNat * b.toNat % 2 ^ s := by
    rw [hl, e64, Nat.mod_mul_right_mod]
  constructor
  · rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, shiftRight_toNat (by omega), hs, hs', mulHigh_eq,
      Nat.mod_eq_of_lt (show 64 - s < 64 by omega), Nat.shiftLeft_eq]
    have e := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
    rw [← hl] at e
    generalize a.toNat * b.toNat / 2 ^ 64 = H at *
    generalize (a * b).toNat = L at *
    have b1 : (H + 1) * 2 ^ (64 - s) ≤ 2 ^ s * 2 ^ (64 - s) := Nat.mul_le_mul_right _ h
    rw [← e64, Nat.add_mul, Nat.one_mul] at b1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← e, e64, Nat.mul_assoc, Nat.mul_add_div hp,
      Nat.mul_comm H]
  · rw [← hmod, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftLeft,
      shiftRight_toNat (by omega), hs, Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq]
    have e := Nat.div_add_mod (a * b).toNat (2 ^ s)
    rw [Nat.mul_comm] at e
    have := (a * b).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The short way gives the same as the long one. -/
theorem leading_eq (m : Nat) (e : Int) : leading m e = leadingBig m e ((m.log2 + e) * 78913 / 262144 - 17) := by
  unfold leading
  simp only [log2_eq]
  generalize ((m.log2 : Int) + e) * 78913 / 262144 - 17 = x
  split
  · next h =>
    split
    · next hh =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have ht : 10 ^ (-x).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show (-x).toNat ≤ 19 by omega)) (by decide)
      obtain ⟨p1, p2⟩ := product_shift (s := (-e).toNat) (by omega) (by omega) hh
      rw [p1, p2, leadingBig_eq, pow10_eq, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h1 (by decide)),
        UInt64.toNat_ofNat_of_lt' ht, show e.toNat = 0 by omega, show x.toNat = 0 by omega]
      simp only [Nat.pow_zero, Nat.mul_one]
    · rfl
  · rfl

theorem leading_spec {m : Nat} {e : Int} (h : Canonical m e) : Leads (leading m e) (m * 2 ^ e) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hl : m.log2 < 53 := (Nat.log2_lt (by omega)).2 h1
  have b1 : (2 : Rat) ^ (m.log2 + e) ≤ m * 2 ^ e := by
    rw [Int.add_comm, two_zpow_add_nat]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (two_zpow_pos e))
    rw [← natCast_two_pow, natCast_le]; exact Nat.log2_self_le (by omega)
  have b2 : (m : Rat) * 2 ^ e < 2 ^ (m.log2 + e + 1) := by
    rw [show (m.log2 : Int) + e + 1 = e + (m.log2 + 1 : Nat) by omega, two_zpow_add_nat,
      Rat.mul_lt_mul_right (two_zpow_pos e), ← natCast_two_pow, natCast_lt]
    exact Nat.lt_log2_self
  obtain ⟨e1, e2⟩ := estimate (x := m.log2 + e) (by omega) (by omega)
  generalize hv : (m : Rat) * 2 ^ e = v at b1 b2
  rw [leading_eq, leadingBig_eq]
  generalize hx : ((m.log2 : Int) + e) * 78913 / 262144 - 17 = x
  rw [show ((m.log2 : Int) + e) * 78913 / 262144 = x + (17 : Nat) by omega] at e1 e2
  rw [show x + ((17 : Nat) : Int) + 2 = x + (19 : Nat) by omega] at e2
  rw [ten_zpow_add] at e1 e2
  generalize ha : m * 2 ^ e.toNat * 10 ^ (-x).toNat = a
  generalize hb : 2 ^ (-e).toNat * 10 ^ x.toNat = b
  have px := ten_zpow_pos x
  have hb0 : 0 < b := by rw [← hb]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have pb : (0 : Rat) < b := natCast_lt.2 hb0
  -- `v · b = a · 10^x`
  have key : v * b = a * 10 ^ x := by
    have s1 := zpow_split (b := 2) (by decide) e
    have s2 := zpow_split (b := 10) (by decide) x
    rw [← ha, ← hb, ← hv]
    simp only [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow]
    rw [← s1, ← s2]; grind
  have hd : (a : Rat) = b * (a / b : Nat) + (a % b : Nat) := by
    have := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod a b)
    rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this.symm
  have hr : ((a % b : Nat) : Rat) < b := natCast_lt.2 (Nat.mod_lt _ hb0)
  have hr0 : (0 : Rat) ≤ (a % b : Nat) := natCast_le.2 (Nat.zero_le _)
  generalize hf : ((a % b : Nat) : Rat) / b = f
  have hfb : ((a % b : Nat) : Rat) = f * b := by rw [← hf]; grind
  have f0 : 0 ≤ f := by
    have := mul_le_mul_iff (a := 0) (b := f) pb
    rw [← hfb, Rat.zero_mul] at this; exact this.1 hr0
  have f1 : f < 1 := by
    have := Rat.mul_lt_mul_right (a := f) (b := 1) pb
    rw [← hfb, Rat.one_mul] at this; exact this.1 hr
  have frest : (a % b != 0) = false ↔ f = 0 := by
    have : (a % b != 0) = false ↔ a % b = 0 := by simp
    rw [this, ← Rat.natCast_inj, hfb]
    have e0 : ((0 : Nat) : Rat) = 0 := rfl
    constructor
    · intro h
      rw [e0] at h
      have := mul_le_mul_iff (a := f) (b := 0) pb
      rw [h, Rat.zero_mul] at this
      have := this.1 Rat.le_refl
      grind
    · intro h; rw [h, Rat.zero_mul]; rfl
  have hval : v = ((a / b : Nat) + f) * 10 ^ x := by
    have h5 : v * b = ((a / b : Nat) + f) * 10 ^ x * b := by rw [key, hd, hfb]; grind
    have h6 := mul_le_mul_iff (a := v) (b := ((a / b : Nat) + f) * 10 ^ x) pb
    have h7 := mul_le_mul_iff (a := ((a / b : Nat) + f) * 10 ^ x) (b := v) pb
    grind
  generalize a / b = q at *
  generalize (a % b != 0) = rest at *
  have q1 : 10 ^ 17 ≤ q := by
    have h5 := Rat.le_trans e1 b1
    rw [hval, mul_le_mul_iff px, ← natCast_ten_pow] at h5
    have h6 : ((10 ^ 17 : Nat) : Rat) < (q + 1 : Nat) := by
      rw [Rat.natCast_add]
      have e0 : ((1 : Nat) : Rat) = 1 := rfl
      grind
    have := natCast_lt.1 h6; omega
  have q2 : q < 10 ^ 19 := by
    have h5 := Std.lt_of_lt_of_le b2 e2
    rw [hval, Rat.mul_lt_mul_right px, ← natCast_ten_pow] at h5
    have h6 : (q : Rat) < (10 ^ 19 : Nat) := by grind
    exact natCast_lt.1 h6
  unfold leadingOf
  split
  · next h => exact ⟨q1, h, f, hval, f0, f1, frest⟩
  · next h =>
    refine ⟨show 10 ^ 17 ≤ q / 10 by omega, show q / 10 < 10 ^ 18 by omega, ((q % 10 : Nat) + f) / 10, ?_⟩
    have hq : (q : Rat) = 10 * (q / 10 : Nat) + (q % 10 : Nat) := by
      have := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod q 10)
      rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this.symm
    have d1 : ((q % 10 : Nat) : Rat) ≤ 9 := natCast_le (b := 9).2 (by omega)
    have d0 : (0 : Rat) ≤ (q % 10 : Nat) := natCast_le.2 (Nat.zero_le _)
    refine ⟨?_, by grind, by grind, ?_⟩
    · show v = ((q / 10 : Nat) + _) * 10 ^ (x + 1)
      have := ten_zpow_add x 1
      rw [show x + ((1 : Nat) : Int) = x + 1 from rfl] at this
      rw [this, hval, hq]; grind
    · show (rest || q % 10 != 0) = false ↔ _
      rw [Bool.or_eq_false_iff, frest]
      have : (q % 10 != 0) = false ↔ q % 10 = 0 := by simp
      rw [this, ← Rat.natCast_inj]
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [e0]
      constructor
      · rintro ⟨rfl, h⟩; rw [h]; decide +kernel
      · intro h; exact (tenth_eq_zero d0 f0 h).symm

/-! ## The candidates -/

/-- A number near enough to a float is rounded to it. -/
theorem roundsTo_close {m : Nat} {e : Int} (h : Canonical m e) {y : Rat} (hy : 2 * 10 ^ 16 * (y - m).abs ≤ m) :
    RoundsTo (y * 2 ^ e) (m * 2 ^ e) := by
  have hc := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hm : (m : Rat) ≤ 2 ^ 53 - 1 := by
    have := natCast_le.2 (show m + 1 ≤ 2 ^ 53 from h1)
    rw [Rat.natCast_add, natCast_two_pow] at this
    have e1 : ((1 : Nat) : Rat) = 1 := rfl
    grind
  have hm1 : (1 : Rat) ≤ m := natCast_le (a := 1).2 h0
  have e53 : (2 : Rat) ^ 53 = 9007199254740992 := by decide +kernel
  have e52 : (2 : Rat) ^ 52 = 4503599627370496 := by decide +kernel
  have e16 : (10 : Rat) ^ 16 = 10000000000000000 := by decide +kernel
  have hx := finite_lt h1 h4
  have hpos : (0 : Rat) < y * 2 ^ e := by
    refine Rat.mul_pos ?_ (two_zpow_pos e)
    simp only [Rat.abs] at hy; grind
  have hO : (0 : Rat) < binary64Overflow := by decide +kernel
  suffices h : ∃ M E, Rounded (y * 2 ^ e) M E ∧ (M : Rat) * 2 ^ E = m * 2 ^ e by
    obtain ⟨M, E, hR, hv⟩ := h
    have h5 := hR.nearest (by rw [hv]; exact hx)
    have h6 : y * 2 ^ e < binary64Overflow := by
      refine Rat.not_le.1 fun hle => ?_
      have := hR.overflow_iff.2 hle
      rw [hv] at this; exact absurd hx (Rat.not_lt.2 this)
    rw [hv] at h5
    exact ⟨⟨by grind, h6⟩, h5⟩
  by_cases hs : 2 ^ 52 ≤ y ∨ e = -1074
  · refine ⟨m, e, ⟨y, rfl, ?_, ?_, hs, h3, ?_, ?_, ?_⟩, rfl⟩ <;> simp only [Rat.abs] at hy <;> grind
  · -- below a power of two the floats are twice as close
    have hy1 : y < 2 ^ 52 := by grind
    have he : e ≠ -1074 := fun h => hs (.inr h)
    have hm2 : 2 ^ 52 ≤ m := h2.resolve_right he
    have hm3 : (2 : Rat) ^ 52 ≤ m := by rw [← natCast_two_pow]; exact natCast_le.2 hm2
    have hm4 : m = 2 ^ 52 := by
      refine Nat.le_antisymm (Nat.le_of_lt_succ ?_) hm2
      have : (m : Rat) < (2 ^ 52 + 1 : Nat) := by
        rw [Rat.natCast_add, natCast_two_pow]
        have e1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Rat.abs] at hy; grind
      exact natCast_lt.1 this
    have h2e : (2 : Rat) ^ e = 2 * 2 ^ (e - 1) := by
      have := two_zpow_add_nat (e - 1) 1
      rw [show e - 1 + ((1 : Nat) : Int) = e by omega] at this
      rw [this]; grind
    have hmr : (m : Rat) = 2 ^ 52 := by rw [hm4, natCast_two_pow]
    have e53' : ((2 ^ 53 : Nat) : Rat) = 2 ^ 53 := natCast_two_pow 53
    refine ⟨2 ^ 53, e - 1, ⟨2 * y, by rw [h2e]; grind, ?_, ?_, .inl ?_, by omega, ?_, ?_, ?_⟩, by rw [h2e, hmr, e53']; grind⟩
    all_goals simp only [Rat.abs] at hy
    all_goals try rw [e53']
    all_goals grind

/-! ## No float halfway between 9 and 10 -/

/-- A number below the float and rounded to it is at most half a place away. -/
theorem RoundsTo.close_below {m : Nat} {e : Int} (h : Canonical m e) {q : Rat} (hq : RoundsTo q (m * 2 ^ e)) (hl : q < m * 2 ^ e) :
    2 * (m * 2 ^ e - q) ≤ 2 ^ e := by
  obtain ⟨h0, h1, _, h3, h4⟩ := h
  have hn := hq.2.1.2 (((m : Int) - 1 : Int) * 2 ^ e) ⟨(m : Int) - 1, e, rfl, by omega, h3, h4⟩
  have e1 : (((m : Int) - 1 : Int) : Rat) * 2 ^ e = m * 2 ^ e - 2 ^ e := by push_cast; grind
  rw [e1] at hn
  have := two_zpow_pos e
  simp only [Rat.abs] at hn
  grind

/-- A negative power of 2 has a denominator without the factor 5. -/
theorem dvd_of_powers {N M t u : Nat} (h : (N : Rat) * 10 ^ (-((t + 3 : Nat) : Int)) = (M : Rat) * 2 ^ (-(u : Int))) : 125 ∣ N := by
  have a1 : (10 : Rat) ^ (-((t + 3 : Nat) : Int)) * 10 ^ (t + 3) = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have a2 : (2 : Rat) ^ (-(u : Int)) * 2 ^ u = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have hn : N * 2 ^ u = M * 10 ^ (t + 3) := by
    refine Rat.natCast_inj.1 ?_
    rw [Rat.natCast_mul, Rat.natCast_mul, natCast_ten_pow, natCast_two_pow]
    generalize (10 : Rat) ^ (-((t + 3 : Nat) : Int)) = x at *
    generalize (10 : Rat) ^ (t + 3) = x' at *
    generalize (2 : Rat) ^ (-(u : Int)) = y at *
    generalize (2 : Rat) ^ u = y' at *
    grind
  have hd : 125 ∣ N * 2 ^ u := by
    rw [hn, Nat.pow_add]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (by decide) _) _
  exact (Nat.Coprime.pow_right u (by decide : Nat.Coprime 125 2)).dvd_of_dvd_mul_right hd

/-- A float is not halfway between a number of one digit and a power of ten that are both rounded to it. -/
theorem no_tie {m : Nat} {e : Int} (h : Canonical m e) {a : Nat} {i p : Int} (ha0 : 0 < a) (ha : a < 10)
    (hne : (a : Rat) * 10 ^ i ≠ 10 ^ p) (h1 : RoundsTo (a * 10 ^ i) (m * 2 ^ e)) (h2 : RoundsTo (10 ^ p) (m * 2 ^ e))
    (ht : (a : Rat) * 10 ^ i + 10 ^ p = 2 * (m * 2 ^ e)) : False := by
  have hU := two_zpow_pos e
  have hm : (2 : Rat) ^ e ≤ m * 2 ^ e := by
    have : (1 : Rat) ≤ m := natCast_le (a := 1).2 h.1
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hU); grind
  have key : (a : Rat) * 10 ^ i ≤ 3 * 10 ^ p ∧ (10 : Rat) ^ p ≤ 3 * (a * 10 ^ i) ∧
      (a : Rat) * 10 ^ i - 10 ^ p ≤ 2 ^ e ∧ (10 : Rat) ^ p - a * 10 ^ i ≤ 2 ^ e := by
    rcases Classical.em ((a : Rat) * 10 ^ i < m * 2 ^ e) with hl | hl
    · have := h1.close_below h hl; grind
    · have := h2.close_below h (by rw [Rat.not_lt] at hl; grind); grind
  obtain ⟨k1, k2, k3, k4⟩ := key
  -- both as multiples of the smaller power of ten
  obtain ⟨A, B, k, hA, hB, hAB⟩ : ∃ A B : Nat, ∃ k : Int, (a : Rat) * 10 ^ i = A * 10 ^ k ∧ (10 : Rat) ^ p = B * 10 ^ k ∧
      (A = a ∨ B = 1) := by
    rcases Int.le_total i p with hip | hip
    · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = i + d := ⟨(p - i).toNat, by omega⟩
      exact ⟨a, 10 ^ d, i, rfl, by rw [ten_zpow_add, natCast_ten_pow], .inl rfl⟩
    · obtain ⟨d, rfl⟩ : ∃ d : Nat, i = p + d := ⟨(i - p).toNat, by omega⟩
      refine ⟨a * 10 ^ d, 1, p, by rw [ten_zpow_add, Rat.natCast_mul, natCast_ten_pow]; grind, ?_, .inr rfl⟩
      show _ = (1 : Rat) * _; rw [Rat.one_mul]
  rw [hA, hB] at ht k1 k2 k3 k4 hne
  have hk := ten_zpow_pos k
  have c1 : A ≤ 3 * B := by
    refine natCast_le.1 ((mul_le_mul_iff hk).1 ?_)
    rw [Rat.natCast_mul]; show _ ≤ (3 : Rat) * B * 10 ^ k; grind
  have c2 : B ≤ 3 * A := by
    refine natCast_le.1 ((mul_le_mul_iff hk).1 ?_)
    rw [Rat.natCast_mul]; show _ ≤ (3 : Rat) * A * 10 ^ k; grind
  have c3 : A + B ≤ 40 := by omega
  have hd : (10 : Rat) ^ k ≤ 2 ^ e := by
    rcases Nat.lt_trichotomy A B with hlt | rfl | hlt
    · have := natCast_le.2 (show A + 1 ≤ B from hlt)
      rw [Rat.natCast_add] at this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hk)
      have e1 : ((1 : Nat) : Rat) = 1 := rfl
      grind
    · exact absurd rfl hne
    · have := natCast_le.2 (show B + 1 ≤ A from hlt)
      rw [Rat.natCast_add] at this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hk)
      have e1 : ((1 : Nat) : Rat) = 1 := rfl
      grind
  have ht' : ((A + B : Nat) : Rat) * 10 ^ k = ((2 * m : Nat) : Rat) * 2 ^ e := by
    rw [Rat.natCast_add, Rat.natCast_mul]; show _ = (2 : Rat) * m * 2 ^ e; grind
  -- the float is one of the smallest
  have hm40 : 2 * m ≤ A + B := by
    refine natCast_le.1 ((mul_le_mul_iff hU).1 ?_)
    rw [← ht']
    exact Rat.mul_le_mul_of_nonneg_left hd (natCast_le.2 (Nat.zero_le _))
  have he : e = -1074 := h.2.2.1.resolve_left (by omega)
  subst he
  have hk3 : k < -2 := by
    refine Int.not_le.1 fun hle => ?_
    obtain ⟨d, rfl⟩ : ∃ d : Nat, k = -2 + d := ⟨(k + 2).toNat, by omega⟩
    rw [ten_zpow_add] at hd
    have o : (1 : Rat) ≤ 10 ^ d := by rw [← natCast_ten_pow]; exact natCast_le (a := 1).2 (Nat.pow_pos (by decide))
    have := Rat.mul_le_mul_of_nonneg_right o (Rat.le_of_lt (ten_zpow_pos (-2)))
    have o2 : ¬ (1 * (10 : Rat) ^ (-2 : Int) ≤ 2 ^ (-1074 : Int)) := by decide +kernel
    exact o2 (Rat.le_trans this hd)
  obtain ⟨t, rfl⟩ : ∃ t : Nat, k = -((t + 3 : Nat) : Int) := ⟨(-k - 3).toNat, by omega⟩
  have : 125 ∣ A + B := dvd_of_powers (u := 1074) ht'
  have := Nat.le_of_dvd (by have := h.1; omega) this
  omega

/-- Where a number stands between its neighbours of `n` digits. -/
structure Between (l : Leading) (n : Nat) (v : Rat) (c : Nat) (j : Int) (g : Rat) : Prop where
  low : 10 ^ (n - 1) ≤ c
  high : c + 1 ≤ 10 ^ n
  value : v = (c + g) * 10 ^ j
  nonneg : 0 ≤ g
  lt : g < 1
  near : (2 * (l.digits % 10 ^ (18 - n)) < 10 ^ (18 - n) ∨
    2 * (l.digits % 10 ^ (18 - n)) = 10 ^ (18 - n) ∧ l.rest = false ∧ c % 2 = 0) ↔
      g < 1 / 2 ∨ g = 1 / 2 ∧ c % 2 = 0

theorem between {l : Leading} {v : Rat} (h : Leads l v) {n : Nat} (h1 : 0 < n) (h2 : n < 18) :
    ∃ g, Between l n v (l.digits / 10 ^ (18 - n)) (l.exp + (18 - n : Nat)) g := by
  obtain ⟨d1, d2, f, hv, f0, f1, hf⟩ := h
  obtain ⟨w, hw⟩ : ∃ w, 18 - n = w + 1 := ⟨17 - n, by omega⟩
  have hp : 10 ^ (18 - n) = 10 * 10 ^ w := by rw [hw, Nat.pow_succ, Nat.mul_comm]
  have hp0 : 0 < 10 ^ w := Nat.pow_pos (by decide)
  have e17 : 10 ^ 17 = 10 ^ (n - 1) * 10 ^ (18 - n) := by rw [← Nat.pow_add]; congr 1; omega
  have e18 : 10 ^ 18 = 10 ^ n * 10 ^ (18 - n) := by rw [← Nat.pow_add]; congr 1; omega
  generalize hP : 10 ^ (18 - n) = p at *
  have hpp : 0 < p := by omega
  have pp : (0 : Rat) < p := natCast_lt.2 hpp
  have hq : (l.digits : Rat) = p * (l.digits / p : Nat) + (l.digits % p : Nat) := by
    have := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod l.digits p)
    rw [Rat.natCast_add, Rat.natCast_mul] at this; exact this.symm
  have hr := Nat.mod_lt l.digits hpp
  have hc1 : 10 ^ (n - 1) ≤ l.digits / p := (Nat.le_div_iff_mul_le hpp).2 (by omega)
  have hc2 : l.digits / p < 10 ^ n := (Nat.div_lt_iff_lt_mul hpp).2 (by omega)
  generalize l.digits / p = c at *
  generalize hR : l.digits % p = r at *
  have hr0 : (0 : Rat) ≤ r := natCast_le.2 (Nat.zero_le _)
  have hr1 : (r : Rat) + 1 ≤ p := by
    have := natCast_le.2 (show r + 1 ≤ p from hr)
    rwa [Rat.natCast_add] at this
  obtain ⟨G, hG⟩ : ∃ G : Rat, G * p = r + f := ⟨(r + f) / p, by grind⟩
  refine ⟨G, hc1, hc2, ?_, ?_, ?_, ?_⟩
  · rw [ten_zpow_add, ← natCast_ten_pow, hP, hv, hq]; grind
  · have := mul_le_mul_iff (a := 0) (b := G) pp
    rw [← this, hG]; grind
  · have := Rat.mul_lt_mul_right (a := G) (b := 1) pp
    rw [← this, hG]; grind
  · have hg1 : G < 1 / 2 ↔ 2 * (r + f) < p := by
      rw [← Rat.mul_lt_mul_right pp, hG]; constructor <;> grind
    have hg2 : G = 1 / 2 ↔ 2 * (r + f) = p := by
      rw [← hG]
      constructor
      · intro h; rw [h]; grind
      · intro h
        have h1 := mul_le_mul_iff (a := G) (b := 1 / 2) pp
        have h2 := mul_le_mul_iff (a := 1 / 2) (b := G) pp
        grind
    have c2 : ((2 * r : Nat) : Rat) = 2 * r := by rw [Rat.natCast_mul]; rfl
    have l1 : 2 * r < p ↔ 2 * (r + f) < p := by
      constructor
      · intro h
        have := natCast_le.2 (show 2 * r + 2 ≤ p by omega)
        rw [Rat.natCast_add, c2] at this
        have e2 : ((2 : Nat) : Rat) = 2 := rfl
        grind
      · intro h
        have : ((2 * r : Nat) : Rat) < p := by rw [c2]; grind
        exact natCast_lt.1 this
    have l2 : 2 * r = p ∧ l.rest = false ↔ 2 * (r + f) = p := by
      rw [hf]
      constructor
      · rintro ⟨h, rfl⟩
        rw [← h, c2]; grind
      · intro h
        have h3 : 2 * r ≤ p := by
          have : ((2 * r : Nat) : Rat) ≤ p := by rw [c2]; grind
          exact natCast_le.1 this
        have h4 : ¬ 2 * r < p := fun h => by have := l1.1 h; grind
        have h5 : 2 * r = p := by omega
        have : ((2 * r : Nat) : Rat) = p := by rw [h5]
        rw [c2] at this
        exact ⟨h5, by grind⟩
    rw [hP, hR, hg1, hg2, ← l1, ← l2, and_assoc]

theorem toBits_inj {x y : Float} : x.toBits = y.toBits ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨⟨a, _⟩⟩ := x
  obtain ⟨⟨b, _⟩⟩ := y
  have : a = b := h
  subst this; rfl

/-- `y` gives the float `x`, has at most `n` digits, and of all such numbers is nearest to the value of `x`, which is
`±v`. If another is as near, then `y` has an even last digit, at the place where the two differ. -/
structure Best (x : Float) (neg : Bool) (v : Rat) (n : Nat) (y : JsonNumber) : Prop where
  reads : y.toFloat = x
  digits : y.coeff < 10 ^ n
  nearest : ∀ y', y'.toFloat = x → y'.coeff < 10 ^ n → (mag y - v).abs ≤ (mag y' - v).abs ∧
    ((mag y' - v).abs = (mag y - v).abs → y' = y ∨
      ∃ c j, 0 < c ∧ c ≤ 10 ^ n ∧ c % 2 = 0 ∧ y = JsonNumber.make neg c j)

theorem eq_of_mag {y y' : JsonNumber} (h : y.neg = y'.neg) (h' : mag y = mag y') : y = y' := by
  rw [← JsonNumber.decimal_inj, ← Decimal.toRat_inj]
  have e : ∀ n : JsonNumber, n.decimal.toRat = JsonNumber.sign n.neg * mag n := fun n => JsonNumber.toRat_sign n
  rw [e, e, h, h']

theorem ofDigits?_spec {x : Float} {neg : Bool} {v : Rat} (hx : floatValue x = some (JsonNumber.sign neg * v)) (hv : 0 < v)
    {l : Leading} (hl : Leads l v) {n : Nat} (h1 : 0 < n) (h2 : n < 18) :
    match ofDigits? x neg l n with
    | some y => Best x neg v n y
    | none => ∀ y' : JsonNumber, y'.toFloat = x → ¬ y'.coeff < 10 ^ n := by
  obtain ⟨g, hb⟩ := between hl h1 h2
  unfold ofDigits?
  simp only [toBits_inj, pow10_eq]
  simp only [hb.near]
  obtain ⟨c1, c2, hval, g0, g1, _⟩ := hb
  generalize l.digits / 10 ^ (18 - n) = c at *
  generalize l.exp + ((18 - n : Nat) : Int) = j at *
  have hc0 : 0 < c := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) c1
  simp only [floatOf_eq hc0, floatOf_eq (Nat.succ_pos c)]
  obtain ⟨an, am⟩ := make_spec (neg := neg) (j := j) hc0
  obtain ⟨bn, bm⟩ := make_spec (neg := neg) (j := j) (Nat.succ_pos c)
  have ad := make_digits (neg := neg) (j := j) hc0 (by omega) h1
  have bd := make_digits (neg := neg) (j := j) (Nat.succ_pos c) c2 h1
  have ae : ∀ y, y = JsonNumber.make neg c j → c % 2 = 0 → ∃ c j, 0 < c ∧ c ≤ 10 ^ n ∧ c % 2 = 0 ∧ y = JsonNumber.make neg c j :=
    fun y hy he => ⟨c, j, hc0, by omega, he, hy⟩
  have be : ∀ y, y = JsonNumber.make neg (c + 1) j → ¬ c % 2 = 0 →
      ∃ c j, 0 < c ∧ c ≤ 10 ^ n ∧ c % 2 = 0 ∧ y = JsonNumber.make neg c j :=
    fun y hy he => ⟨c + 1, j, by omega, c2, by omega, hy⟩
  have rd := fun {y : JsonNumber} => toFloat_eq_iff hx hv (n := y)
  generalize JsonNumber.make neg c j = a at *
  generalize JsonNumber.make neg (c + 1) j = b at *
  have pj := ten_zpow_pos j
  have e1 : ((c + 1 : Nat) : Rat) = c + 1 := by rw [Rat.natCast_add]; rfl
  rw [e1] at bm
  -- with `A = g · 10^j` everything is linear
  obtain ⟨A, hA⟩ : ∃ A, A = g * (10 : Rat) ^ j := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    have := mul_le_mul_iff (a := 0) (b := g) pj
    rw [Rat.zero_mul, ← hA] at this; exact this.2 g0
  have A1 : A < 10 ^ j := by
    have := Rat.mul_lt_mul_right (a := g) (b := 1) pj
    rw [Rat.one_mul, ← hA] at this; exact this.2 g1
  have Alt : g < 1 / 2 ↔ 2 * A < 10 ^ j := by
    have := Rat.mul_lt_mul_right (a := g) (b := 1 / 2) pj
    rw [← hA] at this; rw [← this]; constructor <;> grind
  have Aeq : g = 1 / 2 → 2 * A = 10 ^ j := by intro h; rw [hA, h]; grind
  have Agt : ¬ g < 1 / 2 → 10 ^ j ≤ 2 * A := fun h => Rat.not_lt.1 (mt Alt.2 h)
  have Aeq' : 2 * A = 10 ^ j → g = 1 / 2 := by
    intro h
    have l1 := mt Alt.1 (by grind)
    have := mul_le_mul_iff (a := g) (b := 1 / 2) pj
    rw [← hA] at this
    have := this.1 (by grind)
    grind
  have va : v = mag a + A := by rw [hval, am, hA]; grind
  have vb : mag b = mag a + 10 ^ j := by rw [am, bm]; grind
  have side : ∀ y', y'.toFloat = x → y'.coeff < 10 ^ n →
      y'.neg = neg ∧ (mag y' ≤ mag a ∧ a.toFloat = x ∨ mag b ≤ mag y' ∧ b.toFloat = x) := by
    intro y' hy hd
    obtain ⟨hn, hr⟩ := rd.1 hy
    refine ⟨hn, ?_⟩
    rcases neighbours (i := y'.exp) (j := j) hd c1 h1 with h | h
    · have h : mag y' ≤ mag a := by rw [am]; exact h
      exact .inl ⟨h, rd.2 ⟨an, hr.between (.inl ⟨h, by grind⟩)⟩⟩
    · have h : mag b ≤ mag y' := by rw [bm]; exact h
      exact .inr ⟨h, rd.2 ⟨bn, hr.between (.inr ⟨by grind, h⟩)⟩⟩
  clear hval am bm hA
  by_cases hcond : g < 1 / 2 ∨ g = 1 / 2 ∧ c % 2 = 0
  · rw [ite_eq_left hcond]
    have hA2 : 2 * A ≤ 10 ^ j := by
      rcases hcond with h | ⟨h, _⟩
      · exact Rat.le_of_lt (Alt.1 h)
      · rw [Aeq h]; exact Rat.le_refl
    by_cases ha : a.toFloat = x
    · rw [ite_eq_left ha]
      refine ⟨ha, ad, fun y' hy hd => ?_⟩
      obtain ⟨hn, ⟨h, _⟩ | ⟨h, _⟩⟩ := side y' hy hd
      · refine ⟨by simp only [Rat.abs]; grind, fun he => .inl (eq_of_mag (hn.trans an.symm) ?_)⟩
        simp only [Rat.abs] at he; grind
      · refine ⟨by simp only [Rat.abs]; grind, fun he => .inr (ae a rfl ?_)⟩
        have : 2 * A = 10 ^ j := by simp only [Rat.abs] at he; grind
        rcases hcond with h' | ⟨_, h'⟩
        · have := Alt.1 h'; grind
        · exact h'
    · rw [ite_eq_right ha]
      by_cases hb : b.toFloat = x
      · rw [ite_eq_left hb]
        refine ⟨hb, bd, fun y' hy hd => ?_⟩
        obtain ⟨hn, ⟨_, h⟩ | ⟨h, _⟩⟩ := side y' hy hd
        · exact absurd h ha
        · refine ⟨by simp only [Rat.abs]; grind, fun he => .inl (eq_of_mag (hn.trans bn.symm) ?_)⟩
          simp only [Rat.abs] at he; grind
      · rw [ite_eq_right hb]
        intro y' hy hd
        obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := side y' hy hd
        · exact ha h
        · exact hb h
  · rw [ite_eq_right hcond]
    have hA2 : 10 ^ j ≤ 2 * A := Agt fun h => hcond (.inl h)
    by_cases hb : b.toFloat = x
    · rw [ite_eq_left hb]
      refine ⟨hb, bd, fun y' hy hd => ?_⟩
      obtain ⟨hn, ⟨h, _⟩ | ⟨h, _⟩⟩ := side y' hy hd
      · refine ⟨by simp only [Rat.abs]; grind, fun he => .inr (be b rfl fun h' => hcond (.inr ⟨Aeq' ?_, h'⟩))⟩
        simp only [Rat.abs] at he; grind
      · refine ⟨by simp only [Rat.abs]; grind, fun he => .inl (eq_of_mag (hn.trans bn.symm) ?_)⟩
        simp only [Rat.abs] at he; grind
    · rw [ite_eq_right hb]
      by_cases ha : a.toFloat = x
      · rw [ite_eq_left ha]
        refine ⟨ha, ad, fun y' hy hd => ?_⟩
        obtain ⟨hn, ⟨h, _⟩ | ⟨_, h⟩⟩ := side y' hy hd
        · refine ⟨by simp only [Rat.abs]; grind, fun he => .inl (eq_of_mag (hn.trans an.symm) ?_)⟩
          simp only [Rat.abs] at he; grind
        · exact absurd h hb
      · rw [ite_eq_right ha]
        intro y' hy hd
        obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := side y' hy hd
        · exact ha h
        · exact hb h

/-! ## The search -/

theorem leastFound_spec {α : Type} {t : Nat → Option α} (lo hi : Nat) (found : Option α)
    (mono : ∀ i j, lo ≤ i → i ≤ j → j < hi → t j = none → t i = none) :
    (∃ n, lo ≤ n ∧ n < hi ∧ leastFound t lo hi found = t n ∧ (t n).isSome ∧ ∀ i, lo ≤ i → i < n → t i = none) ∨
      leastFound t lo hi found = found ∧ ∀ i, lo ≤ i → i < hi → t i = none := by
  fun_induction leastFound t lo hi found with
  | case1 lo hi found h n y hy ih =>
    rcases ih fun i j h1 h2 h3 => mono i j h1 h2 (by omega) with ⟨k, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
    · exact .inl ⟨k, h1, by omega, h3, h4, h5⟩
    · exact .inl ⟨n, by omega, by omega, by rw [h1, hy], by rw [hy]; rfl, h2⟩
  | case2 lo hi found h n hn ih =>
    have low : ∀ i, lo ≤ i → i ≤ n → t i = none := fun i h1 h2 => mono i n h1 h2 (by omega) hn
    rcases ih fun i j h1 h2 h3 => mono i j (by omega) h2 h3 with ⟨k, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
    · refine .inl ⟨k, by omega, h2, h3, h4, fun i h6 h7 => ?_⟩
      by_cases h8 : i ≤ n
      · exact low i h6 h8
      · exact h5 i (by omega) h7
    · refine .inr ⟨h1, fun i h6 h7 => ?_⟩
      by_cases h8 : i ≤ n
      · exact low i h6 h8
      · exact h2 i (by omega) h7
  | case3 lo hi found h => exact .inr ⟨rfl, fun i h1 h2 => by omega⟩

/-- 17 digits are enough. -/
theorem ofDigits?_17 {x : Float} {neg : Bool} {m : Nat} {e : Int} (hm : Canonical m e)
    (hx : floatValue x = some (JsonNumber.sign neg * (m * 2 ^ e))) {l : Leading} (hl : Leads l (m * 2 ^ e)) :
    ofDigits? x neg l 17 ≠ none := by
  intro hn
  have hs := ofDigits?_spec hx hm.pos hl (n := 17) (by decide) (by decide)
  rw [hn] at hs
  obtain ⟨g, c1, c2, hval, g0, g1, _⟩ := between hl (n := 17) (by decide) (by decide)
  generalize l.digits / 10 ^ (18 - 17) = c at *
  generalize l.exp + ((18 - 17 : Nat) : Int) = j at *
  have hc0 : 0 < c := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) c1
  have pj := ten_zpow_pos j
  have p2 := two_zpow_pos e
  have hlow : (10 : Rat) ^ 16 * 10 ^ j ≤ c * 10 ^ j := by
    rw [mul_le_mul_iff pj, ← natCast_ten_pow]; exact natCast_le.2 c1
  -- a neighbour at a distance of at most half a unit
  have close : ∀ {c' : Nat}, 0 < c' → c' ≤ 10 ^ 17 → 2 * (c' * (10 : Rat) ^ j - m * 2 ^ e).abs ≤ 10 ^ j →
      c * (10 : Rat) ^ j ≤ m * 2 ^ e → False := by
    intro c' h1 h2 h3 h4
    obtain ⟨hn, hm'⟩ := make_spec (neg := neg) (j := j) h1
    refine hs _ ((toFloat_eq_iff hx hm.pos).2 ⟨hn, ?_⟩) (make_digits (neg := neg) (j := j) h1 h2 (by decide))
    obtain ⟨y, hy⟩ : ∃ y : Rat, c' * (10 : Rat) ^ j = y * 2 ^ e := ⟨c' * 10 ^ j / 2 ^ e, by grind⟩
    rw [hm', hy]
    refine roundsTo_close hm ?_
    rw [hy, show y * 2 ^ e - m * 2 ^ e = (y - m) * 2 ^ e by grind, abs_mul_pos p2] at h3
    rw [← mul_le_mul_iff p2]
    have e16 : (10 : Rat) ^ 16 = 10000000000000000 := by decide +kernel
    rw [e16] at hlow ⊢
    generalize (y - m).abs = d at *
    grind
  have e1 : ((c + 1 : Nat) : Rat) = c + 1 := by rw [Rat.natCast_add]; rfl
  obtain ⟨A, hA⟩ : ∃ A, A = g * (10 : Rat) ^ j := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    have := mul_le_mul_iff (a := 0) (b := g) pj
    rw [Rat.zero_mul, ← hA] at this; exact this.2 g0
  have A1 : A < 10 ^ j := by
    have := Rat.mul_lt_mul_right (a := g) (b := 1) pj
    rw [Rat.one_mul, ← hA] at this; exact this.2 g1
  have va : (m : Rat) * 2 ^ e = c * 10 ^ j + A := by rw [hval, hA]; grind
  by_cases h : 2 * A ≤ 10 ^ j
  · refine close hc0 (by omega) ?_ (by grind)
    simp only [Rat.abs]; grind
  · refine close (Nat.succ_pos c) c2 ?_ (by grind)
    rw [e1]; simp only [Rat.abs]; grind

/-! ## The other floats -/

theorem unpackFloat_special {x : Float} {u : UnpackedFloat} (h : unpackFloat x = u) (hu : ∀ s m e h, u ≠ .finite s m e h) :
    x = .ofModel (Float.Model.pack u) := by
  have h : x.toModel.unpack = u := unpackFloat_eq x ▸ h
  have := unpack_special (f := x.toModel) (by rw [h]; exact hu)
  rw [h] at this
  rw [← this]

theorem unpackFloat_zero {x : Float} {s : Sign} (h : unpackFloat x = .zero s) : x = 0.0 ∨ x = -0.0 := by
  rw [unpackFloat_special h (by simp)]
  cases s
  · exact .inr (toBits_inj.1 (by decide +kernel))
  · exact .inl (toBits_inj.1 (by decide +kernel))

theorem unpackFloat_infinity {x : Float} {s : Sign} (h : unpackFloat x = .infinity s) :
    x = if s = .negative then -Float.inf else Float.inf := by
  rw [unpackFloat_special h (by simp)]
  cases s <;> exact toBits_inj.1 (by decide +kernel)

theorem unpackFloat_nan {x : Float} (h : unpackFloat x = .notANumber) : x = Float.nan :=
  unpackFloat_special h (by simp)

end JsonLib.Internal

namespace JsonLib.JsonNumber

open JsonSpec Internal Float.Model Float.Model.UnpackedFloat

variable {x : Float} {y : JsonNumber}

/-- The search finds the least number of digits. -/
theorem ofFloat?_best {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hx : unpackFloat x = .finite s m e h) :
    ∃ y n, ofFloat? x = some y ∧ n < 17 ∧ Best x (decide (s = .negative)) (m * 2 ^ e) (n + 1) y ∧
      ∀ y' : JsonNumber, y'.toFloat = x → ¬ y'.coeff < 10 ^ n := by
  have hv := value_finite hx
  have hc := (unpack_finite (unpackFloat_eq x ▸ hx)).2
  have hl := leading_spec hc
  unfold ofFloat?
  rw [hx]
  simp only
  generalize decide (s = .negative) = neg at *
  have spec := fun {n : Nat} h1 h2 => ofDigits?_spec hv hc.pos hl (n := n) h1 h2
  have mono : ∀ i j, 1 ≤ i → i ≤ j → j < 18 →
      ofDigits? x neg (leading m e) j = none → ofDigits? x neg (leading m e) i = none := by
    intro i j h1 h2 h3 hj
    have hj' := spec (n := j) (by omega) h3
    have hi' := spec (n := i) h1 (by omega)
    rw [hj] at hj'
    cases hi : ofDigits? x neg (leading m e) i with
    | none => rfl
    | some y =>
      rw [hi] at hi'
      exact absurd (Nat.lt_of_lt_of_le hi'.digits (Nat.pow_le_pow_right (by decide) h2)) (hj' y hi'.reads)
  rcases leastFound_spec 1 18 none mono with ⟨n, h1, h2, h3, h4, h5⟩ | ⟨_, h2⟩
  · rw [h3]
    have hn := spec (n := n) h1 h2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h4
    rw [hy] at hn ⊢
    refine ⟨y, n - 1, rfl, by omega, by rw [show n - 1 + 1 = n by omega]; exact hn, fun y' hy' hd => ?_⟩
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : y'.coeff = 0 := by simpa using hd
      have := ((toFloat_eq_iff hv hc.pos).1 hy').2.pos hc.pos
      unfold mag at this
      rw [h0] at this
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [e0, Rat.zero_mul] at this
      exact absurd this (by decide)
    · have := spec (n := n - 1) (by omega) (by omega)
      rw [h5 (n - 1) (by omega) (by omega)] at this
      exact this y' hy' hd
  · exact absurd (h2 17 (by decide) (by decide)) (ofDigits?_17 hc hv hl)

/-- There is a number exactly if the float is one. -/
theorem ofFloat?_eq_none : ofFloat? x = none ↔ floatValue x = none := by
  cases hu : unpackFloat x with
  | finite s m e h =>
    obtain ⟨y, n, h1, _⟩ := ofFloat?_best hu
    rw [h1, value_finite hu]; simp
  | zero s =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold ofFloat? floatValue
    rw [hu, hu']; simp
  | infinity s =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold ofFloat? floatValue
    rw [hu, hu']; simp
  | notANumber =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold ofFloat? floatValue
    rw [hu, hu']; simp

theorem ofFloat?_zeros : ofFloat? 0.0 = some zero ∧ ofFloat? (-0.0) = some zero := by decide +kernel

/-- **No digit is lost**: the number for a float is turned into the same float, except that -0.0 becomes 0.0. -/
theorem ofFloat?_toFloat (h : ofFloat? x = some y) (hx : x ≠ -0.0) : y.toFloat = x := by
  cases hu : unpackFloat x with
  | finite s m e _ =>
    obtain ⟨y', n, h1, _, h2, _⟩ := ofFloat?_best hu
    rw [h] at h1; cases h1; exact h2.reads
  | zero s =>
    rcases unpackFloat_zero hu with rfl | h'
    · rw [ofFloat?_zeros.1] at h; cases h
      exact toBits_inj.1 (by decide +kernel)
    · exact absurd h' hx
  | infinity s => unfold ofFloat? at h; rw [hu] at h; cases h
  | notANumber => unfold ofFloat? at h; rw [hu] at h; cases h

/-- **The shortest**: a number that gives the same float has at least as many digits. -/
theorem ofFloat?_shortest (h : ofFloat? x = some y) {y' : JsonNumber} (h' : y'.toFloat = x) {n : Nat}
    (hn : y'.coeff < 10 ^ n) : y.coeff < 10 ^ n := by
  cases hu : unpackFloat x with
  | finite s m e _ =>
    obtain ⟨y₀, k, h1, _, h2, h3⟩ := ofFloat?_best hu
    rw [h] at h1; cases h1
    have hk : k < n := Nat.lt_of_not_le fun hle =>
      h3 y' h' (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hle))
    exact Nat.lt_of_lt_of_le h2.digits (Nat.pow_le_pow_right (by decide) hk)
  | zero s =>
    unfold ofFloat? at h; rw [hu] at h; cases h
    exact Nat.pow_pos (by decide)
  | infinity s => unfold ofFloat? at h; rw [hu] at h; cases h
  | notANumber => unfold ofFloat? at h; rw [hu] at h; cases h

/-- It has at most 17 digits. -/
theorem ofFloat?_digits (h : ofFloat? x = some y) : y.coeff < 10 ^ 17 := by
  cases hu : unpackFloat x with
  | finite s m e _ =>
    obtain ⟨y₀, k, h1, hk, h2, _⟩ := ofFloat?_best hu
    rw [h] at h1; cases h1
    exact Nat.lt_of_lt_of_le h2.digits (Nat.pow_le_pow_right (by decide) hk)
  | zero s => unfold ofFloat? at h; rw [hu] at h; cases h; decide
  | infinity s => unfold ofFloat? at h; rw [hu] at h; cases h
  | notANumber => unfold ofFloat? at h; rw [hu] at h; cases h

/-- **The nearest of the shortest**: no number that gives the same float and is no longer is nearer to the value of the
float. If another one is as near, then `y` is the one whose last digit is even. -/
theorem ofFloat?_nearest (h : ofFloat? x = some y) {v : Rat} (hv : floatValue x = some v) {y' : JsonNumber}
    (h' : y'.toFloat = x) (hd : ∀ n, y.coeff < 10 ^ n → y'.coeff < 10 ^ n) :
    (y.decimal.toRat - v).abs ≤ (y'.decimal.toRat - v).abs ∧
      ((y'.decimal.toRat - v).abs = (y.decimal.toRat - v).abs → y' = y ∨ y.coeff % 2 = 0) := by
  cases hu : unpackFloat x with
  | finite s m e _ =>
    obtain ⟨y₀, k, h1, hk, h2, h3⟩ := ofFloat?_best hu
    rw [h] at h1; cases h1
    have hw := value_finite hu
    have hc := (unpack_finite (unpackFloat_eq x ▸ hu)).2
    rw [hv] at hw; cases hw
    generalize decide (s = .negative) = neg at *
    have n1 := ((toFloat_eq_iff hv hc.pos).1 h2.reads).1
    have n2 := ((toFloat_eq_iff hv hc.pos).1 h').1
    have r : ∀ z : JsonNumber, z.neg = neg →
        (z.decimal.toRat - sign neg * (m * 2 ^ e)).abs = (mag z - m * 2 ^ e).abs := by
      intro z hz
      rw [show z.decimal.toRat = sign z.neg * mag z from toRat_sign z, hz]
      cases neg <;> simp only [sign, Rat.abs, Bool.false_eq_true, ite_false, ite_true] <;> grind
    rw [r y n1, r y' n2]
    obtain ⟨h4, h5⟩ := h2.nearest y' h' (hd _ h2.digits)
    refine ⟨h4, fun he => ?_⟩
    have htie := he
    have hd' := hd
    rcases h5 he with h6 | ⟨c, j, c0, c1, c2, hy⟩
    · exact .inl h6
    · by_cases hne : y' = y
      · exact .inl hne
      right
      have hk' := h3 y h2.reads
      have hr := y.reduced
      obtain ⟨d, hd⟩ := make_coeff (neg := neg) (j := j) c0
      rw [← hy] at hd
      cases d with
      | zero => rw [Nat.pow_zero, Nat.mul_one] at hd; omega
      | succ d =>
        -- a final zero: `y` would have fewer digits
        have : y.coeff * 1 ≤ y.coeff * 10 ^ d := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
        rw [Nat.pow_succ, ← Nat.mul_assoc] at hd
        rw [Nat.pow_succ] at c1
        have he : y.coeff = 10 ^ k := by omega
        cases k with
        | zero =>
          -- 10 beside 9, or 1 beside another digit
          exfalso
          have hy1 : mag y = 10 ^ y.exp := by unfold mag; rw [he]; show (1 : Rat) * _ = _; rw [Rat.one_mul]
          have hd' : y'.coeff < 10 := by simpa using hd' 1 (by omega)
          have hp' := ((toFloat_eq_iff hv hc.pos).1 h').2
          have hp := ((toFloat_eq_iff hv hc.pos).1 h2.reads).2
          have h0 : 0 < y'.coeff := by
            refine Nat.pos_of_ne_zero fun h0 => ?_
            have := hp'.pos hc.pos
            unfold mag at this; rw [h0] at this
            have e0 : ((0 : Nat) : Rat) = 0 := rfl
            rw [e0, Rat.zero_mul] at this; exact absurd this (by decide)
          by_cases hm : mag y' = mag y
          · exact hne (eq_of_mag (n2.trans n1.symm) hm)
          · rw [hy1] at hp hm
            unfold mag at hp' hm
            refine no_tie hc h0 hd' hm hp' hp ?_
            rw [hy1] at htie
            unfold mag at htie
            simp only [Rat.abs] at htie; grind
        | succ k => rw [Nat.pow_succ] at he; omega
  | zero s =>
    have hy : y = zero ∧ v = 0 := by
      rcases unpackFloat_zero hu with rfl | rfl
      · rw [ofFloat?_zeros.1] at h; cases h
        exact ⟨rfl, (Option.some.inj (hv.symm.trans (by decide +kernel : floatValue 0.0 = some 0)))⟩
      · rw [ofFloat?_zeros.2] at h; cases h
        exact ⟨rfl, (Option.some.inj (hv.symm.trans (by decide +kernel : floatValue (-0.0) = some 0)))⟩
    obtain ⟨rfl, rfl⟩ := hy
    have hz : y'.coeff = 0 := by simpa using hd 0 (by decide)
    rw [coeff_zero hz]
    exact ⟨Rat.le_refl, fun _ => .inl rfl⟩
  | infinity s => unfold ofFloat? at h; rw [hu] at h; cases h
  | notANumber => unfold ofFloat? at h; rw [hu] at h; cases h

end JsonLib.JsonNumber
