/-
# The shortest number for a float

`ofFloat?_toFloat`: the number that `ofFloat?` gives for a float is turned into the same float by `toFloat`.
`ofFloat?_shortest`, `ofFloat?_nearest`: no number with fewer digits is, and none that is no longer is nearer to the
exact value. `ofFloat?_digits`: at most 17 digits are needed.

The numbers that are rounded to a float form an interval around its value (`RoundsTo.between`). So if one of `n` digits
is in it, one of the two neighbours of the value is (`neighbours`); and with 17 digits the nearer one always is
(`roundsTo_close`). This is the search. For the usual floats `shortestWord` decides with words which multiples of a power of ten are in
the interval (`multiple_iff`), and takes the shortest (`shortest_multiple`, `shortest_nearest`). For the other floats
`zmijFloat?` makes the same choice with a table of powers of ten of 128 bits, only where the error of the table cannot change it
(`units_shortest`, `zmijFloat?_shortest`); otherwise the search decides.
-/
module

public import JsonLibVerif.Float
public import JsonLibVerif.Numbers
public import JsonLib.OfFloat

public section

namespace JsonLib.Internal
open JsonLib.Internal.JsonNumber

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
    Internal.JsonNumber.floatOf neg c j = (JsonNumber.make neg c j).toFloat := by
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

open JsonLib.Internal.JsonNumber (Leading leading leadingOf leadingBig ofDigits?)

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

/-- A number less than half a place away from a float is rounded to it; below a power of two, but the least, less than a quarter. -/
theorem roundsTo_inside {m : Nat} {e : Int} (h : Canonical m e) {y : Rat} (y1 : 2 * (y - m) < 1) (y2 : 2 * (m - y) < 1)
    (y3 : m = 2 ^ 52 → e ≠ -1074 → 4 * (m - y) < 1) : RoundsTo (y * 2 ^ e) (m * 2 ^ e) := by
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
  have hx := finite_lt h1 h4
  have hpos : (0 : Rat) < y * 2 ^ e := Rat.mul_pos (by grind) (two_zpow_pos e)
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
  · refine ⟨m, e, ⟨y, rfl, ?_, ?_, hs, h3, ?_, ?_, ?_⟩, rfl⟩ <;> grind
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
        grind
      exact natCast_lt.1 this
    have y3 := y3 hm4 he
    have h2e : (2 : Rat) ^ e = 2 * 2 ^ (e - 1) := by
      have := two_zpow_add_nat (e - 1) 1
      rw [show e - 1 + ((1 : Nat) : Int) = e by omega] at this
      rw [this]; grind
    have hmr : (m : Rat) = 2 ^ 52 := by rw [hm4, natCast_two_pow]
    have e53' : ((2 ^ 53 : Nat) : Rat) = 2 ^ 53 := natCast_two_pow 53
    refine ⟨2 ^ 53, e - 1, ⟨2 * y, by rw [h2e]; grind, ?_, ?_, .inl ?_, by omega, ?_, ?_, ?_⟩, by rw [h2e, hmr, e53']; grind⟩
    all_goals try rw [e53']
    all_goals grind

/-- A number near enough to a float is rounded to it. -/
theorem roundsTo_close {m : Nat} {e : Int} (h : Canonical m e) {y : Rat} (hy : 2 * 10 ^ 16 * (y - m).abs ≤ m) :
    RoundsTo (y * 2 ^ e) (m * 2 ^ e) := by
  have hm := natCast_lt.2 h.2.1
  have e53 : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by decide +kernel
  have e16 : (10 : Rat) ^ 16 = 10000000000000000 := by decide +kernel
  rw [e53] at hm
  rw [e16] at hy
  simp only [Rat.abs] at hy
  refine roundsTo_inside h (by grind) (by grind) fun h52 _ => ?_
  have e52 : (m : Rat) = 4503599627370496 := by rw [h52]; decide +kernel
  grind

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

/-- A number rounded to a float is at most half a place above it. -/
theorem RoundsTo.close_above {m : Nat} {e : Int} (h : Canonical m e) (he : e < 971) {q : Rat} (hq : RoundsTo q (m * 2 ^ e)) :
    2 * (q - m * 2 ^ e) ≤ 2 ^ e := by
  obtain ⟨h0, h1, _, h3, _⟩ := h
  have hn := hq.2.1.2 ((m + 1 : Nat) * 2 ^ e) (by
    by_cases hm : m + 1 < 2 ^ 53
    · exact ⟨(m + 1 : Nat), e, by rw [Rat.intCast_natCast], by omega, h3, by omega⟩
    · refine ⟨(2 ^ 52 : Nat), e + (1 : Nat), ?_, by decide, by omega, by omega⟩
      rw [show m + 1 = 2 ^ 52 * 2 by omega, two_zpow_add_nat, Rat.intCast_natCast, Rat.natCast_mul]
      have e2 : ((2 : Nat) : Rat) = 2 := rfl
      rw [e2]; grind)
  rw [Rat.natCast_add] at hn
  have e1 : ((1 : Nat) : Rat) = 1 := rfl
  have := two_zpow_pos e
  simp only [Rat.abs] at hn
  grind

/-- A number rounded to a power of two is at most a quarter of a place below it: there the floats are twice as close. -/
theorem RoundsTo.close_below_power {e : Int} (h1 : -1074 < e) (h2 : e ≤ 971) {q : Rat}
    (hq : RoundsTo q ((2 ^ 52 : Nat) * 2 ^ e)) : 4 * ((2 ^ 52 : Nat) * 2 ^ e - q) ≤ 2 ^ e := by
  have hn := hq.2.1.2 ((2 ^ 53 - 1 : Nat) * 2 ^ (e - 1)) ⟨(2 ^ 53 - 1 : Nat), e - 1, by rw [Rat.intCast_natCast], by decide,
    by omega, by omega⟩
  have h2e : (2 : Rat) ^ e = 2 * 2 ^ (e - 1) := by
    have := two_zpow_add_nat (e - 1) 1
    rw [show e - 1 + ((1 : Nat) : Int) = e by omega] at this
    rw [this]; grind
  have e1 : ((2 ^ 53 - 1 : Nat) : Rat) = 9007199254740991 := by decide +kernel
  have e2 : ((2 ^ 52 : Nat) : Rat) = 4503599627370496 := by decide +kernel
  have := two_zpow_pos (e - 1)
  rw [e1] at hn
  rw [e2] at hn ⊢
  rw [h2e] at hn ⊢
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

/-! ## The usual floats, with words: the numbers -/

/-- For every exponent of `shortestWord`: the bounds of `j`, and `10^(j-1) < 2^w ≤ 10^j`. -/
theorem decimals_bounds : ∀ i : Fin 89, let w := i.val + 1; let j := w * 78913 / 2 ^ 18 + 1
    j ≤ w ∧ j ≤ 27 ∧ w - j < 63 ∧ 2 ^ w ≤ 10 ^ j ∧ 10 ^ (j - 1) < 2 ^ w := by decide +kernel

theorem packDecimal_spec {c f : UInt64} (hc : c.toNat < 2 ^ 59) (hf : f.toNat < 32) :
    (packDecimal c f >>> 5).toNat = c.toNat ∧ (packDecimal c f &&& 31).toNat = f.toNat := by
  have e : (packDecimal c f).toNat = c.toNat * 2 ^ 5 + f.toNat := by
    unfold packDecimal
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (5 : UInt64).toNat % 64 = 5 from rfl, Nat.mod_eq_of_lt
      (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt (show f.toNat < 2 ^ 5 from hf), Nat.shiftLeft_eq]
  rw [shiftRight_toNat (by decide), UInt64.toNat_and, e]
  exact ⟨by have : (5 : UInt64).toNat = 5 := rfl
            rw [this]; omega,
    (Nat.and_two_pow_sub_one_eq_mod _ 5).trans (by omega)⟩

/-- One step of `stripZeros`. -/
theorem stripStep {n p : UInt64} (hp : p.toNat = 10 ^ n.toNat) (c f : UInt64) :
    ∃ k, c.toNat = (if n ≤ f && c % p = 0 then c / p else c).toNat * 10 ^ k ∧
      f.toNat = (if n ≤ f && c % p = 0 then f - n else f).toNat + k := by
  by_cases h : (n ≤ f && c % p = 0 : Bool) = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := UInt64.le_iff_toNat_le.1 h.1
    have h2 := congrArg UInt64.toNat h.2
    rw [UInt64.toNat_mod, UInt64.toNat_zero] at h2
    refine ⟨n.toNat, ?_, ?_⟩
    · rw [UInt64.toNat_div, ← hp, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]
    · rw [UInt64.toNat_sub_of_le _ _ h.1]; omega
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨0, by simp, rfl⟩

theorem stripZeros_spec {c f : UInt64} (hc : c.toNat < 2 ^ 59) (hf : f.toNat < 32) : ∃ k,
    c.toNat = (stripZeros c f >>> 5).toNat * 10 ^ k ∧ f.toNat = (stripZeros c f &&& 31).toNat + k := by
  unfold stripZeros
  split
  · obtain ⟨h1, h2⟩ := packDecimal_spec hc hf
    exact ⟨0, by rw [h1]; simp, by rw [h2]; rfl⟩
  · simp only
    obtain ⟨k1, a1, b1⟩ := stripStep (n := 8) (p := 100000000) rfl c f
    generalize (if (8 ≤ f && c % 100000000 = 0 : Bool) then c / 100000000 else c) = c1,
      (if (8 ≤ f && c % 100000000 = 0 : Bool) then f - 8 else f) = f1 at *
    obtain ⟨k2, a2, b2⟩ := stripStep (n := 4) (p := 10000) rfl c1 f1
    generalize (if (4 ≤ f1 && c1 % 10000 = 0 : Bool) then c1 / 10000 else c1) = c2,
      (if (4 ≤ f1 && c1 % 10000 = 0 : Bool) then f1 - 4 else f1) = f2 at *
    obtain ⟨k3, a3, b3⟩ := stripStep (n := 2) (p := 100) rfl c2 f2
    generalize (if (2 ≤ f2 && c2 % 100 = 0 : Bool) then c2 / 100 else c2) = c3,
      (if (2 ≤ f2 && c2 % 100 = 0 : Bool) then f2 - 2 else f2) = f3 at *
    obtain ⟨k4, a4, b4⟩ := stripStep (n := 1) (p := 10) rfl c3 f3
    generalize (if (1 ≤ f3 && c3 % 10 = 0 : Bool) then c3 / 10 else c3) = c4,
      (if (1 ≤ f3 && c3 % 10 = 0 : Bool) then f3 - 1 else f3) = f4 at *
    have e : c.toNat = c4.toNat * 10 ^ (k4 + k3 + k2 + k1) := by
      rw [a1, a2, a3, a4]; simp only [Nat.pow_add, Nat.mul_assoc]
    have : c4.toNat * 1 ≤ c4.toNat * 10 ^ (k4 + k3 + k2 + k1) := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
    obtain ⟨h1, h2⟩ := packDecimal_spec (c := c4) (f := f4) (by omega) (by omega)
    exact ⟨k4 + k3 + k2 + k1, by rw [h1]; exact e, by rw [h2]; omega⟩

/-- What `shortestWord` computes, in natural numbers. With `S = 2^(w-j+1)`, the float is `c * S + r` and the interval goes from `below`
under it to `5^j` above it. -/
theorem shortestWord_spec {b : UInt64} (h : shortestWord b ≠ 0) : ∃ w j c r below k : Nat,
    (1 ≤ w ∧ w ≤ 89) ∧ b.toNat / 2 ^ 52 % 2 ^ 11 = 1075 - w ∧ j = w * 78913 / 2 ^ 18 + 1 ∧
    2 * (b.toNat % 2 ^ 52 + 2 ^ 52) * 5 ^ j = c * 2 ^ (w - j + 1) + r ∧ r < 2 ^ (w - j + 1) ∧
    below = (if b.toNat % 2 ^ 52 = 0 then 5 ^ j / 2 else 5 ^ j) ∧
    let C := (shortestWord b >>> 5).toNat
    let F := (shortestWord b &&& 31).toNat
    (r + c % 10 * 2 ^ (w - j + 1) ≤ below ∧ c / 10 = C * 10 ^ k ∧ j - 1 = F + k) ∨
    ((10 - c % 10) * 2 ^ (w - j + 1) ≤ 5 ^ j + r ∧ c / 10 + 1 = C * 10 ^ k ∧ j - 1 = F + k) ∨
    (¬ r + c % 10 * 2 ^ (w - j + 1) ≤ below ∧ ¬ (10 - c % 10) * 2 ^ (w - j + 1) ≤ 5 ^ j + r ∧ F = j ∧
      if 2 * r < 2 ^ (w - j + 1) ∨ 2 * r = 2 ^ (w - j + 1) ∧ c % 2 = 0 then C = c ∧ r ≤ below else C = c + 1) := by
  revert h
  unfold shortestWord
  have hE : ((b >>> 52) &&& 0x7FF).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
    rw [UInt64.toNat_and, shiftRight_toNat (by decide)]; exact Nat.and_two_pow_sub_one_eq_mod _ 11
  have hM : (b &&& 0xFFFFFFFFFFFFF).toNat = b.toNat % 2 ^ 52 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52
  have hm0 : b &&& 0xFFFFFFFFFFFFF = 0 ↔ b.toNat % 2 ^ 52 = 0 := by rw [← hM]; exact UInt64.toNat_inj.symm
  have hw : ((1075 : UInt64) - ((b >>> 52) &&& 0x7FF)).toNat = (2 ^ 64 - b.toNat / 2 ^ 52 % 2 ^ 11 + 1075) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, hE]; rfl
  have hMlt : b.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  simp only [hm0]
  generalize (1075 : UInt64) - ((b >>> 52) &&& 0x7FF) = w at *
  generalize (b &&& 0xFFFFFFFFFFFFF) = m at *
  generalize b.toNat / 2 ^ 52 % 2 ^ 11 = E at *
  generalize b.toNat % 2 ^ 52 = M at *
  split
  · intro h; exact absurd rfl h
  next hw88 =>
  have hw1 : 1 ≤ w.toNat ∧ w.toNat ≤ 89 ∧ E = 1075 - w.toNat := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at hw88
    have e1 : (88 : UInt64).toNat = 88 := rfl
    have e2 : (1 : UInt64).toNat = 1 := rfl
    have := w.toNat_lt
    omega
  obtain ⟨w1, w2, w3⟩ := hw1
  have hb := decimals_bounds ⟨w.toNat - 1, by omega⟩
  simp only [show w.toNat - 1 + 1 = w.toNat by omega] at hb
  have hj : ((w * 78913) >>> 18 + 1).toNat = w.toNat * 78913 / 2 ^ 18 + 1 := by
    rw [UInt64.toNat_add, shiftRight_toNat (by decide), UInt64.toNat_mul]
    have e1 : (78913 : UInt64).toNat = 78913 := rfl
    have e2 : (1 : UInt64).toNat = 1 := rfl
    have e3 : (18 : UInt64).toNat = 18 := rfl
    rw [e1, e2, e3, Nat.mod_eq_of_lt (show w.toNat * 78913 < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [← hj] at hb
  generalize (w * 78913) >>> 18 + 1 = j at *
  obtain ⟨j1, j2, j3, j4, j5⟩ := hb
  have ja : 1 ≤ j.toNat := by omega
  have hp : (powerOfFive j).toNat = 5 ^ j.toNat := by
    have : 5 ^ j.toNat ≤ 5 ^ 27 := Nat.pow_le_pow_right (by decide) j2
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt this (by decide))
  have hp63 : 5 ^ j.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) j2) (by decide)
  have hhalf : (if M = 0 then powerOfFive j >>> 1 else powerOfFive j).toNat =
      if M = 0 then 5 ^ j.toNat / 2 else 5 ^ j.toNat := by
    split
    · rw [shiftRight_toNat (by decide), hp]; rfl
    · exact hp
  have hs : (w - j + 1).toNat = w.toNat - j.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 j1)]
    have e2 : (1 : UInt64).toNat = 1 := rfl
    omega
  have ha : ((m ||| 0x10000000000000) <<< 1).toNat = 2 * (M + 2 ^ 52) := by
    have e : (m ||| 0x10000000000000).toNat = M + 2 ^ 52 := by
      have e := Nat.shiftLeft_add_eq_or_of_lt hMlt 1
      rw [Nat.shiftLeft_eq, Nat.one_mul] at e
      rw [UInt64.toNat_or, hM, Nat.or_comm, Nat.add_comm, e]; rfl
    have : M + 2 ^ 52 < 2 ^ 53 := by omega
    generalize M + 2 ^ 52 = A at *
    rw [UInt64.toNat_shiftLeft, e, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]
    omega
  -- the product is below `2^59 * 2^s`
  have hP : 2 * (M + 2 ^ 52) * 5 ^ j.toNat < 2 ^ 58 * 2 ^ (w - j + 1).toNat := by
    rw [hs]
    have e1 : 2 ^ w.toNat = 2 ^ (w.toNat - j.toNat) * 2 ^ j.toNat := by rw [← Nat.pow_add, Nat.sub_add_cancel j1]
    have e2 : 10 ^ j.toNat = 10 ^ (j.toNat - 1) * 10 := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ja]
    have e3 : 10 ^ j.toNat = 5 ^ j.toNat * 2 ^ j.toNat := by rw [← Nat.mul_pow]
    have h1 : 5 ^ j.toNat * 2 ^ j.toNat < 10 * 2 ^ (w.toNat - j.toNat) * 2 ^ j.toNat := by
      rw [← e3, e2, Nat.mul_assoc, ← e1]; omega
    have h2 : 5 ^ j.toNat < 10 * 2 ^ (w.toNat - j.toNat) := Nat.lt_of_mul_lt_mul_right h1
    rw [Nat.pow_succ 2 (w.toNat - j.toNat)]
    generalize 2 ^ (w.toNat - j.toNat) = X at *
    calc 2 * (M + 2 ^ 52) * 5 ^ j.toNat ≤ 2 * 2 ^ 53 * 5 ^ j.toNat := Nat.mul_le_mul_right _ (by omega)
      _ < _ := by omega
  have hl := hs
  generalize w - j + 1 = s at *
  have s0 : 0 < s.toNat := by omega
  have s1 : s.toNat < 64 := by omega
  have hS := Nat.two_pow_pos s.toNat
  have hprod := product_shift (a := (m ||| 0x10000000000000) <<< 1) (b := powerOfFive j) (s := s.toNat) s0 s1
  have es : s.toNat.toUInt64 = s := by simp
  rw [es] at hprod
  have hlow : ((m ||| 0x10000000000000) <<< 1 * powerOfFive j).toNat % 2 ^ s.toNat =
      2 * (M + 2 ^ 52) * 5 ^ j.toNat % 2 ^ s.toNat := by
    rw [UInt64.toNat_mul, ha, hp, show (2 : Nat) ^ 64 = 2 ^ s.toNat * 2 ^ (64 - s.toNat) by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_mod]
  rw [ha, hp] at hprod
  have hc := (hprod (by
    rw [← UInt64.toNat_inj, shiftRight_toNat s1, mulHigh_eq, ha, hp, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt hS,
      Nat.div_lt_iff_lt_mul (by decide)]
    omega)).1
  clear hprod
  have hone : ((1 : UInt64) <<< s).toNat = 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt s1, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) s1)
  have hr : (((m ||| 0x10000000000000) <<< 1 * powerOfFive j) &&& ((1 <<< s) - 1)).toNat =
      2 * (M + 2 ^ 52) * 5 ^ j.toNat % 2 ^ s.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hone]; exact hS)), hone,
      ← hlow]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have hh : ((1 : UInt64) <<< (s - 1)).toNat * 2 = 2 ^ s.toNat := by
    have : (s - 1).toNat = s.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 s0)
    rw [UInt64.toNat_shiftLeft, this, Nat.mod_eq_of_lt (show s.toNat - 1 < 64 by omega), Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), ← Nat.pow_succ]
    congr 1; omega
  generalize mulHigh ((m ||| 0x10000000000000) <<< 1) (powerOfFive j) <<< (64 - s) +
    ((m ||| 0x10000000000000) <<< 1 * powerOfFive j) >>> s = c at *
  generalize ((m ||| 0x10000000000000) <<< 1 * powerOfFive j) &&& ((1 <<< s) - 1) = r at *
  generalize (1 : UInt64) <<< (s - 1) = half at *
  generalize (if M = 0 then powerOfFive j >>> 1 else powerOfFive j) = below at *
  generalize powerOfFive j = above at *
  have hdm := Nat.div_add_mod (2 * (M + 2 ^ 52) * 5 ^ j.toNat) (2 ^ s.toNat)
  rw [← hc, ← hr, Nat.mul_comm] at hdm
  have hrlt : r.toNat < 2 ^ s.toNat := by rw [hr]; exact Nat.mod_lt _ hS
  have hclt : c.toNat < 2 ^ 58 := by rw [hc, Nat.div_lt_iff_lt_mul hS]; exact hP
  have hd : (c % 10).toNat = c.toNat % 10 := UInt64.toNat_mod c 10
  have hd' : (10 - c % 10).toNat = 10 - c.toNat % 10 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hd]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide)))), hd]; rfl
  have hq : (c / 10).toNat = c.toNat / 10 := UInt64.toNat_div c 10
  have hq' : (c / 10 + 1).toNat = c.toNat / 10 + 1 := by
    rw [UInt64.toNat_add, hq]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl
                                                          omega)
  have hj' : (j - 1).toNat = j.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 ja)
  have hb63 : below.toNat < 2 ^ 63 := by rw [hhalf]; split <;> omega
  have t1 : (r ≤ below && c % 10 ≤ (below - r) >>> s : Bool) = true ↔ r.toNat + c.toNat % 10 * 2 ^ s.toNat ≤ below.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases hle : r ≤ below
    · have h1 := UInt64.le_iff_toNat_le.1 hle
      rw [UInt64.le_iff_toNat_le (a := c % 10), shiftRight_toNat s1, hd, UInt64.toNat_sub_of_le _ _ hle, Nat.le_div_iff_mul_le hS]
      constructor
      · intro h; omega
      · intro h; exact ⟨hle, by omega⟩
    · have h1 := mt UInt64.le_iff_toNat_le.2 hle
      exact ⟨fun h => absurd h.1 hle, fun h => by omega⟩
  have t2 : (10 - c % 10 ≤ (above + r) >>> s) ↔ (10 - c.toNat % 10) * 2 ^ s.toNat ≤ 5 ^ j.toNat + r.toNat := by
    have : 2 ^ s.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [UInt64.le_iff_toNat_le, shiftRight_toNat s1, hd', UInt64.toNat_add, hp, Nat.mod_eq_of_lt (show 5 ^ j.toNat + r.toNat < 2 ^ 64 by omega),
      Nat.le_div_iff_mul_le hS]
  have t3 : (r < half || (r = half && c % 2 = 0) : Bool) = true ↔
      2 * r.toNat < 2 ^ s.toNat ∨ 2 * r.toNat = 2 ^ s.toNat ∧ c.toNat % 2 = 0 := by
    have e : (c % 2 = 0) ↔ c.toNat % 2 = 0 := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj (a := r)]
    omega
  simp only [t1, t2, t3]
  intro h
  refine ⟨w.toNat, j.toNat, c.toNat, r.toNat, below.toNat, ?_⟩
  rw [← hl]
  have common : ∀ {P : Nat → Prop}, (∃ k, P k) → ∃ k, (1 ≤ w.toNat ∧ w.toNat ≤ 89) ∧ E = 1075 - w.toNat ∧
      j.toNat = w.toNat * 78913 / 2 ^ 18 + 1 ∧
      2 * (M + 2 ^ 52) * 5 ^ j.toNat = c.toNat * 2 ^ s.toNat + r.toNat ∧ r.toNat < 2 ^ s.toNat ∧
      below.toNat = (if M = 0 then 5 ^ j.toNat / 2 else 5 ^ j.toNat) ∧ P k :=
    fun ⟨k, hk⟩ => ⟨k, ⟨w1, w2⟩, w3, hj, hdm.symm, hrlt, hhalf, hk⟩
  refine common ?_
  split at h
  · next h1 =>
    obtain ⟨k, k1, k2⟩ := stripZeros_spec (c := c / 10) (f := j - 1) (by omega) (by omega)
    rw [ite_eq_left h1]
    exact ⟨k, .inl ⟨h1, by rw [← hq]; exact k1, by rw [← hj']; exact k2⟩⟩
  next h1 =>
  split at h
  · next h2 =>
    obtain ⟨k, k1, k2⟩ := stripZeros_spec (c := c / 10 + 1) (f := j - 1) (by omega) (by omega)
    rw [ite_eq_right h1, ite_eq_left h2]
    exact ⟨k, .inr (.inl ⟨h2, by rw [← hq']; exact k1, by rw [← hj']; exact k2⟩)⟩
  next h2 =>
  rw [ite_eq_right h1, ite_eq_right h2]
  refine ⟨0, .inr (.inr ⟨h1, h2, ?_⟩)⟩
  split at h
  · next h3 =>
    split at h
    · next h4 =>
      obtain ⟨p1, p2⟩ := packDecimal_spec (c := c) (f := j) (by omega) (by omega)
      simp only [ite_eq_left h3, ite_eq_left h4]
      exact ⟨p2, p1, UInt64.le_iff_toNat_le.1 h4⟩
    · exact absurd rfl h
  · next h3 =>
    have e : (c + 1).toNat = c.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl
                                                        omega)
    obtain ⟨p1, p2⟩ := packDecimal_spec (c := c + 1) (f := j) (by omega) (by omega)
    simp only [ite_eq_right h3]
    exact ⟨p2, by rw [p1, e]⟩

/-! ## The usual floats, with words: the interval -/

/-- Every positive number has a length. -/
theorem exists_digits : ∀ a : Nat, 0 < a → ∃ n, 10 ^ n ≤ a ∧ a < 10 ^ (n + 1)
  | a, h => by
    by_cases ha : a < 10
    · exact ⟨0, h, ha⟩
    · obtain ⟨n, h1, h2⟩ := exists_digits (a / 10) (by omega)
      rw [Nat.pow_succ] at h2
      exact ⟨n + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩

/-- `y` is the nearest of the shortest numbers for the float `x`, with `n + 1` digits. -/
def Shortest (x : Float) (neg : Bool) (v : Rat) (y : JsonNumber) : Prop :=
  ∃ n, n < 17 ∧ Best x neg v (n + 1) y ∧ ∀ y' : JsonNumber, y'.toFloat = x → ¬ y'.coeff < 10 ^ n

/-- The exponents above `j` give multiples of `10 * 10^j`. -/
theorem mag_multiple {j : Int} {y : JsonNumber} (h : j < y.exp) : ∃ k : Nat, mag y = (10 * k : Nat) * 10 ^ j := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, y.exp = j + (d + 1 : Nat) := ⟨(y.exp - j - 1).toNat, by omega⟩
  refine ⟨y.coeff * 10 ^ d, ?_⟩
  unfold mag
  rw [hd, ten_zpow_add, ← natCast_ten_pow, ← Rat.mul_assoc, ← Rat.natCast_mul, Nat.pow_succ, Nat.mul_left_comm 10,
    Nat.mul_comm 10]

section
variable {x : Float} {neg : Bool} {v : Rat} {j : Int} (hx : floatValue x = some (JsonNumber.sign neg * v)) (hv : 0 < v)
  (width : ∀ {q q'}, RoundsTo q v → RoundsTo q' v → q < q' + 10 * 10 ^ j) (low : ∀ {q}, RoundsTo q v → 100 * 10 ^ j < q)
  (high : ∀ {q}, RoundsTo q v → q < 10 ^ 17 * 10 ^ j)
include hx hv width low high

/-- A multiple of `10 * 10^j` in the interval is the only number there that is no longer. -/
theorem shortest_multiple {t : Nat} (ht : RoundsTo ((10 * t : Nat) * 10 ^ j) v) : Shortest x neg v (.make neg t (j + 1)) := by
  have pj := ten_zpow_pos j
  have cast : ∀ k : Nat, ((10 * k : Nat) : Rat) = 10 * k := fun k => by rw [Rat.natCast_mul]; rfl
  have t10 : 10 < t := by
    have := low ht
    rw [Rat.mul_lt_mul_right pj] at this
    have := natCast_lt (a := 100).1 this
    omega
  have t16 : t < 10 ^ 16 := by
    have := high ht
    rw [Rat.mul_lt_mul_right pj, ← natCast_ten_pow, natCast_lt] at this
    omega
  obtain ⟨y1, y2⟩ := make_spec (neg := neg) (c := t) (j := j + 1) (by omega)
  obtain ⟨d, hd⟩ := make_coeff (neg := neg) (c := t) (j := j + 1) (by omega)
  generalize JsonNumber.make neg t (j + 1) = y at *
  have y2 : mag y = (10 * t : Nat) * 10 ^ j := by
    have := ten_zpow_add j 1
    rw [y2, show j + 1 = j + ((1 : Nat) : Int) from rfl, this, cast]; grind
  have hy : y.toFloat = x := (toFloat_eq_iff hx hv).2 ⟨y1, by rw [y2]; exact ht⟩
  have hdp : 0 < 10 ^ d := Nat.pow_pos (by decide)
  have hle : y.coeff ≤ t := by rw [hd]; exact Nat.le_mul_of_pos_right _ hdp
  obtain ⟨n, n1, n2⟩ := exists_digits y.coeff (Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hd; omega)
  have only : ∀ y' : JsonNumber, y'.toFloat = x → y'.coeff < 10 ^ (n + 1) → y' = y := by
    intro y' h' hc
    obtain ⟨z1, z2⟩ := (toFloat_eq_iff hx hv).1 h'
    have w1 := width z2 ht
    have w2 := width ht z2
    by_cases hj : j < y'.exp
    · obtain ⟨k, hk⟩ := mag_multiple hj
      refine eq_of_mag (z1.trans y1.symm) ?_
      rw [hk] at w1 w2 ⊢
      rw [y2]
      have e1 : ∀ a b : Nat, ((10 * a : Nat) : Rat) * 10 ^ j < (10 * b : Nat) * 10 ^ j + 10 * 10 ^ j → a ≤ b := by
        intro a b h
        have : ((10 * a : Nat) : Rat) * 10 ^ j < (10 * b + 10 : Nat) * 10 ^ j := by
          rw [Rat.natCast_add, Rat.add_mul]; exact h
        rw [Rat.mul_lt_mul_right pj, natCast_lt] at this
        omega
      rw [Nat.le_antisymm (e1 _ _ w1) (e1 _ _ w2)]
    · -- with a smaller exponent it would need one digit more
      exfalso
      obtain ⟨i, hi⟩ : ∃ i : Nat, j = y'.exp + i := ⟨(j - y'.exp).toNat, by omega⟩
      have h1 : mag y' ≤ y'.coeff * 10 ^ j := by
        have p := ten_zpow_pos y'.exp
        have : (1 : Rat) ≤ 10 ^ i := by
          rw [← natCast_ten_pow]; exact natCast_le (a := 1).2 (Nat.pow_pos (by decide))
        unfold mag
        refine Rat.mul_le_mul_of_nonneg_left ?_ (natCast_le.2 (Nat.zero_le _))
        rw [hi, ten_zpow_add]
        have := (mul_le_mul_iff p).2 this
        rwa [Rat.one_mul] at this
      have h2 : ((10 * t : Nat) : Rat) * 10 ^ j < (y'.coeff + 10 : Nat) * 10 ^ j := by
        rw [Rat.natCast_add, Rat.add_mul]
        have : ((10 : Nat) : Rat) = 10 := rfl
        rw [this]; grind
      rw [Rat.mul_lt_mul_right pj, natCast_lt] at h2
      rw [Nat.pow_succ] at hc
      have e : y.coeff = 10 ^ n := by omega
      have hr := y.reduced
      cases n with
      | zero => omega
      | succ n => rw [Nat.pow_succ] at e; omega
  refine ⟨n, (Nat.pow_lt_pow_iff_right (a := 10) (by decide)).1 (by omega), ⟨hy, n2, fun y' h' hc => ?_⟩, fun y' h' hc => ?_⟩
  · rw [only y' h' hc]; exact ⟨Rat.le_refl, fun _ => .inl rfl⟩
  · have := only y' h' (Nat.lt_trans hc (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)))
    subst this; omega

omit width in
/-- If no multiple of `10 * 10^j` is in the interval, the nearest multiple of `10^j` is the shortest number. -/
theorem shortest_nearest {c : Nat} (hc : RoundsTo (c * 10 ^ j) v) (none : ∀ k : Nat, ¬ RoundsTo ((10 * k : Nat) * 10 ^ j) v)
    (near : ∀ k : Nat, (c * 10 ^ j - v).abs ≤ (k * 10 ^ j - v).abs ∧
      ((k * 10 ^ j - v).abs = (c * 10 ^ j - v).abs → k = c ∨ c % 2 = 0)) : Shortest x neg v (.make neg c j) := by
  have pj := ten_zpow_pos j
  have c100 : 100 < c := by
    have := low hc
    rw [Rat.mul_lt_mul_right pj] at this
    exact natCast_lt (a := 100).1 this
  have c17 : c < 10 ^ 17 := by
    have := high hc
    rwa [Rat.mul_lt_mul_right pj, ← natCast_ten_pow, natCast_lt] at this
  obtain ⟨n, n1, n2⟩ := exists_digits c (by omega)
  obtain ⟨y1, y2⟩ := make_spec (neg := neg) (c := c) (j := j) (by omega)
  have y3 := make_digits (neg := neg) (c := c) (j := j) (by omega) (Nat.le_of_lt n2) (Nat.succ_pos n)
  have hy : (JsonNumber.make neg c j).toFloat = x := (toFloat_eq_iff hx hv).2 ⟨y1, by rw [y2]; exact hc⟩
  -- `10^n` is not in the interval, so everything there is above it
  have above : ∀ {q}, RoundsTo q v → (10 ^ n : Nat) * 10 ^ j < q := by
    intro q hq
    refine Rat.not_le.1 fun hle => ?_
    obtain ⟨k, hk⟩ : ∃ k, 10 ^ n = 10 * k := by
      cases n with
      | zero => omega
      | succ n => exact ⟨10 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h1 := (mul_le_mul_iff pj).2 (natCast_le.2 n1)
    refine none k ?_
    rw [← hk]
    rcases Rat.le_total (a := (10 ^ n : Nat) * 10 ^ j) (b := v) with h | h
    · exact hq.between (.inl ⟨hle, h⟩)
    · exact hc.between (.inr ⟨h, h1⟩)
  have only : ∀ y' : JsonNumber, y'.toFloat = x → y'.coeff < 10 ^ (n + 1) → y'.neg = neg ∧ mag y' = y'.coeff * 10 ^ j := by
    intro y' h' hd
    obtain ⟨z1, z2⟩ := (toFloat_eq_iff hx hv).1 h'
    refine ⟨z1, ?_⟩
    by_cases hj : j < y'.exp
    · obtain ⟨k, hk⟩ := mag_multiple hj
      rw [hk] at z2; exact absurd z2 (none k)
    by_cases hj' : y'.exp = j
    · unfold mag; rw [hj']
    exfalso
    obtain ⟨i, hi⟩ : ∃ i : Nat, j = y'.exp + (i + 1 : Nat) := ⟨(j - y'.exp - 1).toNat, by omega⟩
    have h1 : 10 * mag y' ≤ y'.coeff * 10 ^ j := by
      have p := ten_zpow_pos y'.exp
      have : (10 : Rat) ≤ 10 ^ (i + 1) := by
        rw [← natCast_ten_pow]
        exact natCast_le (a := 10).2 (Nat.le_self_pow (by omega) 10)
      have := (mul_le_mul_iff p).2 this
      have := Rat.mul_le_mul_of_nonneg_left this (natCast_le.2 (Nat.zero_le y'.coeff))
      unfold mag
      rw [hi, ten_zpow_add]
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      grind
    have h2 := above z2
    have h3 : ((10 ^ (n + 1) : Nat) : Rat) * 10 ^ j < y'.coeff * 10 ^ j := by
      rw [Nat.pow_succ, Rat.natCast_mul]
      have : ((10 : Nat) : Rat) = 10 := rfl
      rw [this]; grind
    rw [Rat.mul_lt_mul_right pj, natCast_lt] at h3
    omega
  refine ⟨n, (Nat.pow_lt_pow_iff_right (a := 10) (by decide)).1 (by omega), ⟨hy, y3, fun y' h' hd => ?_⟩, fun y' h' hd => ?_⟩
  · obtain ⟨z1, z2⟩ := only y' h' hd
    rw [y2, z2]
    refine ⟨(near _).1, fun h => ?_⟩
    rcases (near _).2 h with h | h
    · exact .inl (eq_of_mag (z1.trans y1.symm) (by rw [y2, z2, h]))
    · exact .inr ⟨c, j, by omega, Nat.le_of_lt n2, h, rfl⟩
  · have hlt := Nat.lt_trans hd (Nat.pow_lt_pow_right (a := 10) (by decide) (Nat.lt_succ_self n))
    have h1 := above ((toFloat_eq_iff hx hv).1 h').2
    rw [(only y' h' hlt).2, Rat.mul_lt_mul_right pj, natCast_lt] at h1
    omega

end

/-- The float that `shortestWord` takes apart. -/
theorem unpackFloat_word {x : Float} {w : Nat} (h1 : 1 ≤ w) (h2 : w ≤ 89) (h : x.toBits.toNat / 2 ^ 52 % 2 ^ 11 = 1075 - w) :
    unpackFloat x = .finite (if x.toBits >>> 63 = 0 then .positive else .negative) (x.toBits.toNat % 2 ^ 52 + 2 ^ 52)
      (-(w : Int)) (Nat.add_pos_right _ (by decide)) := by
  have hE : ((x.toBits >>> 52) &&& 0x7FF).toNat = 1075 - w := by
    rw [UInt64.toNat_and, shiftRight_toNat (by decide), ← h]; exact Nat.and_two_pow_sub_one_eq_mod _ 11
  have hM : (x.toBits &&& 0xFFFFFFFFFFFFF).toNat = x.toBits.toNat % 2 ^ 52 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52
  unfold unpackFloat
  simp only
  rw [ite_eq_right (fun h => by rw [h] at hE; have : (0x7FF : UInt64).toNat = 2047 := rfl
                                omega),
    ite_eq_right (fun h => by rw [h] at hE; have : (0 : UInt64).toNat = 0 := rfl
                              omega)]
  exact finite_ext rfl (by rw [hM]) (by rw [hE]; omega)

/-- A multiple of `T` less than half a place from the float `m * 2^e` is rounded to it, in units of `T / S`: the float is `N = 2 * m * p`
of them, and half the distance to the next float is `p`. Below a power of two the distance is half of it. -/
theorem multiple_of_lt {m : Nat} {e : Int} (h : Canonical m e) {S p N : Nat} {T : Rat} (T0 : 0 < T) (S0 : (0 : Rat) < S)
    (hN : 2 * m * p = N) (hG : 2 * (p * T) = S * 2 ^ e) {K : Nat} (c1 : K * S < N + p)
    (c2 : 2 * N < 2 * (K * S) + if m = 2 ^ 52 ∧ -1074 < e then p else 2 * p) : RoundsTo (K * T) (m * 2 ^ e) := by
  have lt : ∀ {a b : Nat}, (a : Rat) * T < b * T ↔ a < b := by intro a b; rw [Rat.mul_lt_mul_right T0, natCast_lt]
  have scale' : ∀ {a b : Rat}, S * a < S * b ↔ a < b := by
    intro a b; rw [Rat.mul_comm S, Rat.mul_comm S]; exact Rat.mul_lt_mul_right S0
  have add : ∀ a b : Nat, ((a + b : Nat) : Rat) * T = a * T + b * T := fun a b => by rw [Rat.natCast_add, Rat.add_mul]
  have two : ∀ a : Nat, ((2 * a : Nat) : Rat) * T = 2 * (a * T) := fun a => by rw [Rat.natCast_mul, Rat.mul_assoc]; rfl
  have four : ∀ a : Nat, ((4 * a : Nat) : Rat) * T = 4 * (a * T) := fun a => by rw [Rat.natCast_mul, Rat.mul_assoc]; rfl
  have G0 := two_zpow_pos e
  have hK : S * (K * T) = (K * S : Nat) * T := by rw [Rat.natCast_mul]; grind
  have hv : S * (m * 2 ^ e) = N * T := by
    rw [← hN, Nat.mul_assoc, two, Rat.natCast_mul]; grind
  have b1 : 2 * (K * S) < 2 * N + 2 * p := by omega
  have b2 : 2 * N < 2 * (K * S) + 2 * p := by split at c2 <;> omega
  have b1 := lt.2 b1
  have b2 := lt.2 b2
  rw [add, two, two, two, ← hK, ← hv, hG] at b1 b2
  obtain ⟨y, hy⟩ : ∃ y : Rat, K * T = y * 2 ^ e := ⟨K * T / 2 ^ e, by grind⟩
  have unscale : ∀ {a b : Rat}, S * (a * 2 ^ e) < S * (b * 2 ^ e) → a < b := fun h =>
    (Rat.mul_lt_mul_right G0).1 (scale'.1 h)
  rw [hy] at b1 b2 ⊢
  have he := h.2.2.2.1
  refine roundsTo_inside h (unscale (by grind)) (unscale (by grind)) fun hm he' => unscale ?_
  have b3 : 4 * N < 4 * (K * S) + 2 * p := by rw [ite_eq_left ⟨hm, by omega⟩] at c2; omega
  have b3 := lt.2 b3
  rw [add, two, four, four, ← hK, ← hv, hG, hy] at b3
  grind

/-- A multiple of `T` rounded to the float is at most half a place from it, in the units of `multiple_of_lt`. -/
theorem le_of_multiple {m : Nat} {e : Int} (h : Canonical m e) (h2 : e < 971) {S p N : Nat} {T : Rat} (T0 : 0 < T)
    (S0 : (0 : Rat) < S) (hN : 2 * m * p = N) (hG : 2 * (p * T) = S * 2 ^ e) {K : Nat} (hr : RoundsTo (K * T) (m * 2 ^ e)) :
    K * S ≤ N + p ∧ 2 * N ≤ 2 * (K * S) + if m = 2 ^ 52 ∧ -1074 < e then p else 2 * p := by
  have le : ∀ {a b : Nat}, (a : Rat) * T ≤ b * T ↔ a ≤ b := by intro a b; rw [mul_le_mul_iff T0, natCast_le]
  have scale : ∀ {a b : Rat}, S * a ≤ S * b ↔ a ≤ b := by
    intro a b; rw [Rat.mul_comm S, Rat.mul_comm S]; exact mul_le_mul_iff S0
  have add : ∀ a b : Nat, ((a + b : Nat) : Rat) * T = a * T + b * T := fun a b => by rw [Rat.natCast_add, Rat.add_mul]
  have two : ∀ a : Nat, ((2 * a : Nat) : Rat) * T = 2 * (a * T) := fun a => by rw [Rat.natCast_mul, Rat.mul_assoc]; rfl
  have four : ∀ a : Nat, ((4 * a : Nat) : Rat) * T = 4 * (a * T) := fun a => by rw [Rat.natCast_mul, Rat.mul_assoc]; rfl
  have hK : S * (K * T) = (K * S : Nat) * T := by rw [Rat.natCast_mul]; grind
  have hv : S * (m * 2 ^ e) = N * T := by
    rw [← hN, Nat.mul_assoc, two, Rat.natCast_mul]; grind
  have a1 := scale.2 (hr.close_above h h2)
  have a2 : 2 * (m * 2 ^ e - K * T) ≤ 2 ^ e := by
    by_cases hl : K * T < m * 2 ^ e
    · exact hr.close_below h hl
    · grind
  have a2 := scale.2 a2
  have b1 : 2 * (K * S) ≤ 2 * N + 2 * p := le.1 (by rw [add, two, two, two]; grind)
  have b2 : 2 * N ≤ 2 * (K * S) + 2 * p := le.1 (by rw [add, two, two, two]; grind)
  refine ⟨by omega, ?_⟩
  split
  · next hm =>
    obtain ⟨hm, h1⟩ := hm
    subst hm
    have a3 := scale.2 (hr.close_below_power h1 (by omega))
    have b3 : 4 * N ≤ 4 * (K * S) + 2 * p := le.1 (by rw [add, two, four, four]; grind)
    omega
  · omega

/-- Which multiples of `T` are rounded to the float `m * 2^e`, decided in units of `T / S`. The float is `2 * m * p` of them, and half
the distance of two floats is `p`. No number at the end of the interval is a multiple of `T`, as `p` is odd and `S` is even. -/
theorem multiple_iff {m : Nat} {e : Int} (h : Canonical m e) (h1 : -1074 < e) (h2 : e < 971) {S p N below : Nat} {T : Rat}
    (T0 : 0 < T) (S0 : (0 : Rat) < S) (hN : 2 * m * p = N) (hG : 2 * (p * T) = S * 2 ^ e) (hS : S % 2 = 0) (hp : p % 2 = 1)
    (hb : below = if m = 2 ^ 52 then p / 2 else p) (K : Nat) :
    RoundsTo (K * T) (m * 2 ^ e) ↔ K * S ≤ N + p ∧ N ≤ K * S + below := by
  have even : K * S % 2 = 0 := by rw [Nat.mul_mod, hS]; simp
  have even' : N % 2 = 0 := by rw [← hN, Nat.mul_assoc]; omega
  constructor
  · intro hr
    obtain ⟨b1, b2⟩ := le_of_multiple h h2 T0 S0 hN hG hr
    refine ⟨b1, ?_⟩
    by_cases hm : m = 2 ^ 52
    · rw [ite_eq_left ⟨hm, h1⟩] at b2; rw [hb, ite_eq_left hm]; omega
    · rw [ite_eq_right fun h => hm h.1] at b2; rw [hb, ite_eq_right hm]; omega
  · rintro ⟨c1, c2⟩
    refine multiple_of_lt h T0 S0 hN hG (by omega) ?_
    by_cases hm : m = 2 ^ 52
    · rw [ite_eq_left ⟨hm, h1⟩]; rw [hb, ite_eq_left hm] at c2; omega
    · rw [ite_eq_right fun h => hm h.1]; rw [hb, ite_eq_right hm] at c2; omega

/-- The multiple of `T` nearest to `v = (c + r / S) * T`. -/
theorem nearest_multiple {c r S : Nat} {T v : Rat} (T0 : 0 < T) (S0 : (0 : Rat) < S) (hr : r < S)
    (hv : S * v = (c * S + r : Nat) * T) : (c * T ≤ v ∧ v < (c + 1 : Nat) * T) ∧
    ∀ C, C = (if 2 * r < S ∨ 2 * r = S ∧ c % 2 = 0 then c else c + 1) → ∀ K : Nat,
      (C * T - v).abs ≤ (K * T - v).abs ∧ ((K * T - v).abs = (C * T - v).abs → K = C ∨ C % 2 = 0) := by
  have le : ∀ {a b : Nat}, (a : Rat) * T ≤ b * T ↔ a ≤ b := by intro a b; rw [mul_le_mul_iff T0, natCast_le]
  have lt : ∀ {a b : Nat}, (a : Rat) * T < b * T ↔ a < b := by intro a b; rw [Rat.mul_lt_mul_right T0, natCast_lt]
  have scale : ∀ {a b : Rat}, S * a ≤ S * b ↔ a ≤ b := by
    intro a b; rw [Rat.mul_comm S, Rat.mul_comm S]; exact mul_le_mul_iff S0
  have scale' : ∀ {a b : Rat}, S * a < S * b ↔ a < b := by
    intro a b; rw [Rat.mul_comm S, Rat.mul_comm S]; exact Rat.mul_lt_mul_right S0
  have add : ∀ a b : Nat, ((a + b : Nat) : Rat) * T = a * T + b * T := fun a b => by rw [Rat.natCast_add, Rat.add_mul]
  have one : ((1 : Nat) : Rat) * T = T := Rat.one_mul T
  have two : ((2 * r : Nat) : Rat) * T = 2 * (r * T) := by rw [Rat.natCast_mul, Rat.mul_assoc]; rfl
  obtain ⟨δ, hδ⟩ : ∃ δ, v = c * T + δ := ⟨v - c * T, by grind⟩
  have sδ : S * δ = r * T := by rw [hδ, add, Rat.natCast_mul] at hv; grind
  have d0 : 0 ≤ δ := scale.1 (by rw [sδ, Rat.mul_zero]; exact Rat.mul_nonneg (natCast_le.2 (Nat.zero_le r)) (Rat.le_of_lt T0))
  have d1 : δ < T := scale'.1 (by rw [sδ]; exact lt.2 hr)
  have half1 : 2 * r ≤ S → 2 * δ ≤ T := fun h => scale.1 (by have := le.2 h; rw [two] at this; grind)
  have half2 : S ≤ 2 * r → T ≤ 2 * δ := fun h => scale.1 (by have := le.2 h; rw [two] at this; grind)
  have half3 : 2 * δ = T → 2 * r = S := fun h => by
    have : ((2 * r : Nat) : Rat) * T = S * T := by rw [two]; grind
    exact Nat.le_antisymm (le.1 (this ▸ Rat.le_refl)) (le.1 (this ▸ Rat.le_refl))
  subst hδ
  clear hv sδ two scale scale'
  refine ⟨⟨by grind, by rw [add, one]; grind⟩, fun C hC K => ?_⟩
  -- the others are farther away
  have far : K = c ∨ K = c + 1 ∨ (K : Rat) * T + T ≤ c * T ∨ c * T + T + T ≤ K * T := by
    by_cases a1 : K + 1 ≤ c
    · have := le.2 a1; rw [add, one] at this; exact .inr (.inr (.inl this))
    by_cases a2 : c + 1 + 1 ≤ K
    · have := le.2 a2; rw [add, add, one] at this; exact .inr (.inr (.inr this))
    omega
  have e1 := add c 1
  rw [one] at e1
  clear le lt add one
  split at hC
  · next hn =>
    subst hC
    have := half1 (by omega)
    rcases far with rfl | rfl | h | h
    · exact ⟨Rat.le_refl, fun _ => .inl rfl⟩
    · rw [e1]
      refine ⟨by simp only [Rat.abs]; grind, fun he => .inr ?_⟩
      have := half3 (by simp only [Rat.abs] at he; grind)
      omega
    · exact ⟨by simp only [Rat.abs]; grind, fun he => by simp only [Rat.abs] at he; grind⟩
    · exact ⟨by simp only [Rat.abs]; grind, fun he => by simp only [Rat.abs] at he; grind⟩
  · next hn =>
    subst hC
    have := half2 (by omega)
    rw [e1]
    rcases far with rfl | rfl | h | h
    · refine ⟨by simp only [Rat.abs]; grind, fun he => .inr ?_⟩
      have := half3 (by simp only [Rat.abs] at he; grind)
      omega
    · rw [e1]; exact ⟨Rat.le_refl, fun _ => .inl rfl⟩
    · exact ⟨by simp only [Rat.abs]; grind, fun he => by simp only [Rat.abs] at he; grind⟩
    · exact ⟨by simp only [Rat.abs]; grind, fun he => by simp only [Rat.abs] at he; grind⟩

/-- What `shortestWord` gives is the shortest number. -/
theorem shortestWord_shortest {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hu : unpackFloat x = .finite s m e h)
    (hq : shortestWord x.toBits ≠ 0) : Shortest x (decide (s = .negative)) (m * 2 ^ e)
      (.make (x.toBits >>> 63 ≠ 0) (shortestWord x.toBits >>> 5).toNat (-((shortestWord x.toBits &&& 31).toNat : Int))) := by
  obtain ⟨w, j, c, r, below, k, ⟨w1, w2⟩, hE, hj, hdm, hr, hbelow, hspec⟩ := shortestWord_spec hq
  have hu' := unpackFloat_word w1 w2 hE
  rw [hu] at hu'
  have hm0 : x.toBits.toNat % 2 ^ 52 = 0 ↔ m = 2 ^ 52 := by cases hu'; omega
  have hs : decide (x.toBits >>> 63 ≠ 0) = decide (s = .negative) := by
    cases hu'; by_cases h : x.toBits >>> 63 = 0 <;> simp [h]
  have hmv : x.toBits.toNat % 2 ^ 52 + 2 ^ 52 = m := by cases hu'; rfl
  have he : e = -(w : Int) := by cases hu'; rfl
  have hx := value_finite hu
  have hc := (unpack_finite (unpackFloat_eq x ▸ hu)).2
  rw [hs]
  simp only [hm0] at hbelow
  rw [hmv] at hdm
  clear hu hu' hs hmv hm0 hE hq
  generalize decide (s = .negative) = neg at *
  generalize (shortestWord x.toBits >>> 5).toNat = C at *
  generalize (shortestWord x.toBits &&& 31).toNat = F at *
  have hv := hc.pos
  have b := decimals_bounds ⟨w - 1, by omega⟩
  simp only [show w - 1 + 1 = w by omega, ← hj] at b
  obtain ⟨b1, _, _, b4, b5⟩ := b
  have hm52 : 2 ^ 52 ≤ m ∧ m < 2 ^ 53 := ⟨hc.2.2.1.resolve_right (by omega), hc.2.1⟩
  -- `T` is a unit of the last place, `G` the distance of two floats
  obtain ⟨G, hG⟩ : ∃ G : Rat, G = 2 ^ e := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Rat, T = 10 ^ (-(j : Int)) := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ two_zpow_pos e
  have T0 : 0 < T := hT ▸ ten_zpow_pos _
  have G1 : G * (2 ^ w : Nat) = 1 := by
    rw [hG, he, natCast_two_pow, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have T1 : T * (10 ^ j : Nat) = 1 := by
    rw [hT, natCast_ten_pow, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have GT : 0 < G * T := Rat.mul_pos G0 T0
  have TG : T ≤ G := by
    have := Rat.mul_le_mul_of_nonneg_left (natCast_le.2 b4) (Rat.le_of_lt GT)
    grind
  have GT10 : G < 10 * T := by
    have h1 : 10 ^ j < 10 * 2 ^ w := by
      rw [show 10 ^ j = 10 ^ (j - 1) * 10 by rw [← Nat.pow_succ]; congr 1; omega]; omega
    have := Rat.mul_lt_mul_of_pos_left (natCast_lt.2 h1) GT
    rw [Rat.natCast_mul] at this
    have e10 : ((10 : Nat) : Rat) = 10 := rfl
    grind
  obtain ⟨S', hS'⟩ : ∃ S', 2 ^ (w - j + 1) = 2 * S' := ⟨2 ^ (w - j), by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hS0 : 0 < 2 ^ (w - j + 1) := Nat.two_pow_pos _
  have hpS : 2 * 5 ^ j * 2 ^ w = 2 ^ (w - j + 1) * 10 ^ j := by
    rw [show 2 ^ w = 2 ^ (w - j) * 2 ^ j by rw [← Nat.pow_add]; congr 1; omega, show 10 = 5 * 2 from rfl, Nat.mul_pow,
      Nat.pow_succ]
    grind
  have hodd : 5 ^ j % 2 = 1 := by rw [Nat.pow_mod]; simp
  generalize 2 ^ (w - j + 1) = S at *
  generalize 5 ^ j = p at *
  have hPS : 2 * (p : Rat) * T = G * S := by
    have := congrArg (Nat.cast (R := Rat)) hpS
    simp only [Rat.natCast_mul] at this
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e2] at this
    grind
  have S0 : (0 : Rat) < S := natCast_lt.2 hS0
  have hSp : S ≤ 2 * p := by
    have h1 := Rat.mul_le_mul_of_nonneg_right TG (Rat.le_of_lt S0)
    rw [← hPS, Rat.mul_comm T] at h1
    have := (mul_le_mul_iff T0).1 h1
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [← e2, ← Rat.natCast_mul] at this
    exact natCast_le.1 this
  clear hpS b4 b5 G1 T1 GT
  have hG2 : 2 * ((p : Rat) * T) = S * 2 ^ e := by rw [← hG]; grind
  have inside := multiple_iff hc (by omega) (by omega) T0 S0 rfl hG2 (by omega) hodd hbelow
  rw [hdm] at inside
  obtain ⟨v, hvv⟩ : ∃ v : Rat, v = m * 2 ^ e := ⟨_, rfl⟩
  have vG : v = m * G := by rw [hvv, hG]
  have vT : S * v = (c * S + r : Nat) * T := by
    rw [← hdm, Nat.mul_assoc, Rat.natCast_mul, Rat.natCast_mul, vG]
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e2]; grind
  obtain ⟨cv, near⟩ := nearest_multiple T0 S0 hr vT
  have up : ∀ {q}, RoundsTo q v → 2 * (q - v) ≤ G := fun h => by
    rw [hvv] at h ⊢; rw [hG]; exact h.close_above hc (by omega)
  have down : ∀ {q}, RoundsTo q v → 2 * (v - q) ≤ G := fun {q} h => by
    by_cases hl : q < v
    · rw [hvv] at h hl ⊢; rw [hG]; exact h.close_below hc hl
    · grind
  have m1 : (4503599627370496 : Rat) ≤ m := natCast_le (a := 4503599627370496).2 hm52.1
  have m2 : (m : Rat) ≤ 9007199254740992 := natCast_le (b := 9007199254740992).2 (Nat.le_of_lt hm52.2)
  have v1 := Rat.mul_le_mul_of_nonneg_right m1 (Rat.le_of_lt G0)
  have v2 := Rat.mul_le_mul_of_nonneg_right m2 (Rat.le_of_lt G0)
  rw [← vG] at v1 v2
  rw [← hvv] at hx hv inside ⊢
  have width : ∀ {q q'}, RoundsTo q v → RoundsTo q' v → q < q' + 10 * 10 ^ (-(j : Int)) := fun h h' => by
    rw [← hT]; have := up h; have := down h'; grind
  have low : ∀ {q}, RoundsTo q v → 100 * 10 ^ (-(j : Int)) < q := fun h => by rw [← hT]; have := down h; grind
  have high : ∀ {q}, RoundsTo q v → q < 10 ^ 17 * 10 ^ (-(j : Int)) := fun h => by
    have e17 : (10 : Rat) ^ 17 = 100000000000000000 := by decide +kernel
    rw [← hT, e17]; have := up h; grind
  have hc10 : c * S = 10 * (c / 10) * S + c % 10 * S := by rw [← Nat.add_mul, Nat.div_add_mod]
  have hc10' : (10 * (c / 10) + 10) * S = 10 * (c / 10) * S + c % 10 * S + (10 - c % 10) * S := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  -- the multiple of ten below and the one above
  have i1 : RoundsTo ((10 * (c / 10) : Nat) * T) v ↔ r + c % 10 * S ≤ below := by rw [inside]; omega
  have hbp : r < S := hr
  have i2 : RoundsTo ((10 * (c / 10 + 1) : Nat) * T) v ↔ (10 - c % 10) * S ≤ p + r := by
    have : S ≤ (10 - c % 10) * S := Nat.le_mul_of_pos_left _ (by omega)
    rw [inside, Nat.mul_add, Nat.mul_one]; omega
  have multiple : ∀ t : Nat, RoundsTo ((10 * t : Nat) * T) v → t = C * 10 ^ k → j - 1 = F + k →
      Shortest x neg v (.make neg C (-(F : Int))) := by
    intro t ht h1 h2
    rw [hT] at ht
    have t0 : 0 < t := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := low ht
      rw [h0, ← hT] at this
      have e0 : ((10 * 0 : Nat) : Rat) = 0 := rfl
      grind
    have C0 : 0 < C := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at h1; omega
    have := shortest_multiple hx hv width low high ht
    obtain ⟨a1, a2⟩ := make_spec (neg := neg) (j := -(j : Int) + 1) t0
    obtain ⟨a3, a4⟩ := make_spec (neg := neg) (j := -(F : Int)) C0
    rwa [eq_of_mag (a3.trans a1.symm) (by
      rw [a2, a4, h1, show -(F : Int) = -(j : Int) + 1 + k by omega, ten_zpow_add, Rat.natCast_mul, natCast_ten_pow,
        Rat.mul_assoc])]
  rcases hspec with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · exact multiple _ (i1.2 h1) h2 h3
  · exact multiple _ (i2.2 h1) h2 h3
  -- no multiple of ten
  have le_T : ∀ {a b : Nat}, a ≤ b → (a : Rat) * T ≤ b * T := fun h => (mul_le_mul_iff T0).2 (natCast_le.2 h)
  have none : ∀ k : Nat, ¬ RoundsTo ((10 * k : Nat) * T) v := by
    intro k hk
    by_cases hle : k ≤ c / 10
    · exact h1 (i1.1 (hk.between (.inl ⟨le_T (by omega), Rat.le_trans (le_T (by omega)) cv.1⟩)))
    · exact h2 (i2.1 (hk.between (.inr ⟨Rat.le_trans (Rat.le_of_lt cv.2) (le_T (by omega)), le_T (by omega)⟩)))
  subst h3
  have hC : RoundsTo (C * T) v ∧ C = if 2 * r < S ∨ 2 * r = S ∧ c % 2 = 0 then c else c + 1 := by
    rw [inside]
    split at h4
    · next hn => obtain ⟨rfl, _⟩ := h4; exact ⟨⟨by omega, by omega⟩, (ite_eq_left hn).symm⟩
    · next hn => subst h4; rw [Nat.add_mul]; exact ⟨⟨by omega, by omega⟩, (ite_eq_right hn).symm⟩
  have near := near C hC.2
  rw [hT] at none hC near
  exact shortest_nearest hx hv low high hC.1 none near

/-! ## The other floats, with a table of powers of ten -/

/-- The shortest number for a float `m * 2^e`, decided in units of `T / S` with `T = 10^k`, where `10^k ≤ 2^e < 10^(k+1)`: the float is
`N = 2 * m * p` of them, half the distance to the next float is `p`, and to the one before `below`. `N = c * S + r`, and `d` is the last
digit of `c`. Either the multiple of ten below `c`, or the one above, is less than half a place away, or neither is at most and the
nearest of `c` and `c + 1` is less than half a place away. -/
theorem units_shortest {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hu : unpackFloat x = .finite s m e h)
    (he : e < 971) (hm : 128 ≤ m) {k : Int} {N S p below : Nat} (S0 : 0 < S) (hp : p % 2 = 0)
    (hN : 2 * m * p = N) (hG : 2 * ((p : Rat) * 10 ^ k) = S * 2 ^ e) (hb : below = if m = 2 ^ 52 ∧ -1074 < e then p / 2 else p)
    (hT1 : (10 : Rat) ^ k ≤ 2 ^ e) (hT2 : (2 : Rat) ^ e < 10 * 10 ^ k) {y : JsonNumber}
    (hy : N % S + N / S % 10 * S < below ∧ y = .make (decide (s = .negative)) (N / S / 10) (k + 1) ∨
      (10 - N / S % 10) * S - N % S < p ∧ y = .make (decide (s = .negative)) (N / S / 10 + 1) (k + 1) ∨
      below < N % S + N / S % 10 * S ∧ p < (10 - N / S % 10) * S - N % S ∧
        (2 * (N % S) < S ∧ N % S < below ∧ y = .make (decide (s = .negative)) (N / S) k ∨
         S < 2 * (N % S) ∧ S - N % S < p ∧ y = .make (decide (s = .negative)) (N / S + 1) k)) :
    Shortest x (decide (s = .negative)) (m * 2 ^ e) y := by
  have hx := value_finite hu
  have hc := (unpack_finite (unpackFloat_eq x ▸ hu)).2
  generalize decide (s = .negative) = neg at *
  obtain ⟨c, hcd⟩ : ∃ c, c = N / S := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = N % S := ⟨_, rfl⟩
  rw [← hcd, ← hrd] at hy
  have hcr : N = c * S + r := by rw [hcd, hrd, Nat.mul_comm]; exact (Nat.div_add_mod N S).symm
  have hr : r < S := hrd ▸ Nat.mod_lt N S0
  clear hcd hrd
  have T0 := ten_zpow_pos k
  have G0 := two_zpow_pos e
  have S0' : (0 : Rat) < S := natCast_lt.2 S0
  have p0 : 0 < p := Nat.pos_of_ne_zero fun h0 => by
    have := Rat.mul_pos S0' G0
    rw [← hG, h0] at this
    exact absurd this (by simp)
  obtain ⟨v, hvv⟩ : ∃ v : Rat, v = m * 2 ^ e := ⟨_, rfl⟩
  rw [← hvv] at hx ⊢
  have hb2 : 2 * below = if m = 2 ^ 52 ∧ -1074 < e then p else 2 * p := by rw [hb]; split <;> omega
  have inside : ∀ K : Nat, K * S < N + p → N < K * S + below → RoundsTo (K * 10 ^ k) v := fun K c1 c2 =>
    hvv ▸ multiple_of_lt hc T0 S0' hN hG c1 (by rw [← hb2]; omega)
  have outside : ∀ K : Nat, RoundsTo (K * 10 ^ k) v → K * S ≤ N + p ∧ N ≤ K * S + below := fun K hk => by
    have := le_of_multiple hc he T0 S0' hN hG (hvv ▸ hk)
    rw [← hb2] at this
    omega
  have vT : S * v = (c * S + r : Nat) * 10 ^ k := by
    rw [← hcr, ← hN, hvv, Rat.natCast_mul, Rat.natCast_mul]
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e2]; grind
  have hv : 0 < v := hvv ▸ hc.pos
  -- the interval
  have up : ∀ {q}, RoundsTo q v → 2 * (q - v) ≤ 2 ^ e := fun h => by
    rw [hvv] at h ⊢; exact h.close_above hc he
  have down : ∀ {q}, RoundsTo q v → 2 * (v - q) ≤ 2 ^ e := fun {q} h => by
    by_cases hl : q < v
    · rw [hvv] at h hl ⊢; exact h.close_below hc hl
    · grind
  have m1 := Rat.mul_le_mul_of_nonneg_right (natCast_le (a := 128).2 hm) (Rat.le_of_lt G0)
  have m2 := Rat.mul_lt_mul_of_pos_right (natCast_lt (b := 9007199254740992).2 hc.2.1) G0
  rw [← hvv] at m1 m2
  have width : ∀ {q q'}, RoundsTo q v → RoundsTo q' v → q < q' + 10 * 10 ^ k := fun h h' => by
    have := up h; have := down h'; grind
  have low : ∀ {q}, RoundsTo q v → 100 * 10 ^ k < q := fun h => by
    have := down h
    have e128 : ((128 : Nat) : Rat) = 128 := rfl
    rw [e128] at m1; grind
  have high : ∀ {q}, RoundsTo q v → q < 10 ^ 17 * 10 ^ k := fun h => by
    have e17 : (10 : Rat) ^ 17 = 100000000000000000 := by decide +kernel
    have e53 : ((9007199254740992 : Nat) : Rat) = 9007199254740992 := rfl
    rw [e17]; rw [e53] at m2; have := up h; grind
  -- the multiples of ten around `c`
  obtain ⟨q, d, hq, hd, hcq⟩ : ∃ q d, q = c / 10 ∧ d = c % 10 ∧ c = 10 * q + d := ⟨_, _, rfl, rfl, by omega⟩
  rw [← hq, ← hd] at hy
  have hd9 : d ≤ 9 := by omega
  have hN' : N = 10 * (q * S) + d * S + r := by rw [hcr, hcq, Nat.add_mul, Nat.mul_assoc]
  have hK1 : (10 * q) * S = 10 * (q * S) := Nat.mul_assoc ..
  have hK2 : (10 * (q + 1)) * S = 10 * (q * S) + 10 * S := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  have hdS : d * S ≤ 9 * S := Nat.mul_le_mul_right S hd9
  have hA : (10 - d) * S + d * S = 10 * S := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hS1 : S ≤ (10 - d) * S := Nat.le_mul_of_pos_left S (by omega)
  have le_T : ∀ {a b : Nat}, a ≤ b → (a : Rat) * 10 ^ k ≤ b * 10 ^ k := fun h => (mul_le_mul_iff T0).2 (natCast_le.2 h)
  rcases hy with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
  · exact shortest_multiple hx hv width low high (inside _ (by rw [hK1]; omega) (by rw [hK1]; omega))
  · exact shortest_multiple hx hv width low high (inside _ (by rw [hK2]; omega) (by rw [hK2]; omega))
  -- no multiple of ten
  obtain ⟨cv, near⟩ := nearest_multiple T0 S0' hr vT
  have none : ∀ K : Nat, ¬ RoundsTo ((10 * K : Nat) * 10 ^ k) v := by
    intro K hk
    by_cases hle : K ≤ q
    · have := outside (10 * q) (hk.between (.inl ⟨le_T (by omega), Rat.le_trans (le_T (by omega)) cv.1⟩))
      rw [hK1] at this; omega
    · have := outside (10 * (q + 1)) (hk.between (.inr ⟨Rat.le_trans (Rat.le_of_lt cv.2) (le_T (by omega)), le_T (by omega)⟩))
      rw [hK2] at this; omega
  rcases h3 with ⟨h4, h5, rfl⟩ | ⟨h4, h5, rfl⟩
  · exact shortest_nearest hx hv low high (inside c (by omega) (by omega)) none (near c (ite_eq_left (.inl h4)).symm)
  · exact shortest_nearest hx hv low high (inside (c + 1) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)) none
      (near (c + 1) (ite_eq_right (by omega)).symm)


/-- The table and the units it is used with, checked for every exponent. -/
theorem zmij_table : ∀ a : Fin 66, ∀ b : Fin 31, let i := a.val * 31 + b.val
    (i < 1075 → let W := 1075 - max i 1; let J := W * 315653 / 2 ^ 20 + 1; let h := 4 + W - J * 1741647 / 2 ^ 19
      J ≤ W ∧ J ≤ 324 ∧ 1 ≤ h ∧ h ≤ 4 ∧ 2 ^ W ≤ 10 ^ J ∧ 10 ^ J < 10 * 2 ^ W ∧
      powerOfTen128 (324 - J) < 2 ^ 128 ∧ powerOfTen128 (324 - J) = 2 * 5 ^ J * 2 ^ (124 + h) / 2 ^ (W - J + 2)) ∧
    (1075 ≤ i → let E := i - 1075; let t := E * 315653 / 2 ^ 20; let h := if t = 0 then 4 - E else 5 + t * 1741647 / 2 ^ 19 - E
      t ≤ E ∧ t ≤ 292 ∧ 1 ≤ h ∧ h ≤ 4 ∧ 10 ^ t ≤ 2 ^ E ∧ 2 ^ E < 10 * 10 ^ t ∧
      powerOfTen128 (324 + t) < 2 ^ 128 ∧ powerOfTen128 (324 + t) = 2 ^ (E - t + 1) * 2 ^ (124 + h) / (4 * 5 ^ t)) := by
  decide +kernel

/-- An equation in natural numbers between powers of two and ten, as one between negative powers. -/
theorem cross_powers {a b u v : Nat} (h : a * 2 ^ u = b * 10 ^ v) :
    (a : Rat) * 10 ^ (-(v : Int)) = b * 2 ^ (-(u : Int)) := by
  have x1 : (10 : Rat) ^ (-(v : Int)) * 10 ^ v = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have x2 : (2 : Rat) ^ (-(u : Int)) * 2 ^ u = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have hc := congrArg (Nat.cast (R := Rat)) h
  simp only [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow] at hc
  generalize (10 : Rat) ^ (-(v : Int)) = x at *
  generalize (10 : Rat) ^ v = X at *
  generalize (2 : Rat) ^ (-(u : Int)) = y at *
  generalize (2 : Rat) ^ u = Y at *
  grind

/-- An inequality between powers of two and ten, for negative powers. -/
theorem ten_zpow_neg_le {u v : Nat} (h : 2 ^ u ≤ 10 ^ v) : (10 : Rat) ^ (-(v : Int)) ≤ 2 ^ (-(u : Int)) := by
  have x1 : (10 : Rat) ^ (-(v : Int)) * 10 ^ v = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have x2 : (2 : Rat) ^ (-(u : Int)) * 2 ^ u = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have hc := natCast_le.2 h
  rw [natCast_two_pow, natCast_ten_pow] at hc
  have p1 := ten_zpow_pos (-(v : Int))
  have p2 := two_zpow_pos (-(u : Int))
  have := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos p1 p2))
  generalize (10 : Rat) ^ (-(v : Int)) = x at *
  generalize (10 : Rat) ^ v = X at *
  generalize (2 : Rat) ^ (-(u : Int)) = y at *
  generalize (2 : Rat) ^ u = Y at *
  grind

/-- An inequality between powers of two and ten, for negative powers. -/
theorem two_zpow_neg_lt {u v : Nat} (h : 10 ^ v < 10 * 2 ^ u) : (2 : Rat) ^ (-(u : Int)) < 10 * 10 ^ (-(v : Int)) := by
  have x1 : (10 : Rat) ^ (-(v : Int)) * 10 ^ v = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have x2 : (2 : Rat) ^ (-(u : Int)) * 2 ^ u = 1 := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
  have hc := natCast_lt.2 h
  rw [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow] at hc
  have p1 := ten_zpow_pos (-(v : Int))
  have p2 := two_zpow_pos (-(u : Int))
  have := Rat.mul_lt_mul_of_pos_left hc (Rat.mul_pos p1 p2)
  generalize (10 : Rat) ^ (-(v : Int)) = x at *
  generalize (10 : Rat) ^ v = X at *
  generalize (2 : Rat) ^ (-(u : Int)) = y at *
  generalize (2 : Rat) ^ u = Y at *
  have e10 : ((10 : Nat) : Rat) = 10 := rfl
  rw [e10] at this
  grind

/-- What `zmijExponents` chooses: the power of ten with `10^k ≤ 2^e < 10^(k+1)`, and a shift `h`; the entry of the table is
`p · 2^(124+h) / S` with `2 · p · 10^k = S · 2^e`. -/
theorem zmijExponents_spec {be : UInt64} (hbe : be.toNat < 2046) :
    ∃ p S : Nat, 0 < S ∧ p % 2 = 0 ∧ 1 ≤ (zmijExponents be).2.toNat ∧ (zmijExponents be).2.toNat ≤ 4 ∧
      (zmijExponents be).1.toNat < 617 ∧ powerOfTen128 (zmijExponents be).1.toNat < 2 ^ 128 ∧
      powerOfTen128 (zmijExponents be).1.toNat = p * 2 ^ (124 + (zmijExponents be).2.toNat) / S ∧
      2 * ((p : Rat) * 10 ^ (((zmijExponents be).1.toNat : Int) - 324)) =
        S * 2 ^ (if be.toNat = 0 then -1074 else (be.toNat : Int) - 1075) ∧
      (10 : Rat) ^ (((zmijExponents be).1.toNat : Int) - 324) ≤ 2 ^ (if be.toNat = 0 then -1074 else (be.toNat : Int) - 1075) ∧
      (2 : Rat) ^ (if be.toNat = 0 then -1074 else (be.toNat : Int) - 1075) <
        10 * 10 ^ (((zmijExponents be).1.toNat : Int) - 324) := by
  have ht := zmij_table ⟨be.toNat / 31, by omega⟩ ⟨be.toNat % 31, Nat.mod_lt _ (by decide)⟩
  simp only [show be.toNat / 31 * 31 + be.toNat % 31 = be.toNat by omega] at ht
  unfold zmijExponents
  split
  · next hlo =>
    dsimp only
    have hlo' : be.toNat < 1075 := UInt64.lt_iff_toNat_lt.1 hlo
    obtain ⟨j1, j2, h1, h2, t1, t2, p1, p2⟩ := ht.1 hlo'
    generalize hW : 1075 - max be.toNat 1 = W at *
    generalize hJ : W * 315653 / 2 ^ 20 + 1 = J at *
    have ew : ((1075 : UInt64) - if be = 0 then 1 else be).toNat = W := by
      split
      · next h0 => subst h0; rw [← hW]; rfl
      · next h0 =>
        have : be.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.1 (by rw [h]; rfl))
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega))]
        simp only [UInt64.reduceToNat]; omega
    generalize ((1075 : UInt64) - if be = 0 then 1 else be) = w at *
    have ej : ((w * (315653 : UInt64)) >>> (20 : UInt64) + 1).toNat = J := by
      simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reduceMod,
        Nat.shiftRight_eq_div_pow, ew]
      rw [Nat.mod_eq_of_lt (show W * 315653 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    generalize ((w * (315653 : UInt64)) >>> (20 : UInt64) + 1) = j at *
    have eK : ((324 : UInt64) - j).toNat = 324 - J := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega)), ej]; rfl
    have eh : ((4 : UInt64) + w - ((j * (1741647 : UInt64)) >>> (19 : UInt64))).toNat = 4 + W - J * 1741647 / 2 ^ 19 := by
      have e1 : ((j * (1741647 : UInt64)) >>> (19 : UInt64)).toNat = J * 1741647 / 2 ^ 19 := by
        simp only [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, ej]
        rw [Nat.mod_eq_of_lt (show J * 1741647 < 2 ^ 64 by omega)]
      have e2 : ((4 : UInt64) + w).toNat = 4 + W := by rw [UInt64.toNat_add, ew]; simp only [UInt64.reduceToNat]; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e1, e2]; omega)), e1, e2]
    rw [eK, eh]
    have hk : ((324 - J : Nat) : Int) - 324 = -(J : Int) := by omega
    have he : (if be.toNat = 0 then -1074 else (be.toNat : Int) - 1075) = -(W : Int) := by split <;> omega
    rw [hk, he]
    refine ⟨2 * 5 ^ J, 2 ^ (W - J + 2), Nat.two_pow_pos _, by omega, h1, h2, by omega, p1, p2, ?_,
      ten_zpow_neg_le t1, two_zpow_neg_lt t2⟩
    have := cross_powers (a := 2 * (2 * 5 ^ J)) (b := 2 ^ (W - J + 2)) (u := W) (v := J) (by
      have e4 : 2 ^ (W - J + 2) * 2 ^ J = 4 * 2 ^ W := by
        rw [← Nat.pow_add, show W - J + 2 + J = W + 2 by omega, Nat.pow_add]; omega
      rw [show 10 ^ J = 2 ^ J * 5 ^ J by rw [← Nat.mul_pow], ← Nat.mul_assoc (2 ^ (W - J + 2)), e4, Nat.mul_right_comm 4, ← Nat.mul_assoc])
    rw [Rat.natCast_mul] at this
    rw [← this, Rat.mul_assoc]; rfl
  · next hlo =>
    dsimp only
    have hhi : 1075 ≤ be.toNat := Nat.not_lt.1 fun h => hlo (UInt64.lt_iff_toNat_lt.2 h)
    obtain ⟨j1, j2, h1, h2, t1, t2, p1, p2⟩ := ht.2 hhi
    clear ht
    generalize hE : be.toNat - 1075 = E at *
    obtain ⟨T, hT⟩ : ∃ T, E * 315653 / 2 ^ 20 = T := ⟨_, rfl⟩
    rw [hT] at j1 j2 h1 h2 t1 t2 p1 p2
    have ee : (be - 1075).toNat = E := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega))]
      simp only [UInt64.reduceToNat]; omega
    generalize hee : be - 1075 = e at ee ⊢
    have et : ((e * (315653 : UInt64)) >>> (20 : UInt64)).toNat = T := by
      simp only [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, ee]
      rw [Nat.mod_eq_of_lt (show E * 315653 < 2 ^ 64 by omega)]; omega
    generalize htt : ((e * (315653 : UInt64)) >>> (20 : UInt64)) = t at et ⊢
    have eK : ((324 : UInt64) + t).toNat = 324 + T := by
      rw [UInt64.toNat_add, et]; simp only [UInt64.reduceToNat]; omega
    have eh : (if t = 0 then 4 - e else (5 : UInt64) + ((t * (1741647 : UInt64)) >>> (19 : UInt64)) - e).toNat =
        if T = 0 then 4 - E else 5 + T * 1741647 / 2 ^ 19 - E := by
      have e0 : t = 0 ↔ T = 0 := by rw [← et]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 (by rw [h]; rfl)⟩
      by_cases h0 : T = 0
      · rw [ite_eq_left (e0.2 h0), ite_eq_left h0]
        rw [ite_eq_left h0] at h1
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega)), ee]; rfl
      · rw [ite_eq_right (fun h => h0 (e0.1 h)), ite_eq_right h0]
        rw [ite_eq_right h0] at h1
        have e1 : ((t * (1741647 : UInt64)) >>> (19 : UInt64)).toNat = T * 1741647 / 2 ^ 19 := by
          simp only [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, et]
          rw [Nat.mod_eq_of_lt (show T * 1741647 < 2 ^ 64 by omega)]
        have e2 : ((5 : UInt64) + ((t * (1741647 : UInt64)) >>> (19 : UInt64))).toNat = 5 + T * 1741647 / 2 ^ 19 := by
          rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e2, ee]; omega)), e2, ee]
    rw [eK, eh]
    have hk : ((324 + T : Nat) : Int) - 324 = (T : Int) := by omega
    have he : (if be.toNat = 0 then -1074 else (be.toNat : Int) - 1075) = (E : Int) := by split <;> omega
    rw [hk, he, Rat.zpow_natCast, Rat.zpow_natCast]
    refine ⟨2 ^ (E - T + 1), 4 * 5 ^ T, by have := Nat.pow_pos (n := T) (show 0 < 5 by decide); omega,
      by rw [Nat.pow_succ]; omega, h1, h2, by omega, p1, p2, ?_, ?_, ?_⟩
    · have h3 : 2 * 2 ^ (E - T + 1) * 10 ^ T = 4 * 5 ^ T * 2 ^ E := by
        rw [show 10 ^ T = 2 ^ T * 5 ^ T by rw [← Nat.mul_pow], show 2 * 2 ^ (E - T + 1) = 2 ^ (E - T + 2) by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega, ← Nat.mul_assoc, ← Nat.pow_add,
          show E - T + 2 + T = E + 2 by omega, Nat.pow_add, Nat.mul_comm (2 ^ E), Nat.mul_right_comm]
      have := congrArg (Nat.cast (R := Rat)) h3
      simp only [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow] at this
      simp only [Rat.natCast_mul, natCast_two_pow]
      have e2 : ((2 : Nat) : Rat) = 2 := rfl
      have e4 : ((4 : Nat) : Rat) = 4 := rfl
      have e5 : ∀ n, ((5 ^ n : Nat) : Rat) = 5 ^ n := fun n => by simp
      rw [e2, e4, e5] at this; rw [e4, e5]
      grind
    · have := natCast_le.2 t1; rwa [natCast_two_pow, natCast_ten_pow] at this
    · have := natCast_lt.2 t2; rwa [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow] at this

/-- How `zmijChoose` decides. -/
theorem zmij_decide {N S p below HM Hh Bh : Nat} (S0 : 0 < S)
    (x1 : HM * S ≤ N * 2 ^ 59) (x2 : N * 2 ^ 59 < (HM + 2) * S)
    (h1 : Hh * S ≤ p * 2 ^ 59) (h2 : p * 2 ^ 59 < (Hh + 1) * S)
    (b1 : Bh * S ≤ below * 2 ^ 59) (b2 : below * 2 ^ 59 < (Bh + 1) * S) (hr : HM % 2 ^ 59 + 2 ≤ 2 ^ 59) :
    N / S = HM / 2 ^ 59 ∧
    (HM / 2 ^ 59 % 10 * 2 ^ 59 + HM % 2 ^ 59 + 2 ≤ Bh → N % S + HM / 2 ^ 59 % 10 * S < below) ∧
    ((10 - HM / 2 ^ 59 % 10) * 2 ^ 59 - HM % 2 ^ 59 < Hh → (10 - HM / 2 ^ 59 % 10) * S - N % S < p) ∧
    (Bh + 1 < HM / 2 ^ 59 % 10 * 2 ^ 59 + HM % 2 ^ 59 → below < N % S + HM / 2 ^ 59 % 10 * S) ∧
    (Hh + 3 < (10 - HM / 2 ^ 59 % 10) * 2 ^ 59 - HM % 2 ^ 59 → p < (10 - HM / 2 ^ 59 % 10) * S - N % S) ∧
    (HM % 2 ^ 59 + 2 ≤ 2 ^ 58 → 2 * (N % S) < S) ∧
    (2 ^ 58 < HM % 2 ^ 59 → S < 2 * (N % S)) ∧
    (HM % 2 ^ 59 + 2 ≤ Bh → N % S < below) ∧
    (2 ^ 59 - HM % 2 ^ 59 < Hh → S - N % S < p) := by
  obtain ⟨c, f, hc, hf, hHM⟩ : ∃ c f, c = HM / 2 ^ 59 ∧ f = HM % 2 ^ 59 ∧ HM = c * 2 ^ 59 + f :=
    ⟨_, _, rfl, rfl, by rw [Nat.mul_comm]; exact (Nat.div_add_mod HM _).symm⟩
  rw [← hc, ← hf]
  rw [← hf] at hr
  have h58 : (2 : Nat) ^ 59 = 2 * 2 ^ 58 := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h58] at x1 x2 h1 h2 b1 b2 hr hHM ⊢
  generalize (2 : Nat) ^ 58 = U2 at *
  generalize hU : 2 * U2 = U at *
  have U0 : 0 < U := by omega
  clear hc hf
  -- the integer part
  have e1 : (c * S) * U ≤ N * U := calc
    (c * S) * U = (c * U) * S := Nat.mul_right_comm ..
    _ ≤ HM * S := Nat.mul_le_mul_right S (by omega)
    _ ≤ N * U := x1
  have e2 : N * U < ((c + 1) * S) * U := calc
    N * U < (HM + 2) * S := x2
    _ ≤ ((c + 1) * U) * S := Nat.mul_le_mul_right S (by rw [Nat.succ_mul]; omega)
    _ = ((c + 1) * S) * U := Nat.mul_right_comm ..
  have cS := Nat.le_of_mul_le_mul_right e1 U0
  have cS' := Nat.lt_of_mul_lt_mul_right e2
  have hdiv : N / S = c := Nat.div_eq_of_lt_le cS cS'
  refine ⟨hdiv, ?_⟩
  have hNr : N = c * S + N % S := by rw [← hdiv, Nat.mul_comm]; exact (Nat.div_add_mod N S).symm
  generalize N % S = r at *
  have hrS : r < S := by rw [Nat.succ_mul] at cS'; omega
  have q1 : N * U = (c * S) * U + r * U := by rw [hNr, Nat.add_mul]
  have q2 : HM * S = (c * S) * U + f * S := by rw [hHM, Nat.add_mul, Nat.mul_right_comm c U S]
  have q3 : (HM + 2) * S = HM * S + 2 * S := Nat.add_mul ..
  have r1 : f * S ≤ r * U := by omega
  have r2 : r * U < f * S + 2 * S := by omega
  clear q1 q2 q3 x1 x2 e1 e2 hNr hHM
  have hd : c % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize c % 10 = d at *
  have hfU : f < U := by omega
  -- each comparison
  have dSU : ∀ a, (a * S) * U = (a * U) * S := fun a => Nat.mul_right_comm ..
  have sub : ∀ {a b}, b ≤ a → ((a - b) * S) * U = (a * S) * U - (b * S) * U := fun _ => by
    rw [Nat.sub_mul, Nat.sub_mul]
  have hSU : S * U = 2 * (U2 * S) := by rw [← hU, Nat.mul_comm S, Nat.mul_assoc]
  refine ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_, fun hy => ?_, fun hy => ?_, fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · have := Nat.mul_le_mul_right S hy
    rw [Nat.add_mul, Nat.add_mul, ← dSU] at this
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.add_mul]; omega
  · have h3 := Nat.mul_le_mul_right S (show (10 - d) * U - f + 1 ≤ Hh by omega)
    have h4 := Nat.mul_le_mul_right S (show f ≤ (10 - d) * U by have := Nat.le_mul_of_pos_left U (show 0 < 10 - d by omega); omega)
    have h5 : S ≤ (10 - d) * S := Nat.le_mul_of_pos_left S (by omega)
    rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul] at h3
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.sub_mul, dSU]; omega
  · have := Nat.mul_le_mul_right S (show Bh + 2 ≤ d * U + f by omega)
    rw [Nat.add_mul, Nat.add_mul, ← dSU] at this
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.add_mul]; rw [Nat.add_mul] at b2; omega
  · have h3 := Nat.mul_le_mul_right S (show Hh + 4 ≤ (10 - d) * U - f by omega)
    have h5 : S ≤ (10 - d) * S := Nat.le_mul_of_pos_left S (by omega)
    rw [Nat.add_mul, Nat.sub_mul] at h3
    rw [Nat.add_mul, Nat.one_mul] at h2
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.sub_mul, dSU]; omega
  · have := Nat.mul_le_mul_right S hy
    rw [Nat.add_mul] at this
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.mul_assoc, hSU]; omega
  · have := Nat.mul_le_mul_right S (show U2 + 1 ≤ f by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.mul_assoc, hSU]; omega
  · have := Nat.mul_le_mul_right S hy
    rw [Nat.add_mul] at this
    exact Nat.lt_of_mul_lt_mul_right (a := U) (by omega)
  · have h3 := Nat.mul_le_mul_right S (show U - f + 1 ≤ Hh by omega)
    rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul] at h3
    refine Nat.lt_of_mul_lt_mul_right (a := U) ?_
    rw [Nat.sub_mul, Nat.mul_comm S U]
    have := Nat.mul_le_mul_right S (Nat.le_of_lt hfU)
    omega

/-- The bounds that `zmijChoose` is given, from the product with the table. -/
theorem zmij_bounds {P S p N m' h HM2 : Nat} (S0 : 0 < S) (hP : P = p * 2 ^ (124 + h) / S)
    (hN : N * 2 ^ 127 = m' * (p * 2 ^ (124 + h))) (hHM1 : HM2 * 2 ^ 64 ≤ m' * P) (hHM2 : m' * P < (HM2 + 1) * 2 ^ 64)
    (hm' : m' ≤ 2 ^ 64) :
    HM2 / 16 * S ≤ N * 2 ^ 59 ∧ N * 2 ^ 59 < (HM2 / 16 + 2) * S ∧
    P / 2 ^ (65 + h) * S ≤ p * 2 ^ 59 ∧ p * 2 ^ 59 < (P / 2 ^ (65 + h) + 1) * S := by
  have hP1 : P * S ≤ p * 2 ^ (124 + h) := hP ▸ Nat.div_mul_le_self _ S
  have hP2 : p * 2 ^ (124 + h) < (P + 1) * S := by
    have := Nat.lt_mul_div_succ (p * 2 ^ (124 + h)) S0
    rw [← hP, Nat.mul_comm S] at this; exact this
  have e127 : N * 2 ^ 127 = (N * 2 ^ 59) * 16 * 2 ^ 64 := by
    rw [Nat.mul_assoc, Nat.mul_assoc, show 16 * 2 ^ 64 = 2 ^ 68 by decide, ← Nat.pow_add]
  have eQ : p * 2 ^ (124 + h) = (p * 2 ^ 59) * 2 ^ (65 + h) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show 59 + (65 + h) = 124 + h by omega]
  generalize p * 2 ^ (124 + h) = Q at *
  subst eQ
  rw [e127] at hN
  clear e127 hP
  have A0 : 0 < 2 ^ (65 + h) := Nat.two_pow_pos _
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ (65 + h) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = N * 2 ^ 59 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = p * 2 ^ 59 := ⟨_, rfl⟩
  have W0 : 0 < 2 ^ 64 := Nat.two_pow_pos _
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ 64 := ⟨_, rfl⟩
  rw [← hA] at A0 hP1 hP2 hN ⊢
  rw [← hX] at hN ⊢
  rw [← hY] at hP1 hP2 hN ⊢
  rw [← hW] at W0 hN hHM1 hHM2 hm'
  clear hA hX hY hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `HM2 * S ≤ 16 * X`
    have h1 : (HM2 * S) * W ≤ (X * 16) * W := calc
      (HM2 * S) * W = (HM2 * W) * S := Nat.mul_right_comm ..
      _ ≤ (m' * P) * S := Nat.mul_le_mul_right S hHM1
      _ = m' * (P * S) := Nat.mul_assoc ..
      _ ≤ m' * (Y * A) := Nat.mul_le_mul_left m' hP1
      _ = (X * 16) * W := hN.symm
    have h2 := Nat.le_of_mul_le_mul_right h1 W0
    have h3 : (HM2 / 16 * S) * 16 ≤ X * 16 := by
      rw [Nat.mul_right_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right S (by omega)) h2
    exact Nat.le_of_mul_le_mul_right h3 (by decide)
  · by_cases hm0 : m' = 0
    · rw [hm0, Nat.zero_mul] at hN
      have : X * 16 = 0 := (Nat.mul_eq_zero.1 hN).resolve_right (by omega)
      have : X = 0 := by omega
      rw [this]; exact Nat.mul_pos (by omega) S0
    have h1 : (X * 16) * W < ((HM2 + 2) * S) * W := calc
      (X * 16) * W = m' * (Y * A) := hN
      _ < m' * ((P + 1) * S) := Nat.mul_lt_mul_of_pos_left hP2 (Nat.pos_of_ne_zero hm0)
      _ = (m' * P) * S + m' * S := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
      _ ≤ ((HM2 + 1) * W) * S + W * S := Nat.add_le_add (Nat.mul_le_mul_right S (Nat.le_of_lt hHM2)) (Nat.mul_le_mul_right S hm')
      _ = ((HM2 + 2) * S) * W := by
        rw [← Nat.add_mul, Nat.mul_right_comm (HM2 + 2), show (HM2 + 2) * W = (HM2 + 1) * W + W by
          rw [Nat.add_mul (HM2 + 1) 1, Nat.one_mul]]
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : X * 16 < ((HM2 / 16 + 2) * S) * 16 := by
      rw [Nat.mul_right_comm]
      exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right S (by omega))
    exact Nat.lt_of_mul_lt_mul_right h3
  · have h1 : (P / A * S) * A ≤ Y * A := calc
      (P / A * S) * A = (P / A * A) * S := Nat.mul_right_comm ..
      _ ≤ P * S := Nat.mul_le_mul_right S (Nat.div_mul_le_self P A)
      _ ≤ Y * A := hP1
    exact Nat.le_of_mul_le_mul_right h1 A0
  · have h1 : Y * A < ((P / A + 1) * S) * A := calc
      Y * A < (P + 1) * S := hP2
      _ ≤ ((P / A + 1) * A) * S := Nat.mul_le_mul_right S (by
        have := Nat.lt_mul_div_succ P A0; rw [Nat.mul_comm] at this; exact this)
      _ = ((P / A + 1) * S) * A := Nat.mul_right_comm ..
    exact Nat.lt_of_mul_lt_mul_right h1


/-- What `zmijProduct` computes, in natural numbers. -/
theorem zmijProduct_spec {m P1 P0 : UInt64} (hm : m.toNat < 2 ^ 56) :
    (zmijProduct m P1 P0).1.toNat = (m.toNat * P1.toNat + m.toNat * P0.toNat / 2 ^ 64) / 2 ^ 63 ∧
    (zmijProduct m P1 P0).2.toNat = (m.toNat * P1.toNat + m.toNat * P0.toNat / 2 ^ 64) / 16 % 2 ^ 59 := by
  unfold zmijProduct
  dsimp only
  have h1 := P1.toNat_lt
  have h0 := P0.toNat_lt
  have hl : (m * P1).toNat = m.toNat * P1.toNat % 2 ^ 64 := UInt64.toNat_mul m P1
  have hh := mulHigh_eq m P1
  have hq := mulHigh_eq m P0
  have hqlt : m.toNat * P0.toNat / 2 ^ 64 < 2 ^ 56 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul_of_lt_of_le hm (Nat.le_of_lt h0) (by decide)
  have hhlt : m.toNat * P1.toNat / 2 ^ 64 < 2 ^ 56 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul_of_lt_of_le hm (Nat.le_of_lt h1) (by decide)
  have e := Nat.div_add_mod (m.toNat * P1.toNat) (2 ^ 64)
  generalize m.toNat * P1.toNat / 2 ^ 64 = A at *
  generalize m.toNat * P1.toNat % 2 ^ 64 = L at *
  generalize m.toNat * P0.toNat / 2 ^ 64 = Q at *
  generalize m.toNat * P1.toNat = X at *
  have hL := (m * P1).toNat_lt
  -- the middle word and the carry
  have hmid : (m * P1 + mulHigh m P0).toNat = (L + Q) % 2 ^ 64 := by rw [UInt64.toNat_add, hl, hq]
  have hc : (if m * P1 + mulHigh m P0 < m * P1 then (1 : UInt64) else 0).toNat = (L + Q) / 2 ^ 64 := by
    split
    · next h =>
      rw [UInt64.lt_iff_toNat_lt, hmid, hl] at h
      have : 2 ^ 64 ≤ L + Q := by
        refine Nat.not_lt.1 fun h' => ?_
        rw [Nat.mod_eq_of_lt h'] at h; omega
      show 1 = _; omega
    · next h =>
      rw [UInt64.lt_iff_toNat_lt, hmid, hl] at h
      have : L + Q < 2 ^ 64 := by
        refine Nat.not_le.1 fun h' => h ?_
        rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]; omega
      show 0 = _; omega
  have hhi : (mulHigh m P1 + if m * P1 + mulHigh m P0 < m * P1 then 1 else 0).toNat = A + (L + Q) / 2 ^ 64 := by
    rw [UInt64.toNat_add, hh, hc, Nat.mod_eq_of_lt (by omega)]
  generalize m * P1 + mulHigh m P0 = mid at *
  generalize (mulHigh m P1 + if mid < m * P1 then 1 else 0) = hi at *
  have hsum : X + Q = hi.toNat * 2 ^ 64 + mid.toNat := by rw [hhi, hmid]; omega
  rw [hsum]
  have hmlt := mid.toNat_lt
  have hilt : hi.toNat < 2 ^ 57 := by rw [hhi]; omega
  constructor
  · rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, shiftRight_toNat (by decide)]
    have e1 : (1 : UInt64).toNat % 64 = 1 := rfl
    have e63 : (63 : UInt64).toNat = 63 := rfl
    rw [e1, e63, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show mid.toNat / 2 ^ 63 < 2 ^ 1 by omega), Nat.shiftLeft_eq]
    omega
  · rw [UInt64.toNat_and, shiftRight_toNat (by decide)]
    have e4 : (4 : UInt64).toNat = 4 := rfl
    rw [e4, show (0x7FFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 59 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega


/-- What `zmijChoose` decides, in natural numbers. -/
theorem zmijChoose_spec {neg : Bool} {k : Int} {c r H B : UInt64} {y : JsonNumber} (hc : c.toNat < 2 ^ 60)
    (hr : r.toNat + 2 ≤ 2 ^ 59) (hH : H.toNat < 2 ^ 62) (hB : B.toNat < 2 ^ 62) (hy : zmijChoose neg k c r H B = some y) :
    c.toNat % 10 * 2 ^ 59 + r.toNat + 2 ≤ B.toNat ∧ y = .make neg (c.toNat / 10) (k + 1) ∨
    (10 - c.toNat % 10) * 2 ^ 59 - r.toNat < H.toNat ∧ y = .make neg (c.toNat / 10 + 1) (k + 1) ∨
    B.toNat + 1 < c.toNat % 10 * 2 ^ 59 + r.toNat ∧ H.toNat + 3 < (10 - c.toNat % 10) * 2 ^ 59 - r.toNat ∧
      (r.toNat + 2 ≤ 2 ^ 58 ∧ r.toNat + 2 ≤ B.toNat ∧ y = .make neg c.toNat k ∨
       2 ^ 58 < r.toNat ∧ 2 ^ 59 - r.toNat < H.toNat ∧ y = .make neg (c.toNat + 1) k) := by
  unfold zmijChoose at hy
  dsimp only at hy
  have eU : (0x800000000000000 : UInt64).toNat = 2 ^ 59 := rfl
  have eU2 : (0x400000000000000 : UInt64).toNat = 2 ^ 58 := rfl
  have hd : (c % 10).toNat = c.toNat % 10 := UInt64.toNat_mod c 10
  have hd10 : c.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
  have t1 : (c % 10 * 0x800000000000000 + r + 2).toNat = c.toNat % 10 * 2 ^ 59 + r.toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hd, eU]; simp only [UInt64.reduceToNat]; omega
  have t4 : (c % 10 * 0x800000000000000 + r).toNat = c.toNat % 10 * 2 ^ 59 + r.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hd, eU]; omega
  have t2 : ((10 - c % 10) * 0x800000000000000 - r).toNat = (10 - c.toNat % 10) * 2 ^ 59 - r.toNat := by
    have h10 : (10 - c % 10).toNat = 10 - c.toNat % 10 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hd]; simp only [UInt64.reduceToNat]; omega), hd]; rfl
    have hm : ((10 - c % 10) * 0x800000000000000).toNat = (10 - c.toNat % 10) * 2 ^ 59 := by
      rw [UInt64.toNat_mul, h10, eU]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; omega), hm]
  have t3 : (B + 1).toNat = B.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have t5 : (H + 3).toNat = H.toNat + 3 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have t6 : (r + 2).toNat = r.toNat + 2 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have t7 : (0x800000000000000 - r).toNat = 2 ^ 59 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, eU]; omega), eU]
  have t8 : (c / 10).toNat = c.toNat / 10 := UInt64.toNat_div c 10
  have t9 : (c / 10 + 1).toNat = c.toNat / 10 + 1 := by rw [UInt64.toNat_add, t8]; simp only [UInt64.reduceToNat]; omega
  have t10 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, eU2,
    Bool.and_eq_true, decide_eq_true_eq] at hy
  split at hy
  · next h => exact .inl ⟨h, (Option.some.inj hy).symm⟩
  split at hy
  · next h => exact .inr (.inl ⟨h, (Option.some.inj hy).symm⟩)
  split at hy
  · next h3 =>
    refine .inr (.inr ⟨h3.1, h3.2, ?_⟩)
    split at hy
    · next h4 =>
      split at hy
      · next h5 => exact .inl ⟨h4, h5, (Option.some.inj hy).symm⟩
      · cases hy
    · split at hy
      · next h5 => exact .inr ⟨h5.1, h5.2, (Option.some.inj hy).symm⟩
      · cases hy
  · cases hy

/-- The bounds below a power of two, where the distance to the float below is half. -/
theorem half_bounds {H S p : Nat} (hp : p % 2 = 0) (y1 : H * S ≤ p * 2 ^ 59) (y2 : p * 2 ^ 59 < (H + 1) * S) :
    H / 2 * S ≤ p / 2 * 2 ^ 59 ∧ p / 2 * 2 ^ 59 < (H / 2 + 1) * S := by
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by omega⟩
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 2 ∧ H = 2 * a + b := ⟨H / 2, H % 2, Nat.mod_lt _ (by decide), by omega⟩
  rw [show (2 * a + b) / 2 = a by omega, show 2 * q / 2 = q by omega]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.add_zero] at y1 y2 ⊢
  all_goals omega

/-- What `zmijChoose` gives from the product with the table is the shortest number. -/
theorem zmij_core {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hu : unpackFloat x = .finite s m e h)
    (he : e < 971) (hm : 128 ≤ m) (hm53 : m < 2 ^ 53) {k : Int} {p S P g : Nat} (S0 : 0 < S) (hp : p % 2 = 0)
    (g1 : 1 ≤ g) (g4 : g ≤ 4) (hP : P = p * 2 ^ (124 + g) / S) (hP128 : P < 2 ^ 128)
    (hG : 2 * ((p : Rat) * 10 ^ k) = S * 2 ^ e) (hT1 : (10 : Rat) ^ k ≤ 2 ^ e) (hT2 : (2 : Rat) ^ e < 10 * 10 ^ k)
    {c r H B : UInt64} {y : JsonNumber}
    (hc : c.toNat = (m * 2 ^ (4 - g) * (P / 2 ^ 64) + m * 2 ^ (4 - g) * (P % 2 ^ 64) / 2 ^ 64) / 2 ^ 63)
    (hr : r.toNat = (m * 2 ^ (4 - g) * (P / 2 ^ 64) + m * 2 ^ (4 - g) * (P % 2 ^ 64) / 2 ^ 64) / 16 % 2 ^ 59)
    (hr2 : r.toNat + 2 ≤ 2 ^ 59) (hH : H.toNat = P / 2 ^ (65 + g))
    (hB : B.toNat = if m = 2 ^ 52 ∧ -1074 < e then H.toNat / 2 else H.toNat)
    (hy : zmijChoose (decide (s = .negative)) k c r H B = some y) :
    Shortest x (decide (s = .negative)) (m * 2 ^ e) y := by
  obtain ⟨m', hm'⟩ : ∃ m', m' = m * 2 ^ (4 - g) := ⟨_, rfl⟩
  rw [← hm'] at hc hr
  have pg : 2 ^ (4 - g) ≤ 8 := Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 4 - g ≤ 3 by omega)) (by decide)
  have m'56 : m' < 2 ^ 56 := by
    have := Nat.mul_le_mul_left m pg
    omega
  obtain ⟨HM2, hHM⟩ : ∃ HM2, HM2 = m' * (P / 2 ^ 64) + m' * (P % 2 ^ 64) / 2 ^ 64 := ⟨_, rfl⟩
  rw [← hHM] at hc hr
  have hHMe : HM2 = m' * P / 2 ^ 64 := by
    rw [hHM]
    conv => rhs; rw [← Nat.div_add_mod P (2 ^ 64)]
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos 64)]
  have hHM1 : HM2 * 2 ^ 64 ≤ m' * P := hHMe ▸ Nat.div_mul_le_self _ _
  have hHM2 : m' * P < (HM2 + 1) * 2 ^ 64 := by
    have := Nat.lt_mul_div_succ (m' * P) (Nat.two_pow_pos 64)
    rw [← hHMe] at this; rw [Nat.mul_comm _ (2 ^ 64)]; exact this
  have hN : 2 * m * p * 2 ^ 127 = m' * (p * 2 ^ (124 + g)) := by
    have e128 : 2 ^ (4 - g) * 2 ^ (124 + g) = 2 ^ 128 := by rw [← Nat.pow_add]; congr 1; omega
    rw [hm']
    generalize 2 ^ (4 - g) = A at *
    generalize 2 ^ (124 + g) = A' at *
    rw [show m * A * (p * A') = m * p * (A * A') by ac_rfl, e128, show (2 : Nat) ^ 128 = 2 * 2 ^ 127 by decide]
    ac_rfl
  obtain ⟨x1, x2, y1, y2⟩ := zmij_bounds S0 hP hN hHM1 hHM2 (by omega)
  rw [← hH] at y1 y2
  obtain ⟨below, hbelow⟩ : ∃ below, below = if m = 2 ^ 52 ∧ -1074 < e then p / 2 else p := ⟨_, rfl⟩
  have hb : B.toNat * S ≤ below * 2 ^ 59 ∧ below * 2 ^ 59 < (B.toNat + 1) * S := by
    rw [hB, hbelow]; split
    · exact half_bounds hp y1 y2
    · exact ⟨y1, y2⟩
  have mP : m' * P < 2 ^ 56 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le m'56 (Nat.le_of_lt hP128) (by decide)
  have hc60 : c.toNat < 2 ^ 60 := by omega
  have hH62 : H.toNat < 2 ^ 62 := by
    have : P / 2 ^ (65 + g) ≤ P / 2 ^ 66 := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
    omega
  have hB62 : B.toNat < 2 ^ 62 := by rw [hB]; split <;> omega
  have hc' : c.toNat = HM2 / 16 / 2 ^ 59 := by omega
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := zmij_decide S0 x1 x2 y1 y2 hb.1 hb.2 (by omega)
  simp only [← hc', ← hr] at d0 d1 d2 d3 d4 d5 d6 d7 d8
  refine units_shortest hu he hm S0 hp rfl hG hbelow hT1 hT2 ?_
  rw [d0]
  rcases zmijChoose_spec hc60 hr2 hH62 hB62 hy with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ | ⟨a1, a2, ⟨a3, a4, rfl⟩ | ⟨a3, a4, rfl⟩⟩
  · exact .inl ⟨d1 a1, rfl⟩
  · exact .inr (.inl ⟨d2 a1, rfl⟩)
  · exact .inr (.inr ⟨d3 a1, d4 a2, .inl ⟨d5 a3, d7 a4, rfl⟩⟩)
  · exact .inr (.inr ⟨d3 a1, d4 a2, .inr ⟨d6 a3, d8 a4, rfl⟩⟩)

/-- The two tables are the words of `powerOfTen128`, checked for every entry. -/
theorem powersOfTen_eq : powersOfTenHigh.toList.map UInt64.toNat = (List.range 617).map (powerOfTen128 · / 2 ^ 64) ∧
    powersOfTenLow.toList.map UInt64.toNat = (List.range 617).map (powerOfTen128 · % 2 ^ 64) := by
  decide +kernel

/-- An entry of a table given as a list. -/
theorem tableWord_eq {t : Array UInt64} {f : Nat → Nat} (ht : t.toList.map UInt64.toNat = (List.range 617).map f)
    {K : UInt64} (hK : K.toNat < 617) : (tableWord t K).toNat = f K.toNat := by
  have hs : t.size = 617 := by
    have := congrArg List.length ht
    simpa using this
  have h := congrArg (·[K.toNat]?) ht
  simp only [List.getElem?_map, Array.getElem?_toList, List.getElem?_range hK, Option.map_some] at h
  unfold tableWord
  rw [dite_eq_left (show K.toNat < t.size by omega)]
  rw [Array.getElem?_eq_getElem (by omega), Option.map_some] at h
  exact Option.some.inj h

/-- The high word of an entry of the table. -/
theorem tableWord_high {K : UInt64} (hK : K.toNat < 617) :
    (tableWord powersOfTenHigh K).toNat = powerOfTen128 K.toNat / 2 ^ 64 :=
  tableWord_eq powersOfTen_eq.1 hK

/-- The low word of an entry of the table. -/
theorem tableWord_low {K : UInt64} (hK : K.toNat < 617) :
    (tableWord powersOfTenLow K).toNat = powerOfTen128 K.toNat % 2 ^ 64 :=
  tableWord_eq powersOfTen_eq.2 hK

/-- The fields of a finite float. -/
theorem unpackFloat_bits {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hu : unpackFloat x = .finite s m e h) :
    m = (if (x.toBits >>> 52) &&& 0x7FF = 0 then (x.toBits &&& 0xFFFFFFFFFFFFF).toNat
      else (x.toBits &&& 0xFFFFFFFFFFFFF).toNat + 2 ^ 52) ∧
    e = (if ((x.toBits >>> 52) &&& 0x7FF).toNat = 0 then -1074 else (((x.toBits >>> 52) &&& 0x7FF).toNat : Int) - 1075) ∧
    s = if x.toBits >>> 63 = 0 then .positive else .negative := by
  unfold unpackFloat at hu
  dsimp only at hu
  split at hu
  · split at hu <;> cases hu
  · next hne =>
    split at hu
    · next h0 =>
      split at hu
      · cases hu; simp [h0]
      · cases hu
    · next h0 =>
      have h0' : ((x.toBits >>> 52) &&& 0x7FF).toNat ≠ 0 := fun h' => h0 (UInt64.toNat_inj.1 (by rw [h']; rfl))
      cases hu; exact ⟨(ite_eq_right h0).symm, (ite_eq_right h0').symm, rfl⟩

/-- What `zmijFloat?` gives is the shortest number. -/
theorem zmijFloat?_shortest {x : Float} {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hu : unpackFloat x = .finite s m e h)
    {y : JsonNumber} (hy : zmijFloat? x.toBits = some y) : Shortest x (decide (s = .negative)) (m * 2 ^ e) y := by
  obtain ⟨hmv, hev, hsv⟩ := unpackFloat_bits hu
  have hs : decide (x.toBits >>> 63 ≠ 0) = decide (s = .negative) := by
    rw [hsv]; by_cases h : x.toBits >>> 63 = 0 <;> simp [h]
  have hm53 := (unpack_finite (unpackFloat_eq x ▸ hu)).2.2.1
  unfold zmijFloat? at hy
  dsimp only at hy
  rw [hs] at hy
  generalize hBE : (x.toBits >>> 52) &&& 0x7FF = BE at hy hmv hev
  generalize hF : x.toBits &&& 0xFFFFFFFFFFFFF = F at hy hmv hev
  have hF52 : F.toNat < 2 ^ 52 := by
    rw [← hF, UInt64.toNat_and, show (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmU : (if BE = 0 then F else F ||| 0x10000000000000).toNat = m := by
    rw [hmv]; split
    · rfl
    · rw [UInt64.toNat_or, show (0x10000000000000 : UInt64).toNat = 2 ^ 52 from rfl, Nat.or_two_pow_eq_add_of_lt hF52]
  generalize (if BE = 0 then F else F ||| 0x10000000000000) = mU at hy hmU
  split at hy
  · cases hy
  next hbe =>
  split at hy
  · cases hy
  next hm128 =>
  split at hy
  · cases hy
  next hq =>
  have hbe' : BE.toNat < 2046 := by
    have := mt UInt64.le_iff_toNat_le.2 hbe; simp only [UInt64.reduceToNat] at this; omega
  have he : e < 971 := by rw [hev]; split <;> omega
  have hm : 128 ≤ m := by
    have := mt UInt64.lt_iff_toNat_lt.2 hm128; simp only [UInt64.reduceToNat] at this; omega
  have hcond : (F = 0 && 1 < BE) = true ↔ m = 2 ^ 52 ∧ -1074 < e := by
    have eF : F = 0 ↔ F.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 (by rw [h]; rfl)⟩
    have eB : 1 < BE ↔ 1 < BE.toNat := UInt64.lt_iff_toNat_lt
    have eB0 : BE = 0 ↔ BE.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 (by rw [h]; rfl)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, eF, eB]
    rw [hmv, hev]
    by_cases h0 : BE.toNat = 0
    · rw [ite_eq_left (eB0.2 h0), ite_eq_left h0]; omega
    · rw [ite_eq_right (fun h => h0 (eB0.1 h)), ite_eq_right h0]; omega
  obtain ⟨p, S, S0, hp, g1, g4, hK, hP128, hP, hG, hT1, hT2⟩ := zmijExponents_spec hbe'
  rw [← hev] at hG hT1 hT2
  generalize hkh : zmijExponents BE = kh at *
  obtain ⟨K, g⟩ := kh
  dsimp only at *
  have hP1 := tableWord_high hK
  have hP0 := tableWord_low (K := K) hK
  generalize tableWord powersOfTenHigh K = P1 at *
  generalize tableWord powersOfTenLow K = P0 at *
  generalize powerOfTen128 K.toNat = P at *
  have hg4 : (4 - g).toNat = 4 - g.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega))
  have pg : 2 ^ (4 - g.toNat) ≤ 8 := Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 4 - g.toNat ≤ 3 by omega)) (by decide)
  have hmg : (mU <<< (4 - g)).toNat = m * 2 ^ (4 - g.toNat) := by
    rw [UInt64.toNat_shiftLeft, hg4, hmU, Nat.mod_eq_of_lt (show 4 - g.toNat < 64 by omega), Nat.shiftLeft_eq]
    have := Nat.mul_le_mul_left m pg
    exact Nat.mod_eq_of_lt (by omega)
  have m56 : (mU <<< (4 - g)).toNat < 2 ^ 56 := by
    have := Nat.mul_le_mul_left m pg
    omega
  obtain ⟨q1, q2⟩ := zmijProduct_spec (P1 := P1) (P0 := P0) m56
  generalize zmijProduct (mU <<< (4 - g)) P1 P0 = q at *
  obtain ⟨c, r⟩ := q
  dsimp only at *
  rw [hmg, hP1, hP0] at q1 q2
  have hr2 : r.toNat + 2 ≤ 2 ^ 59 := by
    have hr59 : r.toNat < 2 ^ 59 := by rw [q2]; exact Nat.mod_lt _ (by decide)
    have := mt UInt64.lt_iff_toNat_lt.2 hq
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)] at this
    simp only [UInt64.reduceToNat] at this; omega
  have hH : (P1 >>> (g + 1)).toNat = P / 2 ^ (65 + g.toNat) := by
    rw [UInt64.toNat_shiftRight, hP1, UInt64.toNat_add, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2
    simp only [UInt64.reduceToNat]; omega
  generalize P1 >>> (g + 1) = H at *
  have hB : (if (F = 0 && 1 < BE) = true then H >>> 1 else H).toNat = if m = 2 ^ 52 ∧ -1074 < e then H.toNat / 2 else H.toNat := by
    by_cases hc : (F = 0 && 1 < BE) = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.1 hc), UInt64.toNat_shiftRight]; rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hcond.2 h'))]
  exact zmij_core hu he hm hm53 S0 hp g1 g4 hP hP128 hG hT1 hT2 q1 q2 hr2 hH hB hy

/-- The zeros, the infinities and NaN are left to the search. -/
theorem zmijFloat?_none {x : Float} (hu : ∀ s m e h, unpackFloat x ≠ .finite s m e h) : zmijFloat? x.toBits = none := by
  have h0 : (0x7FF : UInt64) ≠ 0 := by decide
  unfold zmijFloat?
  dsimp only
  split
  · rfl
  · next hbe =>
    have hne : (x.toBits >>> 52) &&& 0x7FF ≠ 0x7FF := fun h => hbe (by rw [h]; decide)
    by_cases hb0 : (x.toBits >>> 52) &&& 0x7FF = 0
    · by_cases hf0 : x.toBits &&& 0xFFFFFFFFFFFFF = 0
      · simp [hb0, hf0]
      · exfalso
        have hm : 0 < (x.toBits &&& 0xFFFFFFFFFFFFF).toNat :=
          Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.1 (by rw [h]; rfl))
        refine hu (if x.toBits >>> 63 = 0 then .positive else .negative) _ (-1074) hm ?_
        unfold unpackFloat
        simp only [hb0, ite_eq_right h0.symm, ite_true, dite_eq_left hm]
    · exfalso
      refine hu (if x.toBits >>> 63 = 0 then .positive else .negative) ((x.toBits &&& 0xFFFFFFFFFFFFF).toNat + 4503599627370496)
        (((x.toBits >>> 52) &&& 0x7FF).toNat - 1075) (Nat.add_pos_right _ (by decide)) ?_
      unfold unpackFloat
      simp only [ite_eq_right hne, ite_eq_right hb0]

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
open JsonLib.Internal.JsonNumber

open JsonSpec Internal Float.Model Float.Model.UnpackedFloat

variable {x : Float} {y : JsonNumber}

/-- The search finds the least number of digits. -/
theorem searchFloat?_best {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hx : unpackFloat x = .finite s m e h) :
    ∃ y n, searchFloat? x = some y ∧ n < 17 ∧ Best x (decide (s = .negative)) (m * 2 ^ e) (n + 1) y ∧
      ∀ y' : JsonNumber, y'.toFloat = x → ¬ y'.coeff < 10 ^ n := by
  have hv := value_finite hx
  have hc := (unpack_finite (unpackFloat_eq x ▸ hx)).2
  have hl := leading_spec hc
  unfold searchFloat?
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

/-- The result is a nearest one of the shortest numbers, by either way. Of two that are equally near, `Best` does not say which:
that it is the one with the even last digit is tested against the search, not proved. -/
theorem ofFloat?_best {s : Sign} {m : Nat} {e : Int} {h : 0 < m} (hx : unpackFloat x = .finite s m e h) :
    ∃ y n, ofFloat? x = some y ∧ n < 17 ∧ Best x (decide (s = .negative)) (m * 2 ^ e) (n + 1) y ∧
      ∀ y' : JsonNumber, y'.toFloat = x → ¬ y'.coeff < 10 ^ n := by
  unfold ofFloat?
  simp only
  split
  · unfold otherFloat?
    split
    · next y hz =>
      obtain ⟨n, hn⟩ := zmijFloat?_shortest hx hz
      exact ⟨y, n, rfl, hn⟩
    · exact searchFloat?_best hx
  · next hq =>
    obtain ⟨n, hn⟩ := shortestWord_shortest hx hq
    exact ⟨_, n, rfl, hn⟩

/-- The zeros, the infinities and NaN are left to the search. -/
theorem ofFloat?_other {u : UnpackedFloat} (hu : unpackFloat x = u) (h : ∀ s m e h, u ≠ .finite s m e h) :
    ofFloat? x = match (generalizing := false) u with | .zero _ => some zero | _ => none := by
  unfold ofFloat?
  simp only
  split
  · unfold otherFloat?
    rw [zmijFloat?_none fun s m e h' => hu ▸ h s m e h']
    unfold searchFloat?
    rw [hu]
    cases u with
    | finite s m e h' => exact absurd rfl (h s m e h')
    | _ => rfl
  · next hq =>
    obtain ⟨w, _, _, _, _, _, ⟨w1, w2⟩, hE, _⟩ := shortestWord_spec hq
    exact absurd (hu.symm.trans (unpackFloat_word w1 w2 hE)) (h _ _ _ _)

/-- There is a number exactly if the float is one. -/
theorem ofFloat?_eq_none : ofFloat? x = none ↔ floatValue x = none := by
  cases hu : unpackFloat x with
  | finite s m e h =>
    obtain ⟨y, n, h1, _⟩ := ofFloat?_best hu
    rw [h1, value_finite hu]; simp
  | zero s =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold floatValue
    rw [ofFloat?_other hu (by simp), hu']; simp
  | infinity s =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold floatValue
    rw [ofFloat?_other hu (by simp), hu']; simp
  | notANumber =>
    have hu' : x.toModel.unpack = _ := unpackFloat_eq x ▸ hu
    unfold floatValue
    rw [ofFloat?_other hu (by simp), hu']; simp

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
  | infinity s => rw [ofFloat?_other hu (by simp)] at h; cases h
  | notANumber => rw [ofFloat?_other hu (by simp)] at h; cases h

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
    rw [ofFloat?_other hu (by simp)] at h; cases h
    exact Nat.pow_pos (by decide)
  | infinity s => rw [ofFloat?_other hu (by simp)] at h; cases h
  | notANumber => rw [ofFloat?_other hu (by simp)] at h; cases h

/-- It has at most 17 digits. -/
theorem ofFloat?_digits (h : ofFloat? x = some y) : y.coeff < 10 ^ 17 := by
  cases hu : unpackFloat x with
  | finite s m e _ =>
    obtain ⟨y₀, k, h1, hk, h2, _⟩ := ofFloat?_best hu
    rw [h] at h1; cases h1
    exact Nat.lt_of_lt_of_le h2.digits (Nat.pow_le_pow_right (by decide) hk)
  | zero s => rw [ofFloat?_other hu (by simp)] at h; cases h; decide
  | infinity s => rw [ofFloat?_other hu (by simp)] at h; cases h
  | notANumber => rw [ofFloat?_other hu (by simp)] at h; cases h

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
  | infinity s => rw [ofFloat?_other hu (by simp)] at h; cases h
  | notANumber => rw [ofFloat?_other hu (by simp)] at h; cases h

end JsonLib.JsonNumber
