/-
# Numbers as floats

`JsonNumber.toFloat_rounds`, `toFloat_overflow`: the result of `toFloat` is the float nearest to the number, the even one
if two are equally near, and an infinity beyond the range. Lean defines its floats by a model of the format binary64 of
IEEE 754 (`Float.Model`), and the theorems are about this model; that the machine computes the same is trusted, as it is
for all of Lean.

The steps: what the model's rounding does (`roundWithAccuracy_spec`), then the product, the quotient and the conversion
of a natural number, then core's `Float.ofScientific`, the faster `nearestFloat`, and `wordFloat`, which needs only one product of
words and leaves the numbers too near to a half-way point to `nearestFloat`.
-/
module

public import JsonLibVerif.Rounding
public import JsonLibVerif.Number

public section

namespace JsonLib.Internal
open JsonLib.Internal.JsonNumber

open JsonSpec Float.Model Float.Model.UnpackedFloat

/-! ## Mantissas with residual bits -/

/-- The mantissa is `y` rounded down, the first bit says whether `y` is at least half-way to the next integer, and the
second whether it is neither an integer nor exactly half-way. -/
structure Ext (em : ExtendedMantissa) (y : Rat) : Prop where
  le : (em.mantissa : Rat) ≤ y
  lt : y < em.mantissa + 1
  round : em.roundBit = true ↔ (em.mantissa : Rat) + 1 / 2 ≤ y
  sticky : em.stickyBit = true ↔ y ≠ em.mantissa ∧ y ≠ em.mantissa + 1 / 2

theorem Ext.shiftRightOne {em : ExtendedMantissa} {y : Rat} (h : Ext em y) : Ext em.shiftRightOne (y / 2) := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold ExtendedMantissa.shiftRightOne
  have hm : (m : Rat) = 2 * (m / 2 : Nat) + (m % 2 : Nat) := by
    have e : m = 2 * (m / 2) + m % 2 := by omega
    have := congrArg (Nat.cast (R := Rat)) e
    rw [Rat.natCast_add, Rat.natCast_mul] at this
    exact this
  have hrs : (r || s) = true ↔ y ≠ m := by
    rw [Bool.or_eq_true, h3, h4]; grind
  rcases Nat.mod_two_eq_zero_or_one m with hb | hb
  · rw [hb] at hm
    have e0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [e0] at hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((m / 2 : Nat) : Rat) ≤ _; grind
    · show _ < ((m / 2 : Nat) : Rat) + 1; grind
    · show ((m % 2 != 0) = true) ↔ ((m / 2 : Nat) : Rat) + 1 / 2 ≤ y / 2
      rw [hb]; simp only [bne_self_eq_false, Bool.false_eq_true, false_iff]; grind
    · show (r || s) = true ↔ y / 2 ≠ ((m / 2 : Nat) : Rat) ∧ y / 2 ≠ ((m / 2 : Nat) : Rat) + 1 / 2
      rw [hrs]; grind
  · rw [hb] at hm
    have e0 : ((1 : Nat) : Rat) = 1 := rfl
    rw [e0] at hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((m / 2 : Nat) : Rat) ≤ _; grind
    · show _ < ((m / 2 : Nat) : Rat) + 1; grind
    · show ((m % 2 != 0) = true) ↔ ((m / 2 : Nat) : Rat) + 1 / 2 ≤ y / 2
      rw [hb]; simp only [show (1 != 0) = true from rfl, true_iff]; grind
    · show (r || s) = true ↔ y / 2 ≠ ((m / 2 : Nat) : Rat) ∧ y / 2 ≠ ((m / 2 : Nat) : Rat) + 1 / 2
      rw [hrs]; grind

theorem two_pow_pos (n : Nat) : (0 : Rat) < 2 ^ n := by have := one_le_two_pow n; grind

theorem Ext.shiftRight {em : ExtendedMantissa} {y : Rat} (h : Ext em y) : ∀ n : Nat, Ext (em >>> n) (y / 2 ^ n)
  | 0 => by
    show Ext em _
    rw [Rat.pow_zero]; rwa [show y / 1 = y by grind]
  | n + 1 => by
    have := (h.shiftRight n).shiftRightOne
    have e : y / 2 ^ (n + 1) = y / 2 ^ n / 2 := by
      have := two_pow_pos n
      rw [Rat.pow_succ]; grind
    rw [e]; exact this

theorem Ext.nearestEven {em : ExtendedMantissa} {y : Rat} (h : Ext em y) : NearestEven y em.roundedMantissa := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  have e1 : ((m + 1 : Nat) : Rat) = m + 1 := by rw [Rat.natCast_add]; rfl
  cases r <;> cases s <;> simp only [Bool.false_eq_true, false_iff, true_iff] at h3 h4
  · show NearestEven y m; unfold NearestEven; grind
  · show NearestEven y m; unfold NearestEven; grind
  · show NearestEven y (m + m % 2)
    have hy : y = m + 1 / 2 := by grind
    unfold NearestEven
    rcases Nat.mod_two_eq_zero_or_one m with hb | hb
    · rw [hb, Nat.add_zero]; grind
    · rw [hb, e1]; exact ⟨by grind, by grind, fun _ => by omega⟩
  · show NearestEven y (m + 1); unfold NearestEven; rw [e1]; grind

/-! ## Packed floats -/

/-- The float `f` has the sign `s` and the absolute value `x`; from `2^1024` on it is an infinity. -/
@[expose] def Encodes (f : Float.Model) (s : Sign) (x : Rat) : Prop :=
  (x = 0 ∧ f = pack (.zero s)) ∨ (2 ^ 1024 ≤ x ∧ f = pack (.infinity s)) ∨
    ∃ m e h, f = pack (.finite s m e h) ∧ m < 2 ^ 53 ∧ (2 ^ 52 ≤ m ∨ e = -1074) ∧ -1074 ≤ e ∧ e ≤ 971 ∧
      x = (m : Rat) * 2 ^ e

theorem unpackSign_packComponents {spec : Format} {sign exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  obtain rfl : i = 0 := by omega
  have h : ¬ spec.mantissaBitsWithoutImplicit + spec.exponentBits < spec.mantissaBitsWithoutImplicit := by omega
  simp [unpackSign, packComponents, BitVec.getLsbD_append, BitVec.getElem_append, h]

theorem ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by cases s <;> rfl

theorem unpack_pack_zero (s : Sign) : (pack (.zero s)).unpack = .zero s := by cases s <;> rfl
theorem unpack_pack_infinity (s : Sign) : (pack (.infinity s)).unpack = .infinity s := by cases s <;> rfl

theorem unpack_pack_finite {s : Sign} {m : Nat} {e : Int} (h : 0 < m) (h1 : m < 2 ^ 53)
    (h2 : 2 ^ 52 ≤ m ∨ e = -1074) (h3 : -1074 ≤ e) (h4 : e ≤ 971) :
    (pack (.finite s m e h)).unpack = .finite s m e h := by
  show UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 (.finite s m e h)) = _
  have hb : Format.binary64.exponentBias = 1023 := by decide
  have hmb : Format.binary64.mantissaBits = 53 := by decide
  unfold UnpackedFloat.pack
  simp only [hb, hmb]
  rw [ite_eq_right (by omega)]
  split
  · next hl =>
    have hlo : 2 ^ 52 ≤ m := by
      have := Nat.log2_self_le (n := m) (by omega)
      rwa [show m.log2 = 52 by omega] at this
    unfold UnpackedFloat.unpack
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
      ofBitVec_toBitVec, hb]
    have hn : (e + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat % 2 ^ 11 = (e + 1023 + 52).toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_right, ite_eq_right]
    · congr 1
      · rw [BitVec.toNat_append]
        simp only [BitVec.toNat_ofNat]
        rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
        simp only [Nat.shiftLeft_eq]; omega
      · simp only [BitVec.toNat_ofNat, hn]; omega
    · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, hn]; simp; omega
    · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, hn]; simp; omega
  · next hl =>
    have hlo : m < 2 ^ 52 := by
      refine Nat.not_le.1 fun hle => hl ?_
      rw [(Nat.log2_eq_iff (by omega)).2 ⟨hle, h1⟩]
    obtain rfl : e = -1074 := by omega
    unfold UnpackedFloat.unpack
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
      ofBitVec_toBitVec, hb]
    have hn : m % 2 ^ 52 = m := Nat.mod_eq_of_lt hlo
    rw [ite_eq_right (by decide)]
    simp only [ite_true]
    rw [dite_eq_right]
    · congr 1
    · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, hn]; simp; omega

theorem pack_finite_overflow {s : Sign} {m : Nat} {e : Int} (h : 0 < m) (h1 : 972 ≤ e) :
    pack (.finite s m e h) = pack (.infinity s) := by
  have hb : Format.binary64.exponentBias = 1023 := by decide
  unfold Float.Model.pack
  congr 2
  unfold UnpackedFloat.pack
  simp only [hb]
  rw [ite_eq_left (by omega)]

theorem Encodes.neg {f : Float.Model} {s : Sign} {x : Rat} (h : Encodes f s x) : Encodes (-f) (-s) x := by
  show Encodes (pack f.unpack.neg) (-s) x
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨m, e, hm, rfl, h1, h2, h3, h4, h5⟩
  · rw [unpack_pack_zero]; exact .inl ⟨h, rfl⟩
  · rw [unpack_pack_infinity]; exact .inr (.inl ⟨h, rfl⟩)
  · rw [unpack_pack_finite hm h1 h2 h3 h4]; exact .inr (.inr ⟨m, e, hm, rfl, h1, h2, h3, h4, h5⟩)

/-! ## Rounding in the model -/

/-- The exponent for a number of the size of `m · 2^e`. -/
@[expose] def target (m : Nat) (e : Int) : Int := max (m.log2 + 1 + e - 53) (-1074)

theorem target_eq (m : Nat) (e : Int) : Format.binary64.targetExponent (totalExponent m e) = target m e := by
  have hmb : Format.binary64.mantissaBits = 53 := by decide
  have hme : Format.binary64.minExponent = -1074 := by decide
  rw [Format.targetExponent, totalExponent, hmb, hme]; rfl

theorem shift_eq {m : Nat} {e : Int} {acc : Accuracy} : shiftToTargetExponent Format.binary64 m e acc =
    (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (target m e - e).toNat, e + (target m e - e).toNat) := by
  unfold shiftToTargetExponent shiftToExponent
  simp only [target_eq]

theorem log2_lt {m k : Nat} (h : m < 2 ^ k) (hk : 0 < k) : m.log2 < k := by
  by_cases h0 : m = 0
  · rw [h0, Nat.log2_zero]; exact hk
  · exact (Nat.log2_lt h0).2 h

/-- The second step of `roundWithAccuracy`: a mantissa that rounding has made too long is shortened. -/
@[expose] def shorten (s : Sign) (M : Nat) (t : Int) : UnpackedFloat :=
  if h : (shiftToTargetExponent Format.binary64 M t .exact).1.mantissa = 0 then .zero s
  else .finite s (shiftToTargetExponent Format.binary64 M t .exact).1.mantissa
    (shiftToTargetExponent Format.binary64 M t .exact).2 (Nat.pos_of_ne_zero h)

theorem shorten_eq {s : Sign} {M : Nat} {t : Int} {k : Nat} (h : (target M t - t).toNat = k) :
    shorten s M t = if h : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).mantissa = 0 then .zero s
      else .finite s (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).mantissa (t + k)
        (Nat.pos_of_ne_zero h) := by
  subst h
  unfold shorten
  simp only [shift_eq]

theorem shorten_spec {s : Sign} {M : Nat} {t : Int} (ht : -1074 ≤ t) (hM : M ≤ 2 ^ 53)
    (hlow : M < 2 ^ 52 → t = -1074) : Encodes (pack (shorten s M t)) s (M * 2 ^ t) := by
  rcases Nat.lt_or_eq_of_le hM with hlt | rfl
  · have hl := log2_lt hlt (by decide)
    have e0 : (target M t - t).toNat = 0 := by unfold target; omega
    rw [shorten_eq e0]
    show Encodes (pack (if h : M = 0 then _ else _)) s _
    split
    · next h => exact .inl ⟨by rw [h]; exact Rat.zero_mul _, rfl⟩
    · next h =>
      have hM2 : 2 ^ 52 ≤ M ∨ t = -1074 := by
        rcases Nat.lt_or_ge M (2 ^ 52) with h | h
        · exact .inr (hlow h)
        · exact .inl h
      simp only [Int.natCast_zero, Int.add_zero]
      by_cases ho : 972 ≤ t
      · refine .inr (.inl ⟨?_, pack_finite_overflow _ ho⟩)
        have h3 : (2 : Rat) ^ 52 * 2 ^ (972 : Int) = 2 ^ 1024 := by decide +kernel
        have h4 := two_zpow_le ho
        have h5 := natCast_le.2 (hM2.resolve_right (by omega))
        have e52 : ((2 ^ 52 : Nat) : Rat) = 2 ^ 52 := by decide +kernel
        rw [e52] at h5
        have h6 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt (two_zpow_pos t))
        have h7 := Rat.mul_le_mul_of_nonneg_left h4 (show (0 : Rat) ≤ 2 ^ 52 by decide +kernel)
        rw [← h3]; exact Rat.le_trans h7 h6
      · exact .inr (.inr ⟨M, t, _, rfl, hlt, hM2, ht, by omega, rfl⟩)
  · have e1 : (target (2 ^ 53) t - t).toNat = 1 := by
      have : (2 ^ 53).log2 = 53 := by decide +kernel
      unfold target; rw [this]; omega
    rw [shorten_eq e1]
    have e2 : (ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact >>> 1).mantissa = 2 ^ 52 := by decide +kernel
    rw [dite_eq_right (by rw [e2]; decide)]
    have hv : ((2 ^ 53 : Nat) : Rat) * 2 ^ t = ((2 ^ 52 : Nat) : Rat) * 2 ^ (t + ((1 : Nat) : Int)) := by
      have e53 : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 ^ 1 := by decide +kernel
      rw [two_zpow_add_nat, e53, Rat.mul_assoc]
    simp only [e2]
    by_cases ho : 972 ≤ t + ((1 : Nat) : Int)
    · refine .inr (.inl ⟨?_, pack_finite_overflow _ ho⟩)
      have h3 : ((2 ^ 52 : Nat) : Rat) * 2 ^ (972 : Int) = 2 ^ 1024 := by decide +kernel
      have h4 := two_zpow_le ho
      have h7 := Rat.mul_le_mul_of_nonneg_left h4 (show (0 : Rat) ≤ ((2 ^ 52 : Nat) : Rat) by decide +kernel)
      rw [hv]; grind
    · exact .inr (.inr ⟨2 ^ 52, _, _, rfl, by decide, .inl (Nat.le_refl _), by omega, by omega, hv⟩)

theorem roundWithAccuracy_spec {s : Sign} {m : Nat} {e : Int} {acc : Accuracy} {y : Rat} (he : e ≤ target m e)
    (h : Ext (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (target m e - e).toNat) y) (h1 : y < 2 ^ 53)
    (h2 : 2 ^ 52 ≤ y ∨ target m e = -1074) :
    ∃ M, Rounded (y * 2 ^ target m e) M (target m e) ∧
      Encodes (pack (roundWithAccuracy Format.binary64 s m e acc)) s (M * 2 ^ target m e) := by
  have ht : -1074 ≤ target m e := Int.le_max_right _ _
  have h0 : 0 ≤ y := by
    have := h.le
    have h' : (0 : Rat) ≤ ((ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (target m e - e).toNat).mantissa : Nat) :=
      natCast_le.2 (Nat.zero_le _)
    grind
  refine ⟨_, ⟨y, rfl, h0, h1, h2, ht, h.nearestEven⟩, ?_⟩
  have hM := h.nearestEven.le h1
  have hlow : (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (target m e - e).toNat).roundedMantissa < 2 ^ 52 →
      target m e = -1074 := by
    intro hlt
    refine h2.resolve_left fun hy => ?_
    have h3 := h.nearestEven.2.1
    have h4 := natCast_le.2 (Nat.succ_le_of_lt hlt)
    have e52 : ((2 ^ 52 : Nat) : Rat) = 2 ^ 52 := by decide +kernel
    rw [Nat.succ_eq_add_one, Rat.natCast_add, e52] at h4
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind
  have hf := shorten_spec (s := s) ht hM hlow
  unfold roundWithAccuracy
  simp only [shift_eq (m := m), show e + ((target m e - e).toNat : Int) = target m e by omega]
  exact hf

theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = 2 ^ n := Rat.natCast_pow 2 n

theorem two_pow_add (a b : Nat) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b := by
  rw [← natCast_two_pow, Nat.pow_add, Rat.natCast_mul, natCast_two_pow, natCast_two_pow]

/-- The bounds that the exponent is chosen for. -/
theorem target_bounds {m : Nat} {e : Int} {y₀ : Rat} {n : Nat} (hn : target m e = e + n) (hm : m ≠ 0 ∨ e ≤ -1074)
    (h1 : (m : Rat) ≤ y₀) (h2 : y₀ < m + 1) :
    y₀ / 2 ^ n < 2 ^ 53 ∧ (2 ^ 52 ≤ y₀ / 2 ^ n ∨ target m e = -1074) := by
  have hp := two_pow_pos n
  have hdiv : ∀ z : Rat, z = z / 2 ^ n * 2 ^ n := fun z => by grind
  constructor
  · have h3 : m + 1 ≤ 2 ^ (53 + n) := by
      have h4 := Nat.lt_log2_self (n := m)
      have h5 : m.log2 + 1 ≤ 53 + n := by unfold target at hn; omega
      exact Nat.le_trans h4 (Nat.pow_le_pow_right (by decide) h5)
    have h4 := natCast_le.2 h3
    rw [Rat.natCast_add, natCast_two_pow, two_pow_add] at h4
    have e1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [← Rat.mul_lt_mul_right hp, ← hdiv]
    grind
  · by_cases ht : target m e = -1074
    · exact .inr ht
    · left
      have hm0 : m ≠ 0 := by
        rintro rfl
        have := hm.resolve_left (by simp)
        apply ht
        unfold target; rw [Nat.log2_zero]; omega
      have h3 : 2 ^ (52 + n) ≤ m := by
        have h4 := Nat.log2_self_le hm0
        have h5 : 52 + n = m.log2 := by unfold target at hn ht; omega
        rwa [h5]
      have h4 := natCast_le.2 h3
      rw [natCast_two_pow, two_pow_add] at h4
      rw [← mul_le_mul_iff hp, ← hdiv]
      grind

/-- The result `f` with the sign `s` comes from rounding `q`. -/
@[expose] def Rounds (f : Float.Model) (s : Sign) (q : Rat) : Prop :=
  ∃ M E, Rounded q M E ∧ Encodes f s ((M : Rat) * 2 ^ E)

theorem rounds_accuracy {s : Sign} {m : Nat} {e : Int} {acc : Accuracy} {y : Rat} (he : e ≤ target m e)
    (hm : m ≠ 0 ∨ e ≤ -1074) (h : Ext (ExtendedMantissa.ofMantissaAndAccuracy m acc) y) (hmm :
      (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m) :
    ∃ M, Rounded (y * 2 ^ e) M (target m e) ∧
      Encodes (pack (roundWithAccuracy Format.binary64 s m e acc)) s (M * 2 ^ target m e) := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, target m e = e + n := ⟨(target m e - e).toNat, by omega⟩
  have h1 := h.le
  have h2 := h.lt
  rw [hmm] at h1 h2
  obtain ⟨b1, b2⟩ := target_bounds hn hm h1 h2
  have e1 : (target m e - e).toNat = n := by omega
  obtain ⟨M, h3, h4⟩ := roundWithAccuracy_spec (s := s) he (by rw [e1]; exact h.shiftRight n) b1 b2
  have e2 : y / 2 ^ n * 2 ^ target m e = y * 2 ^ e := by
    have := two_pow_pos n
    rw [hn, two_zpow_add_nat]; grind
  rw [e2] at h3
  exact ⟨M, h3, h4⟩

theorem Rounds.of_accuracy {s : Sign} {m : Nat} {e : Int} {acc : Accuracy} {y : Rat} (he : e ≤ target m e)
    (hm : m ≠ 0 ∨ e ≤ -1074) (h : Ext (ExtendedMantissa.ofMantissaAndAccuracy m acc) y) (hmm :
      (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m) :
    Rounds (pack (roundWithAccuracy Format.binary64 s m e acc)) s (y * 2 ^ e) :=
  let ⟨M, h⟩ := rounds_accuracy he hm h hmm
  ⟨M, _, h⟩

theorem ext_exact (m : Nat) : Ext (ExtendedMantissa.ofMantissaAndAccuracy m .exact) m := by
  constructor
  · exact Rat.le_refl
  · show (m : Rat) < m + 1; grind
  · show false = true ↔ (m : Rat) + 1 / 2 ≤ m; simp only [Bool.false_eq_true, false_iff]; grind
  · show false = true ↔ (m : Rat) ≠ m ∧ _; simp

theorem Rounds.exact {s : Sign} {m : Nat} {e : Int} (he : e ≤ target m e) (hm : m ≠ 0) :
    Rounds (pack (roundWithAccuracy Format.binary64 s m e .exact)) s (m * 2 ^ e) :=
  .of_accuracy he (.inl hm) (ext_exact m) rfl

/-! ## Operations -/

theorem rounds_mul {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h : 2 ^ 52 ≤ m₁ * m₂) :
    Rounds (pack (UnpackedFloat.mul Format.binary64 (.finite .positive m₁ e₁ h₁) (.finite .positive m₂ e₂ h₂)))
      .positive (m₁ * 2 ^ e₁ * (m₂ * 2 ^ e₂)) := by
  have hm : m₁ * m₂ ≠ 0 := by omega
  have hl : 52 ≤ (m₁ * m₂).log2 := (Nat.le_log2 hm).2 h
  have := Rounds.exact (s := .positive) (m := m₁ * m₂) (e := e₁ + e₂) (by unfold target; omega) hm
  have e : ((m₁ * m₂ : Nat) : Rat) * 2 ^ (e₁ + e₂) = m₁ * 2 ^ e₁ * (m₂ * 2 ^ e₂) := by
    rw [Rat.zpow_add (by decide), Rat.natCast_mul]; grind
  rw [e] at this
  exact this

theorem ext_fraction {m k : Nat} (hk : 0 < k) :
    Ext (ExtendedMantissa.ofMantissaAndAccuracy (m / k) (accuracyOfFraction (m % k) k)) ((m : Rat) / k) ∧
      (ExtendedMantissa.ofMantissaAndAccuracy (m / k) (accuracyOfFraction (m % k) k)).mantissa = m / k := by
  have hk' : (0 : Rat) < k := natCast_lt.2 hk
  have hr : ((m % k : Nat) : Rat) < k := natCast_lt.2 (Nat.mod_lt _ hk)
  have h0 : (0 : Rat) ≤ (m % k : Nat) := natCast_le.2 (Nat.zero_le _)
  have hm : (m : Rat) / k = (m / k : Nat) + (m % k : Nat) / k := by
    have e := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod m k)
    rw [Rat.natCast_add, Rat.natCast_mul] at e
    grind
  have hf : ∀ z : Rat, z / k * k = z := fun z => by grind
  -- comparisons of the fraction are comparisons of `m % k`
  have c1 : (0 : Rat) ≤ (m % k : Nat) / k := by rw [← mul_le_mul_iff hk', hf]; grind
  have c2 : ((m % k : Nat) : Rat) / k < 1 := by rw [← Rat.mul_lt_mul_right hk', hf]; grind
  have c3 : (1 / 2 : Rat) ≤ (m % k : Nat) / k ↔ k ≤ 2 * (m % k) := by
    rw [← mul_le_mul_iff hk', hf, ← natCast_le, Rat.natCast_mul]
    have : ((2 : Nat) : Rat) = 2 := rfl
    grind
  have c4 : (m % k : Nat) / k = (1 / 2 : Rat) ↔ 2 * (m % k) = k := by
    rw [← Rat.natCast_inj, Rat.natCast_mul]
    have : ((2 : Nat) : Rat) = 2 := rfl
    have := hf (m % k : Nat)
    grind
  have c5 : (m % k : Nat) / k = (0 : Rat) ↔ m % k = 0 := by
    rw [← Rat.natCast_inj]
    have : ((0 : Nat) : Rat) = 0 := rfl
    have := hf (m % k : Nat)
    grind
  rw [hm]
  generalize m / k = a
  generalize ((m % k : Nat) : Rat) / k = z at *
  unfold accuracyOfFraction
  split
  · next h =>
    refine ⟨?_, rfl⟩
    rw [c5.2 h, show (a : Rat) + 0 = a by grind]
    exact ext_exact a
  · next h =>
    have hz := mt c5.1 h
    have F : ∀ {p : Prop}, ¬ p → (false = true ↔ p) := fun h => ⟨fun h => (nomatch h), fun h' => (h h').elim⟩
    have U : ∀ {p : Prop}, p → (true = true ↔ p) := fun h => ⟨fun _ => h, fun _ => rfl⟩
    cases hc : compare (2 * (m % k)) k with
    | lt =>
      have h1 := Nat.compare_eq_lt.1 hc
      have h2 : ¬ (1 / 2 : Rat) ≤ z := fun h => by have := c3.1 h; omega
      exact ⟨⟨by show (a : Rat) ≤ _; grind, by show _ < (a : Rat) + 1; grind,
        F (by show ¬ (a : Rat) + 1 / 2 ≤ _; grind), U (by show _ ≠ (a : Rat) ∧ _ ≠ (a : Rat) + 1 / 2; grind)⟩, rfl⟩
    | eq =>
      have h1 := Nat.compare_eq_eq.1 hc
      have h2 := c4.2 h1
      exact ⟨⟨by show (a : Rat) ≤ _; grind, by show _ < (a : Rat) + 1; grind,
        U (by show (a : Rat) + 1 / 2 ≤ _; grind), F (by show ¬ (_ ≠ (a : Rat) ∧ _ ≠ (a : Rat) + 1 / 2); grind)⟩, rfl⟩
    | gt =>
      have h1 := Nat.compare_eq_gt.1 hc
      have h2 := c3.2 (by omega)
      have h3 : z ≠ 1 / 2 := fun h => by have := c4.1 h; omega
      exact ⟨⟨by show (a : Rat) ≤ _; grind, by show _ < (a : Rat) + 1; grind,
        U (by show (a : Rat) + 1 / 2 ≤ _; grind), U (by show _ ≠ (a : Rat) ∧ _ ≠ (a : Rat) + 1 / 2; grind)⟩, rfl⟩

theorem rounds_div {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    Rounds (pack (UnpackedFloat.div Format.binary64 (.finite .positive m₁ e₁ h₁) (.finite .positive m₂ e₂ h₂)))
      .positive (m₁ * 2 ^ e₁ / (m₂ * 2 ^ e₂)) := by
  show Rounds (pack (roundWithAccuracy Format.binary64 (.positive / .positive) _ _ _)) _ _
  have hmb : Format.binary64.mantissaBits = 53 := by decide
  have hme : Format.binary64.minExponent = -1074 := by decide
  have ht : Format.binary64.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂) =
      max (m₁.log2 + e₁ - (m₂.log2 + e₂) - 53) (-1074) := by
    rw [Format.targetExponent, totalExponent, totalExponent, hmb, hme]; omega
  simp only [ht]
  generalize hE : min (e₁ - e₂) (max (m₁.log2 + e₁ - (m₂.log2 + e₂) - 53) (-1074)) = E
  obtain ⟨n, hn⟩ : ∃ n : Nat, e₁ - e₂ = E + n := ⟨(e₁ - e₂ - E).toNat, by omega⟩
  rw [show (e₁ - e₂ - E).toNat = n by omega, Nat.shiftLeft_eq]
  -- the quotient has enough digits
  have hQ : 2 ^ 52 ≤ m₁ * 2 ^ n / m₂ ∨ E ≤ -1074 := by
    by_cases hE' : E ≤ -1074
    · exact .inr hE'
    · left
      rw [Nat.le_div_iff_mul_le h₂]
      have h3 := Nat.log2_self_le (n := m₁) (by omega)
      have h4 := Nat.lt_log2_self (n := m₂)
      have h5 : 52 + (m₂.log2 + 1) ≤ m₁.log2 + n := by omega
      calc 2 ^ 52 * m₂ ≤ 2 ^ 52 * 2 ^ (m₂.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt h4)
        _ = 2 ^ (52 + (m₂.log2 + 1)) := (Nat.pow_add ..).symm
        _ ≤ 2 ^ (m₁.log2 + n) := Nat.pow_le_pow_right (by decide) h5
        _ = 2 ^ m₁.log2 * 2 ^ n := Nat.pow_add ..
        _ ≤ m₁ * 2 ^ n := Nat.mul_le_mul_right _ h3
  obtain ⟨h3, h4⟩ := ext_fraction (m := m₁ * 2 ^ n) h₂
  have h5 : E ≤ target (m₁ * 2 ^ n / m₂) E := by
    unfold target
    rcases hQ with h | h
    · have := (Nat.le_log2 (by omega)).2 h; omega
    · omega
  have h6 := Rounds.of_accuracy (s := .positive) h5 (hQ.imp (fun h => by omega) id) h3 h4
  have e : ((m₁ * 2 ^ n : Nat) : Rat) / m₂ * 2 ^ E = m₁ * 2 ^ e₁ / (m₂ * 2 ^ e₂) := by
    have h7 : (2 : Rat) ^ e₁ = 2 ^ n * 2 ^ E * 2 ^ e₂ := by
      rw [← two_zpow_add_nat, ← Rat.zpow_add (by decide)]; congr 1; omega
    have h8 := two_zpow_pos e₂
    have h9 : (0 : Rat) < m₂ := natCast_lt.2 h₂
    have h10 : (m₂ : Rat) * 2 ^ e₂ ≠ 0 := by have := Rat.mul_pos h9 h8; grind
    rw [h7, Rat.natCast_mul, natCast_two_pow]
    grind
  rw [e] at h6
  exact h6

/-! ## The conversion of a natural number -/

theorem shiftRight_succ (em : ExtendedMantissa) : ∀ n : Nat, em >>> (n + 1) = em.shiftRightOne >>> n
  | 0 => rfl
  | n + 1 => congrArg ExtendedMantissa.shiftRightOne (shiftRight_succ em n)

theorem or_one (Q : Nat) : Q ||| 1 = 2 * (Q / 2) + 1 := by
  have h1 : (Q ||| 1) / 2 = Q / 2 := by rw [Nat.or_div_two]; simp
  have h2 : (Q ||| 1) % 2 = 1 := by rw [Nat.or_mod_two_eq_one]; simp
  omega

/-- If the last bit of `Q` is set to stand for the rest of `q`, then from the second shift on nothing is lost. -/
theorem ext_rest {Q : Nat} {q : Rat} (h1 : (Q : Rat) < q) (h2 : q < Q + 1) (n : Nat) :
    Ext (ExtendedMantissa.ofMantissaAndAccuracy (Q ||| 1) .exact >>> (n + 2)) (q / 2 ^ (n + 2)) := by
  have h : Ext ⟨Q, decide ((Q : Rat) + 1 / 2 ≤ q), decide (q ≠ Q + 1 / 2)⟩ q := by
    constructor
    · exact Rat.le_of_lt h1
    · exact h2
    · exact decide_eq_true_iff
    · show decide _ = true ↔ q ≠ (Q : Rat) ∧ q ≠ (Q : Rat) + 1 / 2
      rw [decide_eq_true_iff]; grind
  have hr : (decide ((Q : Rat) + 1 / 2 ≤ q) || decide (q ≠ Q + 1 / 2)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; grind
  have e : ExtendedMantissa.ofMantissaAndAccuracy (Q ||| 1) .exact >>> (n + 2) =
      (⟨Q, decide ((Q : Rat) + 1 / 2 ≤ q), decide (q ≠ Q + 1 / 2)⟩ : ExtendedMantissa) >>> (n + 2) := by
    rw [shiftRight_succ, shiftRight_succ, shiftRight_succ, shiftRight_succ]
    congr 1
    have e1 := or_one Q
    have e2 : (Q ||| 1) / 2 = Q / 2 := by omega
    have e3 : ((Q ||| 1) % 2 != 0) = true := by rw [show (Q ||| 1) % 2 = 1 by omega]; rfl
    unfold ExtendedMantissa.shiftRightOne ExtendedMantissa.ofMantissaAndAccuracy
    simp only [hr, e2, e3, Bool.or_false, Bool.or_true]
  rw [e]; exact h.shiftRight (n + 2)

theorem ofNat_eq {N : Nat} (hN : N ≠ 0) : UnpackedFloat.ofNat Format.binary64 N =
    roundWithAccuracy Format.binary64 .positive (N <<< (0 - target N 0).toNat) (0 - (0 - target N 0).toNat) .exact := by
  unfold UnpackedFloat.ofNat UnpackedFloat.ofInt UnpackedFloat.normalize
  have : compare (N : Int) 0 = .gt := Int.compare_eq_gt.2 (by omega)
  rw [this]
  show UnpackedFloat.round _ _ (N : Int).toNat _ = _
  unfold UnpackedFloat.round decreaseExponent
  simp only [target_eq, Int.toNat_natCast]

theorem log2_shift {N : Nat} (hN : N ≠ 0) (a : Nat) : (N <<< a).log2 = N.log2 + a := by
  have hp := Nat.two_pow_pos a
  rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (by rw [Nat.mul_ne_zero_iff]; omega)]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hN)
  · rw [show N.log2 + a + 1 = N.log2 + 1 + a by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self hp

/-- A natural number as a float; the last bit may stand for what follows. -/
theorem rounds_nat {N : Nat} (hN : N ≠ 0) {q : Rat} (h : q = N ∨
    ∃ Q : Nat, N = Q ||| 1 ∧ 2 ^ 62 ≤ Q ∧ (Q : Rat) < q ∧ q < Q + 1) :
    ∃ M, Rounded q M (target N 0) ∧
      Encodes (pack (UnpackedFloat.ofNat Format.binary64 N)) .positive (M * 2 ^ target N 0) := by
  rw [ofNat_eq hN]
  rcases h with rfl | ⟨Q, hQ, hQ1, h1, h2⟩
  · generalize ha : (0 - target N 0).toNat = a
    have ht : target (N <<< a) (0 - a) = target N 0 := by unfold target; rw [log2_shift hN]; omega
    have h0 : N <<< a ≠ 0 := by
      rw [Nat.shiftLeft_eq, Nat.mul_ne_zero_iff]; have := Nat.two_pow_pos a; omega
    have := rounds_accuracy (s := .positive) (m := N <<< a) (e := 0 - a) (by omega) (.inl h0) (ext_exact _) rfl
    have e : ((N <<< a : Nat) : Rat) * 2 ^ (0 - (a : Int)) = N := by
      have h3 := two_zpow_add_nat (0 - a) a
      rw [show 0 - (a : Int) + a = 0 by omega, Rat.zpow_zero] at h3
      rw [Nat.shiftLeft_eq, Rat.natCast_mul, natCast_two_pow]; grind
    rwa [ht, e] at this
  · have hQ0 : Q ≠ 0 := by omega
    have hl : 62 ≤ Q.log2 := (Nat.le_log2 hQ0).2 hQ1
    have hN' : N.log2 = Q.log2 := by
      have e := or_one Q
      have h3 := Nat.log2_self_le hQ0
      have h4 := Nat.lt_log2_self (n := Q)
      rw [Nat.pow_succ] at h4
      rw [Nat.log2_eq_iff hN, Nat.pow_succ]
      omega
    have ht : target N 0 = target Q 0 := by unfold target; rw [hN']
    have ht2 : 10 ≤ target Q 0 := by unfold target; omega
    obtain ⟨n, hn⟩ : ∃ n : Nat, target Q 0 = 0 + ((n + 2 : Nat) : Int) := ⟨(target Q 0 - 2).toNat, by omega⟩
    obtain ⟨b1, b2⟩ := target_bounds hn (.inl hQ0) (Rat.le_of_lt h1) h2
    rw [← ht] at b2
    have e1 : (0 - target N 0).toNat = 0 := by omega
    have e2 : (target N 0 - 0).toNat = n + 2 := by omega
    obtain ⟨M, h3, h4⟩ := roundWithAccuracy_spec (s := .positive) (m := N) (e := 0) (acc := .exact)
      (y := q / 2 ^ (n + 2)) (by omega) (by rw [e2, hQ]; exact ext_rest h1 h2 n) b1 b2
    have e3 : q / 2 ^ (n + 2) * 2 ^ target N 0 = q := by
      have := two_pow_pos (n + 2)
      rw [ht, hn, two_zpow_add_nat, Rat.zpow_zero]; grind
    rw [e3] at h3
    rw [e1]
    exact ⟨M, h3, h4⟩

/-! ## A power of two as a factor -/

/-- A binary64 number is rounded to itself. -/
theorem Rounded.self {v : Rat} {M : Nat} {E : Int} (h : Rounded v M E) (hv : IsBinary64 v) : (M : Rat) * 2 ^ E = v := by
  refine Decidable.byContradiction fun hne => ?_
  have := (h.other hv (Ne.symm hne)).1
  simp only [Rat.abs] at this
  grind

theorem finite_congr {s : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'} (hm : m = m') (he : e = e') :
    UnpackedFloat.finite s m e h = .finite s m' e' h' := by subst hm he; rfl

theorem ofBits_power {k : Int} (h1 : -900 ≤ k) (h2 : k ≤ 900) :
    (Float.ofBits ((1023 - k).toNat.toUInt64 <<< 52)).toModel = pack (.finite .positive (2 ^ 52) (-k - 52) (by decide)) := by
  show pack (UnpackedFloat.unpack Format.binary64 ((1023 - k).toNat.toUInt64 <<< 52).toBitVec) = _
  congr 1
  generalize hu : (1023 - k).toNat = u
  have hb : Format.binary64.exponentBias = 1023 := by decide
  have hv : ((u.toUInt64 <<< 52).toBitVec).toNat = u * 2 ^ 52 := by
    show (u.toUInt64 <<< 52).toNat = _
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by show u < 2 ^ 64; omega), Nat.shiftLeft_eq]
    show u * 2 ^ 52 % 2 ^ 64 = _
    omega
  have e1 : (unpackExponent (spec := Format.binary64) (u.toUInt64 <<< 52).toBitVec).toNat = u := by
    unfold unpackExponent
    rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow]
    show u * 2 ^ 52 / 2 ^ 52 % 2 ^ 11 = u
    omega
  have e2 : unpackMantissa (spec := Format.binary64) (u.toUInt64 <<< 52).toBitVec = 0#52 := by
    rw [← BitVec.toNat_inj]
    unfold unpackMantissa
    rw [BitVec.extractLsb'_toNat, hv]
    show u * 2 ^ 52 >>> 0 % 2 ^ 52 = 0
    rw [Nat.shiftRight_zero]; omega
  have e3 : unpackSign (spec := Format.binary64) (u.toUInt64 <<< 52).toBitVec = 0#1 := by
    rw [← BitVec.toNat_inj]
    unfold unpackSign
    rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow]
    show u * 2 ^ 52 / 2 ^ 63 % 2 ^ 1 = 0
    omega
  unfold UnpackedFloat.unpack
  simp only [e2, e3, hb]
  rw [ite_eq_right, ite_eq_right]
  · exact finite_congr (by decide) (by rw [e1]; omega)
  · intro h; rw [← BitVec.toNat_inj, e1] at h; simp at h; omega
  · intro h; rw [← BitVec.toNat_inj, e1] at h; simp at h; omega

/-- The product with a power of two changes nothing: if the conversion of `w` rounds as `A`, the product rounds as `A · 2^(-k)`. -/
theorem rounds_product {w : UInt64} {k : Int} {A : Rat} (h1 : -900 ≤ k) (h2 : k ≤ 900)
    (h : ∃ M, Rounded A M (target w.toNat 0) ∧
      Encodes (pack (UnpackedFloat.ofNat Format.binary64 w.toNat)) .positive (M * 2 ^ target w.toNat 0)) :
    Rounds (w.toFloat * Float.ofBits ((1023 - k).toNat.toUInt64 <<< 52)).toModel .positive (A * 2 ^ (-k)) := by
  show Rounds (pack (UnpackedFloat.mul Format.binary64 (pack (UnpackedFloat.ofNat Format.binary64 w.toNat)).unpack
    (Float.toModel _).unpack)) _ _
  rw [ofBits_power h1 h2, unpack_pack_finite _ (by decide) (.inl (Nat.le_refl _)) (by omega) (by omega)]
  obtain ⟨M, h3, h4⟩ := h
  have hNl := w.toNat_lt
  generalize w.toNat = N at *
  have hl : N.log2 < 64 := log2_lt hNl (by decide)
  have ht : -52 ≤ target N 0 := by unfold target; omega
  have ht' : target N 0 ≤ 11 := by unfold target; omega
  generalize target N 0 = t at h3 h4 ht ht'
  obtain ⟨y, hy0, hy1, hy2, hy3, _, hy5⟩ := h3
  have hy3 : 2 ^ 52 ≤ y := hy3.resolve_right (by omega)
  have hM := hy5.le hy2
  have hM0 : 0 < M := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have := hy5.2.1
    rw [h] at this
    have e : ((0 : Nat) : Rat) = 0 := rfl
    have : (1 : Rat) < 2 ^ 52 := by decide +kernel
    grind
  have hMr : (0 : Rat) < M := natCast_lt.2 hM0
  have hpt := two_zpow_pos t
  -- the product is exact
  have hR : Rounded (A * 2 ^ (-k)) M (t - k) := by
    refine ⟨y, ?_, hy1, hy2, .inl hy3, by omega, hy5⟩
    rw [hy0, show t - k = t + -k by omega, Rat.zpow_add (by decide), Rat.mul_assoc]
  have hlt : ∀ {u : Int}, u ≤ 970 → (M : Rat) * 2 ^ u < 2 ^ 1024 := fun {u} hu => by
    have h5 := two_zpow_le hu
    have h6 : ((2 ^ 53 : Nat) : Rat) * 2 ^ (970 : Int) < 2 ^ 1024 := by decide +kernel
    have h7 := Rat.mul_le_mul_of_nonneg_right (natCast_le.2 hM) (Rat.le_of_lt (two_zpow_pos u))
    have h8 := Rat.mul_le_mul_of_nonneg_left h5 (show (0 : Rat) ≤ ((2 ^ 53 : Nat) : Rat) by decide +kernel)
    exact Std.lt_of_le_of_lt (Rat.le_trans h7 h8) h6
  have hb := (hR.even (hlt (by omega))).1
  rcases h4 with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨m, e, hm, hf, hm1, hm2, hm3, hm4, hx⟩
  · have := Rat.mul_pos hMr hpt; grind
  · exact absurd (hlt (u := t) (by omega)) (Rat.not_lt.2 h5)
  · rw [hf, unpack_pack_finite hm hm1 hm2 hm3 hm4]
    obtain ⟨M', E', h6, h7⟩ := rounds_mul (e₁ := e) (e₂ := -k - 52) hm (show 0 < 2 ^ 52 by decide)
      (Nat.le_mul_of_pos_left _ hm)
    have e1 : (m : Rat) * 2 ^ e * (((2 ^ 52 : Nat) : Rat) * 2 ^ (-k - 52)) = M * 2 ^ (t - k) := by
      have h8 := two_zpow_add_nat (-k - 52) 52
      rw [show -k - 52 + ((52 : Nat) : Int) = -k by omega] at h8
      rw [natCast_two_pow, ← h8, ← hx, show t - k = t + -k by omega, Rat.zpow_add (by decide), Rat.mul_assoc]
    rw [e1] at h6
    rw [h6.self hb] at h7
    exact ⟨M, _, hR, h7⟩

/-- `Q · 2^(-k)`, where with `rest` the number `Q` stands for an `A` between `Q` and `Q + 1`. -/
theorem rounds_scaled {Q : Nat} {rest : Bool} {k : Int} {A : Rat} (hQ : 0 < Q) (hQ' : Q < 2 ^ 64) (h1 : -900 ≤ k)
    (h2 : k ≤ 900) (h : rest = false ∧ A = Q ∨ rest = true ∧ 2 ^ 62 ≤ Q ∧ (Q : Rat) < A ∧ A < Q + 1) :
    Rounds (Internal.JsonNumber.scaled Q rest k).toModel .positive (A * 2 ^ (-k)) := by
  have e : Q.toUInt64.toNat = Q := UInt64.toNat_ofNat_of_lt' hQ'
  have e1 := or_one Q
  have e2 : (Q.toUInt64 ||| 1).toNat = Q ||| 1 := by rw [UInt64.toNat_or, e]; rfl
  unfold Internal.JsonNumber.scaled
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine rounds_product h1 h2 ?_
    show ∃ M, Rounded A M (target Q.toUInt64.toNat 0) ∧
      Encodes (pack (.ofNat _ Q.toUInt64.toNat)) _ (_ * 2 ^ target Q.toUInt64.toNat 0)
    rw [e]; exact rounds_nat (by omega) (.inl h)
  · refine rounds_product h1 h2 ?_
    show ∃ M, Rounded A M (target (Q.toUInt64 ||| 1).toNat 0) ∧
      Encodes (pack (.ofNat _ (Q.toUInt64 ||| 1).toNat)) _ (_ * 2 ^ target (Q.toUInt64 ||| 1).toNat 0)
    rw [e2]; exact rounds_nat (by omega) (.inr ⟨Q, rfl, h⟩)

/-- Two numbers between the same neighbouring multiples of 2^9 are rounded to the same float, if they have 63 or 64 binary digits:
then the numbers at which rounding changes are multiples of 2^9. -/
theorem Rounded.near {N M j : Nat} {A : Rat} {t : Int} (h : Rounded N M t) (ht : 10 ≤ t) (h1 : 512 * j < N)
    (h2 : N < 512 * (j + 1)) (h3 : ((512 * j : Nat) : Rat) < A) (h4 : A < (512 * (j + 1) : Nat)) : Rounded A M t := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, t = ((n + 10 : Nat) : Int) := ⟨(t - 10).toNat, by omega⟩
  have hp := two_pow_pos n
  have e : (2 : Rat) ^ ((n + 10 : Nat) : Int) = 1024 * 2 ^ n := by
    rw [Rat.zpow_natCast, two_pow_add, Rat.mul_comm, show (2 : Rat) ^ 10 = 1024 by decide +kernel]
  -- multiples of 2^9 compare with `A` as with `N`
  have cast : ∀ b : Int, ((512 * (b * (2 ^ n : Nat)) : Int) : Rat) = b * 512 * 2 ^ n := fun b => by
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, natCast_two_pow, show ((512 : Int) : Rat) = 512 from rfl]; grind
  have lo : ∀ b : Int, (b * 512 * 2 ^ n : Rat) ≤ N → (b * 512 * 2 ^ n : Rat) < A := fun b hb => by
    rw [← cast] at hb ⊢
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast] at hb
    refine Std.lt_of_le_of_lt ?_ h3
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]; omega
  have hi : ∀ b : Int, (N : Rat) ≤ b * 512 * 2 ^ n → A < (b * 512 * 2 ^ n : Rat) := fun b hb => by
    rw [← cast] at hb ⊢
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast] at hb
    refine Std.lt_of_lt_of_le h4 ?_
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]; omega
  obtain ⟨y, hy, hy0, hy1, hy2, hE, hn1, hn2, -⟩ := h
  have hy2 := hy2.resolve_right (by omega)
  have hc : (0 : Rat) < 1024 * 2 ^ n := by grind
  have i1 : (1 : Rat) = ((1 : Int) : Rat) := rfl
  have l1 := lo (2 * M - 1)
  have l2 := hi (2 * M + 1)
  have l3 := lo (2 ^ 53)
  have l4 := hi (2 ^ 54)
  rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, show ((2 : Int) : Rat) = 2 from rfl, ← i1] at l1
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, show ((2 : Int) : Rat) = 2 from rfl, ← i1] at l2
  rw [show (((2 ^ 53 : Int)) : Rat) = 2 * 2 ^ 52 by decide +kernel] at l3
  rw [show (((2 ^ 54 : Int)) : Rat) = 2 * 2 ^ 53 by decide +kernel] at l4
  rw [e] at hy
  have hA : A / (1024 * 2 ^ n) * (1024 * 2 ^ n) = A := by grind
  generalize A / (1024 * 2 ^ n) = z at hA
  have p1 := (mul_le_mul_iff hc).2 hn1
  have p2 := (mul_le_mul_iff hc).2 hn2
  have p3 := (mul_le_mul_iff hc).2 hy2
  have p4 := (mul_le_mul_iff hc).2 (Rat.le_of_lt hy1)
  have q1 : (M : Rat) - 1 / 2 < z := by rw [← Rat.mul_lt_mul_right hc]; grind
  have q2 : z < M + 1 / 2 := by rw [← Rat.mul_lt_mul_right hc]; grind
  have q3 : 2 ^ 52 < z := by rw [← Rat.mul_lt_mul_right hc]; grind
  have q4 : z < 2 ^ 53 := by rw [← Rat.mul_lt_mul_right hc]; grind
  exact ⟨z, by rw [e, hA], by grind, q4, .inl (Rat.le_of_lt q3), hE, Rat.le_of_lt q1, Rat.le_of_lt q2, by grind⟩

/-! ## Powers of ten -/

theorem ten_pow_pos (n : Nat) : (0 : Rat) < 10 ^ n := Rat.pow_pos (by decide)
theorem natCast_ten_pow (n : Nat) : ((10 ^ n : Nat) : Rat) = 10 ^ n := Rat.natCast_pow 10 n

theorem ten_zpow_neg (n : Nat) : (10 : Rat) ^ (-(n : Int)) = 1 / 10 ^ n := by
  rw [Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def, Rat.one_mul]

set_option exponentiation.threshold 1100 in
/-- The size of `10^n` as a power of two. -/
theorem log2_ten_pow {n : Nat} (h : n ≤ 250) : (10 ^ n).log2 ≤ 832 := by
  apply Nat.le_of_lt_succ
  refine (Nat.log2_lt (by have := Nat.pow_pos (n := n) (show 0 < 10 by decide); omega)).2 ?_
  calc 10 ^ n ≤ 10 ^ 250 := Nat.pow_le_pow_right (by decide) h
    _ < 2 ^ 833 := by decide +kernel

set_option exponentiation.threshold 1100 in
/-- **The fast path**: the same rounding as that of the exact number. -/
theorem rounds_nearestFloat {c : Nat} {x : Int} (hc : 0 < c) (hc' : c < 2 ^ 64) (hx : x.natAbs ≤ 250) :
    Rounds (Internal.JsonNumber.nearestFloat c x).toModel .positive (c * (10 : Rat) ^ x) := by
  have hl : c.log2 < 64 := log2_lt hc' (by decide)
  have hc0 : c ≠ 0 := by omega
  have hp := log2_ten_pow hx
  have hp0 : 0 < 10 ^ x.natAbs := Nat.pow_pos (by decide)
  have c1 := Nat.log2_self_le hc0
  have c2 := Nat.lt_log2_self (n := c)
  have p1 := Nat.log2_self_le (n := 10 ^ x.natAbs) (by omega)
  have p2 := Nat.lt_log2_self (n := 10 ^ x.natAbs)
  unfold Internal.JsonNumber.nearestFloat
  simp only [pow10_eq, log2_eq]
  split
  · next hneg =>
    generalize hn : x.natAbs = n at *
    obtain rfl : x = -(n : Int) := by omega
    rw [ten_zpow_neg]
    have hP := ten_pow_pos n
    have eP := natCast_ten_pow n
    generalize 10 ^ n = p at *
    generalize (10 : Rat) ^ n = P at *
    subst eP
    generalize hk : 63 + p.log2 - c.log2 = k
    rw [Nat.shiftLeft_eq]
    have lo : 2 ^ 62 ≤ c * 2 ^ k / p := by
      rw [Nat.le_div_iff_mul_le hp0]
      calc 2 ^ 62 * p ≤ 2 ^ 62 * 2 ^ (p.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt p2)
        _ = 2 ^ c.log2 * 2 ^ k := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ c * 2 ^ k := Nat.mul_le_mul_right _ c1
    have hi : c * 2 ^ k / p < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hp0]
      calc c * 2 ^ k < 2 ^ (c.log2 + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right c2 (Nat.two_pow_pos k)
        _ = 2 ^ 64 * 2 ^ p.log2 := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ 64 * p := Nat.mul_le_mul_left _ p1
    have key := rounds_scaled (Q := c * 2 ^ k / p) (rest := c * 2 ^ k / p * p != c * 2 ^ k) (k := (k : Int))
      (A := ((c * 2 ^ k : Nat) : Rat) / p) (by omega) hi (by omega) (by omega) (by
        have hdm := Nat.div_add_mod (c * 2 ^ k) p
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (c * 2 ^ k) hp0
        have e := congrArg (Nat.cast (R := Rat)) hdm
        rw [Rat.natCast_add, Rat.natCast_mul] at e
        have hf : ((c * 2 ^ k : Nat) : Rat) / p * p = (c * 2 ^ k : Nat) := by grind
        by_cases h0 : c * 2 ^ k % p = 0
        · left
          have e0 : ((0 : Nat) : Rat) = 0 := rfl
          refine ⟨by simp only [bne_eq_false_iff_eq]; omega, ?_⟩
          rw [h0, e0] at e
          grind
        · right
          refine ⟨by simp only [bne_iff_ne]; omega, lo, ?_, ?_⟩
          · have h3 := natCast_lt.2 (Nat.pos_of_ne_zero h0)
            have e0 : ((0 : Nat) : Rat) = 0 := rfl
            rw [← Rat.mul_lt_mul_right hP, hf]; grind
          · have h3 := natCast_lt.2 hml
            rw [← Rat.mul_lt_mul_right hP, hf]; grind)
    have e : ((c * 2 ^ k : Nat) : Rat) / p * 2 ^ (-(k : Int)) = c * (1 / p) := by
      have h3 := two_pow_pos k
      rw [Rat.natCast_mul, natCast_two_pow, Rat.zpow_neg, Rat.zpow_natCast]
      grind
    rwa [e] at key
  · next hpos =>
    generalize hn : x.natAbs = n at *
    obtain rfl : x = (n : Int) := by omega
    rw [Rat.zpow_natCast, ← natCast_ten_pow, ← Rat.natCast_mul]
    generalize 10 ^ n = p at *
    have ha0 : c * p ≠ 0 := by rw [Nat.mul_ne_zero_iff]; omega
    have a1 := Nat.log2_self_le ha0
    have a2 := Nat.lt_log2_self (n := c * p)
    have al : (c * p).log2 < 64 + 833 := by
      refine (Nat.log2_lt ha0).2 ?_
      calc c * p < 2 ^ 64 * p := Nat.mul_lt_mul_of_pos_right hc' hp0
        _ ≤ 2 ^ 64 * 2 ^ 833 := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_lt_of_le p2
            (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = 2 ^ (64 + 833) := (Nat.pow_add ..).symm
    generalize c * p = a at *
    split
    · next hb =>
      have key := rounds_scaled (Q := a) (rest := false) (k := 0) (A := a) (by omega)
        (Nat.lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by decide) (by omega))) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      rwa [show -(0 : Int) = 0 from rfl, Rat.zpow_zero, Rat.mul_one] at key
    · next hb =>
      generalize hk : a.log2 - 63 = k
      have hk0 := Nat.two_pow_pos k
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have lo : 2 ^ 63 ≤ a / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hk0, ← Nat.pow_add, show 63 + k = a.log2 by omega]; exact a1
      have hi : a / 2 ^ k < 2 ^ 64 := by
        rw [Nat.div_lt_iff_lt_mul hk0, ← Nat.pow_add, show 64 + k = a.log2 + 1 by omega]; exact a2
      have hK : (0 : Rat) < (2 ^ k : Nat) := natCast_lt.2 hk0
      have key := rounds_scaled (Q := a / 2 ^ k) (rest := a / 2 ^ k * 2 ^ k != a) (k := -(k : Int))
        (A := (a : Rat) / (2 ^ k : Nat)) (by omega) hi (by omega) (by omega) (by
          have hdm := Nat.div_add_mod a (2 ^ k)
          rw [Nat.mul_comm] at hdm
          have hml := Nat.mod_lt a hk0
          have e := congrArg (Nat.cast (R := Rat)) hdm
          rw [Rat.natCast_add, Rat.natCast_mul] at e
          have hf : (a : Rat) / (2 ^ k : Nat) * (2 ^ k : Nat) = a := by grind
          by_cases h0 : a % 2 ^ k = 0
          · left
            have e0 : ((0 : Nat) : Rat) = 0 := rfl
            refine ⟨by simp only [bne_eq_false_iff_eq]; omega, ?_⟩
            rw [h0, e0] at e
            grind
          · right
            refine ⟨by simp only [bne_iff_ne]; omega, by omega, ?_, ?_⟩
            · have h3 := natCast_lt.2 (Nat.pos_of_ne_zero h0)
              have e0 : ((0 : Nat) : Rat) = 0 := rfl
              rw [← Rat.mul_lt_mul_right hK, hf]; grind
            · have h3 := natCast_lt.2 hml
              rw [← Rat.mul_lt_mul_right hK, hf]; grind)
      have e : (a : Rat) / (2 ^ k : Nat) * 2 ^ (- -(k : Int)) = a := by
        rw [Int.neg_neg, Rat.zpow_natCast, natCast_two_pow]
        have h3 := two_pow_pos k
        grind
      rwa [e] at key

/-! ## Core's conversion -/

/-- The powers of ten that core keeps as floats are exact. -/
theorem exactPowers : ∀ i : Fin 23, ∃ m e, ∃ h : 0 < m,
    (Float.exactlyRepresentablePowersOfTen[i.val]'(by simp [Float.exactlyRepresentablePowersOfTen])).toModel.unpack =
      .finite .positive m e h ∧ 2 ^ 52 ≤ m ∧ (m : Rat) * 2 ^ e = 10 ^ i.val := by
  have key : ∀ i : Fin 23,
      (match (Float.exactlyRepresentablePowersOfTen[i.val]'(by
          simp [Float.exactlyRepresentablePowersOfTen])).toModel.unpack with
        | .finite .positive m e _ => decide (2 ^ 52 ≤ m) && decide ((m : Rat) * 2 ^ e = 10 ^ i.val)
        | _ => false) = true := by decide +kernel
  intro i
  have := key i
  split at this
  · next m e h he =>
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at this
    exact ⟨m, e, h, he, this⟩
  · cases this

/-- The final form: `f` has the sign `s`, and its absolute value is `q` rounded, or an infinity beyond the range. -/
@[expose] def Good (f : Float.Model) (s : Sign) (q : Rat) : Prop :=
  ((binary64Overflow : Rat) ≤ q ∧ f = pack (.infinity s)) ∨
    (q < binary64Overflow ∧ ∃ x, Encodes f s x ∧ x < 2 ^ 1024 ∧ IsNearestBinary64 x q ∧
      ∀ y, IsNearestBinary64 y q → y = x ∨ IsEvenBinary64 x)

theorem finite_lt {m : Nat} {e : Int} (h : m < 2 ^ 53) (h' : e ≤ 971) : (m : Rat) * 2 ^ e < 2 ^ 1024 := by
  have h5 := two_zpow_le h'
  have h6 : ((2 ^ 53 - 1 : Nat) : Rat) * 2 ^ (971 : Int) < 2 ^ 1024 := by decide +kernel
  have h7 := Rat.mul_le_mul_of_nonneg_right (natCast_le.2 (show m ≤ 2 ^ 53 - 1 by omega))
    (Rat.le_of_lt (two_zpow_pos e))
  have h8 := Rat.mul_le_mul_of_nonneg_left h5 (show (0 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) by decide +kernel)
  exact Std.lt_of_le_of_lt (Rat.le_trans h7 h8) h6

theorem Rounds.good {f : Float.Model} {s : Sign} {q : Rat} (h : Rounds f s q) : Good f s q := by
  obtain ⟨M, E, h1, h2⟩ := h
  have ho := h1.overflow_iff
  by_cases hx : 2 ^ 1024 ≤ (M : Rat) * 2 ^ E
  · refine .inl ⟨ho.1 hx, ?_⟩
    rcases h2 with ⟨h3, _⟩ | ⟨_, h3⟩ | ⟨m, e, _, _, h3, _, _, h4, h5⟩
    · rw [h3] at hx; exact absurd hx (by decide +kernel)
    · exact h3
    · rw [h5] at hx; exact absurd (finite_lt h3 h4) (Rat.not_lt.2 hx)
  · have hx' := Rat.not_le.1 hx
    exact .inr ⟨Rat.not_le.1 (mt ho.2 hx), _, h2, hx', h1.nearest hx'⟩

/-- A natural number below `2^53` is a float. -/
theorem toFloat_small {m : Nat} (h0 : 0 < m) (h : m < 2 ^ 53) : ∃ m' e, ∃ h' : 0 < m',
    m.toUInt64.toFloat.toModel.unpack = .finite .positive m' e h' ∧ (m' : Rat) * 2 ^ e = m := by
  show ∃ m' e, ∃ h' : 0 < m', (pack (UnpackedFloat.ofNat Format.binary64 m.toUInt64.toNat)).unpack = _ ∧ _
  rw [UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by omega)]
  obtain ⟨M, h1, h2⟩ := rounds_nat (by omega : m ≠ 0) (.inl rfl)
  have hb : IsBinary64 (m : Rat) := ⟨m, 0, by rw [Rat.zpow_zero, Rat.mul_one]; rfl, by omega, by decide, by decide⟩
  have hp : (0 : Rat) < m := natCast_lt.2 h0
  rw [h1.self hb] at h2
  rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨m', e, h', hf, h3, h4, h5, h6, h7⟩
  · grind
  · have := finite_lt (e := 0) h (by decide)
    rw [Rat.zpow_zero, Rat.mul_one] at this
    exact absurd this (Rat.not_lt.2 h3)
  · exact ⟨m', e, h', by rw [hf, unpack_pack_finite h' h3 h4 h5 h6], h7.symm⟩

theorem two_pow_le_ten_pow (n : Nat) : 2 ^ n ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n

set_option exponentiation.threshold 1100 in
/-- What core's conversion computes, for a positive number. -/
theorem good_ofScientific {m : Nat} (h0 : 0 < m) (x : Int) :
    Good (Float.ofScientific m (decide (x < 0)) x.natAbs).toModel .positive (m * (10 : Rat) ^ x) := by
  unfold Float.ofScientific
  split
  · next h =>
    -- both operands are exact
    obtain ⟨m₁, e₁, h₁, hm, hv⟩ := toFloat_small h0 h.1
    obtain ⟨m₂, e₂, h₂, hp, hp', hw⟩ := exactPowers ⟨x.natAbs, by omega⟩
    simp only at hp hw
    apply Rounds.good
    by_cases hx : x < 0
    · simp only [hx, decide_true, ite_true]
      show Rounds (pack (UnpackedFloat.div Format.binary64 (Float.toModel _).unpack (Float.toModel _).unpack)) _ _
      rw [hm, hp]
      have := rounds_div (e₁ := e₁) (e₂ := e₂) h₁ h₂
      rw [hv, hw] at this
      obtain ⟨n, rfl⟩ : ∃ n : Nat, x = -(n : Int) := ⟨x.natAbs, by omega⟩
      rw [ten_zpow_neg]
      rw [Int.natAbs_neg, Int.natAbs_natCast] at this
      rwa [show (m : Rat) * (1 / 10 ^ n) = m / 10 ^ n by have := ten_pow_pos n; grind]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      show Rounds (pack (UnpackedFloat.mul Format.binary64 (Float.toModel _).unpack (Float.toModel _).unpack)) _ _
      rw [hm, hp]
      have := rounds_mul (e₁ := e₁) (e₂ := e₂) h₁ h₂ (Nat.le_trans hp' (Nat.le_mul_of_pos_left _ h₁))
      rw [hv, hw] at this
      obtain ⟨n, rfl⟩ : ∃ n : Nat, x = (n : Int) := ⟨x.natAbs, by omega⟩
      rwa [Rat.zpow_natCast]
  · have hE : (if decide (x < 0) = true then Int.negOfNat x.natAbs else Int.ofNat x.natAbs) = x := by
      by_cases hx : x < 0
      · simp only [hx, decide_true, ite_true, Int.negOfNat_eq]
        show -(x.natAbs : Int) = x; omega
      · simp only [hx, decide_false, Bool.false_eq_true, ite_false]; show (x.natAbs : Int) = x; omega
    simp only [hE]
    show Good (pack (UnpackedFloat.ofScientific Format.binary64 m x)) _ _
    have hm0 : (0 : Rat) < m := natCast_lt.2 h0
    have hmb : Format.binary64.mantissaBits = 53 := by decide
    unfold UnpackedFloat.ofScientific
    rw [dite_eq_right (by omega)]
    split
    · next hbig =>
      have hbig : 2048 < x := hbig
      obtain ⟨n, rfl⟩ : ∃ n : Nat, x = (n : Int) := ⟨x.natAbs, by omega⟩
      refine .inl ⟨?_, rfl⟩
      rw [Rat.zpow_natCast, ← natCast_ten_pow, ← Rat.natCast_mul, natCast_le]
      calc binary64Overflow ≤ 2 ^ 1024 := Nat.sub_le _ _
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 10 ^ n := two_pow_le_ten_pow n
        _ ≤ m * 10 ^ n := Nat.le_mul_of_pos_left _ h0
    · split
      · next hsmall =>
        have hsmall : x < -((2048 : Int) + m.log2) := hsmall
        obtain ⟨n, rfl⟩ : ∃ n : Nat, x = -(n : Int) := ⟨x.natAbs, by omega⟩
        apply Rounds.good
        refine ⟨0, -1074, ⟨m / 10 ^ n * 2 ^ 1074, ?_, ?_, ?_, .inr rfl, by decide, ?_⟩, .inl ⟨Rat.zero_mul _, rfl⟩⟩
        all_goals have hP := ten_pow_pos n
        all_goals have h2 : (0 : Rat) < 2 ^ 1074 := two_pow_pos _
        · rw [ten_zpow_neg, show (-1074 : Int) = -((1074 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]
          grind
        all_goals
          have hle : (m : Rat) / 10 ^ n * 2 ^ 1074 ≤ 1 / 2 := by
            have h3 : m * 2 ^ 1075 ≤ 10 ^ n := by
              calc m * 2 ^ 1075 ≤ 2 ^ (m.log2 + 1) * 2 ^ 1075 := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self)
                _ = 2 ^ (m.log2 + 1 + 1075) := (Nat.pow_add ..).symm
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
                _ ≤ 10 ^ n := two_pow_le_ten_pow n
            have h4 := natCast_le.2 h3
            rw [Rat.natCast_mul, natCast_two_pow, natCast_ten_pow, show 1075 = 1074 + 1 from rfl, Rat.pow_succ] at h4
            have hw : (m : Rat) / 10 ^ n * 10 ^ n = m := by grind
            rw [← mul_le_mul_iff hP]
            generalize (2 : Rat) ^ 1074 = z at *
            generalize (m : Rat) / 10 ^ n = w at *
            rw [← hw] at h4
            grind
          have hge : 0 ≤ (m : Rat) / 10 ^ n * 2 ^ 1074 := by
            refine Rat.mul_nonneg ?_ (Rat.le_of_lt h2)
            rw [← mul_le_mul_iff hP]; grind
        · exact hge
        · have : (1 : Rat) / 2 < 2 ^ 53 := by decide +kernel
          exact Std.lt_of_le_of_lt hle this
        · have e : ((0 : Nat) : Rat) = 0 := rfl
          refine ⟨?_, ?_, fun _ => rfl⟩ <;> rw [e]
          · generalize (m : Rat) / 10 ^ n * 2 ^ 1074 = z at *; grind
          · generalize (m : Rat) / 10 ^ n * 2 ^ 1074 = z at *; grind
      · apply Rounds.good
        split
        · next hx =>
          obtain ⟨n, rfl⟩ : ∃ n : Nat, x = (n : Int) := ⟨x.natAbs, by omega⟩
          have hP : 0 < 10 ^ n := Nat.pow_pos (by decide)
          have h3 : 2 ^ 52 ≤ m <<< 53 * 10 ^ n := by
            rw [Nat.shiftLeft_eq]
            calc 2 ^ 52 ≤ 1 * 2 ^ 53 := by decide
              _ ≤ m * 2 ^ 53 := Nat.mul_le_mul_right _ h0
              _ ≤ m * 2 ^ 53 * 10 ^ n := Nat.le_mul_of_pos_right _ hP
          have := rounds_mul (m₁ := m <<< 53) (m₂ := 10 ^ n) (e₁ := -(53 : Nat)) (e₂ := 0)
            (by rw [Nat.shiftLeft_eq]; omega) hP h3
          have e : ((m <<< 53 : Nat) : Rat) * 2 ^ (-((53 : Nat) : Int)) * (((10 ^ n : Nat) : Rat) * 2 ^ (0 : Int)) =
              m * (10 : Rat) ^ (n : Int) := by
            rw [Nat.shiftLeft_eq, Rat.natCast_mul, natCast_two_pow, natCast_ten_pow, Rat.zpow_neg, Rat.zpow_natCast,
              Rat.zpow_natCast, Rat.zpow_zero]
            have := two_pow_pos 53
            generalize (2 : Rat) ^ 53 = z at *
            grind
          rw [e] at this
          exact this
        · next hx =>
          obtain ⟨n, rfl⟩ : ∃ n : Nat, x = -(n : Int) := ⟨x.natAbs, by omega⟩
          have hP : 0 < 10 ^ n := Nat.pow_pos (by decide)
          have := rounds_div (m₁ := m) (m₂ := 10 ^ n) (e₁ := 0) (e₂ := 0) h0 hP
          rw [Rat.zpow_zero, Rat.mul_one, Rat.mul_one, natCast_ten_pow] at this
          rw [ten_zpow_neg, show (m : Rat) * (1 / 10 ^ n) = m / 10 ^ n by have := ten_pow_pos n; grind]
          simp only [Int.neg_neg, Int.toNat_natCast]
          exact this

/-! ## Coefficients of any size -/

/-- As `rounds_nat`, for a mantissa whose last bit stands for what follows, with an exponent. -/
theorem rounds_rest {Q : Nat} {e : Int} {q : Rat} (hQ : 2 ^ 62 ≤ Q) (h1 : (Q : Rat) < q) (h2 : q < Q + 1) :
    Rounds (pack (roundWithAccuracy Format.binary64 .positive (Q ||| 1) e .exact)) .positive (q * 2 ^ e) := by
  have hQ0 : Q ≠ 0 := by omega
  have hl : 62 ≤ Q.log2 := (Nat.le_log2 hQ0).2 hQ
  have hN : (Q ||| 1).log2 = Q.log2 := by
    have e := or_one Q
    have h3 := Nat.log2_self_le hQ0
    have h4 := Nat.lt_log2_self (n := Q)
    rw [Nat.pow_succ] at h4
    rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
    omega
  have ht : target (Q ||| 1) e = target Q e := by unfold target; rw [hN]
  have ht2 : e + 10 ≤ target Q e := by unfold target; omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, target Q e = e + ((n + 2 : Nat) : Int) := ⟨(target Q e - e - 2).toNat, by omega⟩
  obtain ⟨b1, b2⟩ := target_bounds hn (.inl hQ0) (Rat.le_of_lt h1) h2
  rw [← ht] at b2
  have e2 : (target (Q ||| 1) e - e).toNat = n + 2 := by omega
  obtain ⟨M, h3, h4⟩ := roundWithAccuracy_spec (s := .positive) (m := Q ||| 1) (e := e) (acc := .exact)
    (y := q / 2 ^ (n + 2)) (by omega) (by rw [e2]; exact ext_rest h1 h2 n) b1 b2
  have e3 : q / 2 ^ (n + 2) * 2 ^ target (Q ||| 1) e = q * 2 ^ e := by
    have := two_pow_pos (n + 2)
    rw [ht, hn, two_zpow_add_nat]; grind
  rw [e3] at h3
  exact ⟨M, _, h3, h4⟩

/-- `cutFloat` rounds once. -/
theorem rounds_cutFloat {q : Nat} {rest : Bool} {k : Int} {A : Rat} (hq : 2 ^ 62 ≤ q ∨ 0 < q ∧ k = 0)
    (h : rest = false ∧ A = q ∨ rest = true ∧ 2 ^ 62 ≤ q ∧ (q : Rat) < A ∧ A < q + 1) :
    Rounds (Internal.JsonNumber.cutFloat q rest k).toModel .positive (A * 2 ^ (-k)) := by
  have hq0 : q ≠ 0 := by omega
  unfold Internal.JsonNumber.cutFloat
  simp only [log2_eq]
  generalize hs : q.log2 - 63 = s
  have hs0 := Nat.two_pow_pos s
  have hS : (0 : Rat) < 2 ^ s := two_pow_pos s
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have q1 := Nat.log2_self_le hq0
  have q2 := Nat.lt_log2_self (n := q)
  -- the 64 bits that are kept
  obtain ⟨r, hr⟩ : ∃ r, r = q / 2 ^ s := ⟨_, rfl⟩
  rw [← hr]
  have hi : r < 2 ^ 64 := by
    rw [hr, Nat.div_lt_iff_lt_mul hs0, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by omega))
  have lo : 2 ^ 62 ≤ q → 2 ^ 62 ≤ r := by
    intro h62
    rw [hr, Nat.le_div_iff_mul_le hs0, ← Nat.pow_add]
    have : 62 ≤ q.log2 := (Nat.le_log2 hq0).2 h62
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) q1
  have small : ¬ 2 ^ 62 ≤ q → s = 0 := by
    intro h62
    have := (Nat.log2_lt hq0).2 (Nat.not_le.1 h62)
    omega
  have hr0 : 0 < r := by
    by_cases h62 : 2 ^ 62 ≤ q
    · have := lo h62; omega
    · rw [small h62, Nat.pow_zero, Nat.div_one] at hr; omega
  have hdm : r * 2 ^ s + q % 2 ^ s = q := by rw [hr, Nat.mul_comm]; exact Nat.div_add_mod ..
  have hml := Nat.mod_lt q hs0
  have hdm' : (r : Rat) * 2 ^ s + (q % 2 ^ s : Nat) = q := by
    rw [← natCast_two_pow, ← Rat.natCast_mul, ← Rat.natCast_add, hdm]
  have hml' : ((q % 2 ^ s : Nat) : Rat) + 1 ≤ 2 ^ s := by
    have := natCast_le.2 (show q % 2 ^ s + 1 ≤ 2 ^ s from hml)
    rwa [Rat.natCast_add, natCast_two_pow] at this
  have hm0 : (0 : Rat) ≤ (q % 2 ^ s : Nat) := natCast_le.2 (Nat.zero_le _)
  obtain ⟨B, hB⟩ : ∃ B : Rat, A = B * 2 ^ s := ⟨A / 2 ^ s, by grind⟩
  have key : (rest || r * 2 ^ s != q) = false ∧ B = r ∨
      (rest || r * 2 ^ s != q) = true ∧ 2 ^ 62 ≤ r ∧ (r : Rat) < B ∧ B < r + 1 := by
    have up : B * 2 ^ s < (r + 1) * 2 ^ s → B < r + 1 := (Rat.mul_lt_mul_right hS).1
    have dn : (r : Rat) * 2 ^ s < B * 2 ^ s → (r : Rat) < B := (Rat.mul_lt_mul_right hS).1
    by_cases hz : q % 2 ^ s = 0
    · have e1 : (r * 2 ^ s != q) = false := by rw [bne_eq_false_iff_eq]; omega
      have e0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [hz, e0] at hdm' hml'
      rcases h with ⟨rfl, hA⟩ | ⟨rfl, h1, h2, h3⟩
      · refine .inl ⟨by rw [e1]; rfl, ?_⟩
        have : B * 2 ^ s = r * 2 ^ s := by grind
        grind
      · exact .inr ⟨rfl, lo h1, dn (by grind), up (by grind)⟩
    · have e1 : (r * 2 ^ s != q) = true := by rw [bne_iff_ne]; omega
      have h62 : 2 ^ 62 ≤ q := by
        refine Classical.byContradiction fun h62 => hz ?_
        rw [small h62, Nat.pow_zero, Nat.mod_one]
      have hm1 : (1 : Rat) ≤ (q % 2 ^ s : Nat) := natCast_le (a := 1).2 (Nat.pos_of_ne_zero hz)
      refine .inr ⟨by rw [e1, Bool.or_true], lo h62, dn ?_, up ?_⟩
      · rcases h with ⟨_, hA⟩ | ⟨_, _, h2, h3⟩ <;> grind
      · rcases h with ⟨_, hA⟩ | ⟨_, _, h2, h3⟩ <;> grind
  have hval : A * 2 ^ (-k) = B * 2 ^ (-(k - (s : Int))) := by
    rw [hB, show -(k - (s : Int)) = -k + (s : Nat) by omega, two_zpow_add_nat]; grind
  rw [hval]
  generalize (rest || r * 2 ^ s != q) = rest' at key
  split
  · next hk => exact rounds_scaled hr0 hi hk.1 hk.2 key
  · next hk =>
    have h62 : 2 ^ 62 ≤ q := by
      refine Classical.byContradiction fun h62 => hk ?_
      have := small h62
      have := (hq.resolve_left h62).2
      omega
    show Rounds (pack (roundWithAccuracy Format.binary64 .positive (if rest' then r ||| 1 else r) (-(k - (s : Int))) .exact)) _ _
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2, h3⟩
    · have := lo h62
      have hl : 62 ≤ r.log2 := (Nat.le_log2 (by omega)).2 this
      exact Rounds.exact (m := r) (by unfold target; omega) (by omega)
    · exact rounds_rest h1 h2 h3

/-- **Any coefficient**: the same rounding as that of the exact number. -/
theorem good_anyFloat {c : Nat} (hc : 0 < c) (x : Int) :
    Good (Internal.JsonNumber.anyFloat c x).toModel .positive (c * (10 : Rat) ^ x) := by
  have hc0 : c ≠ 0 := by omega
  unfold Internal.JsonNumber.anyFloat
  simp only [pow10_eq, log2_eq]
  split
  · next hx =>
    refine .inl ⟨?_, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : Nat, x = (n : Int) := ⟨x.natAbs, by omega⟩
    rw [Rat.zpow_natCast, ← natCast_ten_pow, ← Rat.natCast_mul, natCast_le]
    calc binary64Overflow ≤ 10 ^ 309 := by decide +kernel
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ c * 10 ^ n := Nat.le_mul_of_pos_left _ hc
  split
  · next hx =>
    obtain ⟨n, rfl⟩ : ∃ n : Nat, x = (n : Int) := ⟨x.natAbs, by omega⟩
    rw [Rat.zpow_natCast, ← natCast_ten_pow, ← Rat.natCast_mul, Int.toNat_natCast]
    have := rounds_cutFloat (q := c * 10 ^ n) (rest := false) (k := 0)
      (.inr ⟨Nat.mul_pos hc (Nat.pow_pos (by decide)), rfl⟩) (.inl ⟨rfl, rfl⟩)
    rw [show -(0 : Int) = 0 from rfl, Rat.zpow_zero, Rat.mul_one] at this
    exact this.good
  · next hx =>
    split
    · have := good_ofScientific hc x
      rwa [decide_eq_true (by omega : x < 0)] at this
    · apply Rounds.good
      generalize hn : x.natAbs = n
      obtain rfl : x = -(n : Int) := by omega
      rw [ten_zpow_neg]
      have hP := ten_pow_pos n
      have eP := natCast_ten_pow n
      have hp0 : 0 < 10 ^ n := Nat.pow_pos (by decide)
      have c1 := Nat.log2_self_le hc0
      have p2 := Nat.lt_log2_self (n := 10 ^ n)
      generalize 10 ^ n = p at *
      generalize (10 : Rat) ^ n = P at *
      subst eP
      generalize hk : 63 + p.log2 - c.log2 = k
      rw [Nat.shiftLeft_eq]
      have lo : 2 ^ 62 ≤ c * 2 ^ k / p := by
        rw [Nat.le_div_iff_mul_le hp0]
        calc 2 ^ 62 * p ≤ 2 ^ 62 * 2 ^ (p.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt p2)
          _ = 2 ^ (62 + (p.log2 + 1)) := (Nat.pow_add ..).symm
          _ ≤ 2 ^ (c.log2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ c.log2 * 2 ^ k := Nat.pow_add ..
          _ ≤ c * 2 ^ k := Nat.mul_le_mul_right _ c1
      have key := rounds_cutFloat (q := c * 2 ^ k / p) (rest := c * 2 ^ k / p * p != c * 2 ^ k) (k := (k : Int))
        (A := ((c * 2 ^ k : Nat) : Rat) / p) (.inl lo) (by
          have hdm := Nat.div_add_mod (c * 2 ^ k) p
          rw [Nat.mul_comm] at hdm
          have hml := Nat.mod_lt (c * 2 ^ k) hp0
          have e := congrArg (Nat.cast (R := Rat)) hdm
          rw [Rat.natCast_add, Rat.natCast_mul] at e
          have hf : ((c * 2 ^ k : Nat) : Rat) / p * p = (c * 2 ^ k : Nat) := by grind
          by_cases h0 : c * 2 ^ k % p = 0
          · left
            have e0 : ((0 : Nat) : Rat) = 0 := rfl
            refine ⟨by simp only [bne_eq_false_iff_eq]; omega, ?_⟩
            rw [h0, e0] at e
            grind
          · right
            refine ⟨by simp only [bne_iff_ne]; omega, lo, ?_, ?_⟩
            · have h3 := natCast_lt.2 (Nat.pos_of_ne_zero h0)
              have e0 : ((0 : Nat) : Rat) = 0 := rfl
              rw [← Rat.mul_lt_mul_right hP, hf]; grind
            · have h3 := natCast_lt.2 hml
              rw [← Rat.mul_lt_mul_right hP, hf]; grind)
      have e : ((c * 2 ^ k : Nat) : Rat) / p * 2 ^ (-(k : Int)) = c * (1 / p) := by
        have h3 := two_pow_pos k
        rw [Rat.natCast_mul, natCast_two_pow, Rat.zpow_neg, Rat.zpow_natCast]
        grind
      rwa [e] at key

end JsonLib.Internal

namespace JsonLib

open JsonSpec Internal Float.Model Float.Model.UnpackedFloat

/-- The number that a float stands for; `none` for the infinities and for NaN ("not a number"). Both zeros stand for
0. -/
@[expose] def floatValue (f : Float) : Option Rat :=
  match f.toModel.unpack with
  | .zero _ => some 0
  | .finite s m e _ => some ((s.apply m : Int) * (2 : Rat) ^ e)
  | .infinity _ | .notANumber => none

/-- The table: the word is `10^(i - 250)`, scaled by a power of two to 64 binary digits and rounded down. -/
theorem powerWord_spec {i : Nat} (hi : i ≤ 500) :
    ∃ e : Int, ((Internal.JsonNumber.powerExponent i : Nat) : Int) = 961 + e ∧ -833 ≤ e ∧ e ≤ 832 ∧
    (Internal.JsonNumber.powerWord i).toNat < 2 ^ 64 ∧ 2 ^ 63 ≤ (Internal.JsonNumber.powerWord i).toNat ∧
    ((Internal.JsonNumber.powerWord i).toNat : Rat) ≤ 10 ^ ((i : Int) - 250) * 2 ^ (63 - e) ∧
    (10 : Rat) ^ ((i : Int) - 250) * 2 ^ (63 - e) < (Internal.JsonNumber.powerWord i).toNat + 1 := by
  generalize hn : i - 250 + (250 - i) = n
  have hp := log2_ten_pow (n := n) (by omega)
  have hp0 : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have p1 := Nat.log2_self_le (n := 10 ^ n) (by omega)
  have p2 := Nat.lt_log2_self (n := 10 ^ n)
  have hP := ten_pow_pos n
  have eP := natCast_ten_pow n
  -- what division gives, for the quotient `t` of `a` and `b`
  have key : ∀ {a b : Nat} {v : Rat}, 0 < b → b * 2 ^ 63 ≤ a → a < b * 2 ^ 64 → v * b = a →
      (a / b).toUInt64.toNat < 2 ^ 64 ∧ 2 ^ 63 ≤ (a / b).toUInt64.toNat ∧ ((a / b).toUInt64.toNat : Rat) ≤ v ∧
        v < (a / b).toUInt64.toNat + 1 := fun {a b v} hb h1 h2 h3 => by
    have h4 : a / b < 2 ^ 64 := by rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]; exact h2
    rw [UInt64.toNat_ofNat_of_lt' h4]
    have hB : (0 : Rat) < b := natCast_lt.2 hb
    refine ⟨h4, (Nat.le_div_iff_mul_le hb).2 (by rwa [Nat.mul_comm]), ?_, ?_⟩
    · rw [← mul_le_mul_iff hB, h3, ← Rat.natCast_mul]; exact natCast_le.2 (Nat.div_mul_le_self a b)
    · rw [← Rat.mul_lt_mul_right hB, h3, show ((a / b : Nat) : Rat) + 1 = (a / b + 1 : Nat) from (Rat.natCast_add ..).symm,
        ← Rat.natCast_mul]
      exact natCast_lt.2 ((Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _))
  unfold Internal.JsonNumber.powerWord Internal.JsonNumber.powerExponent
  simp only [hn]
  split
  · next h =>
    refine ⟨(10 ^ n).log2, by omega, by omega, by omega, ?_⟩
    rw [show (i : Int) - 250 = (n : Int) by omega, Rat.zpow_natCast, ← eP, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    generalize (10 ^ n).log2 = l at *
    generalize 10 ^ n = p at *
    refine key (Nat.two_pow_pos l) ?_ ?_ ?_
    · exact Nat.mul_le_mul_right _ p1
    · rw [Nat.pow_succ] at p2; omega
    · have := two_zpow_add_nat (63 - (l : Int)) l
      rw [show 63 - (l : Int) + (l : Int) = ((63 : Nat) : Int) by omega, Rat.zpow_natCast] at this
      rw [Rat.natCast_mul, natCast_two_pow, natCast_two_pow]; grind
  · next h =>
    have hlt : 2 ^ (10 ^ n).log2 < 10 ^ n := by
      refine Nat.lt_of_le_of_ne p1 fun h => ?_
      have h5 : 5 ∣ 2 ^ (10 ^ n).log2 := by
        rw [h]; exact Nat.dvd_trans (by decide) (Nat.pow_dvd_pow 10 (show 1 ≤ n by omega))
      have h6 := (Nat.Coprime.pow_right (10 ^ n).log2 (show Nat.Coprime 5 2 by decide)).eq_one_of_dvd h5
      omega
    refine ⟨-((10 ^ n).log2 : Int) - 1, by omega, by omega, by omega, ?_⟩
    rw [show (i : Int) - 250 = -(n : Int) by omega, ten_zpow_neg, ← eP, Nat.shiftLeft_eq, Nat.one_mul]
    generalize (10 ^ n).log2 = l at *
    generalize 10 ^ n = p at *
    have hQ : (0 : Rat) < p := natCast_lt.2 hp0
    refine key hp0 ?_ ?_ ?_
    · rw [Nat.pow_add, Nat.pow_succ 2 63]; rw [Nat.pow_succ] at p2; omega
    · rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right hlt (by decide)
    · rw [show 63 - (-(l : Int) - 1) = ((64 + l : Nat) : Int) by omega, Rat.zpow_natCast, natCast_two_pow]; grind

/-- The exact number lies from `q` to `q + 2`, where `q` is the upper half of the product of `u` and a word `t` of the table. -/
theorem product_bounds {u t : Nat} {v : Rat} (hu : u < 2 ^ 64) (h1 : (t : Rat) ≤ v) (h2 : v < t + 1) :
    ((u * t / 2 ^ 64 : Nat) : Rat) ≤ u * v / 2 ^ 64 ∧ (u : Rat) * v / 2 ^ 64 < (u * t / 2 ^ 64 + 2 : Nat) := by
  have h64 : (0 : Rat) < 2 ^ 64 := two_pow_pos 64
  have e64 := natCast_two_pow 64
  have hu0 : (0 : Rat) ≤ u := natCast_le.2 (Nat.zero_le u)
  have hd : (u : Rat) * v / 2 ^ 64 * 2 ^ 64 = u * v := by grind
  have a1 := Rat.mul_le_mul_of_nonneg_left h1 hu0
  have a2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h2) hu0
  have a3 := natCast_le.2 (Nat.div_mul_le_self (u * t) (2 ^ 64))
  have a4 : u * t + u < (u * t / 2 ^ 64 + 2) * 2 ^ 64 := by omega
  have a4 := natCast_lt.2 a4
  rw [Rat.natCast_mul, Rat.natCast_mul, e64] at a3
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, e64] at a4
  constructor
  · rw [← mul_le_mul_iff h64, hd]; grind
  · rw [← Rat.mul_lt_mul_right h64, hd]; grind

/-- One product of words rounds as the exact number. -/
theorem rounds_wordFloat {c : Nat} {x : Int} (hc : 0 < c) (hc' : c < 2 ^ 64) (hx : x.natAbs ≤ 250) :
    Rounds (Internal.JsonNumber.wordFloat c x).toModel .positive (c * (10 : Rat) ^ x) := by
  have hl : c.log2 < 64 := log2_lt hc' (by decide)
  have c1 := Nat.log2_self_le (n := c) (by omega)
  have c2 := Nat.lt_log2_self (n := c)
  have ec : c.toUInt64.toNat = c := UInt64.toNat_ofNat_of_lt' hc'
  obtain ⟨i, hi⟩ : ∃ i, (x + 250).toNat = i := ⟨_, rfl⟩
  obtain rfl : x = (i : Int) - 250 := by omega
  unfold Internal.JsonNumber.wordFloat
  simp only [hi, logWord_eq, ec]
  split
  · next h0 =>
    -- the conversion of an integer
    obtain ⟨M, r1, r2⟩ := rounds_nat (N := c) (by omega) (.inl rfl)
    refine ⟨M, target c 0, ?_, ?_⟩
    · rw [h0, Rat.zpow_zero, Rat.mul_one]; exact r1
    · show Encodes (pack (UnpackedFloat.ofNat Format.binary64 c.toUInt64.toNat)) _ _
      rw [ec]; exact r2
  split
  case isFalse => exact rounds_nearestFloat hc hc' hx
  next hq =>
  obtain ⟨e, he, e3, e4, t1, t2, t3, t4⟩ := powerWord_spec (i := i) (by omega)
  generalize Internal.JsonNumber.powerWord i = t at *
  generalize hk : 62 - (c.log2 : Int) - e = k
  -- the coefficient, shifted
  have hs : (63 - c.log2).toUInt64.toNat = 63 - c.log2 := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have hu : (c.toUInt64 <<< (63 - c.log2).toUInt64).toNat = c * 2 ^ (63 - c.log2) := by
    rw [UInt64.toNat_shiftLeft, hs, ec, Nat.mod_eq_of_lt (show 63 - c.log2 < 64 by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt]
    calc c * 2 ^ (63 - c.log2) < 2 ^ (c.log2 + 1) * 2 ^ (63 - c.log2) := Nat.mul_lt_mul_of_pos_right c2 (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add, show c.log2 + 1 + (63 - c.log2) = 64 by omega]
  have hu1 := (c.toUInt64 <<< (63 - c.log2).toUInt64).toNat_lt
  have hu2 : 2 ^ 63 ≤ (c.toUInt64 <<< (63 - c.log2).toUInt64).toNat := by
    rw [hu]
    calc 2 ^ 63 = 2 ^ c.log2 * 2 ^ (63 - c.log2) := by rw [← Nat.pow_add, show c.log2 + (63 - c.log2) = 63 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ c1
  generalize c.toUInt64 <<< (63 - c.log2).toUInt64 = u at *
  have hQ := mulHigh_eq u t
  obtain ⟨b1, b2⟩ := product_bounds hu1 t3 t4
  have lo : 2 ^ 62 ≤ u.toNat * t.toNat / 2 ^ 64 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul hu2 t2)
  rw [← hQ] at b1 b2 lo
  generalize mulHigh u t = q at *
  -- `q`, `q ||| 1` and the exact number lie between two neighbouring multiples of 2^9
  have hq : 2 ≤ (q.toNat + 1) % 512 := by
    have h := UInt64.le_iff_toNat_le.1 hq
    rw [UInt64.toNat_and, UInt64.toNat_add] at h
    have e5 := Nat.and_two_pow_sub_one_eq_mod ((q.toNat + 1) % 2 ^ 64) 9
    have h : 2 ≤ ((q.toNat + 1) % 2 ^ 64) &&& (2 ^ 9 - 1) := h
    rw [e5] at h
    omega
  have ho : (q ||| 1).toNat = 2 * (q.toNat / 2) + 1 := by rw [← or_one]; exact UInt64.toNat_or q 1
  have hA : (c : Rat) * 10 ^ ((i : Int) - 250) = u.toNat * (10 ^ ((i : Int) - 250) * 2 ^ (63 - e)) / 2 ^ 64 * 2 ^ (-k) := by
    have h2 : (2 : Rat) ^ (63 - c.log2 : Nat) * (2 ^ (63 - e) * 2 ^ (-k)) = 2 ^ 64 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide),
        show ((63 - c.log2 : Nat) : Int) + (63 - e + -k) = ((64 : Nat) : Int) by omega]
    have h3 := two_pow_pos 64
    rw [hu, Rat.natCast_mul, natCast_two_pow]
    generalize (2 : Rat) ^ (63 - c.log2 : Nat) = X at *
    generalize (2 : Rat) ^ (63 - e) = Y at *
    generalize (2 : Rat) ^ (-k) = Z at *
    generalize (10 : Rat) ^ ((i : Int) - 250) = T at *
    have h4 : (c : Rat) * X * (T * Y) / 2 ^ 64 * Z = c * T * (X * (Y * Z)) / 2 ^ 64 := by grind
    rw [h4, h2]; grind
  rw [hA, show Internal.JsonNumber.powerExponent i + c.log2 = (1023 - k).toNat by omega]
  refine rounds_product (by omega) (by omega) ?_
  have hN : (q ||| 1).toNat ≠ 0 := by omega
  obtain ⟨M, r1, r2⟩ := rounds_nat hN (.inl rfl)
  have hlog : 62 ≤ (q ||| 1).toNat.log2 := (Nat.le_log2 hN).2 (by omega)
  exact ⟨M, r1.near (j := (q.toNat + 1) / 512) (by unfold target; omega) (by omega) (by omega)
    (Std.lt_of_lt_of_le (natCast_lt.2 (by omega)) b1) (Std.lt_of_lt_of_le b2 (natCast_le.2 (by omega))), r2⟩

namespace JsonNumber
open JsonLib.Internal.JsonNumber

/-- The float of a coefficient and an exponent, which need not be in lowest terms. -/
theorem good_floatOf (neg : Bool) {c : Nat} (h : c ≠ 0) (x : Int) :
    Good (floatOf neg c x).toModel (if neg then .negative else .positive) (c * (10 : Rat) ^ x) := by
  have key : Good (if c < 9007199254740992 && x.natAbs ≤ 22 then Float.ofScientific c (decide (x < 0)) x.natAbs
      else if isWord c && x.natAbs ≤ 250 then wordFloat c x
      else anyFloat c x).toModel .positive (c * (10 : Rat) ^ x) := by
    split
    · exact good_ofScientific (by omega) _
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, isWord_iff] at hc
      exact (rounds_wordFloat (by omega) (by omega) (by omega)).good
    · exact good_anyFloat (by omega) _
  unfold floatOf
  simp only
  cases neg with
  | false => exact key
  | true =>
    simp only [ite_true]
    rcases key with ⟨h1, h2⟩ | ⟨h1, x, h2, h3⟩
    · refine .inl ⟨h1, ?_⟩
      show pack (Float.toModel _).unpack.neg = _
      rw [h2, unpack_pack_infinity]; rfl
    · exact .inr ⟨h1, x, h2.neg, h3⟩

theorem good_toFloat (n : JsonNumber) (h : n.coeff ≠ 0) :
    Good n.toFloat.toModel (if n.neg then .negative else .positive) (n.coeff * (10 : Rat) ^ n.exp) :=
  good_floatOf n.neg h n.exp

/-- The number with the sign `s` and the absolute value `x`. -/
@[expose] def withSign (s : Sign) (x : Rat) : Rat := match s with | .positive => x | .negative => -x

theorem value_of_encodes {f : Float} {s : Sign} {x : Rat} (h : Encodes f.toModel s x) (hx : x < 2 ^ 1024) :
    floatValue f = some (withSign s x) := by
  unfold floatValue
  rcases h with ⟨hx0, h⟩ | ⟨h, _⟩ | ⟨m, e, hm, h, h1, h2, h3, h4, h5⟩
  · rw [h, unpack_pack_zero, hx0]
    cases s with
    | positive => rfl
    | negative => exact congrArg some (by decide +kernel : (0 : Rat) = -0)
  · exact absurd hx (Rat.not_lt.2 h)
  · rw [h, unpack_pack_finite hm h1 h2 h3 h4, h5]
    cases s with
    | positive => rfl
    | negative =>
      show some (((-(m : Int) : Int) : Rat) * 2 ^ e) = some (-((m : Rat) * 2 ^ e))
      rw [Rat.intCast_neg, Rat.neg_mul]; rfl

theorem coeff_zero {n : JsonNumber} (h : n.coeff = 0) : n = zero := by
  obtain ⟨neg, c, x, hr⟩ := n
  simp only at h
  subst h
  obtain ⟨rfl, _, rfl⟩ := hr.resolve_left (by decide)
  rfl

theorem neg_nearest {x q : Rat} (h : IsNearestBinary64 x q) : IsNearestBinary64 (-x) (-q) := by
  refine ⟨h.1.neg, fun y hy => ?_⟩
  have := h.2 (-y) hy.neg
  simp only [Rat.abs] at this ⊢
  grind

theorem neg_even {x : Rat} (h : IsEvenBinary64 x) : IsEvenBinary64 (-x) := by
  obtain ⟨k, e, rfl, h1, h2⟩ := h
  refine ⟨-k, e, ?_, by omega, h2⟩
  rw [← Rat.neg_mul, ← Rat.intCast_neg]; congr 2; omega

/-- **`toFloat` rounds correctly.** Within the range of the format binary64 the result is the number to which the
specification says that `n` is rounded: the nearest float, the even one if two are equally near. -/
theorem toFloat_rounds {n : JsonNumber} (h : n.decimal.InBinary64Range) :
    ∃ d, RoundsToBinary64 n.decimal d ∧ floatValue n.toFloat = some d.toRat := by
  suffices h' : ∃ x, floatValue n.toFloat = some x ∧ IsNearestBinary64 x n.decimal.toRat ∧
      ∀ y, IsNearestBinary64 y n.decimal.toRat → y = x ∨ IsEvenBinary64 x by
    obtain ⟨x, h1, h2, h3⟩ := h'
    obtain ⟨d, rfl⟩ := h2.1.exists_decimal
    exact ⟨d, ⟨h, h2, h3⟩, h1⟩
  by_cases hc : n.coeff = 0
  · rw [coeff_zero hc]
    have h0 : zero.decimal.toRat = 0 := zero_toRat
    have hz : IsBinary64 0 := ⟨0, 0, by simp, by decide, by decide, by decide⟩
    refine ⟨0, by decide +kernel, ?_, fun y _ => .inr ⟨0, 0, by simp, by decide, by decide, by decide⟩⟩
    rw [h0]
    refine ⟨hz, fun y _ => ?_⟩
    simp only [Rat.abs]; grind
  · have hv := toRat_sign n
    rcases good_toFloat n hc with ⟨h1, _⟩ | ⟨h1, x, h2, h3, h4, h5⟩
    · unfold Decimal.InBinary64Range at h
      rw [hv] at h
      unfold sign at h
      cases hn : n.neg <;> simp only [hn, Bool.false_eq_true, ite_false, ite_true] at h <;> grind
    · have h6 := value_of_encodes h2 h3
      rw [hv]
      unfold sign
      cases hn : n.neg with
      | false =>
        simp only [hn, Bool.false_eq_true, ite_false] at h6 ⊢
        rw [Rat.one_mul]
        exact ⟨x, h6, h4, h5⟩
      | true =>
        simp only [hn, ite_true] at h6 ⊢
        rw [Rat.neg_mul, Rat.one_mul]
        refine ⟨-x, h6, neg_nearest h4, fun y hy => ?_⟩
        have := neg_nearest hy
        rw [Rat.neg_neg] at this
        rcases h5 _ this with h | h
        · left; rw [← h, Rat.neg_neg]
        · exact .inr (neg_even h)

/-- Beyond the range it is an infinity. -/
theorem toFloat_overflow {n : JsonNumber} (h : ¬ n.decimal.InBinary64Range) :
    n.toFloat = if n.neg then -Float.inf else Float.inf := by
  have hO : (0 : Rat) < binary64Overflow := by decide +kernel
  have hv := toRat_sign n
  by_cases hc : n.coeff = 0
  · refine absurd ?_ h
    rw [coeff_zero hc]
    unfold Decimal.InBinary64Range
    rw [zero_toRat]
    generalize (binary64Overflow : Rat) = z at *
    grind
  · rcases good_toFloat n hc with ⟨_, h1⟩ | ⟨h1, _⟩
    · have e : n.toFloat = .ofModel n.toFloat.toModel := rfl
      rw [e, h1]
      cases n.neg with
      | false => rfl
      | true =>
        simp only [ite_true]
        show _ = Float.ofModel (pack (pack (.infinity .positive)).unpack.neg)
        rw [unpack_pack_infinity]; rfl
    · refine absurd ?_ h
      have hp : 0 ≤ (n.coeff : Rat) * 10 ^ n.exp :=
        Rat.mul_nonneg (natCast_le.2 (Nat.zero_le _)) (Rat.le_of_lt (Rat.zpow_pos (by decide)))
      unfold Decimal.InBinary64Range
      rw [hv]
      unfold sign
      generalize (binary64Overflow : Rat) = z at *
      generalize (n.coeff : Rat) * 10 ^ n.exp = w at *
      cases n.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

end JsonNumber

end JsonLib
