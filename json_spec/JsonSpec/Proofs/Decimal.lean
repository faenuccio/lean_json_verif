/-
# Equal numbers are equal decimals

Two decimals that denote the same number are equal (`Decimal.toRat_inj`), and `Decimal.normalize c e`
denotes c · 10^e (`Decimal.toRat_normalize`).
-/
module

public import JsonSpec.Checker.Decimal

@[expose] public section

namespace JsonSpec

namespace Decimal

/-! ## Powers of ten -/

theorem ten_zpow_ne_zero (e : Int) : (10 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (Rat.zpow_pos (by decide))

theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

/-! ## Equal numbers are equal decimals -/

/-- Of two representations of one number, the one with the smaller exponent has a coefficient that
ends in the digit 0, unless the two are the same. -/
theorem eq_of_mul_zpow_eq {c c' e e' : Int} (hle : e ≤ e') (hc : c % 10 ≠ 0)
    (h : (c : Rat) * (10 : Rat) ^ e = c' * (10 : Rat) ^ e') : c = c' ∧ e = e' := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, e' = k + e := ⟨(e' - e).toNat, by omega⟩
  rw [ten_zpow_add, ← Rat.mul_assoc, Rat.zpow_natCast] at h
  have h : c = c' * 10 ^ k := by
    rw [← Rat.intCast_inj]
    push_cast
    have := ten_zpow_ne_zero e
    grind
  cases k with
  | zero => exact ⟨by simpa using h, by omega⟩
  | succ k =>
    rw [h, Int.pow_succ, ← Int.mul_assoc] at hc
    exact absurd (Int.mul_emod_left ..) hc

theorem toRat_eq_zero {d : Decimal} : d.toRat = 0 ↔ d.coefficient = 0 := by
  rw [toRat, Rat.mul_eq_zero, Rat.intCast_eq_zero_iff]
  simp [ten_zpow_ne_zero]

/-- **Two decimals that denote the same number are equal.** -/
theorem toRat_inj {a b : Decimal} : a.toRat = b.toRat ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h0 : a.coefficient = 0 ↔ b.coefficient = 0 := by rw [← toRat_eq_zero, h, toRat_eq_zero]
  obtain ⟨c, e, hr⟩ := a
  obtain ⟨c', e', hr'⟩ := b
  suffices h : c = c' ∧ e = e' by obtain ⟨rfl, rfl⟩ := h; rfl
  simp only at h0
  rcases hr with hc | ⟨rfl, rfl⟩
  · have hc' : c' % 10 ≠ 0 := hr'.elim id fun hz => absurd (h0.mpr hz.1) (by omega)
    rcases Int.le_total e e' with hle | hle
    · exact eq_of_mul_zpow_eq hle hc h
    · exact (eq_of_mul_zpow_eq hle hc' h.symm).imp Eq.symm Eq.symm
  · have hz : c' = 0 := h0.mp rfl
    exact hr'.elim (fun hc' => absurd hz (by omega)) fun hz => ⟨hz.1.symm, hz.2.symm⟩

/-! ## The decimal of a given coefficient and exponent -/

theorem toRat_normalizeLoop (fuel : Nat) (c e : Int) (h0 : c ≠ 0) (hf : c.natAbs ≤ fuel) :
    (normalizeLoop fuel c e h0 hf).toRat = c * (10 : Rat) ^ e := by
  induction fuel generalizing c e with
  | zero => omega
  | succ fuel ih =>
    rw [normalizeLoop]
    split
    · rename_i h
      have hc : (c : Rat) = ((c / 10 : Int) : Rat) * 10 := by
        have := congrArg (Int.cast (R := Rat)) (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h))
        simpa using this.symm
      rw [ih, Int.add_comm, ten_zpow_add, Rat.zpow_one, hc, Rat.mul_assoc]
    · rfl

/-- `normalize c e` denotes `c · 10^e`. -/
theorem toRat_normalize (c e : Int) : (normalize c e).toRat = c * (10 : Rat) ^ e := by
  rw [normalize]
  split
  · rename_i h
    simp [h, toRat]
  · exact toRat_normalizeLoop ..

/-- `normalize c e` is the only decimal that denotes `c · 10^e`. -/
theorem eq_normalize_iff {d : Decimal} {c e : Int} :
    d = normalize c e ↔ d.toRat = c * (10 : Rat) ^ e := by
  rw [← toRat_inj, toRat_normalize]

theorem normalize_coefficient_exponent (d : Decimal) :
    normalize d.coefficient d.exponent = d :=
  (eq_normalize_iff.mpr rfl).symm

/-- Final zeros of the coefficient may be moved to the exponent. -/
theorem normalize_mul_ten_pow (c e : Int) (k : Nat) :
    normalize (c * 10 ^ k) e = normalize c (e + k) := by
  rw [eq_normalize_iff, toRat_normalize, Int.add_comm, ten_zpow_add, Rat.zpow_natCast]
  push_cast
  rw [Rat.mul_assoc]

end Decimal

end JsonSpec
