/-
# Rounding to the nearest binary64 number

`Rounded q M E`: the number `q > 0` is rounded to `M · 2^E`, where `E` is the exponent that the format binary64 of
IEEE 754 (the standard for floating-point arithmetic) demands for a number of the size of `q`, and `M` is the integer
nearest to `q / 2^E`, the even one if two are equally near. `Rounded.nearest` and `Rounded.overflow_iff` say that this
is what the specification means by rounding. This file is about numbers only, not about `Float`.
-/
module

public import JsonSpec.Proofs.Binary64

public section

namespace JsonLib.Internal

open JsonSpec

/-- `M` is the integer nearest to `y`, the even one if two are equally near. -/
@[expose] def NearestEven (y : Rat) (M : Nat) : Prop :=
  (M : Rat) - 1 / 2 ≤ y ∧ y ≤ M + 1 / 2 ∧ (y = M - 1 / 2 ∨ y = M + 1 / 2 → M % 2 = 0)

@[expose] def Rounded (q : Rat) (M : Nat) (E : Int) : Prop :=
  ∃ y : Rat, q = y * 2 ^ E ∧ 0 ≤ y ∧ y < 2 ^ 53 ∧ (2 ^ 52 ≤ y ∨ E = -1074) ∧ -1074 ≤ E ∧ NearestEven y M

theorem two_zpow_add_nat (e : Int) (j : Nat) : (2 : Rat) ^ (e + j) = 2 ^ j * 2 ^ e := by
  rw [Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.mul_comm]

theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [two_zpow_add_nat]
  have := one_le_two_pow k
  have := two_zpow_pos a
  have := Rat.mul_le_mul_of_nonneg_right ‹(1 : Rat) ≤ 2 ^ k› (Rat.le_of_lt this)
  grind

theorem natCast_le {a b : Nat} : (a : Rat) ≤ b ↔ a ≤ b := Rat.natCast_le_natCast
theorem natCast_lt {a b : Nat} : (a : Rat) < b ↔ a < b := Rat.natCast_lt_natCast

theorem mul_le_mul_iff {a b c : Rat} (h : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  rw [← Rat.not_lt, Rat.mul_lt_mul_right h, Rat.not_lt]

theorem abs_mul_pos {a c : Rat} (h : 0 < c) : (a * c).abs = a.abs * c := by
  have h1 := mul_le_mul_iff (a := 0) (b := a) h
  rw [Rat.zero_mul] at h1
  simp only [Rat.abs, h1]
  split <;> grind

variable {q : Rat} {M : Nat} {E : Int}

theorem NearestEven.le {y : Rat} (h : NearestEven y M) (hy : y < 2 ^ 53) : M ≤ 2 ^ 53 := by
  apply Nat.le_of_lt_succ
  apply natCast_lt.1
  have := h.1
  have e : ((2 ^ 53 + 1 : Nat) : Rat) = 2 ^ 53 + 1 := by decide +kernel
  show (M : Rat) < ((2 ^ 53 + 1 : Nat) : Rat)
  rw [e]
  grind

/-- The result in the form of the format: a mantissa of at most 53 binary digits. -/
theorem Rounded.form (h : Rounded q M E) (hx : (M : Rat) * 2 ^ E < 2 ^ 1024) :
    E ≤ 971 ∧ (M < 2 ^ 53 ∨ M = 2 ^ 53 ∧ E ≤ 970) := by
  obtain ⟨y, rfl, h0, hy, hE, hE', hn⟩ := h
  have hM := hn.le hy
  have p := two_zpow_pos E
  have big : ∀ {e : Int}, 971 ≤ e → (2 : Rat) ^ (53 : Nat) * 2 ^ e ≥ 2 ^ 1024 := fun {e} he => by
    have h1 := two_zpow_le he
    have h2 : (2 : Rat) ^ (53 : Nat) * 2 ^ (971 : Int) = 2 ^ 1024 := by decide +kernel
    have := Rat.mul_le_mul_of_nonneg_left h1 (show (0 : Rat) ≤ 2 ^ 53 by decide +kernel)
    grind
  have hE2 : E ≤ 971 := by
    refine Int.not_lt.1 fun hlt => ?_
    have h1 : (2 : Rat) ^ 52 ≤ M := by
      rcases hE with h | h
      · have h2 : ((2 ^ 52 : Nat) : Rat) = 2 ^ 52 := by decide +kernel
        rw [← h2, natCast_le]
        refine Nat.not_lt.1 fun hlt => ?_
        have : M + 1 ≤ 2 ^ 52 := hlt
        rw [← natCast_le, Rat.natCast_add, h2] at this
        have := hn.2.1
        have e : ((1 : Nat) : Rat) = 1 := rfl
        grind
      · omega
    have h3 := big (e := E - 1) (by omega)
    have h4 : (2 : Rat) ^ E = 2 * 2 ^ (E - 1) := by
      have := two_zpow_add_nat (E - 1) 1
      rw [show E - 1 + (1 : Nat) = E by omega] at this
      rw [this]; grind
    have h5 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt p)
    grind
  refine ⟨hE2, ?_⟩
  rcases Nat.lt_or_eq_of_le hM with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    refine Int.not_lt.1 fun hlt => ?_
    have h3 := big (e := E) (by omega)
    have h2 : ((2 ^ 53 : Nat) : Rat) = 2 ^ 53 := by decide +kernel
    rw [h, h2] at hx
    grind

theorem intCast_natCast (n : Nat) : ((n : Int) : Rat) = n := rfl

theorem Rounded.even (h : Rounded q M E) (hx : (M : Rat) * 2 ^ E < 2 ^ 1024) :
    IsBinary64 ((M : Rat) * 2 ^ E) ∧ (M % 2 = 0 → IsEvenBinary64 ((M : Rat) * 2 ^ E)) := by
  have hf := h.form hx
  obtain ⟨y, rfl, h0, hy, hE, hE', hn⟩ := h
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := hf
  · refine ⟨⟨M, E, rfl, by omega, hE', h1⟩, fun he => ⟨(M / 2 : Nat), E, ?_, by omega, hE', h1⟩⟩
    rw [show (2 * ((M / 2 : Nat) : Int)) = (M : Int) by omega]; rfl
  · have e : (M : Rat) * 2 ^ E = ((2 * 2 ^ 51 : Int) : Rat) * 2 ^ (E + 1) := by
      have := two_zpow_add_nat E 1
      have e1 : ((2 ^ 53 : Nat) : Rat) = 2 ^ 53 := by decide +kernel
      have e2 : ((2 * 2 ^ 51 : Int) : Rat) * 2 ^ 1 = 2 ^ 53 := by decide +kernel
      rw [show E + ((1 : Nat) : Int) = E + 1 from rfl] at this
      rw [h2, e1, this, ← Rat.mul_assoc, e2]
    rw [e]
    exact ⟨⟨_, _, rfl, by decide, by omega, by omega⟩, fun _ => ⟨_, _, rfl, by decide, by omega, by omega⟩⟩

/-- Any other binary64 number is at least as far from `q`, and equally far only if `M` is even. -/
theorem Rounded.other (h : Rounded q M E) {z : Rat} (hz : IsBinary64 z) (hne : z ≠ (M : Rat) * 2 ^ E) :
    (q - M * 2 ^ E).abs ≤ (q - z).abs ∧ ((q - z).abs ≤ (q - M * 2 ^ E).abs → M % 2 = 0) := by
  obtain ⟨y, rfl, h0, hy, hE, hE', h1, h2, h3⟩ := h
  have p := two_zpow_pos E
  -- in units of `2^E`
  have unit : ∀ w w' : Rat, (w * 2 ^ E - w' * 2 ^ E).abs = (w - w').abs * 2 ^ E := by
    intro w w'
    rw [show w * 2 ^ E - w' * 2 ^ E = (w - w') * 2 ^ E by grind, abs_mul_pos p]
  have key : ∀ m : Int, m ≠ M → (y - M).abs ≤ (y - m).abs ∧ ((y - m).abs ≤ (y - M).abs → M % 2 = 0) := by
    intro m hm
    have hc : (m : Rat) ≤ M - 1 ∨ (M : Rat) + 1 ≤ m := by
      rcases Int.lt_or_gt_of_ne hm with h | h
      · left
        have := Rat.intCast_le_intCast.2 (show m + 1 ≤ (M : Int) by omega)
        rw [Rat.intCast_add, intCast_natCast] at this
        have e : ((1 : Int) : Rat) = 1 := rfl
        grind
      · right
        have := Rat.intCast_le_intCast.2 (show (M : Int) + 1 ≤ m by omega)
        rw [Rat.intCast_add, intCast_natCast] at this
        have e : ((1 : Int) : Rat) = 1 := rfl
        grind
    simp only [Rat.abs]
    constructor
    · grind
    · intro h; exact h3 (by grind)
  obtain ⟨m, e, rfl, hm, he, he'⟩ := hz
  rcases Int.le_total E e with hle | hle
  · obtain ⟨j, rfl⟩ : ∃ j : Nat, e = E + j := ⟨(e - E).toNat, by omega⟩
    rw [mul_two_zpow_add] at hne ⊢
    have hk := key (m * 2 ^ j) fun h => hne (by rw [h]; rfl)
    rw [unit, unit, mul_le_mul_iff p, mul_le_mul_iff p]
    exact hk
  · by_cases heq : e = E
    · subst heq
      have hk := key m fun h => hne (by rw [h]; rfl)
      rw [unit, unit, mul_le_mul_iff p, mul_le_mul_iff p]
      exact hk
    · -- `z` is below `2^52 · 2^E`, and this is at most `q`
      have h5 : (2 : Rat) ^ 52 ≤ y := hE.resolve_right (by omega)
      obtain ⟨j, rfl⟩ : ∃ j : Nat, E = e + 1 + j := ⟨(E - (e + 1)).toNat, by omega⟩
      have hz : (m : Rat) * 2 ^ e < 2 ^ 52 * 2 ^ (e + 1 + (j : Int)) := by
        have h6 : (m : Rat) < 2 ^ 53 := by
          have := Rat.intCast_lt_intCast.2 (show m < 2 ^ 53 by omega)
          have e' : ((2 ^ 53 : Int) : Rat) = 2 ^ 53 := by decide +kernel
          rwa [e'] at this
        have h7 := (Rat.mul_lt_mul_right (two_zpow_pos e)).2 h6
        have h8 := two_zpow_le (show e + 1 ≤ e + 1 + (j : Int) by omega)
        have h9 := two_zpow_add_nat e 1
        rw [show e + ((1 : Nat) : Int) = e + 1 from rfl] at h9
        grind
      by_cases hM : M = 2 ^ 52
      · have e' : (M : Rat) = 2 ^ 52 := by rw [hM]; decide +kernel
        rw [e']
        have h10 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt p)
        have : (y * 2 ^ (e + 1 + (j : Int)) - 2 ^ 52 * 2 ^ (e + 1 + (j : Int))).abs <
            (y * 2 ^ (e + 1 + (j : Int)) - m * 2 ^ e).abs := by
          simp only [Rat.abs]; grind
        exact ⟨Rat.le_of_lt this, fun h => absurd this (Rat.not_lt.2 h)⟩
      · have hk := key (2 ^ 52 : Int) (by omega)
        have e' : ((2 ^ 52 : Int) : Rat) = 2 ^ 52 := by decide +kernel
        rw [e'] at hk
        have h10 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt p)
        have h11 := Rat.mul_le_mul_of_nonneg_right hk.1 (Rat.le_of_lt p)
        have : (y * 2 ^ (e + 1 + (j : Int)) - 2 ^ 52 * 2 ^ (e + 1 + (j : Int))).abs <
            (y * 2 ^ (e + 1 + (j : Int)) - m * 2 ^ e).abs := by
          simp only [Rat.abs]; grind
        rw [← unit, ← unit] at h11
        exact ⟨Rat.le_of_lt (Std.lt_of_le_of_lt h11 this),
          fun h => absurd (Std.lt_of_le_of_lt h11 this) (Rat.not_lt.2 h)⟩

/-- **`M · 2^E` is the binary64 number to which `q` is rounded.** -/
theorem Rounded.nearest (h : Rounded q M E) (hx : (M : Rat) * 2 ^ E < 2 ^ 1024) :
    IsNearestBinary64 (M * 2 ^ E) q ∧
      ∀ y, IsNearestBinary64 y q → y = M * 2 ^ E ∨ IsEvenBinary64 ((M : Rat) * 2 ^ E) := by
  obtain ⟨h1, h2⟩ := h.even hx
  refine ⟨⟨h1, fun y hy => ?_⟩, fun y hy => ?_⟩
  · by_cases e : y = M * 2 ^ E
    · rw [e]; exact Rat.le_refl
    · exact (h.other hy e).1
  · by_cases e : y = M * 2 ^ E
    · exact .inl e
    · exact .inr (h2 ((h.other hy.1 e).2 (hy.2 _ h1)))

/-- **The range**: the result is too large exactly if `q` is. -/
theorem Rounded.overflow_iff (h : Rounded q M E) : 2 ^ 1024 ≤ (M : Rat) * 2 ^ E ↔ (binary64Overflow : Rat) ≤ q := by
  have hO : (binary64Overflow : Rat) = (2 ^ 53 - 1 / 2) * 2 ^ (971 : Int) := by decide +kernel
  have hT : (2 : Rat) ^ 1024 = 2 ^ 53 * 2 ^ (971 : Int) := by decide +kernel
  have hp := two_zpow_pos 971
  have e53 : ((2 ^ 53 : Nat) : Rat) = 2 ^ 53 := by decide +kernel
  constructor
  · intro hx
    obtain ⟨y, rfl, h0, hy, hE, hE', hn⟩ := h
    have hM := hn.le hy
    have hM' : (M : Rat) ≤ 2 ^ 53 := by rw [← e53]; exact natCast_le.2 hM
    have p := two_zpow_pos E
    rcases Int.lt_trichotomy E 971 with hlt | rfl | hgt
    · have h1 := two_zpow_le (show E ≤ 970 by omega)
      have h2 : (2 : Rat) ^ 53 * 2 ^ (970 : Int) < 2 ^ 1024 := by decide +kernel
      have h3 := Rat.mul_le_mul_of_nonneg_right hM' (Rat.le_of_lt p)
      have h4 := Rat.mul_le_mul_of_nonneg_left h1 (show (0 : Rat) ≤ 2 ^ 53 by decide +kernel)
      grind
    · rw [hO]
      rw [hT, mul_le_mul_iff hp] at hx
      have := hn.1
      rw [mul_le_mul_iff hp]
      grind
    · have h1 := two_zpow_le (show 972 ≤ E by omega)
      have h2 : (2 : Rat) ^ 52 * 2 ^ (972 : Int) ≥ binary64Overflow := by decide +kernel
      have h3 := Rat.mul_le_mul_of_nonneg_right (hE.resolve_right (by omega)) (Rat.le_of_lt p)
      have h4 := Rat.mul_le_mul_of_nonneg_left h1 (show (0 : Rat) ≤ 2 ^ 52 by decide +kernel)
      grind
  · intro hq
    refine Rat.not_lt.1 fun hx => ?_
    obtain ⟨h1, h2⟩ := h.form hx
    obtain ⟨y, rfl, h0, hy, hE, hE', hn⟩ := h
    have p := two_zpow_pos E
    by_cases hE2 : E ≤ 970
    · have h3 := two_zpow_le hE2
      have h4 : (2 : Rat) ^ 53 * 2 ^ (970 : Int) < binary64Overflow := by decide +kernel
      have h5 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hy) (Rat.le_of_lt p)
      have h6 := Rat.mul_le_mul_of_nonneg_left h3 (show (0 : Rat) ≤ 2 ^ 53 by decide +kernel)
      grind
    · obtain rfl : E = 971 := by omega
      rw [hO, mul_le_mul_iff hp] at hq
      have h3 : M < 2 ^ 53 := by omega
      have h4 : (M : Rat) + 1 ≤ 2 ^ 53 := by
        have := natCast_le.2 (show M + 1 ≤ 2 ^ 53 from h3)
        rwa [Rat.natCast_add, e53] at this
      have h5 := hn.2.1
      have h6 : M % 2 = 0 := hn.2.2 (.inr (by grind))
      have h7 : (M : Rat) = ((2 ^ 53 - 1 : Nat) : Rat) := by
        have e : ((2 ^ 53 - 1 : Nat) : Rat) = 2 ^ 53 - 1 := by decide +kernel
        rw [e]; grind
      have := Rat.natCast_inj.1 h7
      omega

end JsonLib.Internal
