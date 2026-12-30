/-
# Rounding to a binary64 number is decided by two half-way points

`Rfc8785.ratRoundsToBinary64_iff`: a rational number is rounded to the binary64 number `M · 2^E`, in the form
`Rfc8785.Normal`, exactly if it lies strictly between the two half-way points `Rfc8785.below` and `Rfc8785.above`, or at one
of them and `M` is even. The proof is about the neighbours of `M · 2^E`: no binary64 number lies strictly between it and
them (`Rfc8785.gap`). `Rfc8785.normal?` finds the form `Normal` of every positive binary64 number
(`Rfc8785.normal?_complete`).
-/
module

public import JsonSpec.Checker.Rfc8785
public import JsonSpec.Proofs.Binary64

@[expose] public section

namespace JsonSpec.Rfc8785

/-! ## Rounding, given the neighbours -/

/-- Rounding to `m`, when `p` and `s` are its neighbours and `lo` and `hi` the points half-way to them. Above the greatest
binary64 number, `s` is 2^1024, which is not one, and `hi` is the point of overflow; then `m` is not even. -/
theorem roundsTo_of_neighbours {p m s lo hi q : Rat} {ev : Prop} (hp : IsBinary64 p) (hm : IsBinary64 m)
    (hlo : 2 * lo = p + m) (hhi : 2 * hi = m + s) (hpm : p < m) (hms : m < s) (hp0 : 0 ≤ p)
    (gap : ∀ y, IsBinary64 y → y ≤ p ∨ y = m ∨ s ≤ y) (hs : IsBinary64 s ∨ hi = binary64Overflow ∧ ¬ ev)
    (even : IsEvenBinary64 m ↔ ev) :
    RatRoundsToBinary64 q m ↔ (lo < q ∧ q < hi) ∨ (ev ∧ (q = lo ∨ q = hi)) := by
  have key : ((2 ^ 53 - 1 : Int) : Rat) * 2 ^ (971 : Int) < (binary64Overflow : Rat) := by decide +kernel
  have hov : 0 < (binary64Overflow : Rat) := by decide +kernel
  have hhi' : IsBinary64 s → hi < binary64Overflow := fun h => by
    have := h.le_max; have := hm.le_max; grind
  constructor
  · rintro ⟨⟨r1, r2⟩, ⟨-, near⟩, tie⟩
    have a := near p hp
    simp only [Rat.abs] at a
    have qlo : lo ≤ q := by grind
    have qhi : q ≤ hi := by
      rcases hs with hs | ⟨hs, -⟩
      · have b := near s hs
        simp only [Rat.abs] at b
        grind
      · grind
    by_cases h1 : q = lo
    · have np : IsNearestBinary64 p q := ⟨hp, fun y hy => by
        have := near y hy; simp only [Rat.abs] at this ⊢; grind⟩
      rcases tie p np with h | h
      · grind
      · exact .inr ⟨even.1 h, .inl h1⟩
    by_cases h2 : q = hi
    · rcases hs with hs | ⟨hs, -⟩
      · have ns : IsNearestBinary64 s q := ⟨hs, fun y hy => by
          have := near y hy; simp only [Rat.abs] at this ⊢; grind⟩
        rcases tie s ns with h | h
        · grind
        · exact .inr ⟨even.1 h, .inr h2⟩
      · grind
    · exact .inl ⟨by grind, by grind⟩
  · intro h
    have qlo : lo ≤ q := by grind
    have qhi : q ≤ hi := by grind
    have range : -(binary64Overflow : Rat) < q ∧ q < binary64Overflow := by
      refine ⟨by grind, ?_⟩
      rcases hs with hs | ⟨hs, hne⟩
      · have := hhi' hs; grind
      · rcases h with h | ⟨h, -⟩
        · grind
        · exact absurd h hne
    have near : ∀ y, IsBinary64 y → (q - m).abs ≤ (q - y).abs := fun y hy => by
      simp only [Rat.abs]
      rcases gap y hy with h | h | h <;> grind
    refine ⟨range, ⟨hm, near⟩, fun y ⟨hy, ny⟩ => ?_⟩
    have a := near y hy
    have b := ny m hm
    simp only [Rat.abs] at a b
    rcases gap y hy with h' | h' | h'
    · rcases h with h | ⟨he, -⟩
      · grind
      · exact .inr (even.2 he)
    · exact .inl h'
    · rcases h with h | ⟨he, -⟩
      · grind
      · exact .inr (even.2 he)

/-! ## The neighbours of `M · 2^E` -/

theorem two_zpow_shift (a : Int) (e : Int) (j : Nat) : (a : Rat) * 2 ^ (e + j) = ((a * 2 ^ j : Int) : Rat) * 2 ^ e :=
  mul_two_zpow_add a e j

theorem mul_two_zpow_inj {a b e : Int} (h : (a : Rat) * 2 ^ e = b * 2 ^ e) : a = b := by
  rcases Int.lt_trichotomy a b with hab | hab | hab
  · have := mul_two_zpow_lt (e := e) |>.2 hab; grind
  · exact hab
  · have := mul_two_zpow_lt (e := e) |>.2 hab; grind

theorem mul_two_zpow_le {a b e : Int} : (a : Rat) * 2 ^ e ≤ b * 2 ^ e ↔ a ≤ b :=
  ⟨fun h => Rat.intCast_le_intCast.mp (Rat.le_of_mul_le_mul_right h (two_zpow_pos e)),
    fun h => Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt (two_zpow_pos e))⟩

/-- `M · 2^E` as a multiple of `2^(E-2)`. -/
theorem bin_eq (M : Nat) (E : Int) : bin M E = ((4 * M : Int) : Rat) * 2 ^ (E - 2) := by
  unfold bin
  have := two_zpow_shift (M : Int) (E - 2) 2
  rw [show E - 2 + ((2 : Nat) : Int) = E by omega] at this
  rw [show ((M : Nat) : Rat) = ((M : Int) : Rat) from rfl, this]
  congr 2; omega

/-- Whether `M` is the least of its binade, so that the next smaller number is nearer. -/
def Bottom (M : Nat) (E : Int) : Prop := M = 2 ^ 52 ∧ -1074 < E

instance (M : Nat) (E : Int) : Decidable (Bottom M E) := by unfold Bottom; infer_instance

/-- The coefficient of the next smaller binary64 number, as a multiple of `2^(E-2)`. -/
def predCoeff (M : Nat) (E : Int) : Int := if Bottom M E then 4 * M - 2 else 4 * M - 4

/-- The next smaller binary64 number. -/
def pred (M : Nat) (E : Int) : Rat := (predCoeff M E : Rat) * 2 ^ (E - 2)

/-- The next greater binary64 number, or 2^1024. -/
def succ (M : Nat) (E : Int) : Rat := ((4 * M + 4 : Int) : Rat) * 2 ^ (E - 2)

theorem below_eq (M : Nat) (E : Int) (h : 0 < M) :
    below M E = ((if Bottom M E then 4 * M - 1 else 4 * M - 2 : Int) : Rat) * 2 ^ (E - 2) := by
  unfold below Bottom
  split <;> rename_i hb
  · rw [show ((4 * M - 1 : Nat) : Rat) = (((4 * M - 1 : Nat) : Int) : Rat) from rfl,
      show ((4 * M - 1 : Nat) : Int) = 4 * (M : Int) - 1 by omega]
  · rw [show ((4 * M - 2 : Nat) : Rat) = (((4 * M - 2 : Nat) : Int) : Rat) from rfl,
      show ((4 * M - 2 : Nat) : Int) = 4 * (M : Int) - 2 by omega]

theorem above_eq (M : Nat) (E : Int) : above M E = ((4 * M + 2 : Int) : Rat) * 2 ^ (E - 2) := by
  unfold above; congr 2

theorem normal_pos {M : Nat} {E : Int} (h : Normal M E) : 0 < bin M E := by
  rw [bin_eq]
  exact Rat.mul_pos (by have := h.1; exact Rat.intCast_pos.mpr (by omega)) (two_zpow_pos _)

theorem normal_isBinary64 {M : Nat} {E : Int} (h : Normal M E) : IsBinary64 (bin M E) :=
  ⟨M, E, rfl, by have := h.2.1; omega, h.2.2.1, h.2.2.2.1⟩

theorem pred_isBinary64 {M : Nat} {E : Int} (h : Normal M E) : IsBinary64 (pred M E) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold pred predCoeff
  split <;> rename_i hb
  · refine ⟨2 ^ 53 - 1, E - 1, ?_, by decide, by unfold Bottom at hb; omega, by omega⟩
    have := two_zpow_shift (2 ^ 53 - 1) (E - 2) 1
    rw [show E - 2 + ((1 : Nat) : Int) = E - 1 by omega] at this
    rw [this]; unfold Bottom at hb; congr 2; omega
  · refine ⟨M - 1, E, ?_, by omega, h2, h3⟩
    have := two_zpow_shift ((M : Int) - 1) (E - 2) 2
    rw [show E - 2 + ((2 : Nat) : Int) = E by omega] at this
    rw [this]; congr 2; omega

theorem succ_isBinary64 {M : Nat} {E : Int} (h : Normal M E) (hmax : ¬ (M = 2 ^ 53 - 1 ∧ E = 971)) :
    IsBinary64 (succ M E) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold succ
  by_cases hM : M + 1 < 2 ^ 53
  · refine ⟨M + 1, E, ?_, by omega, h2, h3⟩
    have := two_zpow_shift ((M : Int) + 1) (E - 2) 2
    rw [show E - 2 + ((2 : Nat) : Int) = E by omega] at this
    rw [this]; congr 2; omega
  · refine ⟨2 ^ 52, E + 1, ?_, by decide, by omega, by omega⟩
    have := two_zpow_shift (2 ^ 52) (E - 2) 3
    rw [show E - 2 + ((3 : Nat) : Int) = E + 1 by omega] at this
    rw [this]; congr 2; omega

/-- **No binary64 number lies strictly between `M · 2^E` and its neighbours.** -/
theorem gap {M : Nat} {E : Int} (h : Normal M E) {y : Rat} (hy : IsBinary64 y) :
    y ≤ pred M E ∨ y = bin M E ∨ succ M E ≤ y := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨M', E', rfl, hM', hE', hE''⟩ := hy
  unfold pred succ predCoeff Bottom
  rw [bin_eq]
  rcases Int.lt_or_le E' (E - 2) |>.symm with hle | hlt
  · obtain ⟨j, hj⟩ : ∃ j : Nat, E' = E - 2 + j := ⟨(E' - (E - 2)).toNat, by omega⟩
    rw [hj, two_zpow_shift]
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · -- `E'` is `E - 2` or `E - 1`; then `M` has 53 binary digits.
      have hb : 2 ^ 52 ≤ M := by omega
      have hp : M' * 2 ^ j ≤ 2 * (2 ^ 53 - 1) := by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [Int.pow_zero]; omega
        · rw [Int.pow_one]; omega
      left
      apply mul_two_zpow_le.2
      split <;> omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have e : M' * 2 ^ (i + 2) = 4 * (M' * 2 ^ i) := by rw [Int.pow_add]; grind
      rw [e]
      generalize M' * 2 ^ i = a
      rcases Int.lt_trichotomy a M with ha | ha | ha
      · left; apply mul_two_zpow_le.2; split <;> omega
      · right; left; rw [ha]
      · right; right; apply mul_two_zpow_le.2; omega
  · -- `E'` is below `E - 2`: `y` is far below.
    have hb : 2 ^ 52 ≤ M := by omega
    left
    obtain ⟨j, hj⟩ : ∃ j : Nat, E - 2 = E' + j := ⟨(E - 2 - E').toNat, by omega⟩
    rw [hj, two_zpow_shift]
    apply mul_two_zpow_le.2
    have hj1 : (1 : Int) ≤ 2 ^ j := Int.pow_pos (by decide)
    have hc : (2 ^ 53 : Int) ≤ (if M = 2 ^ 52 ∧ -1074 < E then 4 * (M : Int) - 2 else 4 * M - 4) := by
      split <;> omega
    generalize (if M = 2 ^ 52 ∧ -1074 < E then 4 * (M : Int) - 2 else 4 * M - 4) = c at hc
    have := Int.mul_le_mul_of_nonneg_left hj1 (show 0 ≤ c by omega)
    omega

/-- **`M · 2^E` is even exactly if `M` is.** -/
theorem isEven_iff {M : Nat} {E : Int} (h : Normal M E) : IsEvenBinary64 (bin M E) ↔ M % 2 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  constructor
  · rintro ⟨k, e, he, hk, he1, he2⟩
    refine Decidable.byContradiction fun hodd => ?_
    unfold bin at he
    rw [show ((M : Nat) : Rat) = ((M : Int) : Rat) from rfl] at he
    rcases Int.le_total E e with hle | hle
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, e = E + j := ⟨(e - E).toNat, by omega⟩
      rw [two_zpow_shift] at he
      have := mul_two_zpow_inj he
      have : (M : Int) = 2 * (k * 2 ^ j) := by rw [this]; grind
      omega
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, E = e + j := ⟨(E - e).toNat, by omega⟩
      rw [two_zpow_shift] at he
      have := mul_two_zpow_inj he
      cases j with
      | zero => simp only [Int.pow_zero, Int.mul_one] at this; omega
      | succ j =>
        have hb : 2 ^ 52 ≤ M := by omega
        have : (M : Int) * 2 ^ (j + 1) = 2 * (M * 2 ^ j) := by rw [Int.pow_succ]; grind
        have hj1 : (1 : Int) ≤ 2 ^ j := Int.pow_pos (by decide)
        have := Int.mul_le_mul_of_nonneg_left hj1 (show (0 : Int) ≤ M by omega)
        omega
  · intro hm
    refine ⟨M / 2, E, ?_, by omega, h2, h3⟩
    unfold bin; rw [show 2 * ((M : Int) / 2) = (M : Int) by omega]; rfl

theorem above_max : above (2 ^ 53 - 1) 971 = binary64Overflow := by
  rw [above_eq]; decide +kernel

/-- **Rounding to `M · 2^E` is decided by the two half-way points.** -/
theorem ratRoundsToBinary64_iff {M : Nat} {E : Int} (h : Normal M E) {q : Rat} :
    RatRoundsToBinary64 q (bin M E) ↔ roundsTo M E q = true := by
  have hP := two_zpow_pos (E - 2)
  have h0 := h.1
  have e : roundsTo M E q = true ↔ (below M E < q ∧ q < above M E) ∨
      (M % 2 = 0 ∧ (q = below M E ∨ q = above M E)) := by
    unfold roundsTo; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rw [e]
  refine roundsTo_of_neighbours (pred_isBinary64 h) (normal_isBinary64 h) ?_ ?_ ?_ ?_ ?_ (fun y hy => gap h hy) ?_ (isEven_iff h)
  · rw [below_eq M E h0, pred, predCoeff, bin_eq]; split <;> push_cast <;> grind
  · rw [above_eq, succ, bin_eq]; push_cast; grind
  · rw [pred, predCoeff, bin_eq]; apply mul_two_zpow_lt.2; split <;> omega
  · rw [succ, bin_eq]; apply mul_two_zpow_lt.2; omega
  · rw [pred, predCoeff]
    apply Rat.mul_nonneg _ (Rat.le_of_lt hP)
    apply Rat.intCast_nonneg.mpr; split <;> omega
  · by_cases hmax : M = 2 ^ 53 - 1 ∧ E = 971
    · obtain ⟨rfl, rfl⟩ := hmax
      exact .inr ⟨above_max, by decide⟩
    · exact .inl (succ_isBinary64 h hmax)

/-! ## The form of a positive binary64 number -/

/-- Every positive binary64 number has the form `Normal`. -/
theorem exists_normal {x : Rat} (hx : IsBinary64 x) (h0 : 0 < x) : ∃ M E, Normal M E ∧ bin M E = x := by
  obtain ⟨m, e, rfl, hm, he1, he2⟩ := hx
  have hm0 : 0 < m := by
    refine Decidable.byContradiction fun hle => ?_
    have : (m : Rat) ≤ 0 := Rat.intCast_nonpos.mpr (by omega)
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos e))
    rw [Rat.zero_mul] at this
    grind
  -- Shift the coefficient to the left by `j` places, as far as the format allows.
  let j := min (52 - m.toNat.log2) (e + 1074).toNat
  have hlog : m.toNat < 2 ^ (m.toNat.log2 + 1) := Nat.lt_log2_self
  have hlog' : 2 ^ m.toNat.log2 ≤ m.toNat := Nat.log2_self_le (by omega)
  have hmt : m.toNat < 2 ^ 53 := by omega
  have hl52 : m.toNat.log2 ≤ 52 := by
    have : 2 ^ m.toNat.log2 < 2 ^ 53 := Nat.lt_of_le_of_lt hlog' hmt
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this)
  refine ⟨m.toNat * 2 ^ j, e - j, ⟨?_, ?_, by omega, by omega, ?_⟩, ?_⟩
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  · calc m.toNat * 2 ^ j < 2 ^ (m.toNat.log2 + 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right hlog (Nat.pow_pos (by decide))
      _ = 2 ^ (m.toNat.log2 + 1 + j) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
  · by_cases hj : j = 52 - m.toNat.log2
    · left
      calc 2 ^ 52 = 2 ^ m.toNat.log2 * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ m.toNat * 2 ^ j := Nat.mul_le_mul_right _ hlog'
    · right; omega
  · unfold bin
    have := two_zpow_shift m (e - j) j
    rw [show e - (j : Int) + (j : Int) = e by omega] at this
    rw [this, show ((m.toNat * 2 ^ j : Nat) : Rat) = (((m.toNat * 2 ^ j : Nat) : Int) : Rat) from rfl]
    congr 2
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]

theorem normal?_sound {x : Rat} {r : Nat × Int} (h : normal? x = some r) : Normal r.1 r.2 ∧ bin r.1 r.2 = x := by
  unfold normal? at h
  simp only at h
  split at h
  · cases h; assumption
  · cases h

/-- **`normal?` finds the form of every positive binary64 number.** -/
theorem normal?_complete {M : Nat} {E : Int} (h : Normal M E) : ∃ r, normal? (bin M E) = some r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : Nat, E = -1074 + u := ⟨(E + 1074).toNat, by omega⟩
  have hy : bin M E * 2 ^ 1074 = ((M * 2 ^ u : Nat) : Rat) := by
    unfold bin
    rw [hu, Rat.mul_assoc, ← Rat.zpow_natCast (2 : Rat) 1074, ← Rat.zpow_add (by decide),
      show -1074 + (u : Int) + ((1074 : Nat) : Int) = (u : Int) by omega, Rat.zpow_natCast]
    push_cast; rfl
  have key : normalCandidate (bin M E) = (M, E) := by
    unfold normalCandidate
    simp only [hy, Rat.num_natCast, Int.toNat_natCast]
    cases u with
    | zero => rw [ite_eq_left (by simpa using h1)]; simp [hu]
    | succ u =>
      have hb : 2 ^ 52 ≤ M := by omega
      have hlt : ¬ M * 2 ^ (u + 1) < 2 ^ 53 := by
        have := Nat.mul_le_mul hb (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ u + 1 by omega))
        rw [← Nat.pow_add] at this; omega
      rw [ite_eq_right hlt]
      have hlog : (M * 2 ^ (u + 1)).log2 = 52 + (u + 1) := by
        rw [Nat.log2_eq_iff (Nat.ne_of_gt (Nat.mul_pos h0 (Nat.pow_pos (by decide : 0 < 2))))]
        constructor
        · calc 2 ^ (52 + (u + 1)) = 2 ^ 52 * 2 ^ (u + 1) := Nat.pow_add ..
            _ ≤ M * 2 ^ (u + 1) := Nat.mul_le_mul_right _ hb
        · calc M * 2 ^ (u + 1) < 2 ^ 53 * 2 ^ (u + 1) := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
            _ = 2 ^ (52 + (u + 1) + 1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hlog, show 52 + (u + 1) - 52 = u + 1 by omega,
        Nat.mul_div_cancel _ (Nat.pow_pos (n := u + 1) (by decide : 0 < 2)), hu]
  unfold normal?
  simp only [key]
  exact ⟨_, ite_eq_left ⟨⟨h0, h1, h2, h3, h4⟩, trivial⟩⟩

end JsonSpec.Rfc8785
