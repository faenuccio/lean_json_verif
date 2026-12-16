/-
# Rounding to binary64 is a function

About `RoundsToBinary64` (`JsonSpec.Related.Interoperability`), the rounding of IEEE 754 (the standard for
floating-point numbers) to the nearest number of the format binary64, with ties to even. Each number within the
range has exactly one result (`exists_roundsToBinary64`, `RoundsToBinary64.unique`), and one beyond the range has
none.

The proof is about neighbours. Between two even binary64 numbers there is another one, and likewise between two
that are not even. But between two numbers that are both nearest to the same number there is none.
-/
module

public import JsonSpec.Proofs.Interoperability

@[expose] public section

namespace JsonSpec

theorem two_zpow_pos (e : Int) : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide)

theorem mul_two_zpow_lt {a b e : Int} : (a : Rat) * 2 ^ e < b * 2 ^ e ↔ a < b := by
  rw [Rat.mul_lt_mul_right (two_zpow_pos e), Rat.intCast_lt_intCast]

/-- The same number with a smaller exponent. -/
theorem mul_two_zpow_add (m e : Int) (j : Nat) : (m : Rat) * 2 ^ (e + j) = ((m * 2 ^ j : Int) : Rat) * 2 ^ e := by
  rw [Int.add_comm, Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.intCast_mul, Rat.intCast_pow, Rat.mul_assoc]
  rfl

/-- `y` is a binary64 number strictly between `x` and `x'`. -/
def Separates (y x x' : Rat) : Prop := IsBinary64 y ∧ (x < y ∧ y < x' ∨ x' < y ∧ y < x)

theorem Separates.symm {y x x' : Rat} (h : Separates y x x') : Separates y x' x := ⟨h.1, h.2.symm⟩

/-- Nothing separates two numbers that are nearest to the same number. -/
theorem IsNearestBinary64.not_separates {x x' y q : Rat} (h : IsNearestBinary64 x q)
    (h' : IsNearestBinary64 x' q) : ¬ Separates y x x' := by
  rintro ⟨hy, hb⟩
  have a := h.2 y hy
  have b := h'.2 y hy
  simp only [Rat.abs] at a b
  grind

theorem exists_separates_of_even_aux {k k' e e' : Int} (hk : (2 * k).natAbs < 2 ^ 53)
    (he : -1074 ≤ e) (he' : e ≤ 971) (hle : e ≤ e')
    (hne : ((2 * k : Int) : Rat) * 2 ^ e ≠ ((2 * k' : Int) : Rat) * 2 ^ e') :
    ∃ y, Separates y (((2 * k : Int) : Rat) * 2 ^ e) (((2 * k' : Int) : Rat) * 2 ^ e') := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, e' = e + j := ⟨(e' - e).toNat, by omega⟩
  rw [mul_two_zpow_add, Int.mul_assoc] at hne ⊢
  generalize k' * 2 ^ j = l at *
  have hkl : k ≠ l := fun h => hne (by rw [h])
  rcases Int.lt_or_gt_of_ne hkl with h | h
  · exact ⟨((2 * k + 1 : Int) : Rat) * 2 ^ e, ⟨_, _, rfl, by omega, he, he'⟩,
      .inl ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩
  · exact ⟨((2 * k - 1 : Int) : Rat) * 2 ^ e, ⟨_, _, rfl, by omega, he, he'⟩,
      .inr ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩

/-- Between two even numbers there is another number. -/
theorem exists_separates_of_even {x x' : Rat} (h : IsEvenBinary64 x) (h' : IsEvenBinary64 x') (hne : x ≠ x') :
    ∃ y, Separates y x x' := by
  obtain ⟨k, e, rfl, hk, he, he₁⟩ := h
  obtain ⟨k', e', rfl, hk', he', he₁'⟩ := h'
  rcases Int.le_total e e' with hle | hle
  · exact exists_separates_of_even_aux hk he he₁ hle hne
  · exact (exists_separates_of_even_aux hk' he' he₁' hle hne.symm).imp fun _ => .symm

theorem exists_separates_of_not_even_aux {m m' e e' : Int} (hm : m.natAbs < 2 ^ 53) (hm' : m'.natAbs < 2 ^ 53)
    (he : -1074 ≤ e) (he' : e' ≤ 971) (hle : e ≤ e') (hx : ¬ IsEvenBinary64 ((m : Rat) * 2 ^ e))
    (hx' : ¬ IsEvenBinary64 ((m' : Rat) * 2 ^ e')) (hne : (m : Rat) * 2 ^ e ≠ (m' : Rat) * 2 ^ e') :
    ∃ y, Separates y ((m : Rat) * 2 ^ e) ((m' : Rat) * 2 ^ e') := by
  have odd : ∀ {m e : Int}, m.natAbs < 2 ^ 53 → -1074 ≤ e → e ≤ 971 → ¬ IsEvenBinary64 ((m : Rat) * 2 ^ e) →
      m % 2 = 1 := fun {m e} hm he he' h => by
    refine Decidable.byContradiction fun hodd => h ⟨m / 2, e, ?_, by omega, he, he'⟩
    rw [show 2 * (m / 2) = m by omega]
  have o := odd hm he (by omega) hx
  have o' := odd hm' (by omega) he' hx'
  obtain ⟨j, rfl⟩ : ∃ j : Nat, e' = e + j := ⟨(e' - e).toNat, by omega⟩
  cases j with
  | zero =>
    simp only [Int.add_zero, Int.cast_ofNat_Int] at *
    have : m ≠ m' := fun h => hne (by rw [h])
    rcases Int.lt_or_gt_of_ne this with h | h
    · exact ⟨((m + 1 : Int) : Rat) * 2 ^ e, ⟨_, _, rfl, by omega, he, by omega⟩,
        .inl ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩
    · exact ⟨((m - 1 : Int) : Rat) * 2 ^ e, ⟨_, _, rfl, by omega, he, by omega⟩,
        .inr ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩
  | succ j =>
    -- The number with the greater exponent has all 53 digits; otherwise it would be even.
    have big : 2 ^ 52 < m'.natAbs := by
      refine Decidable.byContradiction fun hs => hx' ⟨m', e + j, ?_, by omega, by omega, by omega⟩
      rw [show e + ((j + 1 : Nat) : Int) = (e + j) + (1 : Nat) by omega, mul_two_zpow_add, Int.pow_one,
        Int.mul_comm]
    rw [mul_two_zpow_add] at hne ⊢
    have hp : (1 : Int) ≤ 2 ^ j := Int.pow_pos (by decide)
    have e2 : m' * 2 ^ (j + 1) = 2 * (m' * 2 ^ j) := by rw [Int.pow_succ]; grind
    have large : 2 ^ 52 < (m' * 2 ^ j).natAbs := by
      rw [Int.natAbs_mul]
      have : 1 ≤ (2 ^ j : Int).natAbs := by omega
      exact Nat.lt_of_lt_of_le big (Nat.le_mul_of_pos_right _ this)
    rw [e2] at hne ⊢
    generalize m' * 2 ^ j = l at *
    have half : ∀ h : Int, ((2 * h : Int) : Rat) * 2 ^ e = (h : Rat) * 2 ^ (e + (1 : Nat)) := fun h => by
      rw [mul_two_zpow_add, Int.pow_one, Int.mul_comm]
    rcases Int.lt_or_gt_of_ne (show m ≠ 2 * l by omega) with h | h
    · exact ⟨((2 * ((m + 1) / 2) : Int) : Rat) * 2 ^ e, ⟨_, _, half _, by omega, by omega, by omega⟩,
        .inl ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩
    · exact ⟨((2 * ((m - 1) / 2) : Int) : Rat) * 2 ^ e, ⟨_, _, half _, by omega, by omega, by omega⟩,
        .inr ⟨mul_two_zpow_lt.mpr (by omega), mul_two_zpow_lt.mpr (by omega)⟩⟩

/-- Between two numbers that are not even there is another number. -/
theorem exists_separates_of_not_even {x x' : Rat} (hx : IsBinary64 x) (hx' : IsBinary64 x')
    (h : ¬ IsEvenBinary64 x) (h' : ¬ IsEvenBinary64 x') (hne : x ≠ x') : ∃ y, Separates y x x' := by
  obtain ⟨m, e, rfl, hm, he, he₁⟩ := hx
  obtain ⟨m', e', rfl, hm', he', he₁'⟩ := hx'
  rcases Int.le_total e e' with hle | hle
  · exact exists_separates_of_not_even_aux hm hm' he he₁' hle h h' hne
  · exact (exists_separates_of_not_even_aux hm' hm he' he₁ hle h' h hne.symm).imp fun _ => .symm

/-! ## One result -/

/-- **A number is rounded to at most one number.** -/
theorem RoundsToBinary64.unique {d a b : Decimal} (ha : RoundsToBinary64 d a) (hb : RoundsToBinary64 d b) :
    a = b := by
  refine Decidable.byContradiction fun hne => ?_
  have hne : a.toRat ≠ b.toRat := fun h => hne (Decimal.toRat_inj.mp h)
  have ea := (ha.2.2 _ hb.2.1).resolve_left hne.symm
  have eb := (hb.2.2 _ ha.2.1).resolve_left hne
  obtain ⟨y, hy⟩ := exists_separates_of_even ea eb hne
  exact ha.2.1.not_separates hb.2.1 hy

/-- Where the nearest number is unique, it is the result. -/
theorem RoundsToBinary64.of_unique {d d' : Decimal} (hd : d.InBinary64Range)
    (h : IsNearestBinary64 d'.toRat d.toRat) (hu : ∀ y, IsNearestBinary64 y d.toRat → y = d'.toRat) :
    RoundsToBinary64 d d' :=
  ⟨hd, h, fun y hy => .inl (hu y hy)⟩

theorem one_le_two_pow (k : Nat) : (1 : Rat) ≤ 2 ^ k := by
  have : (1 : Int) ≤ 2 ^ k := Int.pow_pos (by decide)
  have := Rat.intCast_le_intCast.mpr this
  rwa [Rat.intCast_pow] at this

/-- No binary64 number is greater than (2^53 - 1) · 2^971. -/
theorem IsBinary64.le_max {x : Rat} (h : IsBinary64 x) : x ≤ ((2 ^ 53 - 1 : Int) : Rat) * 2 ^ (971 : Int) := by
  obtain ⟨m, e, rfl, hm, -, he⟩ := h
  have h1 : (m : Rat) * 2 ^ e ≤ ((2 ^ 53 - 1 : Int) : Rat) * 2 ^ e :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt (two_zpow_pos e))
  obtain ⟨k, hk⟩ : ∃ k : Nat, (971 : Int) = e + k := ⟨(971 - e).toNat, by omega⟩
  have h2 : (2 : Rat) ^ e ≤ 2 ^ (971 : Int) := by
    rw [hk, Rat.zpow_add (by decide), Rat.zpow_natCast]
    have := Rat.mul_le_mul_of_nonneg_left (one_le_two_pow k) (Rat.le_of_lt (two_zpow_pos e)); grind
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 (by decide))

theorem IsBinary64.neg {x : Rat} (h : IsBinary64 x) : IsBinary64 (-x) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨-m, e, by rw [Rat.intCast_neg, Rat.neg_mul], by omega, he⟩

/-- A number is rounded to itself exactly if it is a binary64 number. -/
theorem roundsToBinary64_self_iff {d : Decimal} : RoundsToBinary64 d d ↔ IsBinary64 d.toRat := by
  refine ⟨fun h => h.2.1.1, fun h => ?_⟩
  have key : ((2 ^ 53 - 1 : Int) : Rat) * 2 ^ (971 : Int) < (binary64Overflow : Rat) := by decide +kernel
  have h₁ := h.le_max
  have h₂ := h.neg.le_max
  have nearest : IsNearestBinary64 d.toRat d.toRat := ⟨h, fun y _ => by simp only [Rat.abs]; grind⟩
  refine .of_unique ⟨?_, ?_⟩ nearest fun y hy => ?_
  · grind
  · grind
  · have := hy.2 _ h
    simp only [Rat.abs] at this; grind

/-! ## There is a result -/

theorem exists_least {α : Type} (f : α → Rat) (a : α) :
    ∀ l : List α, ∃ x ∈ a :: l, ∀ y ∈ a :: l, f x ≤ f y
  | [] => ⟨a, by simp, fun y hy => by rw [List.mem_singleton.mp hy]; exact Rat.le_refl⟩
  | b :: l => by
    obtain ⟨x, hx, h⟩ := exists_least f b l
    by_cases hab : f a ≤ f x
    · exact ⟨a, by simp, List.forall_mem_cons.mpr ⟨Rat.le_refl, fun y hy => Rat.le_trans hab (h y hy)⟩⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, List.forall_mem_cons.mpr ⟨Rat.le_of_lt (Rat.not_le.mp hab), h⟩⟩

/-- There are finitely many numbers `m · 2^e` with bounded `m` and `e`. -/
theorem exists_list (N K : Nat) (b : Int) : ∃ l : List Rat, ∀ m e : Int, m.natAbs < N → b ≤ e → e ≤ b + K →
    (m : Rat) * 2 ^ e ∈ l := by
  refine ⟨(List.range (2 * N)).flatMap fun i : Nat => (List.range (K + 1)).map fun j : Nat =>
    (((i : Int) - N : Int) : Rat) * 2 ^ (b + (j : Int)), fun m e hm h h' => ?_⟩
  refine List.mem_flatMap.mpr ⟨(m + N).toNat, List.mem_range.mpr (by omega), List.mem_map.mpr
    ⟨(e - b).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [show (((m + N).toNat : Nat) : Int) - N = m by omega, show b + (((e - b).toNat : Nat) : Int) = e by omega]

theorem exists_nearestBinary64 (q : Rat) : ∃ x, IsNearestBinary64 x q := by
  classical
  obtain ⟨l, hl⟩ := exists_list (2 ^ 53) 2045 (-1074)
  have hmem : ∀ y, IsBinary64 y → y ∈ l.filter (fun y => IsBinary64 y) := fun y hy => by
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hy⟩
    obtain ⟨m, e, rfl, hm, he, he'⟩ := hy
    exact hl m e hm he (by omega)
  have h0 : IsBinary64 0 := ⟨0, 0, by simp, by decide, by decide, by decide⟩
  obtain ⟨x, hx, h⟩ := exists_least (fun y => (q - y).abs) 0 (l.filter (fun y => IsBinary64 y))
  refine ⟨x, ?_, fun y hy => h y (List.mem_cons_of_mem _ (hmem y hy))⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h0
  · exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem ten_pow (k : Nat) : (10 : Rat) ^ k = 2 ^ k * 5 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- Every binary64 number is a decimal number. -/
theorem IsBinary64.exists_decimal {x : Rat} (h : IsBinary64 x) : ∃ d : Decimal, d.toRat = x := by
  obtain ⟨m, e, rfl, -⟩ := h
  by_cases he : 0 ≤ e
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
    refine ⟨Decimal.normalize (m * 2 ^ k) 0, ?_⟩
    rw [Decimal.toRat_normalize, Rat.zpow_zero, Rat.mul_one, Rat.zpow_natCast, Rat.intCast_mul, Rat.intCast_pow]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    refine ⟨Decimal.normalize (m * 5 ^ k) (-(k : Int)), ?_⟩
    rw [Decimal.toRat_normalize, Rat.intCast_mul, Rat.intCast_pow]
    have h10 : (10 : Rat) ^ (-(k : Int)) * 10 ^ k = 1 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
    have h2 : (2 : Rat) ^ (-(k : Int)) * 2 ^ k = 1 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero]
    have h : (10 : Rat) ^ k = 2 ^ k * 5 ^ k := ten_pow k
    rw [h] at h10
    have hp : (2 : Rat) ^ k ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
    push_cast
    grind

/-- **Every number within the range is rounded to some number.** -/
theorem exists_roundsToBinary64 {d : Decimal} (hd : d.InBinary64Range) : ∃ d', RoundsToBinary64 d d' := by
  classical
  obtain ⟨x, hx⟩ := exists_nearestBinary64 d.toRat
  suffices h : ∃ x, IsNearestBinary64 x d.toRat ∧
      ∀ y, IsNearestBinary64 y d.toRat → y = x ∨ IsEvenBinary64 x by
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨d', rfl⟩ := hx.1.exists_decimal
    exact ⟨d', hd, hx, h⟩
  by_cases he : IsEvenBinary64 x
  · exact ⟨x, hx, fun _ _ => .inr he⟩
  · by_cases hy : ∃ y, IsNearestBinary64 y d.toRat ∧ y ≠ x
    · obtain ⟨y, hy, hne⟩ := hy
      refine ⟨y, hy, fun _ _ => .inr (Classical.byContradiction fun he' => ?_)⟩
      obtain ⟨z, hz⟩ := exists_separates_of_not_even hx.1 hy.1 he he' hne.symm
      exact hx.not_separates hy hz
    · exact ⟨x, hx, fun y hy' => .inl (Classical.byContradiction fun h => hy ⟨y, hy', h⟩)⟩

end JsonSpec
