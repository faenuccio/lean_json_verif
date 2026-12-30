/-
# The text of a number: `numberText?` computes `NumberText`

`Rfc8785.numberText?_iff`: the function `Rfc8785.numberText?` (`JsonSpec.Checker.Rfc8785`) computes the text that
ECMAScript writes for a number, `Rfc8785.NumberText`. So a number has at most one text (`Rfc8785.NumberText.unique`), and
every binary64 number has one (`Rfc8785.exists_numberText`).

The candidates of step 5 of ECMA-262 §7.1.12.1 with `k` digits are those that `Rfc8785.candidates` lists
(`Rfc8785.mem_candidates`): the numbers rounded to `M · 2^E` lie between `below` and `above`
(`Rfc8785.ratRoundsToBinary64_iff`), which bounds both the position and the digits. Since these numbers form an interval,
two candidates that are nearest and equally near are next to each other, so that one of them is even
(`Rfc8785.closest_pair`). The one exception is among the eleven smallest numbers, where the search is evaluated.
-/
module

public import JsonSpec.Proofs.Rfc8785Rounding
public import JsonSpec.Proofs.Interoperability

@[expose] public section

namespace JsonSpec.Rfc8785

/-! ## Powers of ten -/

theorem ten_zpow_pos (a : Int) : (0 : Rat) < 10 ^ a := Rat.zpow_pos (by decide)

theorem ten_zpow_add' (a b : Int) : (10 : Rat) ^ (a + b) = 10 ^ a * 10 ^ b := Rat.zpow_add (by decide) a b

theorem ten_pow_ge_one (j : Nat) : (1 : Rat) ≤ 10 ^ j := by
  have : (1 : Nat) ≤ 10 ^ j := Nat.one_le_pow _ _ (by decide)
  have h : ((1 : Nat) : Rat) ≤ ((10 ^ j : Nat) : Rat) := Rat.natCast_le_natCast.mpr this
  rwa [Rat.natCast_pow] at h

theorem ten_zpow_le {a b : Int} (h : a ≤ b) : (10 : Rat) ^ a ≤ 10 ^ b := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, b = a + j := ⟨(b - a).toNat, by omega⟩
  rw [ten_zpow_add', Rat.zpow_natCast]
  have := ten_zpow_pos a
  have := ten_pow_ge_one j
  have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt (ten_zpow_pos a))
  rwa [Rat.mul_one] at this

theorem ten_zpow_succ (a : Int) : (10 : Rat) ^ (a + 1) = 10 * 10 ^ a := by
  rw [ten_zpow_add', Rat.zpow_one, Rat.mul_comm]

theorem ten_zpow_lt {a b : Int} (h : a < b) : (10 : Rat) ^ a < 10 ^ b := by
  have := ten_zpow_le (show a + 1 ≤ b by omega)
  rw [ten_zpow_succ] at this
  have := ten_zpow_pos a
  grind

theorem lt_of_ten_zpow_lt {a b : Int} (h : (10 : Rat) ^ a < 10 ^ b) : a < b :=
  Int.not_le.mp fun hle => by have := ten_zpow_le hle; grind

theorem le_of_ten_zpow_le {a b : Int} (h : (10 : Rat) ^ a ≤ 10 ^ b) : a ≤ b :=
  Int.not_lt.mp fun hlt => by have := ten_zpow_lt hlt; grind

theorem natCast_ten_pow (k : Nat) : ((10 ^ k : Nat) : Rat) = (10 : Rat) ^ (k : Int) := by
  rw [Rat.natCast_pow, Rat.zpow_natCast]; rfl

/-! ## Digits -/

theorem digitOf_eq : ∀ {d : Nat}, d < 10 → digitOf d = Nat.digitChar d
  | 0, _ => (Nat.digitChar_eq_zero.2 rfl).symm
  | 1, _ => (Nat.digitChar_eq_one.2 rfl).symm
  | 2, _ => (Nat.digitChar_eq_two.2 rfl).symm
  | 3, _ => (Nat.digitChar_eq_three.2 rfl).symm
  | 4, _ => (Nat.digitChar_eq_four.2 rfl).symm
  | 5, _ => (Nat.digitChar_eq_five.2 rfl).symm
  | 6, _ => (Nat.digitChar_eq_six.2 rfl).symm
  | 7, _ => (Nat.digitChar_eq_seven.2 rfl).symm
  | 8, _ => (Nat.digitChar_eq_eight.2 rfl).symm
  | 9, _ => (Nat.digitChar_eq_nine.2 rfl).symm
  | _ + 10, h => absurd h (by omega)

theorem decimalDigitsAux_eq : ∀ (fuel n : Nat), n < fuel → decimalDigitsAux fuel n = Nat.toDigits 10 n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
    rw [decimalDigitsAux, Nat.toDigits_eq_ite (by decide)]
    by_cases hn : n < 10
    · rw [ite_eq_left hn, ite_eq_left hn, digitOf_eq hn]
    · rw [ite_eq_right hn, ite_eq_right hn, decimalDigitsAux_eq fuel (n / 10) (by omega),
        digitOf_eq (Nat.mod_lt _ (by decide))]

/-- The checker's digits are those of Lean core. -/
theorem decimalDigits_eq (n : Nat) : decimalDigits n = Nat.toDigits 10 n :=
  decimalDigitsAux_eq _ _ (Nat.lt_succ_self n)

theorem numDigits_eq (n : Nat) : numDigits n = (Nat.toDigits 10 n).length := by
  rw [numDigits, decimalDigits_eq]

theorem numDigits_pos {n : Nat} : 0 < numDigits n := by
  rw [numDigits_eq]; exact Nat.length_toDigits_pos

/-- The checker's layout is `layout`. -/
theorem layout'_eq (n : Int) (k s : Nat) : layout' n k s = layout n k s := by
  simp only [layout', layout, digits, decimalDigits_eq]

theorem numDigits_bounds {a : Nat} (h : 0 < a) : 10 ^ (numDigits a - 1) ≤ a ∧ a < 10 ^ numDigits a := by
  rw [numDigits_eq]
  have hpos : 0 < (Nat.toDigits 10 a).length := Nat.length_toDigits_pos
  refine ⟨?_, (Nat.length_toDigits_le_iff (by decide) hpos).1 (Nat.le_refl _)⟩
  have hL := Nat.length_toDigits_le_iff (b := 10) (n := a) (k := (Nat.toDigits 10 a).length - 1) (by decide)
  generalize (Nat.toDigits 10 a).length = L at hpos hL ⊢
  by_cases h1 : L = 1
  · subst h1; exact h
  · refine Nat.le_of_not_lt fun hlt => ?_
    have := (hL (by omega)).2 hlt
    omega

theorem numDigits_le {a k : Nat} (hk : 0 < k) (h : a < 10 ^ k) : numDigits a ≤ k := by
  rw [numDigits_eq]; exact (Nat.length_toDigits_le_iff (by decide) hk).2 h

/-- The number that `k` digits stand for lies between `10^(n-1)` and `10^n`. -/
theorem value_bounds {n : Int} {k s : Nat} (hk : 1 ≤ k) (h1 : 10 ^ (k - 1) ≤ s) (h2 : s < 10 ^ k) :
    (10 : Rat) ^ (n - 1) ≤ value n k s ∧ value n k s < 10 ^ n := by
  unfold value
  have hu := ten_zpow_pos (n - k)
  have c1 := (Rat.natCast_le_natCast).mpr h1
  have c2 := (Rat.natCast_lt_natCast).mpr h2
  rw [natCast_ten_pow] at c1 c2
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right c1 (Rat.le_of_lt hu)
    rwa [← ten_zpow_add', show ((k - 1 : Nat) : Int) + (n - k) = n - 1 by omega] at this
  · have := (Rat.mul_lt_mul_right hu).2 c2
    rwa [← ten_zpow_add', show (k : Int) + (n - k) = n by omega] at this

theorem value_pos {n : Int} {k s : Nat} (hk : 1 ≤ k) (h1 : 10 ^ (k - 1) ≤ s) (h2 : s < 10 ^ k) :
    0 < value n k s :=
  have := ten_zpow_pos (n - 1)
  have := (value_bounds (n := n) hk h1 h2).1
  by grind

/-- Digits of the same number and the same position stand for the same number only if they are the same. -/
theorem value_inj {n n' : Int} {k s s' : Nat} (hk : 1 ≤ k) (h1 : 10 ^ (k - 1) ≤ s) (h2 : s < 10 ^ k)
    (h1' : 10 ^ (k - 1) ≤ s') (h2' : s' < 10 ^ k) (h : value n k s = value n' k s') : n = n' ∧ s = s' := by
  have b := value_bounds (n := n) hk h1 h2
  have b' := value_bounds (n := n') hk h1' h2'
  have hn : n = n' := by
    rcases Int.lt_trichotomy n n' with hlt | heq | hgt
    · have := ten_zpow_le (show n ≤ n' - 1 by omega); grind
    · exact heq
    · have := ten_zpow_le (show n' ≤ n - 1 by omega); grind
  subst hn
  refine ⟨rfl, ?_⟩
  unfold value at h
  have e := congrArg (· / (10 : Rat) ^ (n - k)) h
  simp only [Rat.mul_div_cancel (Rat.ne_of_gt (ten_zpow_pos _))] at e
  exact_mod_cast e

theorem value_lt_of_lt {n : Int} {k s s' : Nat} (h : s < s') : value n k s < value n k s' := by
  unfold value
  exact (Rat.mul_lt_mul_right (ten_zpow_pos _)).2 (Rat.natCast_lt_natCast.mpr h)

/-! ## The candidates -/

variable {M : Nat} {E : Int}

/-- The half-way points, as multiples of `2^(E-2)`, beside `M · 2^E = 4M · 2^(E-2)`. -/
theorem interval_facts (h0 : 0 < M) : 0 < (2 : Rat) ^ (E - 2) ∧
    (((4 * M - 2 : Int) : Rat) * 2 ^ (E - 2) ≤ below M E) ∧
    (below M E ≤ ((4 * M - 1 : Int) : Rat) * 2 ^ (E - 2)) ∧
    bin M E = ((4 * M : Int) : Rat) * 2 ^ (E - 2) ∧ above M E = ((4 * M + 2 : Int) : Rat) * 2 ^ (E - 2) := by
  refine ⟨two_zpow_pos _, ?_, ?_, bin_eq M E, above_eq M E⟩
  · rw [below_eq M E h0]; apply mul_two_zpow_le.2; split <;> omega
  · rw [below_eq M E h0]; apply mul_two_zpow_le.2; split <;> omega

/-- A number rounded to `M · 2^E` lies between `below` and `above`, which lie between half of it and one and a half times
it. -/
theorem roundsTo_bounds (h0 : 0 < M) {q : Rat} (h : roundsTo M E q = true) :
    below M E ≤ q ∧ q ≤ above M E ∧ bin M E ≤ 2 * below M E ∧ 2 * above M E ≤ 3 * bin M E := by
  obtain ⟨hP, hb1, hb2, hm, ha⟩ := interval_facts (E := E) h0
  have hM : ((1 : Int) : Rat) ≤ ((M : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
  have hPM := Rat.mul_le_mul_of_nonneg_right hM (Rat.le_of_lt hP)
  push_cast at hb1 hb2 hm ha hPM
  rw [Rat.one_mul] at hPM
  unfold roundsTo at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨-, rfl | rfl⟩ <;> grind

/-- `M · 2^E` lies strictly between the two half-way points, and so is rounded to itself. -/
theorem roundsTo_bin (h0 : 0 < M) : roundsTo M E (bin M E) = true := by
  obtain ⟨hP, hb1, hb2, hm, ha⟩ := interval_facts (E := E) h0
  push_cast at hb1 hb2 hm ha
  unfold roundsTo
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; constructor <;> grind

/-- Between two numbers rounded to `M · 2^E`, every number is. -/
theorem roundsTo_between {q₁ q₂ q : Rat} (h₁ : roundsTo M E q₁ = true) (h₂ : roundsTo M E q₂ = true) (h0 : 0 < M)
    (hq₁ : q₁ < q) (hq₂ : q < q₂) : roundsTo M E q = true := by
  have b₁ := roundsTo_bounds h0 h₁
  have b₂ := roundsTo_bounds h0 h₂
  unfold roundsTo
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left; constructor <;> grind

/-- `M · 2^E` is `numer M E / denom E`. -/
theorem bin_mul_denom : bin M E * (denom E : Rat) = (numer M E : Rat) := by
  unfold bin numer denom
  split <;> rename_i hE
  · obtain ⟨j, rfl⟩ : ∃ j : Nat, E = j := ⟨E.toNat, by omega⟩
    simp only [Int.toNat_natCast, Rat.zpow_natCast]
    push_cast
    rw [Rat.mul_one]
  · obtain ⟨j, rfl⟩ : ∃ j : Nat, E = -(j : Int) := ⟨(-E).toNat, by omega⟩
    simp only [Int.neg_neg, Int.toNat_natCast]
    push_cast
    rw [Rat.mul_assoc, ← Rat.zpow_natCast (2 : Rat) j, ← Rat.zpow_add (by decide),
      Int.add_left_neg, Rat.zpow_zero, Rat.mul_one]

theorem numer_pos (h0 : 0 < M) : 0 < numer M E := by
  unfold numer; split
  · exact Nat.mul_pos h0 (Nat.pow_pos (by decide))
  · exact h0

theorem denom_pos : 0 < denom E := by
  unfold denom; split
  · decide
  · exact Nat.pow_pos (by decide)

/-- `M · 2^E` lies between `10^(D-1)` and `10^(D+1)`, where `D` is the difference of the numbers of digits of `numer` and
`denom`. -/
theorem bin_bounds (h0 : 0 < M) :
    (10 : Rat) ^ ((numDigits (numer M E) : Int) - numDigits (denom E) - 1) < bin M E ∧
      bin M E < 10 ^ ((numDigits (numer M E) : Int) - numDigits (denom E) + 1) := by
  have ha := numDigits_bounds (numer_pos (E := E) h0)
  have hb := numDigits_bounds (denom_pos (E := E))
  have pa : 0 < numDigits (numer M E) := numDigits_pos
  have pb : 0 < numDigits (denom E) := numDigits_pos
  generalize numDigits (numer M E) = A at ha pa
  generalize numDigits (denom E) = B at hb pb
  have e := bin_mul_denom (M := M) (E := E)
  generalize numer M E = a at ha e
  generalize denom E = b at hb e
  have ha1 := Rat.natCast_le_natCast.mpr ha.1
  have ha2 := Rat.natCast_lt_natCast.mpr ha.2
  have hb1 := Rat.natCast_le_natCast.mpr hb.1
  have hb2 := Rat.natCast_lt_natCast.mpr hb.2
  rw [natCast_ten_pow] at ha1 ha2 hb1 hb2
  have p2 := ten_zpow_pos (((B - 1 : Nat) : Int))
  have hb0 : (0 : Rat) < b := by grind
  have q1 : (10 : Rat) ^ ((A : Int) - B - 1) * 10 ^ (B : Int) = 10 ^ ((A - 1 : Nat) : Int) := by
    rw [← ten_zpow_add']; congr 1; omega
  have q2 : (10 : Rat) ^ ((A : Int) - B + 1) * 10 ^ ((B - 1 : Nat) : Int) = 10 ^ (A : Int) := by
    rw [← ten_zpow_add']; congr 1; omega
  have s1 := (Rat.mul_lt_mul_left (ten_zpow_pos ((A : Int) - B - 1))).2 hb2
  have s2 := Rat.mul_le_mul_of_nonneg_left hb1 (Rat.le_of_lt (ten_zpow_pos ((A : Int) - B + 1)))
  constructor
  · refine (Rat.mul_lt_mul_right hb0).1 ?_
    grind
  · refine (Rat.mul_lt_mul_right hb0).1 ?_
    grind

/-- **Only four positions can occur.** -/
theorem mem_positions (h0 : 0 < M) {n : Int} {k s : Nat} (hk : 1 ≤ k) (h1 : 10 ^ (k - 1) ≤ s) (h2 : s < 10 ^ k)
    (hr : roundsTo M E (value n k s) = true) : n ∈ positions M E := by
  obtain ⟨b1, b2, b3, b4⟩ := roundsTo_bounds h0 hr
  obtain ⟨v1, v2⟩ := value_bounds (n := n) hk h1 h2
  obtain ⟨x1, x2⟩ := bin_bounds (M := M) (E := E) h0
  unfold positions
  generalize (numDigits (numer M E) : Int) - numDigits (denom E) = D at x1 x2 ⊢
  have e1 := ten_zpow_succ (D + 1)
  have e2 := ten_zpow_succ (D - 2)
  rw [show D - 2 + 1 = D - 1 by omega] at e2
  have p1 := ten_zpow_pos (D - 2)
  have up : n - 1 < D + 1 + 1 := lt_of_ten_zpow_lt (by grind)
  have lo : D - 2 < n := lt_of_ten_zpow_lt (by grind)
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  omega

/-- The digits that `digitsAt` lists. -/
theorem mem_digitsAt (h0 : 0 < M) {k s : Nat} {n : Int} :
    s ∈ digitsAt M E k n ↔ 10 ^ (k - 1) ≤ s ∧ s < 10 ^ k ∧ roundsTo M E (value n k s) = true := by
  have hu := ten_zpow_pos (n - k)
  unfold digitsAt
  simp only [List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hr⟩
    generalize 10 ^ k = P at hhi ⊢
    generalize 10 ^ (k - 1) = Q at hlo hhi ⊢
    refine ⟨by omega, by omega, hr⟩
  · rintro ⟨h1, h2, hr⟩
    obtain ⟨b1, b2, -, -⟩ := roundsTo_bounds h0 hr
    unfold value at b1 b2
    have c1 : (below M E / 10 ^ (n - k)).ceil ≤ (s : Int) := by
      rw [Rat.ceil_le_iff]
      exact Rat.not_lt.mp fun hlt => by
        have := (Rat.lt_div_iff hu).1 hlt
        push_cast at this
        grind
    have c2 : (s : Int) ≤ (above M E / 10 ^ (n - k)).floor := by
      rw [Rat.le_floor_iff]
      exact Rat.not_lt.mp fun hlt => by
        have := (Rat.div_lt_iff hu).1 hlt
        push_cast at this
        grind
    refine ⟨⟨by omega, ?_⟩, hr⟩
    have := Nat.one_le_pow k 10 (by decide)
    omega

/-- **`candidates` lists exactly the candidates of step 5 with `k` digits.** -/
theorem mem_candidates (h : Normal M E) {k : Nat} (hk : 1 ≤ k) {n : Int} {s : Nat} :
    (n, s) ∈ candidates M E k ↔ IsDigits (bin M E) n k s := by
  unfold candidates IsDigits
  rw [ratRoundsToBinary64_iff h]
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨n', -, s', hs', rfl, rfl⟩
    exact ⟨hk, (mem_digitsAt h.1).1 hs'⟩
  · rintro ⟨-, h1, h2, hr⟩
    exact ⟨n, mem_positions h.1 hk h1 h2 hr, s, (mem_digitsAt h.1).2 ⟨h1, h2, hr⟩, rfl, rfl⟩

/-! ## The nearest candidate -/

theorem better_iff {x : Rat} {k : Nat} {c b : Int × Nat} : better x k c b = true ↔
    distance x k c < distance x k b ∨ (distance x k c = distance x k b ∧ c.2 % 2 = 0 ∧ b.2 % 2 ≠ 0) := by
  unfold better
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
    · exact .inl h
    · exact .inr ⟨h1, h2, h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact .inl h
    · exact .inr ⟨⟨h1, h2⟩, h3⟩

/-- `pick` takes a nearest candidate, and an even one if there is one as near. -/
theorem pick_spec (x : Rat) (k : Nat) : ∀ (b : Int × Nat) (cs : List (Int × Nat)),
    pick x k b cs ∈ b :: cs ∧ ∀ c ∈ b :: cs, distance x k (pick x k b cs) ≤ distance x k c ∧
      (distance x k c = distance x k (pick x k b cs) → c.2 % 2 = 0 → (pick x k b cs).2 % 2 = 0)
  | b, [] => by
    refine ⟨List.mem_singleton.2 rfl, fun c hc => ?_⟩
    rw [List.mem_singleton.1 hc]
    exact ⟨Rat.le_refl, fun _ h => h⟩
  | b, c :: cs => by
    have ih := pick_spec x k (if better x k c b then c else b) cs
    have e : pick x k b (c :: cs) = pick x k (if better x k c b then c else b) cs := rfl
    rw [e]
    generalize pick x k (if better x k c b then c else b) cs = r at ih ⊢
    obtain ⟨hr, hall⟩ := ih
    by_cases hb : better x k c b = true
    · rw [ite_eq_left hb] at hr hall
      have hbc := better_iff.1 hb
      refine ⟨?_, fun a ha => ?_⟩
      · rcases List.mem_cons.1 hr with h | h
        · exact h ▸ List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 ha with rfl | ha
        · have ⟨h1, h2⟩ := hall c List.mem_cons_self
          refine ⟨by grind, fun hd he => ?_⟩
          rcases hbc with hbc | ⟨-, -, hodd⟩
          · grind
          · exact absurd he hodd
        · exact hall a ha
    · rw [ite_eq_right hb] at hr hall
      have hbc : ¬ (distance x k c < distance x k b ∨
          (distance x k c = distance x k b ∧ c.2 % 2 = 0 ∧ b.2 % 2 ≠ 0)) := fun h => hb (better_iff.2 h)
      refine ⟨?_, fun a ha => ?_⟩
      · rcases List.mem_cons.1 hr with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact hall a List.mem_cons_self
        · rcases List.mem_cons.1 ha with rfl | ha
          · have ⟨h1, h2⟩ := hall b List.mem_cons_self
            have hle : distance x k b ≤ distance x k a := Rat.not_lt.mp fun h => hbc (.inl h)
            refine ⟨by grind, fun hd he => h2 (by grind) ?_⟩
            exact Decidable.byContradiction fun hodd => hbc (.inr ⟨by grind, he, hodd⟩)
          · exact hall a (List.mem_cons_of_mem _ ha)

/-- The number that `10^(k-1)` stands for, with `k` digits at position `n`, is `10^(n-1)`. -/
theorem value_least (n : Int) {k : Nat} (hk : 1 ≤ k) : value n k (10 ^ (k - 1)) = 10 ^ (n - 1) := by
  unfold value
  rw [natCast_ten_pow, ← ten_zpow_add']
  congr 1; omega

/-- **Two nearest candidates that are equally near and stand for different numbers are next to each other**, unless the
number is one of the eleven smallest. -/
theorem closest_pair (h : Normal M E) {k : Nat} {n₁ n₂ : Int} {s₁ s₂ : Nat}
    (hmin : ∀ n' k' s', IsDigits (bin M E) n' k' s' → k ≤ k')
    (h₁ : IsDigits (bin M E) n₁ k s₁) (h₂ : IsDigits (bin M E) n₂ k s₂)
    (c₁ : ∀ n' s', IsDigits (bin M E) n' k s' → distance (bin M E) k (n₁, s₁) ≤ distance (bin M E) k (n', s'))
    (hd : distance (bin M E) k (n₁, s₁) = distance (bin M E) k (n₂, s₂))
    (hlt : value n₁ k s₁ < value n₂ k s₂) :
    (n₁ = n₂ ∧ s₂ = s₁ + 1) ∨ (k = 1 ∧ s₂ = 1 ∧ M < 10 ∧ E = -1074) := by
  obtain ⟨hk, a1, a2, r1⟩ := h₁
  obtain ⟨-, b1, b2, r2⟩ := h₂
  rw [ratRoundsToBinary64_iff h] at r1 r2
  unfold distance at c₁ hd
  simp only at c₁ hd
  generalize hx : bin M E = x at *
  generalize hq₁ : value n₁ k s₁ = q₁ at *
  generalize hq₂ : value n₂ k s₂ = q₂ at *
  simp only [Rat.abs] at hd
  have side : q₁ < x ∧ x < q₂ ∧ x - q₁ = q₂ - x := by grind
  -- A candidate strictly between `q₁` and `q₂` would be nearer.
  have nearer : ∀ n' s', 10 ^ (k - 1) ≤ s' → s' < 10 ^ k → q₁ < value n' k s' → value n' k s' < q₂ → False := by
    intro n' s' h1 h2 l1 l2
    have hr := roundsTo_between r1 r2 h.1 l1 l2
    have := c₁ n' s' ⟨hk, h1, h2, hx ▸ (ratRoundsToBinary64_iff h).2 hr⟩
    simp only [Rat.abs] at this
    grind
  have v1 := value_bounds (n := n₁) hk a1 a2
  have v2 := value_bounds (n := n₂) hk b1 b2
  rw [hq₁] at v1
  rw [hq₂] at v2
  rcases Int.lt_trichotomy n₁ n₂ with hn | rfl | hn
  · -- Different positions: `10^(n₂-1)` lies in between, and is `q₂`.
    have hc := value_least n₂ hk
    have l1 : q₁ < value n₂ k (10 ^ (k - 1)) := by
      rw [hc]; have := ten_zpow_le (show n₁ ≤ n₂ - 1 by omega); grind
    have l2 : value n₂ k (10 ^ (k - 1)) ≤ q₂ := by rw [hc]; exact v2.1
    have heq : value n₂ k (10 ^ (k - 1)) = q₂ := by
      refine Decidable.byContradiction fun hne => nearer n₂ _ (Nat.le_refl _) ?_ l1 (by grind)
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hs₂ : s₂ = 10 ^ (k - 1) := (value_inj hk b1 b2 (Nat.le_refl _) (Nat.pow_lt_pow_right (by decide) (by omega))
      (hq₂.trans heq.symm)).2
    -- With more than one digit, `10^(n₂-1)` would be a candidate of one digit.
    have hk1 : k = 1 := by
      refine Decidable.byContradiction fun hk1 => ?_
      have e : value n₂ 1 1 = q₂ := by rw [← heq, hc, value]; simp
      have := hmin n₂ 1 1 ⟨Nat.le_refl _, by decide, by decide, hx ▸ (ratRoundsToBinary64_iff h).2 (e ▸ r2)⟩
      omega
    subst hk1
    have hM10 : M < 10 := by
      -- `q₂ - q₁` is at least a tenth of `q₂`, and at most `above - below`, which is `4 · 2^(E-2)`.
      obtain ⟨hP, hb1, -, hm, ha⟩ := interval_facts (E := E) h.1
      obtain ⟨-, d2, -, -⟩ := roundsTo_bounds h.1 r2
      obtain ⟨d1, -, -, -⟩ := roundsTo_bounds h.1 r1
      rw [hx] at hm
      push_cast at hb1 hm ha
      have hq1 : q₁ ≤ 9 * 10 ^ (n₁ - 1) := by
        rw [← hq₁]; unfold value
        exact Rat.mul_le_mul_of_nonneg_right (by have : s₁ ≤ 9 := by omega
                                                 exact_mod_cast this)
          (Rat.le_of_lt (ten_zpow_pos _))
      have hq2 : 10 * 10 ^ (n₁ - 1) ≤ q₂ := by
        rw [← ten_zpow_succ, show n₁ - 1 + 1 = n₁ by omega]
        have := ten_zpow_le (show n₁ ≤ n₂ - 1 by omega); grind
      refine Nat.lt_of_not_le fun hM => ?_
      have hMP := Rat.mul_le_mul_of_nonneg_right (show (10 : Rat) ≤ (M : Rat) by exact_mod_cast hM)
        (Rat.le_of_lt hP)
      grind
    exact .inr ⟨rfl, by simpa using hs₂, hM10, by have := h.2.2.2.2; omega⟩
  · -- The same position: the digits are next to each other.
    left
    refine ⟨rfl, ?_⟩
    have hs : s₁ < s₂ := Nat.lt_of_not_le fun hle => by
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have := value_lt_of_lt (n := n₁) (k := k) hlt; grind
      · grind
    refine Decidable.byContradiction fun hne => nearer n₁ (s₁ + 1) (by omega) (by omega) ?_ ?_
    · rw [← hq₁]; exact value_lt_of_lt (by omega)
    · rw [← hq₂]; exact value_lt_of_lt (by omega)
  · have := ten_zpow_le (show n₂ ≤ n₁ - 1 by omega); grind

/-! ## The search -/

theorem mem_pick {x : Rat} {k : Nat} {c : Int × Nat} {cs : List (Int × Nat)} : pick x k c cs ∈ c :: cs :=
  (pick_spec x k c cs).1

/-- What `search` finds satisfies step 5, if no smaller number of digits has a candidate. -/
theorem search_sound (h : Normal M E) : ∀ (fuel k : Nat) {n : Int} {k' s : Nat}, 1 ≤ k →
    (∀ j, 1 ≤ j → j < k → ∀ n s, ¬ IsDigits (bin M E) n j s) → search M E fuel k = some (n, k', s) →
    Shortest (bin M E) n k' s
  | 0, _, _, _, _, _, _, hs => by cases hs
  | fuel + 1, k, n, k', s, hk, hinv, hs => by
    unfold search at hs
    split at hs
    · rename_i he
      refine search_sound h fuel (k + 1) (by omega) (fun j hj hjk n s hd => ?_) hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hjk | rfl
      · exact hinv j hj hjk n s hd
      · have := (mem_candidates h hj).2 hd; rw [he] at this; cases this
    · rename_i c cs he
      simp only at hs
      split at hs
      · rename_i ht
        cases hs
        have hp := pick_spec (bin M E) k c cs
        generalize pick (bin M E) k c cs = r at hp ht ⊢
        obtain ⟨hr, hall⟩ := hp
        rw [← he] at hr hall
        refine ⟨(mem_candidates h hk).1 hr, fun n' k'' s' hd => ?_, fun n' s' hd => ?_, fun n' s' hd hde => ?_⟩
        · exact Nat.le_of_not_lt fun hlt => hinv k'' hd.1 hlt n' s' hd
        · exact (hall (n', s') ((mem_candidates h hk).2 hd)).1
        · have := List.all_eq_true.1 ht (n', s') (he ▸ (mem_candidates h hk).2 hd)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
          rcases this with (h1 | h1) | h1
          · exact absurd hde h1
          · exact .inl h1
          · exact .inr h1
      · cases hs

/-- If `(n, k, s)` satisfies step 5, `search` finds it. -/
theorem search_complete (h : Normal M E) {n : Int} {k s : Nat} (hS : Shortest (bin M E) n k s) :
    ∀ (fuel j : Nat), 1 ≤ j → j ≤ k → k < j + fuel → search M E fuel j = some (n, k, s)
  | 0, j, _, hjk, hf => by omega
  | fuel + 1, j, hj, hjk, hf => by
    obtain ⟨hd, hmin, hclose, htie⟩ := hS
    unfold search
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · have he : candidates M E j = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun ⟨n', s'⟩ hm => ?_
        have := hmin n' j s' ((mem_candidates h hj).1 hm)
        omega
      rw [he]
      exact search_complete h ⟨hd, hmin, hclose, htie⟩ fuel (j + 1) (by omega) hlt (by omega)
    · have hmem := (mem_candidates h hj).2 hd
      generalize hc : candidates M E j = l at hmem
      cases l with
      | nil => cases hmem
      | cons c cs =>
        simp only
        have hp := pick_spec (bin M E) j c cs
        generalize pick (bin M E) j c cs = r at hp ⊢
        obtain ⟨hr, hall⟩ := hp
        rw [← hc] at hr hall
        have hdr := (mem_candidates h hj).1 hr
        have d1 := (hall (n, s) (hc ▸ hmem)).1
        have d2 := hclose r.1 r.2 hdr
        have hdist : distance (bin M E) j r = distance (bin M E) j (n, s) := Rat.le_antisymm d1 d2
        have hrv : value r.1 j r.2 = value n j s := by
          refine Decidable.byContradiction fun hne => ?_
          have hs2 : s % 2 = 0 := (htie r.1 r.2 hdr hdist).resolve_left hne
          have hr2 : r.2 % 2 = 0 := (hall (n, s) (hc ▸ hmem)).2 hdist.symm hs2
          have cr : ∀ n' s', IsDigits (bin M E) n' j s' → distance (bin M E) j r ≤ distance (bin M E) j (n', s') :=
            fun n' s' hd' => (hall (n', s') ((mem_candidates h hj).2 hd')).1
          rcases (show value r.1 j r.2 < value n j s ∨ value n j s < value r.1 j r.2 by grind) with hv | hv
          · rcases closest_pair h hmin hdr hd cr hdist hv with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> omega
          · rcases closest_pair h hmin hd hdr hclose hdist.symm hv with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> omega
        have hr' : r = (n, s) := by
          obtain ⟨hk, a1, a2, -⟩ := hdr
          obtain ⟨-, b1, b2, -⟩ := hd
          obtain ⟨e1, e2⟩ := value_inj hk a1 a2 b1 b2 hrv
          exact Prod.ext e1 e2
        subst hr'
        have ht : ties (bin M E) j (n, s) (c :: cs) = true := by
          refine List.all_eq_true.2 fun ⟨n', s'⟩ hm => ?_
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
          by_cases hde : distance (bin M E) j (n', s') = distance (bin M E) j (n, s)
          · rcases htie n' s' ((mem_candidates h hj).1 (hc ▸ hm)) hde with h1 | h1
            · exact .inl (.inr h1)
            · exact .inr h1
          · exact .inl (.inl hde)
        rw [ite_eq_left ht]

/-! ## Existence -/

/-- Digits that stand for a number exactly. -/
theorem isDigits_of_eq (h : Normal M E) {n : Int} {s : Nat} (hs : 0 < s)
    (he : value n (numDigits s) s = bin M E) : IsDigits (bin M E) n (numDigits s) s := by
  have hb := numDigits_bounds hs
  refine ⟨numDigits_pos, hb.1, hb.2, ?_⟩
  rw [he, ratRoundsToBinary64_iff h]
  exact roundsTo_bin h.1

/-- The digits of `M · 2^E` itself are a candidate, with at most 800 digits. -/
theorem exists_exact (h : Normal M E) : ∃ n K s, IsDigits (bin M E) n K s ∧ K ≤ 800 := by
  have h0 := h.1
  have hM := h.2.1
  by_cases hE : 0 ≤ E
  · obtain ⟨u, rfl⟩ : ∃ u : Nat, E = u := ⟨E.toNat, by omega⟩
    have hs : 0 < M * 2 ^ u := Nat.mul_pos h0 (Nat.two_pow_pos _)
    refine ⟨numDigits (M * 2 ^ u), _, _, isDigits_of_eq h hs ?_, numDigits_le (by decide) ?_⟩
    · unfold value bin
      rw [Int.sub_self, Rat.zpow_zero, Rat.mul_one, Rat.zpow_natCast]
      push_cast; rfl
    · have hu : u ≤ 971 := by have := h.2.2.2.1; omega
      calc M * 2 ^ u < 2 ^ 53 * 2 ^ u := Nat.mul_lt_mul_of_pos_right hM (Nat.two_pow_pos u)
        _ ≤ 2 ^ 53 * 2 ^ 971 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)
        _ < 10 ^ 800 := by decide +kernel
  · obtain ⟨u, hu⟩ : ∃ u : Nat, E = -(u : Int) := ⟨(-E).toNat, by omega⟩
    subst hu
    have hs : 0 < M * 5 ^ u := Nat.mul_pos h0 (Nat.pow_pos (by decide))
    refine ⟨numDigits (M * 5 ^ u) - u, _, _, isDigits_of_eq h hs ?_, numDigits_le (by decide) ?_⟩
    · unfold value bin
      rw [show numDigits (M * 5 ^ u) - (u : Int) - (numDigits (M * 5 ^ u) : Nat) = -(u : Int) by omega,
        Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast]
      have e10 : (10 : Rat) ^ u = 2 ^ u * 5 ^ u := by
        have : ((10 ^ u : Nat) : Rat) = ((2 ^ u * 5 ^ u : Nat) : Rat) := by rw [← Nat.mul_pow]
        push_cast at this; exact this
      have a0 : (2 : Rat) ^ u ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
      have b0 : (5 : Rat) ^ u ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
      rw [e10]
      push_cast
      have := Rat.mul_inv_cancel _ b0
      grind
    · have hu : u ≤ 1074 := by have := h.2.2.1; omega
      calc M * 5 ^ u < 2 ^ 53 * 5 ^ u := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by decide))
        _ ≤ 2 ^ 53 * 5 ^ 1074 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)
        _ < 10 ^ 800 := by decide +kernel

/-- The least number of digits with a candidate. -/
theorem exists_least_digits {x : Rat} (K : Nat) {n : Int} {s : Nat} (hd : IsDigits x n K s) :
    ∃ n₀ k₀ s₀, IsDigits x n₀ k₀ s₀ ∧ k₀ ≤ K ∧ ∀ n' k' s', IsDigits x n' k' s' → k₀ ≤ k' := by
  by_cases hex : ∃ n' k' s', IsDigits x n' k' s' ∧ k' < K
  · obtain ⟨n', k', s', hd', hlt⟩ := hex
    obtain ⟨n₀, k₀, s₀, h0, hle, hmin⟩ := exists_least_digits k' hd'
    exact ⟨n₀, k₀, s₀, h0, by omega, hmin⟩
  · exact ⟨n, K, s, hd, Nat.le_refl _, fun n' k' s' hd' => Nat.le_of_not_lt fun hlt => hex ⟨n', k', s', hd', hlt⟩⟩
termination_by K

set_option maxRecDepth 100000 in
/-- For the nine smallest numbers `search` finds the digits. -/
theorem search_small : ∀ M, M < 10 → 0 < M → (search M (-1074) 800 1).isSome = true := by
  decide +kernel

/-- **Every positive binary64 number has digits as step 5 asks.** -/
theorem exists_shortest (h : Normal M E) : ∃ n k s, Shortest (bin M E) n k s := by
  by_cases hx : M < 10 ∧ E = -1074
  · obtain ⟨hM, rfl⟩ := hx
    have hs := search_small M hM h.1
    obtain ⟨⟨n, k, s⟩, he⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨n, k, s, search_sound h 800 1 (Nat.le_refl _) (fun j hj hjk => absurd hjk (by omega)) he⟩
  obtain ⟨n, K, s, hd, -⟩ := exists_exact h
  obtain ⟨n₀, k₀, s₀, hd₀, -, hmin⟩ := exists_least_digits K hd
  have hk := hd₀.1
  have hmem := (mem_candidates h hk).2 hd₀
  generalize hc : candidates M E k₀ = l at hmem
  cases l with
  | nil => cases hmem
  | cons c cs =>
    obtain ⟨hr, hall⟩ := pick_spec (bin M E) k₀ c cs
    generalize pick (bin M E) k₀ c cs = r at hr hall
    rw [← hc] at hr hall
    have hdr := (mem_candidates h hk).1 hr
    have cr : ∀ n' s', IsDigits (bin M E) n' k₀ s' → distance (bin M E) k₀ r ≤ distance (bin M E) k₀ (n', s') :=
      fun n' s' hd' => (hall (n', s') ((mem_candidates h hk).2 hd')).1
    refine ⟨r.1, k₀, r.2, hdr, hmin, cr, fun n' s' hd' hde => ?_⟩
    refine Decidable.byContradiction fun hno => ?_
    have hodd : r.2 % 2 ≠ 0 := fun e => hno (.inr e)
    have hs' : s' % 2 ≠ 0 := fun e => hodd ((hall (n', s') ((mem_candidates h hk).2 hd')).2 hde e)
    rcases (show value r.1 k₀ r.2 < value n' k₀ s' ∨ value n' k₀ s' < value r.1 k₀ r.2 by grind) with hv | hv
    · rcases closest_pair h hmin hdr hd' cr hde.symm hv with ⟨-, h2⟩ | ⟨-, -, hM, hE⟩
      · omega
      · exact hx ⟨hM, hE⟩
    · have cr' : ∀ n'' s'', IsDigits (bin M E) n'' k₀ s'' →
          distance (bin M E) k₀ (n', s') ≤ distance (bin M E) k₀ (n'', s'') :=
        fun n'' s'' hd'' => (show distance (bin M E) k₀ (n', s') = distance (bin M E) k₀ r from hde) ▸ cr n'' s'' hd''
      rcases closest_pair h hmin hd' hdr cr' hde hv with ⟨-, h2⟩ | ⟨-, -, hM, hE⟩
      · omega
      · exact hx ⟨hM, hE⟩

/-! ## The text of a positive number -/

theorem Shortest.isBinary64 {x : Rat} {n : Int} {k s : Nat} (h : Shortest x n k s) : IsBinary64 x :=
  h.1.2.2.2.2.1.1

/-- `positiveText?` is step 5 to 10 for positive binary64 numbers. -/
theorem positiveText?_iff {x : Rat} {cs : List Char} :
    positiveText? x = some cs ↔ 0 < x ∧ ∃ n k s, Shortest x n k s ∧ cs = layout n k s := by
  constructor
  · intro hp
    unfold positiveText? at hp
    split at hp
    · cases hp
    · rename_i r hn
      obtain ⟨h, rfl⟩ := normal?_sound hn
      obtain ⟨⟨n, k, s⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨normal_pos h, n, k, s, search_sound h 800 1 (Nat.le_refl _) (fun j hj hjk => absurd hjk (by omega)) hs,
        layout'_eq _ _ _⟩
  · rintro ⟨h0, n, k, s, hS, rfl⟩
    obtain ⟨M, E, hN, rfl⟩ := exists_normal hS.isBinary64 h0
    obtain ⟨r, hr⟩ := normal?_complete hN
    obtain ⟨h, he⟩ := normal?_sound hr
    rw [← he] at hS
    obtain ⟨_, K, _, hd, hK⟩ := exists_exact h
    have hkK := hS.2.1 _ _ _ hd
    unfold positiveText?
    rw [hr]
    simp only
    rw [search_complete h hS 800 1 (Nat.le_refl _) hS.1.1 (by omega)]
    exact congrArg some (layout'_eq _ _ _)

/-! ## The exponent of a binary64 decimal -/

theorem mul_two_zpow_eq (m : Int) (K j : Nat) :
    (m : Rat) * 2 ^ (-(K : Int) + j) = ((m * 2 ^ j * 5 ^ K : Int) : Rat) * (10 : Rat) ^ (-(K : Int)) := by
  rw [Rat.zpow_add (by decide), Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, Rat.zpow_natCast,
    ten_pow]
  have a0 : (2 : Rat) ^ K ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have b0 : (5 : Rat) ^ K ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  push_cast
  have := Rat.mul_inv_cancel _ b0
  grind

/-- A decimal that is a binary64 number has an exponent between -1074 and 308. -/
theorem exponent_bounds {d : Decimal} (h : IsBinary64 d.toRat) :
    -1074 ≤ d.exponent ∧ d.exponent ≤ 308 := by
  constructor
  · obtain ⟨m, e, hx, -, he, -⟩ := h
    obtain ⟨j, hj⟩ : ∃ j : Nat, e = -1074 + j := ⟨(e + 1074).toNat, by omega⟩
    have hr : d.toRat = ((m * 2 ^ j * 5 ^ 1074 : Int) : Rat) * (10 : Rat) ^ (-((1074 : Nat) : Int)) := by
      rw [hx, hj]; exact mul_two_zpow_eq m 1074 j
    refine Int.not_lt.mp fun hlt => ?_
    have hred : d.coefficient % 10 ≠ 0 := by have := d.reduced; omega
    have := (Decimal.eq_of_mul_zpow_eq (Int.le_of_lt hlt) hred hr).2
    omega
  · have hr := (roundsToBinary64_self_iff.2 h).1
    have := (Decimal.inBinary64Range_iff d).1 hr
    split at this
    · exact this.1
    · omega

/-! ## Uniqueness -/

/-- **The digits of step 5 are unique.** -/
theorem Shortest.unique {x : Rat} {n n' : Int} {k k' s s' : Nat} (hpos : 0 < x) (h : Shortest x n k s)
    (h' : Shortest x n' k' s') : n = n' ∧ k = k' ∧ s = s' := by
  have hk : k = k' := Nat.le_antisymm (h.2.1 _ _ _ h'.1) (h'.2.1 _ _ _ h.1)
  subst hk
  obtain ⟨M, E, hN, rfl⟩ := exists_normal h.isBinary64 hpos
  have d1 := h.2.2.1 _ _ h'.1
  have d2 := h'.2.2.1 _ _ h.1
  have hd : distance (bin M E) k (n, s) = distance (bin M E) k (n', s') := Rat.le_antisymm d1 d2
  have hv : value n k s = value n' k s' := by
    refine Decidable.byContradiction fun hne => ?_
    have e1 : s % 2 = 0 := (h.2.2.2 _ _ h'.1 hd.symm).resolve_left (Ne.symm hne)
    have e2 : s' % 2 = 0 := (h'.2.2.2 _ _ h.1 hd).resolve_left hne
    rcases (show value n k s < value n' k s' ∨ value n' k s' < value n k s by grind) with hv | hv
    · rcases closest_pair hN h.2.1 h.1 h'.1 h.2.2.1 hd hv with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> omega
    · rcases closest_pair hN h.2.1 h'.1 h.1 h'.2.2.1 hd.symm hv with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;> omega
  obtain ⟨hk, a1, a2, -⟩ := h.1
  obtain ⟨-, b1, b2, -⟩ := h'.1
  obtain ⟨e1, e2⟩ := value_inj hk a1 a2 b1 b2 hv
  exact ⟨e1, rfl, e2⟩

theorem NumberText.pos_iff {x : Rat} {cs : List Char} (hx : 0 < x) :
    NumberText x cs ↔ ∃ n k s, Shortest x n k s ∧ cs = layout n k s := by
  constructor
  · intro h
    cases h with
    | zero => exact absurd hx Rat.lt_irrefl
    | negative hm _ => exact absurd hx (by grind)
    | positive _ h => exact ⟨_, _, _, h, rfl⟩
  · rintro ⟨n, k, s, h, rfl⟩
    exact .positive hx h

theorem NumberText.eq_zero {x : Rat} {cs : List Char} (h : NumberText x cs) (hx : x = 0) : cs = ['0'] := by
  cases h with
  | zero => rfl
  | negative hm _ => subst hx; exact absurd hm Rat.lt_irrefl
  | positive hm _ => subst hx; exact absurd hm Rat.lt_irrefl

/-- **A number has at most one text.** -/
theorem NumberText.unique {x : Rat} {a b : List Char} (ha : NumberText x a) (hb : NumberText x b) : a = b := by
  induction ha generalizing b with
  | zero =>
    cases hb with
    | zero => rfl
    | negative hm _ => exact absurd hm Rat.lt_irrefl
    | positive hm _ => exact absurd hm Rat.lt_irrefl
  | negative hm _ ih =>
    cases hb with
    | zero => exact absurd hm Rat.lt_irrefl
    | negative _ h => rw [ih h]
    | positive hm' _ => exact absurd hm' (by grind)
  | positive hm h =>
    obtain ⟨n', k', s', h', rfl⟩ := (NumberText.pos_iff hm).1 hb
    obtain ⟨rfl, rfl, rfl⟩ := h.unique hm h'
    rfl

/-! ## Existence -/

theorem NumberText.isBinary64 {x : Rat} {cs : List Char} (h : NumberText x cs) : IsBinary64 x := by
  induction h with
  | zero => exact ⟨0, 0, by rw [Rat.intCast_zero, Rat.zero_mul], by decide, by decide, by decide⟩
  | negative _ _ ih => have := ih.neg; rwa [Rat.neg_neg] at this
  | positive _ h => exact h.isBinary64

/-- **Every binary64 number has a text**, and only these. -/
theorem exists_numberText_iff {x : Rat} : (∃ cs, NumberText x cs) ↔ IsBinary64 x := by
  refine ⟨fun ⟨_, h⟩ => h.isBinary64, fun hx => ?_⟩
  have pos : ∀ y, IsBinary64 y → 0 < y → ∃ cs, NumberText y cs := by
    intro y hy h0
    obtain ⟨M, E, hN, rfl⟩ := exists_normal hy h0
    obtain ⟨n, k, s, h⟩ := exists_shortest hN
    exact ⟨_, .positive h0 h⟩
  rcases (show x = 0 ∨ 0 < x ∨ x < 0 by grind) with rfl | h0 | h0
  · exact ⟨_, .zero⟩
  · exact pos x hx h0
  · obtain ⟨cs, h⟩ := pos (-x) hx.neg (by grind)
    exact ⟨_, .negative h0 h⟩

/-! ## The checker -/

theorem toRat_neg_iff {d : Decimal} : d.toRat < 0 ↔ d.coefficient < 0 := by
  have hp := ten_zpow_pos d.exponent
  unfold Decimal.toRat
  constructor
  · intro h
    refine Int.not_le.mp fun hc => ?_
    have : (0 : Rat) ≤ d.coefficient := Rat.intCast_nonneg.mpr hc
    have := Rat.mul_nonneg this (Rat.le_of_lt hp)
    grind
  · intro hc
    have : (d.coefficient : Rat) < 0 := Rat.intCast_neg_iff.mpr hc
    have := (Rat.mul_lt_mul_right hp).2 this
    rwa [Rat.zero_mul] at this

theorem toRat_pos_iff {d : Decimal} : 0 < d.toRat ↔ 0 < d.coefficient := by
  have hp := ten_zpow_pos d.exponent
  unfold Decimal.toRat
  constructor
  · intro h
    refine Int.not_le.mp fun hc => ?_
    have : (d.coefficient : Rat) ≤ 0 := Rat.intCast_nonpos.mpr hc
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
    rw [Rat.zero_mul] at this
    grind
  · intro hc
    have : (0 : Rat) < d.coefficient := Rat.intCast_pos.mpr hc
    have := (Rat.mul_lt_mul_right hp).2 this
    rwa [Rat.zero_mul] at this

/-- **`numberText?` decides `NumberText`.** -/
theorem numberText?_iff {d : Decimal} {cs : List Char} : numberText? d = some cs ↔ NumberText d.toRat cs := by
  unfold numberText?
  by_cases hb : d.exponent < -1074 ∨ 308 < d.exponent
  · rw [ite_eq_left hb]
    refine ⟨fun h => (nomatch h), fun h => ?_⟩
    have := exponent_bounds h.isBinary64
    omega
  rw [ite_eq_right hb]
  by_cases h0 : d.coefficient = 0
  · rw [ite_eq_left h0, show d.toRat = 0 from Decimal.toRat_eq_zero.2 h0]
    constructor
    · rintro ⟨⟩; exact .zero
    · intro h
      exact congrArg some (h.eq_zero rfl).symm
  rw [ite_eq_right h0]
  by_cases hn : d.coefficient < 0
  · rw [ite_eq_left hn]
    have hx := toRat_neg_iff.2 hn
    have hx' : 0 < -d.toRat := by grind
    constructor
    · intro h
      obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨-, n, k, s, hS, rfl⟩ := positiveText?_iff.1 h'
      exact .negative hx (.positive hx' hS)
    · intro h
      generalize d.toRat = y at h hx hx' ⊢
      cases h with
      | zero => exact absurd hx Rat.lt_irrefl
      | negative _ h =>
        obtain ⟨n, k, s, hS, rfl⟩ := (NumberText.pos_iff hx').1 h
        rw [positiveText?_iff.2 ⟨hx', n, k, s, hS, rfl⟩]
        rfl
      | positive hm _ => exact absurd hm (by grind)
  · rw [ite_eq_right hn]
    have hx := toRat_pos_iff (d := d) |>.2 (by omega)
    rw [positiveText?_iff, NumberText.pos_iff hx]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

end JsonSpec.Rfc8785
