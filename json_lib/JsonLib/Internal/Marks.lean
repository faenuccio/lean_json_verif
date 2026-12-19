/-
# Marks for sixteen bytes

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`marks` makes a number of 16 bytes, with a 1 for each byte that has a property, and `lowestBit` finds the first of them. So the loops of
`JsonLib.Internal.Scan` look at 16 bytes at once. Bit masks of this kind are the method of simdjson (https://github.com/simdjson/simdjson;
G. Langdale and D. Lemire, "Parsing Gigabytes of JSON per Second", https://arxiv.org/abs/1902.08318).
`lowestBit` counts bits in parallel, a well-known method (see "Counting bits set, in parallel" in Sean Eron Anderson's "Bit Twiddling
Hacks", https://graphics.stanford.edu/~seander/bithacks.html). See `CREDITS.md`.

Both are written in a form that the C compiler of Lean recognises. For x86-64 it makes of `marks` one load, a few vector instructions (`pcmpeqb`
compares 16 bytes) and `pmovmskb`, which collects the bits, and of `lowestBit` the one instruction `tzcnt`. In another form the result is the same but
may take several times as long, for instance with `∨` between three conditions in place of `|||` between three `flag`s, or with `UInt64.log2`, which is a
loop over the bits. `lake test` measures both, so after a change here, or with a new version of Lean, it says whether the form is still recognised.
-/
module

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- 1 if `c`, else 0. -/
@[inline] abbrev flag (c : Prop) [Decidable c] : UInt8 := if c then 1 else 0

/-- Bit `k` is `f` of byte `k`, where `f` is 0 or 1. -/
@[inline] def marks (f : UInt8 → UInt8) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) : UInt32 :=
  (f b0).toUInt32 ||| (f b1).toUInt32 <<< 1 ||| (f b2).toUInt32 <<< 2 ||| (f b3).toUInt32 <<< 3 ||| (f b4).toUInt32 <<< 4 |||
  (f b5).toUInt32 <<< 5 ||| (f b6).toUInt32 <<< 6 ||| (f b7).toUInt32 <<< 7 ||| (f b8).toUInt32 <<< 8 ||| (f b9).toUInt32 <<< 9 |||
  (f b10).toUInt32 <<< 10 ||| (f b11).toUInt32 <<< 11 ||| (f b12).toUInt32 <<< 12 ||| (f b13).toUInt32 <<< 13 |||
  (f b14).toUInt32 <<< 14 ||| (f b15).toUInt32 <<< 15

/-- Half the bits of each group of two, four and eight are added to the other half. -/
@[inline] def bitPairs (x : UInt64) : UInt64 := x - (x >>> 1 &&& (0x5555555555555555 : UInt64))
@[inline] def bitFours (x : UInt64) : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + (x >>> 2 &&& (0x3333333333333333 : UInt64))
@[inline] def bitEights (x : UInt64) : UInt64 := x + (x >>> 4) &&& (0x0F0F0F0F0F0F0F0F : UInt64)

/-- The place of the lowest 1, for a number that is not 0: the number of ones in `~~~m &&& (m - 1)`, which has a 1 for each 0 below it. -/
@[inline] def lowestBit (m : UInt64) : UInt64 :=
  (bitEights (bitFours (bitPairs (~~~m &&& (m - 1)))) * (0x0101010101010101 : UInt64)) >>> 56

theorem flag_toNat_testBit {b : UInt8} (hb : b = 0 ∨ b = 1) {s : UInt32} (hs : s.toNat < 32) (k : Nat) :
    (b.toUInt32 <<< s).toNat.testBit k = (decide (b = 1) && decide (k = s.toNat)) := by
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rcases hb with rfl | rfl
  · simp
  · by_cases h : k = s.toNat
    · subst h; simp [hs]
    · simp only [h, decide_false, Bool.and_false]
      rcases Nat.lt_or_gt_of_ne h with h | h
      · simp [Nat.not_le.2 h]
      · have : (1 : UInt8).toUInt32.toNat = 2 ^ 0 := rfl
        rw [this, Nat.testBit_two_pow_of_ne (by omega)]; simp

theorem testBit_marks {f : UInt8 → UInt8} (hf : ∀ b, f b = 0 ∨ f b = 1) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) :
    ∀ k, (h : k < 16) → (marks f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15).toNat.testBit k =
      decide (f ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15][k]'h) = 1) := by
  have t := fun b (s : UInt32) hs k => flag_toNat_testBit (hf b) (s := s) hs k
  have t0 : ∀ b k, (f b).toUInt32.toNat.testBit k = (decide (f b = 1) && decide (k = 0)) := fun b k => by
    simpa using t b 0 (by decide) k
  intro k hk
  simp only [marks, UInt32.toNat_or, Nat.testBit_or, t0,
    t _ 1 (by decide), t _ 2 (by decide), t _ 3 (by decide), t _ 4 (by decide), t _ 5 (by decide), t _ 6 (by decide), t _ 7 (by decide),
    t _ 8 (by decide), t _ 9 (by decide), t _ 10 (by decide), t _ 11 (by decide), t _ 12 (by decide), t _ 13 (by decide),
    t _ 14 (by decide), t _ 15 (by decide)]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | k + 16, hk => omega

theorem marks_lt {f : UInt8 → UInt8} (hf : ∀ b, f b = 0 ∨ f b = 1) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) (k : Nat)
    (hk : 16 ≤ k) : (marks f b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15).toNat.testBit k = false := by
  have t := fun b (s : UInt32) hs => flag_toNat_testBit (hf b) (s := s) hs k
  have t0 : ∀ b, (f b).toUInt32.toNat.testBit k = (decide (f b = 1) && decide (k = 0)) := fun b => by
    simpa using t b 0 (by decide)
  simp only [marks, UInt32.toNat_or, Nat.testBit_or, t0,
    t _ 1 (by decide), t _ 2 (by decide), t _ 3 (by decide), t _ 4 (by decide), t _ 5 (by decide), t _ 6 (by decide), t _ 7 (by decide),
    t _ 8 (by decide), t _ 9 (by decide), t _ 10 (by decide), t _ 11 (by decide), t _ 12 (by decide), t _ 13 (by decide),
    t _ 14 (by decide), t _ 15 (by decide)]
  simp; omega

theorem toNat_lowestBit {m : UInt64} {k : Nat} (hk : k < 64) (h : m.toNat.testBit k = true) (hl : ∀ j < k, m.toNat.testBit j = false) :
    (lowestBit m).toNat = k := by
  have e : ~~~m &&& (m - 1) = .ofNat (2 ^ k - 1) := by
    have hw := m.toNat_lt
    have h0 : 1 ≤ m.toNat := Nat.one_le_iff_ne_zero.2 fun e => by simp [e] at h
    have hlow : m.toNat % 2 ^ k = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < k
      · simp [hl j hj]
      · simp [hj]
    have hodd : m.toNat / 2 ^ k % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq] at h; exact of_decide_eq_true h
    have hm : m.toNat = 2 ^ k * (2 * (m.toNat / 2 ^ k / 2) + 1) + 0 := by
      have := Nat.div_add_mod m.toNat (2 ^ k); rw [hlow] at this
      rw [show 2 * (m.toNat / 2 ^ k / 2) + 1 = m.toNat / 2 ^ k by omega]; exact this.symm
    have hp := Nat.two_pow_pos k
    have hm1 : m.toNat - 1 = 2 ^ k * (2 * (m.toNat / 2 ^ k / 2)) + (2 ^ k - 1) := by
      rw [Nat.mul_add] at hm; omega
    generalize m.toNat / 2 ^ k / 2 = q at hm hm1
    have hk' : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using h0)), UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, show (1 : UInt64).toNat = 1 from rfl, hm1, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
    have hn : (~~~m).toNat.testBit j = (decide (j < 64) && !m.toNat.testBit j) := by
      rw [UInt64.toNat_not, show UInt64.size - 1 - m.toNat = 2 ^ 64 - (m.toNat + 1) by simp only [UInt64.size]; omega,
        Nat.testBit_two_pow_sub_succ hw]
    rw [hn]
    by_cases hj : j < k
    · simp [hj, hl j hj]; omega
    · rw [hm, Nat.testBit_two_pow_mul_add _ hp]
      simp only [hj, ite_false, decide_false]
      cases j - k with
      | zero => simp
      | succ n => simp [Nat.testBit_succ, Nat.mul_add_div]
  have all : ∀ k < 64, ((bitEights (bitFours (bitPairs (.ofNat (2 ^ k - 1)))) * (0x0101010101010101 : UInt64)) >>> 56).toNat = k := by decide +kernel
  rw [lowestBit, e]; exact all k hk

/-- If some bit is 1, there is a lowest one. -/
theorem lowest_testBit {x : Nat} : ∀ {n : Nat}, (∃ k < n, x.testBit k = true) → ∃ k < n, x.testBit k = true ∧ ∀ j < k, x.testBit j = false
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨k, hk, h⟩ => by
    by_cases e : ∃ k < n, x.testBit k = true
    · obtain ⟨k, hk, h⟩ := lowest_testBit e; exact ⟨k, by omega, h⟩
    · refine ⟨k, hk, h, fun j hj => ?_⟩
      exact Bool.eq_false_iff.2 fun hj' => e ⟨j, by omega, hj'⟩

end JsonLib.Internal
