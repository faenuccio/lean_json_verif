/-
# Numbers in a window of a text

The steps of the cursor that read numbers read in a window of a text (`Win`) as in the text, where they end inside the window:
the end of an integer (`integerEnd_win`, `plainEnd?_win`), the number between two positions (`number_win`), and the readers
`natAt`, `intAt`, `natFromText` and `intFromText` (`natAt_local` and the others).
-/
module

public import JsonLibVerif.CursorWin

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a b : ByteArray} {s : USize}

theorem eq_sub_wn {x y : USize} (h : s.toNat ≤ y.toNat) (hx : x.toNat = y.toNat - s.toNat) : x = y - s :=
  USize.toNat_inj.1 (by rw [Win.sub_toNat h]; exact hx)

theorem sub_lt_sub_wn {x y : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) : x - s < y - s ↔ x < y := by
  rw [USize.lt_iff_toNat_lt, USize.lt_iff_toNat_lt, Win.sub_toNat hx, Win.sub_toNat hy]; omega

theorem sub_le_sub_wn {x y : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) : x - s ≤ y - s ↔ x ≤ y := by
  rw [USize.le_iff_toNat_le, USize.le_iff_toNat_le, Win.sub_toNat hx, Win.sub_toNat hy]; omega

theorem sub_sub_sub_wn (x y s : USize) : x - s - (y - s) = x - y := by grind

theorem sub_eq_sub_wn {x y : USize} : x - s = y - s ↔ x = y := by
  constructor
  · intro h; grind
  · intro h; rw [h]

/-! ## The end of an integer -/

theorem later_pos_wn {i e : USize} (h : Later a i e) (h0 : e ≠ 0) : i.toNat < e.toNat ∧ e.toNat ≤ a.size := by
  rcases h with h | h
  · exact absurd h h0
  · exact h

theorem digits1_gt_wn {i : USize} (h : digits1 a i ≠ 0) : i < digits1 a i := by
  unfold digits1 at h ⊢
  dsimp only at h ⊢
  by_cases hl : i < digitsEnd a i
  · rw [ite_eq_left hl]; exact hl
  · rw [ite_eq_right hl] at h; exact absurd rfl h

theorem digitsEnd_eq_wn (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h2 : i.toNat ≤ s.toNat + b.size)
    (hE : (digitsEnd a i).toNat ≤ s.toNat + b.size) : digitsEnd b (i - s) = digitsEnd a i - s := by
  have := digitsEnd_win w i h1 h2
  have := le_digitsEnd a i
  exact eq_sub_wn (by omega) (by omega)

theorem digits1_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h2 : i.toNat ≤ s.toNat + b.size)
    (h0 : digits1 a i ≠ 0) (hE : (digits1 a i).toNat ≤ s.toNat + b.size) : digits1 b (i - s) = digits1 a i - s := by
  have hg := digits1_gt_wn h0
  unfold digits1 at hg hE ⊢
  dsimp only at hg hE ⊢
  have hl : i < digitsEnd a i := by
    by_cases hn : i < digitsEnd a i
    · exact hn
    · rw [ite_eq_right hn] at hg; exact absurd hg USize.not_lt_zero
  rw [ite_eq_left hl] at hE ⊢
  rw [digitsEnd_eq_wn w h1 h2 hE, ite_eq_left ((sub_lt_sub_wn h1 (by have := USize.lt_iff_toNat_lt.1 hl; omega)).2 hl)]

theorem exponentEnd_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : exponentEnd a i ≠ 0)
    (hE : (exponentEnd a i).toNat ≤ s.toNat + b.size) : exponentEnd b (i - s) = exponentEnd a i - s := by
  have hg := later_pos_wn (later_exponentEnd (a := a) i) h0
  have hi : i.toNat < s.toNat + b.size := by omega
  have hb := (w.lt_iff h1).2 hi
  have ha := w.a_lt hi
  have hs := toNat_succ ha
  unfold exponentEnd at h0 hE ⊢
  rw [dite_eq_left ha] at h0 hE ⊢
  rw [dite_eq_left hb, w.uget h1 hb ha]
  dsimp only at h0 hE ⊢
  split
  · next hc =>
    rw [ite_eq_left hc] at h0 hE
    rw [← Win.succ_sub]
    exact digits1_win w (by omega) (by omega) h0 hE
  · next hc =>
    rw [ite_eq_right hc] at h0 hE
    exact digits1_win w h1 (by omega) h0 hE

theorem exponent?_ge_wn {i : USize} (h : exponent? a i ≠ 0) : i.toNat ≤ (exponent? a i).toNat := by
  unfold exponent? at h ⊢
  split
  · next hi =>
    rw [dite_eq_left hi] at h
    dsimp only at h ⊢
    split
    · next hc =>
      rw [ite_eq_left hc] at h
      have := later_pos_wn (later_exponentEnd (a := a) (i + 1)) h
      have := toNat_succ hi
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem exponent?_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h2 : i.toNat ≤ s.toNat + b.size)
    (h0 : exponent? a i ≠ 0) (hE : (exponent? a i).toNat ≤ s.toNat + b.size) : exponent? b (i - s) = exponent? a i - s := by
  by_cases hi : i.toNat < s.toNat + b.size
  · have hb := (w.lt_iff h1).2 hi
    have ha := w.a_lt hi
    have hs := toNat_succ ha
    unfold exponent? at h0 hE ⊢
    rw [dite_eq_left ha] at h0 hE ⊢
    rw [dite_eq_left hb, w.uget h1 hb ha]
    dsimp only at h0 hE ⊢
    split
    · next hc =>
      rw [ite_eq_left hc] at h0 hE
      rw [← Win.succ_sub]
      exact exponentEnd_win w (by omega) h0 hE
    · rfl
  · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
    have hie : i.toNat = s.toNat + b.size := by omega
    unfold exponent? at h0 hE ⊢
    rw [dite_eq_right hb]
    split
    · next ha =>
      rw [dite_eq_left ha] at h0 hE
      dsimp only at h0 hE ⊢
      split
      · next hc =>
        rw [ite_eq_left hc] at h0 hE
        have := later_pos_wn (later_exponentEnd (a := a) (i + 1)) h0
        have := toNat_succ ha
        omega
      · rfl
    · rfl

theorem fraction?_ge_wn {i : USize} (h : fraction? a i ≠ 0) : i.toNat ≤ (fraction? a i).toNat := by
  unfold fraction? at h ⊢
  split
  · next hi =>
    rw [dite_eq_left hi] at h
    dsimp only at h ⊢
    split
    · next hc =>
      rw [ite_eq_left hc] at h
      split
      · next hj => rw [ite_eq_left hj] at h; exact absurd rfl h
      · next hj =>
        rw [ite_eq_right hj] at h
        have := exponent?_ge_wn h
        have := digits1_gt_wn hj
        have := USize.lt_iff_toNat_lt.1 this
        have := toNat_succ hi
        omega
    · next hc =>
      rw [ite_eq_right hc] at h
      exact exponent?_ge_wn h
  · exact Nat.le_refl _

theorem fraction?_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h2 : i.toNat ≤ s.toNat + b.size)
    (h0 : fraction? a i ≠ 0) (hE : (fraction? a i).toNat ≤ s.toNat + b.size) : fraction? b (i - s) = fraction? a i - s := by
  by_cases hi : i.toNat < s.toNat + b.size
  · have hb := (w.lt_iff h1).2 hi
    have ha := w.a_lt hi
    have hs := toNat_succ ha
    unfold fraction? at h0 hE ⊢
    rw [dite_eq_left ha] at h0 hE ⊢
    rw [dite_eq_left hb, w.uget h1 hb ha]
    dsimp only at h0 hE ⊢
    split
    · next hc =>
      rw [ite_eq_left hc] at h0 hE
      have hj : ¬ digits1 a (i + 1) = 0 := fun e => by rw [ite_eq_left e] at h0; exact h0 rfl
      rw [ite_eq_right hj] at h0 hE
      have hg := USize.lt_iff_toNat_lt.1 (digits1_gt_wn hj)
      have hge := exponent?_ge_wn h0
      rw [← Win.succ_sub, digits1_win w (by omega) (by omega) hj (by omega)]
      have hj' : ¬ digits1 a (i + 1) - s = 0 := fun e => by
        have := congrArg USize.toNat e; rw [Win.sub_toNat (by omega)] at this; simp at this; omega
      rw [ite_eq_right hj', ite_eq_right hj]
      exact exponent?_win w (by omega) (by omega) h0 hE
    · next hc =>
      rw [ite_eq_right hc] at h0 hE
      exact exponent?_win w h1 h2 h0 hE
  · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
    have hie : i.toNat = s.toNat + b.size := by omega
    unfold fraction? at h0 hE ⊢
    rw [dite_eq_right hb]
    split
    · next ha =>
      rw [dite_eq_left ha] at h0 hE
      have := toNat_succ ha
      dsimp only at h0 hE ⊢
      split
      · next hc =>
        rw [ite_eq_left hc] at h0 hE
        have hj : ¬ digits1 a (i + 1) = 0 := fun e => by rw [ite_eq_left e] at h0; exact h0 rfl
        rw [ite_eq_right hj] at h0 hE
        have hg := USize.lt_iff_toNat_lt.1 (digits1_gt_wn hj)
        have hge := exponent?_ge_wn h0
        omega
      · next hc =>
        rw [ite_eq_right hc] at h0 hE
        unfold exponent? at h0 hE ⊢
        rw [dite_eq_left ha] at h0 hE ⊢
        dsimp only at h0 hE ⊢
        split
        · next hc2 =>
          rw [ite_eq_left hc2] at h0 hE
          have := later_pos_wn (later_exponentEnd (a := a) (i + 1)) h0
          omega
        · rfl
    · rfl

/-- `integerEnd` in the window: where it ends inside the window, it ends there in the window too. The byte at the end of the
window, which the text may have, is one that does not continue the number, so that its end is the end of the window. -/
theorem integerEnd_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : integerEnd a i ≠ 0)
    (hE : (integerEnd a i).toNat ≤ s.toNat + b.size) : integerEnd b (i - s) = integerEnd a i - s := by
  have hg := later_pos_wn (later_integerEnd (a := a) i) h0
  have hi : i.toNat < s.toNat + b.size := by omega
  have hb := (w.lt_iff h1).2 hi
  have ha := w.a_lt hi
  have hs := toNat_succ ha
  unfold integerEnd at h0 hE ⊢
  rw [dite_eq_left ha] at h0 hE ⊢
  rw [dite_eq_left hb, w.uget h1 hb ha]
  dsimp only at h0 hE ⊢
  split
  · next hc =>
    rw [ite_eq_left hc] at h0 hE
    rw [← Win.succ_sub]
    exact fraction?_win w (by omega) (by omega) h0 hE
  · next hc =>
    rw [ite_eq_right hc] at h0 hE
    split
    · next hd =>
      rw [ite_eq_left hd] at h0 hE
      have hge := fraction?_ge_wn h0
      have := le_digitsEnd a (i + 1)
      rw [← Win.succ_sub, digitsEnd_eq_wn w (by omega) (by omega) (by omega)]
      exact fraction?_win w (by omega) (by omega) h0 hE
    · next hd => rw [ite_eq_right hd] at h0; exact absurd rfl h0

/-- The end that `plainEnd?` gives where it does not give up: after the first digit, or after the digits. -/
theorem plainEnd?_d_wn {j : USize} {c : UInt8} (h0 : plainEnd? a j c ≠ 0) :
    plainEnd? a j c = if c = 0x30 then j + 1 else digitsEnd a (j + 1) := by
  unfold plainEnd? at h0 ⊢
  generalize (if c = 0x30 then j + 1 else digitsEnd a (j + 1)) = d at h0 ⊢
  dsimp only at h0 ⊢
  split
  · next hd =>
    rw [dite_eq_left hd] at h0
    split
    · next hc => rw [ite_eq_left hc] at h0; exact absurd rfl h0
    · rfl
  · rfl

theorem plainEnd?_gt_wn {j : USize} {c : UInt8} (hj : j < a.usize) (h0 : plainEnd? a j c ≠ 0) :
    j.toNat < (plainEnd? a j c).toNat ∧ (plainEnd? a j c).toNat ≤ a.size := by
  rw [plainEnd?_d_wn h0]
  have := toNat_succ hj
  have := lt_size hj
  split
  · omega
  · have := le_digitsEnd a (j + 1)
    have := digitsEnd_le (a := a) (j + 1) (by omega)
    omega

/-- `plainEnd?` in the window, as `integerEnd_win`. -/
theorem plainEnd?_win (w : Win a b s) {j : USize} {c : UInt8} (hj : j < a.usize) (h1 : s.toNat ≤ j.toNat)
    (h0 : plainEnd? a j c ≠ 0) (hE : (plainEnd? a j c).toNat ≤ s.toNat + b.size) :
    plainEnd? b (j - s) c = plainEnd? a j c - s := by
  have hg := plainEnd?_gt_wn hj h0
  have hs := toNat_succ hj
  have hd := plainEnd?_d_wn h0
  have hdb : (if c = 0x30 then j - s + 1 else digitsEnd b (j - s + 1)) =
      (if c = 0x30 then j + 1 else digitsEnd a (j + 1)) - s := by
    rw [hd] at hE
    split
    · exact (Win.succ_sub j).symm
    · next hc =>
      rw [ite_eq_right hc] at hE
      have := le_digitsEnd a (j + 1)
      rw [← Win.succ_sub, digitsEnd_eq_wn w (by omega) (by omega) hE]
  rw [hd] at hg hE ⊢
  unfold plainEnd? at h0 ⊢
  rw [hdb]
  generalize (if c = 0x30 then j + 1 else digitsEnd a (j + 1)) = d at hg hE h0 ⊢
  have hsd : s.toNat ≤ d.toNat := by omega
  dsimp only at h0 ⊢
  by_cases hi : d.toNat < s.toNat + b.size
  · have hb := (w.lt_iff hsd).2 hi
    have ha := w.a_lt hi
    rw [dite_eq_left hb, w.uget hsd hb ha]
    rw [dite_eq_left ha] at h0
    by_cases hc : a.uget d (lt_size ha) = 0x2E ∨ a.uget d (lt_size ha) = 0x65 ∨ a.uget d (lt_size ha) = 0x45
    · rw [ite_eq_left hc] at h0; exact absurd rfl h0
    · rw [ite_eq_right hc]
  · have hb : ¬ d - s < b.usize := fun e => hi ((w.lt_iff hsd).1 e)
    rw [dite_eq_right hb]

/-! ## The number between two positions -/

theorem pointEnd_stop_wn (x : ByteArray) {i e : USize} (h : ¬ i < e) : pointEnd x i e = e := by
  rw [pointEnd.eq_1]; split <;> simp_all

/-- `pointEnd` inside the window: it looks only at bytes from `i` to `e`. -/
theorem pointEnd_win (w : Win a b s) : ∀ (n : Nat) {i e : USize}, e.toNat - i.toNat = n → s.toNat ≤ i.toNat →
    i.toNat ≤ e.toNat → e.toNat ≤ s.toNat + b.size →
    pointEnd b (i - s) (e - s) = pointEnd a i e - s ∧ i.toNat ≤ (pointEnd a i e).toNat ∧ (pointEnd a i e).toNat ≤ e.toNat
  | n, i, e, hn, h1, hie, he => by
    by_cases hlt : i < e
    · have hi' := USize.lt_iff_toNat_lt.1 hlt
      have hi : i.toNat < s.toNat + b.size := by omega
      have hb := (w.lt_iff h1).2 hi
      have ha := w.a_lt hi
      have hs := toNat_succ ha
      have hlt' : i - s < e - s := (sub_lt_sub_wn h1 (by omega)).2 hlt
      rw [pointEnd.eq_1 b, dite_eq_left hb, ite_eq_left hlt', w.uget h1 hb ha, pointEnd.eq_1 a, dite_eq_left ha, ite_eq_left hlt]
      dsimp only
      split
      · exact ⟨rfl, Nat.le_refl _, by omega⟩
      · rw [← Win.succ_sub]
        obtain ⟨h, h', h''⟩ := pointEnd_win w (n - 1) (i := i + 1) (e := e) (by omega) (by omega) (by omega) he
        exact ⟨h, by omega, h''⟩
    · have : ¬ i - s < e - s := fun h => hlt ((sub_lt_sub_wn h1 (by omega)).1 h)
      rw [pointEnd_stop_wn _ hlt, pointEnd_stop_wn _ this]
      exact ⟨rfl, hie, Nat.le_refl _⟩

theorem digits64_stop_wn (x : ByteArray) {i j : USize} (acc : UInt64) (h : ¬ i < j) : digits64 x i j acc = acc := by
  rw [digits64.eq_1]; split <;> simp_all

/-- `digits64` inside the window. -/
theorem digits64_win (w : Win a b s) : ∀ (n : Nat) {i j : USize} (acc : UInt64), j.toNat - i.toNat = n →
    s.toNat ≤ i.toNat → s.toNat ≤ j.toNat → j.toNat ≤ s.toNat + b.size →
    digits64 b (i - s) (j - s) acc = digits64 a i j acc
  | n, i, j, acc, hn, h1, hj1, hj => by
    by_cases hlt : i < j
    · have hi' := USize.lt_iff_toNat_lt.1 hlt
      have hi : i.toNat < s.toNat + b.size := by omega
      have hb := (w.lt_iff h1).2 hi
      have ha := w.a_lt hi
      have hs := toNat_succ ha
      have hlt' : i - s < j - s := (sub_lt_sub_wn h1 hj1).2 hlt
      rw [digits64.eq_1 b, dite_eq_left hb, ite_eq_left hlt', w.uget h1 hb ha, digits64.eq_1 a, dite_eq_left ha,
        ite_eq_left hlt, ← Win.succ_sub]
      exact digits64_win w (n - 1) _ (by omega) (by omega) hj1 hj
    · have : ¬ i - s < j - s := fun h => hlt ((sub_lt_sub_wn h1 hj1).1 h)
      rw [digits64_stop_wn _ _ hlt, digits64_stop_wn _ _ this]

theorem toUSize_sub_wn {i k : Nat} (hi : i < USize.size) (hk : k ≤ i) : (i - k).toUSize = i.toUSize - k.toUSize := by
  apply USize.toNat_inj.1
  have e1 : (i - k).toUSize.toNat = i - k := USize.toNat_ofNat_of_lt' (by omega)
  have e2 : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' hi
  have e3 : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  rw [e1, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), e2, e3]

/-- The digits from `i` to `j`, in pieces of 18, inside the window. -/
theorem pieces_win (w : Win a b s) : ∀ (n : Nat) {i j : Nat}, j - i = n → s.toNat ≤ i → i ≤ j →
    j ≤ s.toNat + b.size →
    pieces b (i - s.toNat) (j - s.toNat) = pieces a i j
  | n, i, j, hn, h1, hij, hj => by
    have hsz := w.le
    have hsm := w.small
    have hsub : ∀ k, s.toNat ≤ k → k ≤ s.toNat + b.size → (k - s.toNat).toUSize = k.toUSize - s := fun k h h' => by
      have e : s.toNat.toUSize = s := USize.ofNat_toNat
      rw [toUSize_sub_wn (by omega) h, e]
    have hk : ∀ k, k ≤ s.toNat + b.size → k.toUSize.toNat = k := fun k h => USize.toNat_ofNat_of_lt' (by omega)
    rw [pieces.eq_1 b, pieces.eq_1 a, show j - s.toNat - (i - s.toNat) = j - i by omega]
    split
    · rw [hsub i h1 (by omega), hsub j (by omega) hj]
      rw [digits64_win w _ 0 rfl (by rw [hk i (by omega)]; exact h1) (by rw [hk j hj]; omega) (by rw [hk j hj]; exact hj)]
    · rw [show j - s.toNat - 18 = (j - 18) - s.toNat by omega, pieces_win w (n - 18) (i := i) (j := j - 18) (by omega) h1
        (by omega) (by omega), hsub (j - 18) (by omega) (by omega), hsub j (by omega) hj,
        digits64_win w _ 0 rfl (by rw [hk _ (by omega)]; omega) (by rw [hk j hj]; omega) (by rw [hk j hj]; exact hj)]

/-- The digits from `i` to `j` inside the window. -/
theorem digits_win (w : Win a b s) {i j : USize} (h1 : s.toNat ≤ i.toNat) (hij : i.toNat ≤ j.toNat)
    (hj : j.toNat ≤ s.toNat + b.size) : digits b (i - s) (j - s) = digits a i j := by
  rw [digits_pieces (USize.le_iff_toNat_le.2 hij), digits_pieces ((sub_le_sub_wn h1 (by omega)).2 (USize.le_iff_toNat_le.2 hij)),
    Win.sub_toNat h1, Win.sub_toNat (by omega)]
  exact pieces_win w _ rfl h1 hij hj

/-- `zerosStart` inside the window: it looks only at bytes from `i` to `j`. -/
theorem zerosStart_win (w : Win a b s) : ∀ (n : Nat) {i j : USize}, j.toNat = n → s.toNat ≤ i.toNat →
    i.toNat ≤ j.toNat →
    j.toNat ≤ s.toNat + b.size →
    zerosStart b (i - s) (j - s) = zerosStart a i j - s ∧ i.toNat ≤ (zerosStart a i j).toNat ∧
      (zerosStart a i j).toNat ≤ j.toNat
  | n, i, j, hn, h1, hij, hj => by
    by_cases hlt : i < j
    · have hlt' : i - s < j - s := (sub_lt_sub_wn h1 (by omega)).2 hlt
      have hj1 := usize_pred hlt
      have hi' := USize.lt_iff_toNat_lt.1 hlt
      have e : j - s - 1 = j - 1 - s := by grind
      rw [zerosStart.eq_1 b, dite_eq_left hlt', zerosStart.eq_1 a, dite_eq_left hlt, e,
        byteAt_win w (by omega) (by omega)]
      dsimp only
      split
      · rw [← e]
        obtain ⟨h, h', h''⟩ := zerosStart_win w (n - 1) (i := i) (j := j - 1) (by omega) h1 (by omega) (by omega)
        rw [e]
        exact ⟨h, h', by omega⟩
      · exact ⟨rfl, by omega, Nat.le_refl _⟩
    · have hlt' : ¬ i - s < j - s := fun h => hlt ((sub_lt_sub_wn h1 (by omega)).1 h)
      rw [zerosStart.eq_1 b, dite_eq_right hlt', zerosStart.eq_1 a, dite_eq_right hlt]
      exact ⟨rfl, Nat.le_refl _, hij⟩

theorem digits_self_wn (x : ByteArray) (e : USize) : digits x e e = 0 := by
  rw [digits, ite_eq_left (by rw [USize.sub_self]; decide), digits64_stop_wn _ _ (USize.lt_irrefl e)]
  rfl

theorem digits_succ_self_wn (x : ByteArray) {e : USize} (h : e.toNat + 1 < USize.size) : digits x (e + 1) e = 0 := by
  have h1 : (e + 1).toNat = e.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt h
  have hn : ¬ e + 1 < e := fun h' => by have := USize.lt_iff_toNat_lt.1 h'; omega
  rw [digits]
  split
  · rw [digits64_stop_wn _ _ hn]; rfl
  · have e : ∀ k : USize, k.toNat.toUSize = k := fun k => USize.ofNat_toNat
    rw [longDigits_pieces, pieces, ite_eq_left (by omega), e, e, digits64_stop_wn _ _ hn]
    rfl

theorem exponent_self_wn (x : ByteArray) {e : USize} (hs : x.size < USize.size) :
    exponent x e e = 0 := by
  unfold exponent
  by_cases h : e < x.usize
  · have := lt_size h
    rw [digits_succ_self_wn x (by omega), digits_self_wn]
    dsimp only
    split <;> first | rfl | split <;> rfl
  · rw [byteAt, dite_eq_right h, digits_self_wn]
    rfl

/-- The exponent from `i` to `e` inside the window. Where `i` is `e`, the exponent is 0 in both, whatever the byte at `e`. -/
theorem exponent_win (w : Win a b s) {i e : USize} (h1 : s.toNat ≤ i.toNat) (hie : i.toNat ≤ e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : exponent b (i - s) (e - s) = exponent a i e := by
  have hsz := w.le
  have hsm := w.small
  by_cases hlt : i.toNat < e.toNat
  · have hs : (i + 1).toNat = i.toNat + 1 := usize_succ (USize.lt_iff_toNat_lt.2 hlt)
    unfold exponent
    rw [byteAt_win w h1 (by omega), ← Win.succ_sub, digits_win w (by omega) (by omega) he, digits_win w h1 hie he]
  · have : i = e := USize.toNat_inj.1 (by omega)
    subst this
    rw [exponent_self_wn a hsm, exponent_self_wn b (by omega)]

/-- The number from `j` to `e`, inside the window, is the same number in the window. -/
theorem number_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : number b (j - s) (e - s) = number a j e := by
  have hsz := w.le
  have hsm := w.small
  have hca : (if e ≤ a.usize then e else a.usize) = e := by
    rw [ite_eq_left (USize.le_iff_toNat_le.2 (by rw [w.ausize_toNat]; omega))]
  have hcb : (if e - s ≤ b.usize then e - s else b.usize) = e - s := by
    rw [ite_eq_left (USize.le_iff_toNat_le.2 (by rw [w.usize_toNat, Win.sub_toNat (by omega)]; omega))]
  unfold number
  dsimp only
  rw [hca, hcb, byteAt_win w h1 (by omega)]
  have hj1 : (j + 1).toNat = j.toNat + 1 := usize_succ (USize.lt_iff_toNat_lt.2 hje)
  have hi : (if (byteAt a j == 45) = true then j - s + 1 else j - s) =
      (if (byteAt a j == 45) = true then j + 1 else j) - s := by
    split
    · exact (Win.succ_sub j).symm
    · rfl
  have hI1 : s.toNat ≤ (if (byteAt a j == 45) = true then j + 1 else j).toNat ∧
      (if (byteAt a j == 45) = true then j + 1 else j).toNat ≤ e.toNat := by
    split <;> omega
  rw [hi]
  generalize (if (byteAt a j == 45) = true then j + 1 else j) = I at hI1 ⊢
  obtain ⟨hp, hp1, hp2⟩ := pointEnd_win w _ rfl hI1.1 hI1.2 he
  rw [hp]
  generalize pointEnd a I e = P at hp1 hp2 ⊢
  have hm : (if byteAt b (P - s) = 46 ∧ P - s < e - s then pointEnd b (P - s + 1) (e - s) else P - s) =
      (if byteAt a P = 46 ∧ P < e then pointEnd a (P + 1) e else P) - s ∧
      P.toNat ≤ (if byteAt a P = 46 ∧ P < e then pointEnd a (P + 1) e else P).toNat ∧
      (if byteAt a P = 46 ∧ P < e then pointEnd a (P + 1) e else P).toNat ≤ e.toNat := by
    by_cases hPe : P < e
    · have hPe' := USize.lt_iff_toNat_lt.1 hPe
      have hP1 : (P + 1).toNat = P.toNat + 1 := usize_succ hPe
      have hPeb : P - s < e - s := (sub_lt_sub_wn (by omega) (by omega)).2 hPe
      rw [byteAt_win w (by omega) (by omega)]
      by_cases hd : byteAt a P = 46
      · rw [ite_eq_left ⟨hd, hPeb⟩, ite_eq_left ⟨hd, hPe⟩, ← Win.succ_sub]
        obtain ⟨h, h', h''⟩ := pointEnd_win w _ rfl (i := P + 1) (e := e) (by omega) (by omega) he
        exact ⟨h, by omega, h''⟩
      · rw [ite_eq_right (fun h => hd h.1), ite_eq_right (fun h => hd h.1)]
        exact ⟨rfl, Nat.le_refl _, hp2⟩
    · have : ¬ P - s < e - s := fun h => hPe ((sub_lt_sub_wn (by omega) (by omega)).1 h)
      rw [ite_eq_right (fun h => this h.2), ite_eq_right (fun h => hPe h.2)]
      exact ⟨rfl, Nat.le_refl _, hp2⟩
  rw [hm.1]
  obtain ⟨-, hm1, hm2⟩ := hm
  generalize (if byteAt a P = 46 ∧ P < e then pointEnd a (P + 1) e else P) = M at hm1 hm2 ⊢
  have hx : (if M - s < e - s then exponent b (M - s + 1) (e - s) else 0) = (if M < e then exponent a (M + 1) e else 0) := by
    by_cases hMe : M < e
    · have := USize.lt_iff_toNat_lt.1 hMe
      have hM1 : (M + 1).toNat = M.toNat + 1 := usize_succ hMe
      rw [ite_eq_left ((sub_lt_sub_wn (by omega) (by omega)).2 hMe), ite_eq_left hMe, ← Win.succ_sub,
        exponent_win w (by omega) (by omega) he]
    · rw [ite_eq_right (fun h => hMe ((sub_lt_sub_wn (by omega) (by omega)).1 h)), ite_eq_right hMe]
  rw [hx]
  obtain ⟨hz, hz1, hz2⟩ := zerosStart_win w _ rfl (i := I) (j := M) hI1.1 (by omega) (by omega)
  rw [hz]
  generalize zerosStart a I M = Q at hz1 hz2 ⊢
  rw [sub_sub_sub_wn, sub_sub_sub_wn, sub_sub_sub_wn]
  by_cases hq : Q = I
  · rw [ite_eq_left (sub_eq_sub_wn.2 hq), ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq (sub_eq_sub_wn.1 h)), ite_eq_right hq]
    by_cases hqp : Q ≤ P
    · rw [ite_eq_left ((sub_le_sub_wn (by omega) (by omega)).2 hqp), ite_eq_left hqp]
      unfold wholeNumber
      rw [digits_win w hI1.1 hz1 (by omega)]
    · rw [ite_eq_right (fun h => hqp ((sub_le_sub_wn (by omega) (by omega)).1 h)), ite_eq_right hqp]
      have hPQ : P.toNat < Q.toNat := by
        have : ¬ Q.toNat ≤ P.toNat := fun h => hqp (USize.le_iff_toNat_le.2 h)
        omega
      have hP1 : (P + 1).toNat = P.toNat + 1 := usize_succ (USize.lt_iff_toNat_lt.2 hPQ)
      rw [digits64_win w _ 0 rfl hI1.1 (by omega) (by omega), digits_win w hI1.1 hp1 (by omega), ← Win.succ_sub,
        digits_win w (by omega) (by omega) (by omega)]

/-- `wordAt` in the window. -/
theorem wordAt_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : wordAt b (j - s) (e - s) = wordAt a j e := by
  unfold wordAt
  rw [number_win w h1 hje he]

/-- `natWord` in the window: the same value, and the end shifted. -/
theorem natWord_win (w : Win a b s) {o : ReadOptions} {j e e' : USize} {x : Nat} (h1 : s.toNat ≤ j.toNat)
    (hje : j.toNat < e.toNat) (he : e.toNat ≤ s.toNat + b.size) (h : natWord o a j e = .ok x e') :
    natWord o b (j - s) (e - s) = .ok x (e' - s) := by
  obtain ⟨rfl, -⟩ := natWord_spec h
  unfold natWord natFromTextSlow at h ⊢
  rw [sub_sub_sub_wn, wordAt_win w h1 hje he, number_win w h1 hje he]
  split at h
  · next hc =>
    rw [ite_eq_left hc]
    dsimp only at h ⊢
    split at h
    · next hw => rw [ite_eq_left hw]; cases h; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next n hn => (try rw [hn]); cases h; rfl
      · cases h
  · next hc =>
    rw [ite_eq_right hc]
    split at h
    · next n hn => (try rw [hn]); cases h; rfl
    · cases h

/-- `intWord` in the window: the same value, and the end shifted. -/
theorem intWord_win (w : Win a b s) {o : ReadOptions} {j e e' : USize} {x : Int} (h1 : s.toNat ≤ j.toNat)
    (hje : j.toNat < e.toNat) (he : e.toNat ≤ s.toNat + b.size) (h : intWord o a j e = .ok x e') :
    intWord o b (j - s) (e - s) = .ok x (e' - s) := by
  obtain ⟨rfl, -⟩ := intWord_spec h
  unfold intWord intFromTextSlow at h ⊢
  rw [sub_sub_sub_wn, wordAt_win w h1 hje he, number_win w h1 hje he]
  split at h
  · next hc =>
    rw [ite_eq_left hc]
    dsimp only at h ⊢
    split at h
    · next hw =>
      rw [ite_eq_left hw]
      split at h
      · next n hn => (try rw [hn]); cases h; rfl
      · cases h
    · next hw => rw [ite_eq_right hw]; cases h; rfl
  · next hc =>
    rw [ite_eq_right hc]
    split at h
    · next n hn => (try rw [hn]); cases h; rfl
    · cases h

/-! ## The readers of numbers -/

/-- Where a step ends inside the window after white space from `i`, the white space ends at the same place in the window. -/
theorem skipWs_eq_wn (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (hE : (skipWs a i).toNat < s.toNat + b.size) :
    skipWs b (i - s) = skipWs a i - s := by
  have := le_skipWs a i
  have := skipWs_win w i h1 (by omega)
  exact eq_sub_wn (by omega) (by omega)

/-- `natAt` reads in a window as in the text. -/
theorem natAt_local : Local natAt where
  bound := by
    intro o a i e x h hs
    unfold natAt at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    obtain ⟨rfl, -⟩ := natWord_spec h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have := (plainEnd?_gt_wn hj (by intro h0; rw [h0] at hie'; simp at hie')).2
    exact ⟨by omega, this⟩
  win := by
    intro o a b s i e x w h1 h hE
    unfold natAt at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    have h' := h
    obtain ⟨rfl, -⟩ := natWord_spec h'
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have h0 : plainEnd? a (skipWs a i) (a.uget (skipWs a i) (lt_size hj)) ≠ 0 := by
      intro h0; rw [h0] at hie'; simp at hie'
    have hg := plainEnd?_gt_wn hj h0
    have hw := le_skipWs a i
    have hsk := skipWs_eq_wn w h1 (by omega)
    have hjs : s.toNat ≤ (skipWs a i).toNat := by omega
    have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
    unfold natAt
    dsimp only
    rw [hsk, dite_eq_left hb, w.uget hjs hb hj, ite_eq_left hd, plainEnd?_win w hj hjs h0 hE,
      ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]
    exact natWord_win w hjs (by omega) hE h

/-- `natFromText` reads in a window as in the text. -/
theorem natFromText_local : Local natFromText where
  bound := by
    intro o a i e x h hs
    unfold natFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    obtain ⟨rfl, -⟩ := natWord_spec h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have := (later_pos_wn (later_integerEnd (a := a) (skipWs a i)) (by intro h0; rw [h0] at hie'; simp at hie')).2
    exact ⟨by omega, this⟩
  win := by
    intro o a b s i e x w h1 h hE
    unfold natFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    have h' := h
    obtain ⟨rfl, -⟩ := natWord_spec h'
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have h0 : integerEnd a (skipWs a i) ≠ 0 := by
      intro h0; rw [h0] at hie'; simp at hie'
    have hg := later_pos_wn (later_integerEnd (a := a) (skipWs a i)) h0
    have hw := le_skipWs a i
    have hsk := skipWs_eq_wn w h1 (by omega)
    have hjs : s.toNat ≤ (skipWs a i).toNat := by omega
    have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
    unfold natFromText
    dsimp only
    rw [hsk, dite_eq_left hb, w.uget hjs hb hj, ite_eq_left hd, integerEnd_win w hjs h0 hE,
      ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]
    exact natWord_win w hjs (by omega) hE h

/-- `intFromText` reads in a window as in the text. -/
theorem intFromText_local : Local intFromText where
  bound := by
    intro o a i e x h hs
    unfold intFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    obtain ⟨rfl, -⟩ := intWord_spec h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    unfold numberEnd at hie' ⊢
    have := (later_pos_wn (later_integerEnd (a := a) _) (by intro h0; rw [h0] at hie'; simp at hie')).2
    exact ⟨by omega, this⟩
  win := by
    intro o a b s i e x w h1 h hE
    unfold intFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    have h' := h
    obtain ⟨rfl, -⟩ := intWord_spec h'
    have hie' := USize.lt_iff_toNat_lt.1 hie
    unfold numberEnd at hie' hE h ⊢
    generalize hK : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = K at hie' hE h
    have h0 : integerEnd a K ≠ 0 := by
      intro h0; rw [h0] at hie'; simp at hie'
    have hg := later_pos_wn (later_integerEnd (a := a) K) h0
    have hw := le_skipWs a i
    have hs1 := toNat_succ hj
    have hKj : (skipWs a i).toNat ≤ K.toNat := by
      rw [← hK]; split <;> omega
    have hsk := skipWs_eq_wn w h1 (by omega)
    have hjs : s.toNat ≤ (skipWs a i).toNat := by omega
    have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
    have hKb : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i - s + 1 else skipWs a i - s) = K - s := by
      rw [← hK]; split
      · exact (Win.succ_sub _).symm
      · rfl
    unfold intFromText numberEnd
    dsimp only
    rw [hsk, dite_eq_left hb, w.uget hjs hb hj, ite_eq_left hd, hKb, integerEnd_win w (by omega) h0 hE,
      ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 (USize.lt_iff_toNat_lt.2 hie'))]
    exact intWord_win w hjs (by omega) hE h

/-- `intAt` reads in a window as in the text. -/
theorem intAt_local : Local intAt where
  bound := by
    intro o a i e x h hs
    unfold intAt at h
    dsimp only at h
    by_cases hj : skipWs a i < a.usize
    case neg => rw [dite_eq_right hj] at h; cases h
    rw [dite_eq_left hj] at h
    generalize (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = K at h
    split at h
    case isFalse => cases h
    next hk =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    obtain ⟨rfl, -⟩ := intWord_spec h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have := (plainEnd?_gt_wn hk (by intro h0; rw [h0] at hie'; simp at hie')).2
    exact ⟨by omega, this⟩
  win := by
    intro o a b s i e x w h1 h hE
    unfold intAt at h
    dsimp only at h
    by_cases hj : skipWs a i < a.usize
    case neg => rw [dite_eq_right hj] at h; cases h
    rw [dite_eq_left hj] at h
    have hw := le_skipWs a i
    have hs1 := toNat_succ hj
    have hKb : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i - s + 1 else skipWs a i - s) =
        (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) - s := by
      split
      · exact (Win.succ_sub _).symm
      · rfl
    have hKj : (skipWs a i).toNat ≤ (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i).toNat := by
      split <;> omega
    unfold intAt
    dsimp only
    generalize (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = K at h hKb hKj
    split at h
    case isFalse => cases h
    next hk =>
    split at h
    case isFalse => cases h
    next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    have h' := h
    obtain ⟨rfl, -⟩ := intWord_spec h'
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have h0 : plainEnd? a K (a.uget K (lt_size hk)) ≠ 0 := by
      intro h0; rw [h0] at hie'; simp at hie'
    have hg := plainEnd?_gt_wn hk h0
    have hsk := skipWs_eq_wn w h1 (by omega)
    have hjs : s.toNat ≤ (skipWs a i).toNat := by omega
    have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
    have hKs : s.toNat ≤ K.toNat := by omega
    have hkb := (w.lt_iff hKs).2 (show K.toNat < s.toNat + b.size by omega)
    rw [hsk, dite_eq_left hb, w.uget hjs hb hj, hKb, dite_eq_left hkb, w.uget hKs hkb hk, ite_eq_left hd,
      plainEnd?_win w hk hKs h0 hE, ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]
    exact intWord_win w hjs (by omega) hE h

end

end JsonLib.Internal.Cursor
