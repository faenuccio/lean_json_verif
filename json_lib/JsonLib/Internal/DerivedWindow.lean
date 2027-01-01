/-
# Derived readers read in a window of a text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The readers from the text of derived structures and inductive types (`JsonLib.Internal.FromFields`,
`JsonLib.Internal.FromVariants`)
read in a window of a text as in the text (`Local`), where the readers of their fields do. The next member is found in the
window
where it is found in the text (`nextMember_win`), and so is the place of a name among those of the fields (`fieldOf_win`). The
readers are composed field by field (`fieldText_local`, `closeText_local`, `objectText_local`) and constructor by constructor
(`caseText_local`, `variantText_local`), as their laws are; the deriving handler generates the proof from these parts.
-/
module

public import JsonLib.Internal.FieldsWindow

public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

open JsonLib.Internal.Cursor

section
variable {a b : ByteArray} {s : USize}

/-! ## The next member -/

/-- `fieldOf` in the window, for a name that lies inside the window. -/
theorem fieldOf_win (w : Win a b s) {p : USize} {l : Nat} (h1 : s.toNat ≤ p.toNat) (h2 : p.toNat + l ≤ s.toNat + b.size)
    (names : Array String) (k m : Nat) : fieldOf b (p - s) l names k m = fieldOf a p l names k m := by
  fun_induction fieldOf a p l names k m with
  | case1 k h hk =>
    rw [fieldOf, dite_eq_left h]
    have : nameAtIs b (p - s) l names[k] = nameAtIs a p l names[k] := by
      unfold nameAtIs
      by_cases hl : l = names[k].utf8ByteSize
      · rw [equalFrom_win w p 0 h1 (by omega)]
      · have hf : (l == names[k].utf8ByteSize) = false := by simpa using hl
        simp only [hf, Bool.false_and]
    rw [this, ite_eq_left hk]
  | case2 k h hk ih =>
    rw [fieldOf, dite_eq_left h]
    have : nameAtIs b (p - s) l names[k] = nameAtIs a p l names[k] := by
      unfold nameAtIs
      by_cases hl : l = names[k].utf8ByteSize
      · rw [equalFrom_win w p 0 h1 (by omega)]
      · have hf : (l == names[k].utf8ByteSize) = false := by simpa using hl
        simp only [hf, Bool.false_and]
    rw [this, ite_eq_right hk, ih]
  | case3 k h => rw [fieldOf, dite_eq_right h]

theorem packNext_eq (c : USize) (k : Nat) : packNext c k = c.toNat * 2 ^ 32 + k := by
  unfold packNext; rw [Nat.shiftLeft_eq]

theorem packNext_inj {c c' : USize} {k k' : Nat} (hk : k < 2 ^ 32) (hk' : k' < 2 ^ 32) (h : packNext c k = packNext c' k') :
    c = c' ∧ k = k' := by
  rw [packNext_eq, packNext_eq] at h
  have e1 : c.toNat = c'.toNat := by
    have : (c.toNat * 2 ^ 32 + k) / 2 ^ 32 = (c'.toNat * 2 ^ 32 + k') / 2 ^ 32 := by rw [h]
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hk', Nat.zero_add] at this
  exact ⟨USize.toNat_inj.1 e1, by rw [e1] at h; omega⟩

theorem fieldOf_le (p : USize) (l : Nat) (names : Array String) (k m : Nat) (h : k ≤ m) : fieldOf a p l names k m ≤ m := by
  fun_induction fieldOf a p l names k m with
  | case1 k h' hk => omega
  | case2 k h' hk ih => exact ih (by omega)
  | case3 => exact Nat.le_refl _

/-- Where `nextMember` finds the next member in the text, it gives its position after `cur` and not beyond the text, and a place
in `names` or its size; and where that position is inside the window, it finds the same in the window, with the position
shifted. -/
theorem nextMember_win (w : Win a b s) {names : Array String} {skip : Bool} {hint : Nat} :
    ∀ (n : Nat) (cur : USize) (first : Bool), USize.size - cur.toNat = n → s.toNat ≤ cur.toNat →
      nextMember a names skip hint cur first ≠ 0 →
      ∃ c k, nextMember a names skip hint cur first = packNext c k ∧ cur.toNat < c.toNat ∧ c.toNat ≤ a.size ∧
        k ≤ names.size ∧ (c.toNat ≤ s.toNat + b.size → nextMember b names skip hint (cur - s) first = packNext (c - s) k) := by
  have hsm := w.small
  have hle := w.le
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cur first hn' h1 h0
  rw [nextMember.eq_1] at h0 ⊢
  rw [nextMember.eq_1 b]
  have hJ := le_skipWs a cur
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  have hj1 := toNat_succ hj
  have hjl := lt_size hj
  -- the byte at `j` in the window, where `j` is inside it
  have byteJ : (skipWs a cur).toNat < s.toNat + b.size → ∃ hb : skipWs b (cur - s) < b.usize,
      skipWs b (cur - s) = skipWs a cur - s ∧ b.uget (skipWs b (cur - s)) (lt_size hb) = a.uget (skipWs a cur) (lt_size hj) :=
    fun hE => skipWs_byte_cl w h1 hj hE
  by_cases hc : a.uget (skipWs a cur) (lt_size hj) = 0x7D
  · rw [ite_eq_left hc]
    refine ⟨_, _, rfl, by omega, by omega, Nat.le_refl _, fun hE => ?_⟩
    obtain ⟨hb, eb, ub⟩ := byteJ (by omega)
    rw [dite_eq_left hb, ub, ite_eq_left hc, eb, ← Win.succ_sub]
  rw [ite_eq_right hc] at h0 ⊢
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 ⊢
  generalize hI : (if first = true then skipWs a cur else skipWs a cur + 1) = I at h0 ⊢
  have hIJ : (skipWs a cur).toNat ≤ I.toNat ∧ I.toNat ≤ (skipWs a cur).toNat + 1 := by
    rw [← hI]; split <;> omega
  have hQ := le_skipWs a I
  by_cases hq : skipWs a I < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 ⊢
  have hq1 := toNat_succ hq
  by_cases hqq : a.uget (skipWs a I) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hqq] at h0; exact absurd rfl h0
  rw [ite_eq_left hqq] at h0 ⊢
  by_cases hie : I < (stringEnd a (skipWs a I + 1) false / 2).toUSize ∧ stringEnd a (skipWs a I + 1) false % 2 = 0
  case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
  rw [ite_eq_left hie] at h0 ⊢
  have hie' := USize.lt_iff_toNat_lt.1 hie.1
  have hV : stringEnd a (skipWs a I + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
  have bd := stringEnd_bound a _ false hV
  rw [hq1] at bd
  have heN : (stringEnd a (skipWs a I + 1) false / 2).toUSize.toNat = stringEnd a (skipWs a I + 1) false / 2 :=
    toUSize_toNat_ws (by omega)
  rw [heN] at hie'
  have hC := le_skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize
  rw [heN] at hC
  by_cases hcc : skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize < a.usize
  case neg => rw [dite_eq_right hcc] at h0; exact absurd rfl h0
  rw [dite_eq_left hcc] at h0 ⊢
  have hc1 := toNat_succ hcc
  have hcl := lt_size hcc
  by_cases hco : a.uget (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize) (lt_size hcc) = 0x3A
  case neg => rw [ite_eq_right hco] at h0; exact absurd rfl h0
  rw [ite_eq_left hco] at h0 ⊢
  -- the common facts about the window, where the value of the member begins inside it
  have inWin : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size →
      ∃ hb : skipWs b (cur - s) < b.usize, skipWs b (cur - s) = skipWs a cur - s ∧
      b.uget (skipWs b (cur - s)) (lt_size hb) = a.uget (skipWs a cur) (lt_size hj) ∧
      (if first = true then skipWs a cur - s else skipWs a cur - s + 1) = I - s ∧
      ∃ hqb : skipWs b (I - s) < b.usize, skipWs b (I - s) = skipWs a I - s ∧
      b.uget (skipWs b (I - s)) (lt_size hqb) = a.uget (skipWs a I) (lt_size hq) ∧
      stringEnd b (skipWs a I - s + 1) false = stringEnd a (skipWs a I + 1) false - 2 * s.toNat ∧
      ((stringEnd a (skipWs a I + 1) false - 2 * s.toNat) / 2).toUSize = (stringEnd a (skipWs a I + 1) false / 2).toUSize - s ∧
      ∃ hcb : skipWs b ((stringEnd a (skipWs a I + 1) false / 2).toUSize - s) < b.usize,
      skipWs b ((stringEnd a (skipWs a I + 1) false / 2).toUSize - s) =
        skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize - s ∧
      b.uget (skipWs b ((stringEnd a (skipWs a I + 1) false / 2).toUSize - s)) (lt_size hcb) =
        a.uget (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize) (lt_size hcc) := by
    intro hE
    obtain ⟨hb, eb, ub⟩ := byteJ (by omega)
    have hIs : (if first = true then skipWs a cur - s else skipWs a cur - s + 1) = I - s := by
      rw [← hI]; cases first
      · exact (Win.succ_sub _).symm
      · rfl
    refine ⟨hb, eb, ub, hIs, ?_⟩
    obtain ⟨hqb, eq', uq⟩ := skipWs_byte_cl w (i := I) (by omega) hq (by omega)
    refine ⟨hqb, eq', uq, ?_, ?_⟩
    · rw [← Win.succ_sub]; exact stringEnd_win w (by omega) hV (by omega)
    refine ⟨usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega), ?_⟩
    exact skipWs_byte_cl w (i := (stringEnd a (skipWs a I + 1) false / 2).toUSize) (by omega) hcc (by omega)
  have hV2 : stringEnd a (skipWs a I + 1) false % 2 = 0 := hie.2
  have hl : ∀ hE : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size,
      (stringEnd a (skipWs a I + 1) false - 2 * s.toNat) / 2 - 1 - (skipWs a I - s + 1).toNat = (stringEnd a (skipWs a I +
          1) false / 2 - 1 - (skipWs a I + 1).toNat) := by
    intro hE
    have : (skipWs a I - s + 1).toNat = (skipWs a I).toNat - s.toNat + 1 := by
      rw [← Win.succ_sub, Win.sub_toNat (by omega), hq1]; omega
    rw [this, hq1]; omega
  have hfo : ∀ hE : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size, ∀ k m,
      fieldOf b (skipWs a I - s + 1) (stringEnd a (skipWs a I + 1) false / 2 - 1 - (skipWs a I + 1).toNat) names k m =
          fieldOf a (skipWs a I + 1) (stringEnd a (skipWs a I + 1) false / 2 - 1 - (skipWs a I + 1).toNat) names k m := by
    intro hE k m
    rw [← Win.succ_sub (skipWs a I)]
    exact fieldOf_win w (by omega) (by omega) names k m
  have hjb : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size → skipWs a cur - s <
      b.usize := fun hE => (w.lt_iff (by omega)).2 (by omega)
  have hqb : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size → skipWs a I - s <
      b.usize := fun hE => (w.lt_iff (by omega)).2 (by omega)
  have hcb : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size → skipWs a (stringEnd a
      (skipWs a I + 1) false / 2).toUSize - s < b.usize := fun hE => (w.lt_iff (by omega)).2 (by omega)
  have hlt : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size → I - s < (stringEnd a
      (skipWs a I + 1) false / 2).toUSize - s := fun hE => usub_lt_ws (by omega) (by omega) hie.1
  by_cases hk : fieldOf a (skipWs a I + 1) (stringEnd a (skipWs a I + 1) false / 2 - 1 - (skipWs a I + 1).toNat) names hint
      names.size < names.size
  · simp only [ite_eq_left hk]
    refine ⟨_, _, rfl, by omega, by omega, by omega, fun hE => ?_⟩
    obtain ⟨hb, eb, ub, hIs, hqb', eq', uq, se, heB, hcb', ecb, ucb⟩ := inWin (by omega)
    have hE' : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size := by omega
    simp only [eb, hjb hE', dite_true, w.uget (show s.toNat ≤ (skipWs a cur).toNat by omega) (hjb hE') hj, hc, ite_false, hf,
      ite_true, hIs, eq', hqb hE', w.uget (show s.toNat ≤ (skipWs a I).toNat by omega) (hqb hE') hq, hqq, se, heB, hlt hE',
      show (stringEnd a (skipWs a I + 1) false - 2 * s.toNat) % 2 = 0 by omega, and_self, ecb, hcb hE',
      w.uget (show s.toNat ≤ (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat by omega) (hcb hE') hcc, hco,
          hl hE', hfo hE', hk, Win.succ_sub]
  · simp only [ite_eq_right hk] at h0 ⊢
    by_cases hsk : (skip && fieldOf a (skipWs a I + 1) (stringEnd a (skipWs a I + 1) false / 2 - 1 - (skipWs a I + 1).toNat)
        names 0 hint == hint) = true
    case neg => simp only [ite_eq_right hsk] at h0; exact absurd rfl h0
    simp only [ite_eq_left hsk] at h0 ⊢
    by_cases hst : skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1) ≠
        0 ∧ cur < skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1)
    case neg => simp only [dite_eq_right hst] at h0; exact absurd rfl h0
    simp only [dite_eq_left hst] at h0 ⊢
    have hstB := skipFrom_bound hsm _ _ _ _ hst.1
    have hcs := USize.lt_iff_toNat_lt.1 hst.2
    have hlt' := USize.toNat_lt_size (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false
        / 2).toUSize + 1))
    obtain ⟨c, k, e, hcA, hc2, hk2, hw⟩ := ih (USize.size - (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a
        (skipWs a I + 1) false / 2).toUSize + 1)).toNat) (by omega) _ false rfl (by omega) h0
    refine ⟨c, k, e, by omega, hc2, hk2, fun hE => ?_⟩
    obtain ⟨hb, eb, ub, hIs, hqb', eq', uq, se, heB, hcb', ecb, ucb⟩ := inWin (by omega)
    have hE' : (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat < s.toNat + b.size :=
        by rw [hc1] at hstB; omega
    have hsw : skipFrom b (2 * b.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize - s + 1) =
        skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1) - s := by
      have hs1 : s.toNat ≤ (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1).toNat := by rw [hc1]; omega
      have hs2 : (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize +
          1)).toNat ≤ s.toNat + b.size := by omega
      have := skipAt_win w (i := skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1) hs1 hst.1 hs2
      unfold skipAt at this
      rw [← Win.succ_sub]; exact this
    have hne : skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize + 1) - s ≠
        0 ∧ cur - s < skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize +
            1) - s :=
      ⟨sub_ne_zero_cl (by omega) (by omega), (sub_lt_sub_wn h1 (by omega)).2 hst.2⟩
    simp only [eb, hjb hE', dite_true, w.uget (show s.toNat ≤ (skipWs a cur).toNat by omega) (hjb hE') hj, hc, ite_false, hf,
      ite_true, hIs, eq', hqb hE', w.uget (show s.toNat ≤ (skipWs a I).toNat by omega) (hqb hE') hq, hqq, se, heB, hlt hE',
      show (stringEnd a (skipWs a I + 1) false - 2 * s.toNat) % 2 = 0 by omega, and_self, ecb, hcb hE',
      w.uget (show s.toNat ≤ (skipWs a (stringEnd a (skipWs a I + 1) false / 2).toUSize).toNat by omega) (hcb hE') hcc, hco,
          hl hE', hfo hE', hk, hsk, hsw, hne.2]
    rw [dite_eq_left ⟨hne.1, trivial⟩]
    exact hw hE

/-- Where the object does not end at `cur` in the text, it does not end there in the window either. -/
theorem closeAt_zero_win (w : Win a b s) {cur : USize} (h1 : s.toNat ≤ cur.toNat) (h2 : cur.toNat ≤ s.toNat + b.size)
    (h0 : closeAt a cur = 0) : closeAt b (cur - s) = 0 := by
  by_cases hb0 : closeAt b (cur - s) = 0
  · exact hb0
  exfalso
  have hsc : (cur - s).toNat ≤ b.size := by rw [Win.sub_toNat h1]; omega
  unfold closeAt at hb0 h0
  by_cases hj : skipWs b (cur - s) < b.usize
  case neg => rw [dite_eq_right hj] at hb0; exact hb0 rfl
  rw [dite_eq_left hj] at hb0
  by_cases hc : b.uget (skipWs b (cur - s)) (lt_size hj) = 0x7D
  case neg => rw [ite_eq_right hc] at hb0; exact hb0 rfl
  have e := skipWs_unwin w hsc hj
  rw [USize.sub_add_cancel] at e
  have ha : skipWs a cur < a.usize := by rw [e]; exact lt_uw w hj
  rw [dite_eq_left ha] at h0
  have hu : a.uget (skipWs a cur) (lt_size ha) = 0x7D := by
    have := uget_uw w hj
    simp only [← e] at this
    rw [this, hc]
  rw [ite_eq_left hu] at h0
  have := USize.lt_iff_toNat_lt.1 ha
  have hs1 := toNat_succ ha
  rw [h0] at hs1
  simp at hs1

/-- What `nextMember` gives, with `withNext`: the rest at the next member, in the window as in the text. -/
theorem withNext_win {γ : Type} (w : Win a b s) {names : Array String} {skip : Bool} {hint : Nat} (hn : names.size < 2 ^ 32)
    {cur : USize} {first : Bool} {KA KB : Cont γ} {y : γ} {e : USize} (h1 : s.toNat ≤ cur.toNat)
    (h : withNext (nextMember a names skip hint cur first) KA = .ok y e)
    (hk : ∀ c k, cur.toNat < c.toNat → c.toNat ≤ a.size → KA c k = .ok y e → e.toNat ≤ s.toNat + b.size →
      KB (c - s) k = .ok y (e - s) ∧ c.toNat ≤ e.toNat) (hE : e.toNat ≤ s.toNat + b.size) :
    withNext (nextMember b names skip hint (cur - s) first) KB = .ok y (e - s) := by
  by_cases h0 : nextMember a names skip hint cur first = 0
  · rw [h0] at h; simp [withNext] at h
  obtain ⟨c, k, ec, hc1, hc2, hk2, hw⟩ := nextMember_win w _ cur first rfl h1 h0
  rw [ec, withNext_pack (by omega) (by omega)] at h
  obtain ⟨hkb, hce⟩ := hk c k hc1 hc2 h hE
  rw [hw (by omega), withNext_pack (by rw [Win.sub_toNat (by omega)]; omega) (by omega)]
  exact hkb

/-- The bound of `withNext` of `nextMember`: the rest is at the next member, after `cur`. -/
theorem withNext_bound {γ : Type} (hs : a.size < USize.size) {names : Array String} {skip : Bool} {hint : Nat}
    (hn : names.size < 2 ^ 32) {cur : USize} {first : Bool} {K : Cont γ} {y : γ} {e : USize}
    (h : withNext (nextMember a names skip hint cur first) K = .ok y e) :
    ∃ c k, cur.toNat < c.toNat ∧ c.toNat ≤ a.size ∧ K c k = .ok y e := by
  by_cases h0 : nextMember a names skip hint cur first = 0
  · rw [h0] at h; simp [withNext] at h
  obtain ⟨c, k, ec, hc1, hc2, hk2, -⟩ := nextMember_win (win_self_wk hs) _ cur first rfl (by simp) h0
  rw [ec, withNext_pack (by omega) (by omega)] at h
  exact ⟨c, k, hc1, hc2, h⟩

/-! ## The readers -/

/-- `Local` for the rest of a derived reader at the next member, a function of the options, the text, the position of the value
of the member and the place of its name. -/
structure LocalC {γ : Type} (K : ReadOptions → ByteArray → Cont γ) : Prop where
  bound : ∀ {o : ReadOptions} {a : ByteArray} {v : USize} {n : Nat} {e : USize} {y : γ}, K o a v n = .ok y e →
    a.size < USize.size → v.toNat ≤ a.size → v.toNat ≤ e.toNat ∧ e.toNat ≤ a.size
  win : ∀ {o : ReadOptions} {a b : ByteArray} {s v : USize} {n : Nat} {e : USize} {y : γ}, Win a b s → s.toNat ≤ v.toNat →
    K o a v n = .ok y e → e.toNat ≤ s.toNat + b.size → K o b (v - s) n = .ok y (e - s)

/-- `closeText` reads in a window as in the text. -/
theorem closeText_local {γ : Type} (names : Array String) (x : γ) : LocalC (fun _ _ => closeText names x) where
  bound := fun {o a v n e y} h _ hv => by
    simp only [closeText] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, hv⟩
    · cases h
  win := fun {o a b s v n e y} w h1 h hE => by
    simp only [closeText] at h ⊢
    split at h
    · next hn => cases h; rw [ite_eq_left hn]
    · cases h

/-- The name of the next field, or the end of the object, as `fieldText` looks for it after a value. -/
abbrev nameOrClose (a : ByteArray) (e : USize) : Option String → USize
  | some str => plainNameAt a e false str
  | none => closeAt a e

theorem nameOrClose_bound (hs : a.size < USize.size) {e : USize} {next : Option String} (h : nameOrClose a e next ≠ 0) :
    e.toNat < (nameOrClose a e next).toNat ∧ (nameOrClose a e next).toNat ≤ a.size := by
  cases next with
  | some str => exact key_bound hs h
  | none => exact closeAt_bound h

theorem nameOrClose_win (w : Win a b s) {e : USize} {next : Option String} (h1 : s.toNat ≤ e.toNat)
    (h : nameOrClose a e next ≠ 0) (hE : (nameOrClose a e next).toNat ≤ s.toNat + b.size) :
    nameOrClose b (e - s) next = nameOrClose a e next - s := by
  cases next with
  | some str => exact key_win w h1 h hE
  | none => exact closeAt_win w h1 h hE

theorem nameOrClose_zero_win (w : Win a b s) {e : USize} {next : Option String} (h1 : s.toNat ≤ e.toNat)
    (h2 : e.toNat ≤ s.toNat + b.size) (h : nameOrClose a e next = 0) : nameOrClose b (e - s) next = 0 := by
  cases next with
  | some str => exact key_zero_win w h1 h2 h
  | none => exact closeAt_zero_win w h1 h2 h

theorem fieldText_eq {β γ : Type} (o : ReadOptions) (a : ByteArray) (names : Array String) (skip : Bool) (i : Nat)
    (next : Option String) (r : TextReader β) (dflt : Option β) (k : β → Cont γ) (v : USize) (n : Nat) :
    fieldText o a names skip i next r dflt k v n =
      if n = i then
        match r o a v with
        | .ok x e =>
          if nameOrClose a e next ≠ 0 then k x (nameOrClose a e next) (i + 1)
          else withNext (nextMember a names (skipFor o skip) (i + 1) e false) (k x)
        | .fail => .fail
      else
        match dflt with
        | some x => k x v n
        | none => .fail := by
  unfold fieldText; cases next <;> rfl

/-- `fieldText` reads in a window as in the text, where the reader of the field and the rest do. -/
theorem fieldText_local {β γ : Type} {names : Array String} {skip : Bool} {i : Nat} {next : Option String}
    {r : TextReader β} {dflt : Option β} {k : ReadOptions → ByteArray → β → Cont γ} (hn : names.size < 2 ^ 32)
    (hr : Local r) (hk : ∀ x, LocalC (fun o a => k o a x)) :
    LocalC (fun o a => fieldText o a names skip i next r dflt (k o a)) where
  bound := fun {o a v n e y} h hs hv => by
    simp only [fieldText_eq] at h
    split at h
    · split at h
      case h_2 => cases h
      next x e1 hx =>
      have b1 := hr.bound hx hs
      split at h
      · next hc =>
        have hcb := nameOrClose_bound hs hc
        have := (hk x).bound h hs hcb.2
        omega
      · obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hn h
        have := (hk x).bound hK hs hc2
        omega
    · cases dflt with
      | none => cases h
      | some x => exact (hk x).bound h hs hv
  win := fun {o a b s v n e y} w h1 h hE => by
    have hs := w.small
    simp only [fieldText_eq] at h ⊢
    split at h
    · next hni =>
      rw [ite_eq_left hni]
      split at h
      case h_2 => cases h
      next x e1 hx =>
      have b1 := hr.bound hx hs
      split at h
      · next hc =>
        have hcb := nameOrClose_bound hs hc
        have bk := (hk x).bound h hs hcb.2
        have ew := nameOrClose_win w (by omega) hc (by omega)
        rw [hr.win w h1 hx (by omega)]
        dsimp only
        rw [ew, ite_eq_left (sub_ne_zero_cl (by omega) (by omega))]
        exact (hk x).win w (by omega) h hE
      · next hc =>
        have hc0 : nameOrClose a e1 next = 0 := by simpa using hc
        obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hn h
        have bk := (hk x).bound hK hs hc2
        rw [hr.win w h1 hx (by omega)]
        dsimp only
        rw [nameOrClose_zero_win w (by omega) (by omega) hc0, ite_eq_right (by simp)]
        exact withNext_win w hn (by omega) h (fun c k hc1 hc2 hK hE => ⟨(hk x).win w (by omega) hK hE,
          ((hk x).bound hK hs hc2).1⟩) hE
    · next hni =>
      rw [ite_eq_right hni]
      cases dflt with
      | none => cases h
      | some x => exact (hk x).win w h1 h hE

/-- The first member, if it has the name of the first field, as `objectText` looks for it. -/
abbrev firstName (a : ByteArray) (j : USize) : Option String → USize
  | some str => plainNameAt a j true str
  | none => 0

theorem firstName_bound (hs : a.size < USize.size) {j : USize} {first : Option String} (h : firstName a j first ≠ 0) :
    j.toNat < (firstName a j first).toNat ∧ (firstName a j first).toNat ≤ a.size := by
  cases first with
  | some str => exact key_bound hs h
  | none => exact absurd rfl h

theorem firstName_win (w : Win a b s) {j : USize} {first : Option String} (h1 : s.toNat ≤ j.toNat)
    (h : firstName a j first ≠ 0) (hE : (firstName a j first).toNat ≤ s.toNat + b.size) :
    firstName b (j - s) first = firstName a j first - s := by
  cases first with
  | some str => exact key_win w h1 h hE
  | none => exact absurd rfl h

theorem firstName_zero_win (w : Win a b s) {j : USize} {first : Option String} (h1 : s.toNat ≤ j.toNat)
    (h2 : j.toNat ≤ s.toNat + b.size) (h : firstName a j first = 0) : firstName b (j - s) first = 0 := by
  cases first with
  | some str => exact key_zero_win w h1 h2 h
  | none => rfl

theorem objectText_eq {γ : Type} (names : Array String) (skip : Bool) (first : Option String) (dflts : Option γ)
    (body : ReadOptions → ByteArray → Cont γ) (o : ReadOptions) (a : ByteArray) (i : USize) :
    objectText names skip first dflts body o a i =
      if h : skipWs a i < a.usize then
        if a.uget (skipWs a i) (lt_size h) = 0x7B then
          if Doc.Node.distinctNames names && names.size < 4294967296 then
            if firstName a (skipWs a i + 1) first ≠ 0 then body o a (firstName a (skipWs a i + 1) first) 0
            else
              if closeAt a (skipWs a i + 1) ≠ 0 then
                match dflts with
                | some x => .ok x (closeAt a (skipWs a i + 1))
                | none => .fail
              else withNext (nextMember a names (skipFor o skip) 0 (skipWs a i + 1) true) (body o a)
          else .fail
        else .fail
      else .fail := by
  unfold objectText; cases first <;> rfl

/-- `objectText` reads in a window as in the text, where the reader of its members does. -/
theorem objectText_local {γ : Type} {names : Array String} {skip : Bool} {first : Option String} {dflts : Option γ}
    {body : ReadOptions → ByteArray → Cont γ} (hb : LocalC body) : Local (objectText names skip first dflts body) where
  bound := fun {o a i e y} h hs => by
    rw [objectText_eq] at h
    split at h
    case isFalse => cases h
    next hj =>
    have := le_skipWs a i
    have hj1 := toNat_succ hj
    split at h
    case isFalse => cases h
    split at h
    case isFalse => cases h
    next hd =>
    have hn : names.size < 2 ^ 32 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
    split at h
    · next hc =>
      have hcb := firstName_bound hs hc
      have := hb.bound h hs hcb.2
      omega
    split at h
    · next hc =>
      have hcb := closeAt_bound hc
      cases dflts with
      | none => cases h
      | some x => cases h; omega
    · obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hn h
      have := hb.bound hK hs hc2
      omega
  win := fun {o a b s i e y} w h1 h hE => by
    have hs := w.small
    rw [objectText_eq] at h ⊢
    split at h
    case isFalse => cases h
    next hj =>
    have := le_skipWs a i
    have hj1 := toNat_succ hj
    split at h
    case isFalse => cases h
    next hjb =>
    split at h
    case isFalse => cases h
    next hd =>
    have hn : names.size < 2 ^ 32 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.2
    -- the end is after the `{`, so the `{` is inside the window
    have hjE : (skipWs a i).toNat + 1 ≤ e.toNat := by
      split at h
      · next hc =>
        have hcb := firstName_bound hs hc
        have := hb.bound h hs hcb.2
        omega
      split at h
      · next hc =>
        have hcb := closeAt_bound hc
        cases dflts with
        | none => cases h
        | some x => cases h; omega
      · obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hn h
        have := hb.bound hK hs hc2
        omega
    obtain ⟨hjb', ej, uj⟩ := skipWs_byte_cl w h1 hj (by omega)
    rw [dite_eq_left hjb', uj, ite_eq_left hjb, ite_eq_left hd, ej, ← Win.succ_sub]
    split at h
    · next hc =>
      have hcb := firstName_bound hs hc
      have := hb.bound h hs hcb.2
      rw [firstName_win w (by omega) hc (by omega), ite_eq_left (sub_ne_zero_cl (by omega) (by omega))]
      exact hb.win w (by omega) h hE
    · next hc =>
      have hc0 : firstName a (skipWs a i + 1) first = 0 := by simpa using hc
      rw [firstName_zero_win w (by omega) (by omega) hc0, ite_eq_right (by simp)]
      split at h
      · next hcl =>
        have hcb := closeAt_bound hcl
        cases dflts with
        | none => cases h
        | some x =>
          cases h
          rw [closeAt_win w (by omega) hcl hE, ite_eq_left (sub_ne_zero_cl (by omega) (by omega))]
      · next hcl =>
        have hc0' : closeAt a (skipWs a i + 1) = 0 := by simpa using hcl
        rw [closeAt_zero_win w (by omega) (by omega) hc0', ite_eq_right (by simp)]
        exact withNext_win w hn (by omega) h (fun c k hc1 hc2 hK hE => ⟨hb.win w (by omega) hK hE,
          (hb.bound hK hs hc2).1⟩) hE

/-! ## Inductive types -/

theorem caseText_local {γ : Type} {j : Nat} {f : TextReader γ} {g : Nat → TextReader γ} (hf : Local f)
    (hg : ∀ k, Local (g k)) : ∀ k, Local (caseText j f g k) := fun k => by
  unfold caseText
  split
  · exact hf
  · exact hg k

theorem noCase_local {γ : Type} : ∀ k, Local (noCase (γ := γ) k) := fun _ => Local.fail

theorem giveUp_local {γ : Type} : Local (giveUp (γ := γ)) := Local.fail

/-- `variantText` reads in a window as in the text, where the readers of its constructors do. -/
theorem variantText_local {γ : Type} {plain tagged : Array String} {pk : Array γ} {body : Nat → TextReader γ}
    (hb : ∀ k, Local (body k)) : Local (variantText plain tagged pk body) where
  bound := fun {o a i e y} h hs => by
    simp only [variantText] at h
    split at h
    case isFalse => cases h
    next hj =>
    have := le_skipWs a i
    have hj1 := toNat_succ hj
    split at h
    · split at h
      case isFalse => cases h
      next hie =>
      split at h
      case isFalse => cases h
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie.1
      have hV : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
      have bd := stringEnd_bound a _ false hV
      rw [toUSize_toNat_ws (by omega)] at hie' ⊢
      exact ⟨by omega, bd.2⟩
    split at h
    case isFalse => cases h
    next hd =>
    obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hd.2.2 h
    try dsimp only at hK
    split at hK
    case isFalse => cases hK
    split at hK
    case h_2 => cases hK
    next x e1 hx =>
    split at hK
    case isFalse => cases hK
    next hcl =>
    cases hK
    have := (hb k').bound hx hs
    have := closeAt_bound hcl
    omega
  win := fun {o a b s i e y} w h1 h hE => by
    have hs := w.small
    have hle := w.le
    simp only [variantText] at h ⊢
    split at h
    case isFalse => cases h
    next hj =>
    have := le_skipWs a i
    have hj1 := toNat_succ hj
    split at h
    · next hq =>
      split at h
      case isFalse => cases h
      next hie =>
      split at h
      case isFalse => cases h
      next hk =>
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie.1
      have hV : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
      have bd := stringEnd_bound a _ false hV
      have heN : (stringEnd a (skipWs a i + 1) false / 2).toUSize.toNat = stringEnd a (skipWs a i + 1) false / 2 :=
        toUSize_toNat_ws (by omega)
      rw [heN] at hie' hE
      obtain ⟨hjb', ej, uj⟩ := skipWs_byte_cl w h1 hj (by omega)
      have se : stringEnd b (skipWs a i - s + 1) false = stringEnd a (skipWs a i + 1) false - 2 * s.toNat := by
        rw [← Win.succ_sub]; exact stringEnd_win w (by omega) hV (by omega)
      have heB : ((stringEnd a (skipWs a i + 1) false - 2 * s.toNat) / 2).toUSize =
          (stringEnd a (skipWs a i + 1) false / 2).toUSize - s :=
        usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega)
      have hl : (stringEnd a (skipWs a i + 1) false - 2 * s.toNat) / 2 - 1 - (skipWs a i - s + 1).toNat =
          stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat := by
        have : (skipWs a i - s + 1).toNat = (skipWs a i).toNat - s.toNat + 1 := by
          rw [← Win.succ_sub, Win.sub_toNat (by omega), hj1]; omega
        rw [this, hj1]; omega
      have hfo : fieldOf b (skipWs a i - s + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) plain
          0 plain.size = fieldOf a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat)
          plain 0 plain.size := by
        rw [← Win.succ_sub (skipWs a i)]
        exact fieldOf_win w (by omega) (by omega) plain 0 plain.size
      rw [dite_eq_left hjb', uj, ite_eq_left hq, ej]
      simp only [se, heB, hl, hfo,
        show (stringEnd a (skipWs a i + 1) false - 2 * s.toNat) % 2 = 0 by omega, hie.2.2,
        usub_lt_ws h1 (by omega) hie.1, and_self, ite_true, dite_eq_left hk]
    · next hq =>
      split at h
      case isFalse => cases h
      next hd =>
      have hjE : (skipWs a i).toNat + 1 ≤ e.toNat := by
        obtain ⟨c, k', hc1, hc2, hK⟩ := withNext_bound hs hd.2.2 h
        try dsimp only at hK
        split at hK
        case isFalse => cases hK
        split at hK
        case h_2 => cases hK
        next x e1 hx =>
        split at hK
        case isFalse => cases hK
        next hcl =>
        cases hK
        have := (hb k').bound hx hs
        have := closeAt_bound hcl
        omega
      obtain ⟨hjb', ej, uj⟩ := skipWs_byte_cl w h1 hj (by omega)
      rw [dite_eq_left hjb', uj, ite_eq_right hq, ite_eq_left hd, ej, ← Win.succ_sub]
      refine withNext_win w hd.2.2 (by omega) h (fun c k hc1 hc2 hK hE => ?_) hE
      try dsimp only at hK ⊢
      split at hK
      case isFalse => cases hK
      next hkt =>
      split at hK
      case h_2 => cases hK
      next x e1 hx =>
      split at hK
      case isFalse => cases hK
      next hcl =>
      cases hK
      have b1 := (hb k).bound hx hs
      have b2 := closeAt_bound hcl
      rw [ite_eq_left hkt, (hb k).win w (by omega) hx (by omega)]
      dsimp only
      rw [closeAt_win w (by omega) hcl hE, ite_eq_left (sub_ne_zero_cl (by omega) (by omega))]
      exact ⟨rfl, by omega⟩

end

end JsonLib.Internal
