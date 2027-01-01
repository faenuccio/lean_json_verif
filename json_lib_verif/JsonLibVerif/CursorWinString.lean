/-
# Strings and names in a window of a text

The steps of the cursor that read a string or a name read in a window `b` of a text `a` (`Win a b s`) as in `a`, where they end
inside the window, with their positions shifted by `s`: the end of a string (`stringEnd_win`), a comparison with a given string
(`equalFrom_win`, `stringIs_win`), the name of a member (`nameAt_win`), and the decoding of a string (`string?_win`, by way of
`decodeFrom_win`: from one escape to the next, `stringEnd` accepts the same string, so that every byte that an escape looks at
is inside the string). The readers `stringFromText` and `exact` are thus `Local` (`stringFromText_local`, `exact_local`).
-/
module

public import JsonLibVerif.CursorWin

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

/-! ## Positions -/

theorem usub_eq_ws {x y s : USize} (hs : s.toNat ≤ y.toNat) (h : x.toNat = y.toNat - s.toNat) : x = y - s :=
  USize.toNat_inj.1 (by rw [Win.sub_toNat hs]; exact h)

theorem usub_lt_ws {x y s : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) (h : x < y) : x - s < y - s := by
  rw [USize.lt_iff_toNat_lt] at h ⊢; rw [Win.sub_toNat hx, Win.sub_toNat hy]; omega

theorem ne_zero_ws {e : USize} {i : USize} (h : i < e) : e ≠ 0 := by
  intro h0; rw [h0, USize.lt_iff_toNat_lt] at h; simp at h

/-! ## Escapes and UTF-8 sequences -/

section
variable {a b : ByteArray} {s : USize}

theorem hexEnd_ge_ws (a : ByteArray) : ∀ (n : Nat) (i : USize), hexEnd a i n ≠ 0 → i.toNat ≤ (hexEnd a i n).toNat
  | 0, i, _ => by simp [hexEnd]
  | n + 1, i, h => by
    rcases later_hexEnd (a := a) n (i := i) with h0 | h0
    · exact absurd h0 h
    · omega

/-- `hexEnd` in the window. -/
theorem hexEnd_win (w : Win a b s) : ∀ (n : Nat) (i : USize), s.toNat ≤ i.toNat → hexEnd a i n ≠ 0 →
    (hexEnd a i n).toNat ≤ s.toNat + b.size → hexEnd b (i - s) n = hexEnd a i n - s
  | 0, i, _, _, _ => by simp [hexEnd]
  | n + 1, i, h1, h0, hE => by
    simp only [hexEnd] at h0 hE ⊢
    by_cases ha : i < a.usize
    · rw [dite_eq_left ha] at h0 hE ⊢
      by_cases hx : isHex (a.uget i (lt_size ha)) = true
      · rw [ite_eq_left hx] at h0 hE ⊢
        have hs := toNat_succ ha
        have := hexEnd_ge_ws a n (i + 1) h0
        have hb := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
        rw [dite_eq_left hb, w.uget h1 hb ha, ite_eq_left hx, ← Win.succ_sub]
        exact hexEnd_win w n (i + 1) (by omega) h0 hE
      · rw [ite_eq_right hx] at h0; exact absurd rfl h0
    · rw [dite_eq_right ha] at h0; exact absurd rfl h0

/-- `escapeEnd` in the window. -/
theorem escapeEnd_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : escapeEnd a i ≠ 0)
    (hE : (escapeEnd a i).toNat ≤ s.toNat + b.size) : escapeEnd b (i - s) = escapeEnd a i - s := by
  rcases later_escapeEnd (a := a) i with hl | hl
  · exact absurd hl h0
  have hb := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
  have ha := w.a_lt (show i.toNat < s.toNat + b.size by omega)
  have hs := toNat_succ ha
  unfold escapeEnd at h0 hE ⊢
  rw [dite_eq_left ha] at h0 hE ⊢
  rw [dite_eq_left hb, w.uget h1 hb ha]
  dsimp only at h0 hE ⊢
  by_cases c1 : isSimpleEscape (a.uget i (lt_size ha)) = true
  · rw [ite_eq_left c1, ite_eq_left c1, Win.succ_sub]
  · rw [ite_eq_right c1] at h0 hE; rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : a.uget i (lt_size ha) = 0x75
    · rw [ite_eq_left c2] at h0 hE; rw [ite_eq_left c2, ite_eq_left c2]
      rw [← Win.succ_sub]; exact hexEnd_win w 4 (i + 1) (by omega) h0 hE
    · rw [ite_eq_right c2] at h0; exact absurd rfl h0

theorem utf8Rest_zero_ws (a : ByteArray) (i : USize) (lo hi : UInt8) : utf8Rest a i lo hi 0 =
    if h : i < a.usize then if lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi then i + 1 else 0 else 0 := by
  rw [utf8Rest]; simp

theorem utf8Rest_win (w : Win a b s) : ∀ (n : Nat) (i : USize) (lo hi : UInt8), s.toNat ≤ i.toNat → utf8Rest a i lo hi n ≠ 0 →
    (utf8Rest a i lo hi n).toNat ≤ s.toNat + b.size → utf8Rest b (i - s) lo hi n = utf8Rest a i lo hi n - s := by
  intro n
  induction n with
  | zero =>
    intro i lo hi h1 h0 hE
    rcases later_utf8Rest (a := a) 0 (i := i) lo hi with hl | hl
    · exact absurd hl h0
    have hb := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
    have ha := w.a_lt (show i.toNat < s.toNat + b.size by omega)
    simp only [utf8Rest_zero_ws] at h0 hE ⊢
    rw [dite_eq_left ha] at h0 hE ⊢
    rw [dite_eq_left hb, w.uget h1 hb ha]
    split
    · rw [Win.succ_sub]
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  | succ n ih =>
    intro i lo hi h1 h0 hE
    rcases later_utf8Rest (a := a) (n + 1) (i := i) lo hi with hl | hl
    · exact absurd hl h0
    have hb := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
    have ha := w.a_lt (show i.toNat < s.toNat + b.size by omega)
    have hs := toNat_succ ha
    simp only [utf8Rest_succ] at h0 hE ⊢
    rw [dite_eq_left ha] at h0 hE ⊢
    rw [dite_eq_left hb, w.uget h1 hb ha]
    split
    · next hc =>
      rw [ite_eq_left hc] at h0 hE
      rw [← Win.succ_sub]; exact ih (i + 1) _ _ (by omega) h0 hE
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0

/-- `utf8End` in the window. -/
theorem utf8End_win (w : Win a b s) {i : USize} (c : UInt8) (h1 : s.toNat ≤ i.toNat) (h0 : utf8End a i c ≠ 0)
    (hE : (utf8End a i c).toNat ≤ s.toNat + b.size) : utf8End b (i - s) c = utf8End a i c - s := by
  unfold utf8End at h0 hE ⊢
  split
  · next n lo hi _ =>
    simp only [*] at h0 hE
    exact utf8Rest_win w n i lo hi h1 h0 hE
  · next hn =>
    split at h0
    · next n lo hi e => exact absurd e (hn n lo hi)
    · exact absurd rfl h0

end

/-! ## The end of a string -/

/-- Where `stringEnd` accepts a string, the position after its closing quote is after `i` and not beyond the text. -/
theorem stringEnd_bound (a : ByteArray) (i : USize) (esc : Bool) (h : stringEnd a i esc ≠ 0) :
    i.toNat + 1 ≤ stringEnd a i esc / 2 ∧ stringEnd a i esc / 2 ≤ a.size := by
  fun_induction stringEnd a i esc with
  | case1 i esc j hj =>
    have := toNat_succ hj; have := lt_size hj; have : i.toNat ≤ j.toNat := le_plainEnd a i
    cases esc <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  | case2 i esc j hj _ _ _ k hk ih =>
    have := ih h; have := USize.lt_iff_toNat_lt.1 hk; omega
  | case5 i esc j hj _ _ _ _ k hk ih =>
    have := ih h; have := USize.lt_iff_toNat_lt.1 hk; omega
  | _ => exact absurd rfl h

theorem plainEnd_eq_ws {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h2 : (plainEnd a i).toNat < s.toNat + b.size) : plainEnd b (i - s) = plainEnd a i - s := by
  have := le_plainEnd a i
  have e := plainEnd_win w i h1 (by omega)
  exact usub_eq_ws (by omega) (by rw [e]; omega)

/-- `stringEnd` in the window: where it accepts a string in the text whose closing quote is inside the window, it accepts it in
the window, with its end shifted by `s`. -/
theorem stringEnd_win {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} {esc : Bool} (h1 : s.toNat ≤ i.toNat)
    (h0 : stringEnd a i esc ≠ 0) (hE : stringEnd a i esc / 2 ≤ s.toNat + b.size) :
    stringEnd b (i - s) esc = stringEnd a i esc - 2 * s.toNat := by
  fun_induction stringEnd a i esc with
  | case1 i esc j hj c hq =>
    have hs := toNat_succ hj
    have hs' : (plainEnd a i + 1).toNat = (plainEnd a i).toNat + 1 := hs
    have hjj : j.toNat = (plainEnd a i).toNat := rfl
    have hle : i.toNat ≤ j.toNat := le_plainEnd a i
    have hjE : j.toNat < s.toNat + b.size := by cases esc <;> simp only [Bool.toNat_false, Bool.toNat_true] at hE <;> omega
    have hp := plainEnd_eq_ws w h1 hjE
    have hb := (w.lt_iff (show s.toNat ≤ j.toNat by omega)).2 hjE
    rw [stringEnd, hp]
    dsimp only
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ← Win.succ_sub, Win.sub_toNat (by omega), hs']
    omega
  | case2 i esc j hj c hq hbs k hk ih =>
    have hq' : ¬ a.uget (plainEnd a i) (lt_size hj) = 0x22 := hq
    have hbs' : a.uget (plainEnd a i) (lt_size hj) = 0x5C := hbs
    have hk' : i < escapeEnd a (plainEnd a i + 1) := hk
    have hkk : k.toNat = (escapeEnd a (plainEnd a i + 1)).toNat := rfl
    have hs : (plainEnd a i + 1).toNat = (plainEnd a i).toNat + 1 := toNat_succ hj
    have hle := le_plainEnd a i
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have bd := stringEnd_bound a (escapeEnd a (plainEnd a i + 1)) true h0
    have hE' : stringEnd a (escapeEnd a (plainEnd a i + 1)) true / 2 ≤ s.toNat + b.size := hE
    have hl : (plainEnd a i + 1).toNat < (escapeEnd a (plainEnd a i + 1)).toNat := by
      rcases later_escapeEnd (a := a) (plainEnd a i + 1) with e | e
      · exact absurd e (ne_zero_ws hk')
      · exact e.1
    have hjE : (plainEnd a i).toNat < s.toNat + b.size := by omega
    have hp := plainEnd_eq_ws w h1 hjE
    have hb := (w.lt_iff (show s.toNat ≤ (plainEnd a i).toNat by omega)).2 hjE
    have he := escapeEnd_win w (i := plainEnd a i + 1) (by omega) (ne_zero_ws hk') (by omega)
    rw [stringEnd, hp]
    dsimp only
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_right hq', ite_eq_left hbs', ← Win.succ_sub, he,
      ite_eq_left (usub_lt_ws h1 (by omega) hk')]
    exact ih (by omega) h0 (by omega)
  | case5 i esc j hj c hq hbs hlt k hk ih =>
    have hq' : ¬ a.uget (plainEnd a i) (lt_size hj) = 0x22 := hq
    have hbs' : ¬ a.uget (plainEnd a i) (lt_size hj) = 0x5C := hbs
    have hlt' : ¬ a.uget (plainEnd a i) (lt_size hj) < 0x20 := hlt
    have hk' : i < utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) := hk
    have hkk : k.toNat = (utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj))).toNat := rfl
    have hs : (plainEnd a i + 1).toNat = (plainEnd a i).toNat + 1 := toNat_succ hj
    have hle := le_plainEnd a i
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have bd := stringEnd_bound a (utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj))) esc h0
    have hE' : stringEnd a (utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj))) esc / 2 ≤
      s.toNat + b.size := hE
    have hl : (plainEnd a i + 1).toNat < (utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj))).toNat := by
      rcases later_utf8End (a := a) (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) with e | e
      · exact absurd e (ne_zero_ws hk')
      · exact e.1
    have hjE : (plainEnd a i).toNat < s.toNat + b.size := by omega
    have hp := plainEnd_eq_ws w h1 hjE
    have hb := (w.lt_iff (show s.toNat ≤ (plainEnd a i).toNat by omega)).2 hjE
    have he := utf8End_win w (i := plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) (by omega) (ne_zero_ws hk')
      (by omega)
    rw [stringEnd, hp]
    dsimp only
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_right hq', ite_eq_right hbs', ite_eq_right hlt', ← Win.succ_sub, he,
      ite_eq_left (usub_lt_ws h1 (by omega) hk')]
    exact ih (by omega) h0 (by omega)
  | _ => exact absurd rfl h0

/-! ## A given string -/

/-- `equalFrom` in the window, where the bytes it compares are inside the window. -/
theorem equalFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) {str : String} (i : USize) (j : Nat)
    (h1 : s.toNat ≤ i.toNat) (h2 : i.toNat + (str.utf8ByteSize - j) ≤ s.toNat + b.size) :
    equalFrom b (i - s) str j = equalFrom a i str j := by
  fun_induction equalFrom a i str j with
  | case1 i j h ih =>
    have hi : i.toNat < s.toNat + b.size := by omega
    have hs := toNat_succ (w.a_lt hi)
    rw [equalFrom.eq_1 b (i - s), dite_eq_left h, byteAt_win w h1 hi, ← Win.succ_sub, ih (by omega) (by omega)]
  | case2 i j h => rw [equalFrom.eq_1 b (i - s), dite_eq_right h]

/-! ## Names -/

theorem skipWs_eq_ws {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h2 : (skipWs a i).toNat < s.toNat + b.size) : skipWs b (i - s) = skipWs a i - s := by
  have := le_skipWs a i
  have e := skipWs_win w i h1 (by omega)
  exact usub_eq_ws (by omega) (by rw [e]; omega)

theorem toUSize_toNat_ws {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt' h

/-- `memberFrom` in the window, for tests `okA` in the text and `okB` in the window that agree on names that end inside the
window. -/
theorem memberFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) {okA okB : USize → Nat → Bool}
    (hok : ∀ j v, s.toNat ≤ j.toNat → j.toNat + 2 ≤ v / 2 → v / 2 ≤ s.toNat + b.size → okA j v = true →
      okB (j - s) (v - 2 * s.toNat) = true)
    {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : memberFrom a i okA ≠ 0)
    (hE : (memberFrom a i okA).toNat ≤ s.toNat + b.size) : memberFrom b (i - s) okB = memberFrom a i okA - s := by
  have hsm := w.small
  have hle := w.le
  unfold memberFrom at h0 hE ⊢
  dsimp only at h0 hE ⊢
  have hJi := le_skipWs a i
  generalize hJ : skipWs a i = J at h0 hE hJi ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hq : a.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 hE ⊢
  generalize hV : stringEnd a (J + 1) false = V at h0 hE ⊢
  generalize he : (V / 2).toUSize = e at h0 hE ⊢
  by_cases hc : i < e ∧ okA J V = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 hE ⊢
  have hCe := le_skipWs a e
  generalize hC : skipWs a e = C at h0 hE hCe ⊢
  by_cases hk : C < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 hE ⊢
  by_cases hd : a.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd] at hE ⊢
  have hsC := toNat_succ hk
  have hsJ := toNat_succ hj
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : V ≠ 0 := by
    intro h; rw [h] at he; rw [← he] at hie; simp at hie
  have bd := stringEnd_bound a (J + 1) false (by rw [hV]; exact hV0)
  rw [hV] at bd
  have heN : e.toNat = V / 2 := by rw [← he]; exact toUSize_toNat_ws (by omega)
  have hJ' : skipWs a i = J := hJ
  rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
  have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ← Win.succ_sub,
    stringEnd_win w (by omega) (by rw [hV]; exact hV0) (by rw [hV]; omega), hV]
  have heB : ((V - 2 * s.toNat) / 2).toUSize = e - s :=
    usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega)]; omega)
  rw [heB, ite_eq_left ⟨usub_lt_ws h1 (by omega) hc.1, hok J V (by omega) (by omega) (by omega) hc.2⟩]
  rw [← hC, skipWs_eq_ws w (by omega) (by rw [hC]; omega), hC]
  have hb2 := (w.lt_iff (show s.toNat ≤ C.toNat by omega)).2 (show C.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb2, w.uget (by omega) hb2 hk, ite_eq_left hd, Win.succ_sub]

/-- Where `memberFrom` finds a name and a colon, the position after the colon is after `i` and not beyond the text. -/
theorem memberFrom_bound (a : ByteArray) (i : USize) (ok : USize → Nat → Bool) (h0 : memberFrom a i ok ≠ 0) :
    i.toNat < (memberFrom a i ok).toNat ∧ (memberFrom a i ok).toNat ≤ a.size := by
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  split at h0
  case isFalse => exact absurd rfl h0
  next hj =>
  rw [dite_eq_left hj]
  split at h0
  case isFalse => exact absurd rfl h0
  next hq =>
  rw [ite_eq_left hq]
  split at h0
  case isFalse => exact absurd rfl h0
  next hc =>
  rw [ite_eq_left hc]
  split at h0
  case isFalse => exact absurd rfl h0
  next hk =>
  rw [dite_eq_left hk]
  split at h0
  case isFalse => exact absurd rfl h0
  next hd =>
  rw [ite_eq_left hd, toNat_succ hk]
  have := lt_size hk
  have := USize.lt_iff_toNat_lt.1 hc.1
  have := le_skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize
  omega

/-- `memberAt` in the window, for functions `fA` in the text and `fB` in the window that agree where `fA` ends inside the
window. -/
theorem memberAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {fA fB : USize → USize}
    (hf : ∀ i, s.toNat ≤ i.toNat → fA i ≠ 0 → (fA i).toNat ≤ s.toNat + b.size → fB (i - s) = fA i - s)
    (hfb : ∀ i, fA i ≠ 0 → i.toNat < (fA i).toNat)
    {cur : USize} {first : Bool} (h1 : s.toNat ≤ cur.toNat) (h0 : memberAt a cur first fA ≠ 0)
    (hE : (memberAt a cur first fA).toNat ≤ s.toNat + b.size) :
    memberAt b (cur - s) first fB = memberAt a cur first fA - s := by
  unfold memberAt at h0 hE ⊢
  dsimp only at h0 hE ⊢
  have hJi := le_skipWs a cur
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  have hsJ := toNat_succ hj
  cases first with
  | true =>
    simp only [ite_true] at h0 hE ⊢
    by_cases hc : a.uget (skipWs a cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hc] at h0; exact absurd rfl h0
    rw [ite_eq_right hc] at h0 hE ⊢
    have := hfb _ h0
    rw [skipWs_eq_ws w h1 (by omega)]
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a cur).toNat by omega)).2 (by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_right hc]
    exact hf _ (by omega) h0 hE
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 hE ⊢
    by_cases hc : a.uget (skipWs a cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
    rw [ite_eq_left hc] at h0 hE ⊢
    have := hfb _ h0
    rw [skipWs_eq_ws w h1 (by omega)]
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a cur).toNat by omega)).2 (by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hc, ← Win.succ_sub]
    exact hf _ (by omega) h0 hE

/-- `nameIs` in the window, for a name that ends inside the window. -/
theorem nameIs_win {a b : ByteArray} {s : USize} (w : Win a b s) {str : String} (j : USize) (v : Nat)
    (h1 : s.toNat ≤ j.toNat) (h2 : j.toNat + 2 ≤ v / 2) (h3 : v / 2 ≤ s.toNat + b.size) (h : nameIs a j v str = true) :
    nameIs b (j - s) (v - 2 * s.toNat) str = true := by
  have hle := w.le
  have hj : j < a.usize := w.a_lt (by omega)
  have hs := toNat_succ hj
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨hm, hn⟩, he⟩ := h
  have hb := (w.lt_iff h1).2 (show j.toNat < s.toNat + b.size by omega)
  have hs' := toNat_succ hb
  rw [Win.sub_toNat h1] at hs'
  refine ⟨⟨by omega, by rw [hs']; omega⟩, ?_⟩
  rw [← Win.succ_sub, equalFrom_win w (j + 1) 0 (by omega) (by omega)]
  exact he

/-- Where `nameAt` finds the name, the position of the value is after `cur` and not beyond the text. -/
theorem nameAt_bound (a : ByteArray) (cur : USize) (first : Bool) (str : String) (h0 : nameAt a cur first str ≠ 0) :
    cur.toNat < (nameAt a cur first str).toNat ∧ (nameAt a cur first str).toNat ≤ a.size := by
  unfold nameAt memberAt at h0 ⊢
  dsimp only at h0 ⊢
  have hJi := le_skipWs a cur
  split at h0
  case isFalse => exact absurd rfl h0
  next hj =>
  rw [dite_eq_left hj]
  have := toNat_succ hj
  cases first with
  | true =>
    simp only [ite_true] at h0 ⊢
    split at h0
    case isTrue => exact absurd rfl h0
    next hc =>
    rw [ite_eq_right hc]
    have := memberFrom_bound a _ _ h0
    simp only [nameFrom] at this ⊢
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 ⊢
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    rw [ite_eq_left hc]
    have := memberFrom_bound a _ _ h0
    simp only [nameFrom] at this ⊢
    omega

/-- `nameAt` in the window: where the next member has the name `str` in the text, and its value begins inside the window, the
same holds in the window, with the position shifted by `s`. -/
theorem nameAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h0 : nameAt a cur first str ≠ 0) (hE : (nameAt a cur first str).toNat ≤ s.toNat + b.size) :
    nameAt b (cur - s) first str = nameAt a cur first str - s := by
  unfold nameAt at h0 hE ⊢
  refine memberAt_win w (fun i hi h0 hE => ?_) (fun i h0 => (memberFrom_bound a i _ h0).1) h1 h0 hE
  exact memberFrom_win w (fun j v hj h2 h3 h => nameIs_win w j v hj h2 h3 h) hi h0 hE

/-! ## A given string, as a value -/

/-- `rawStringFrom` in the window, where the string ends inside the window. -/
theorem rawStringFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) {j : USize} {str : String} (h1 : s.toNat ≤ j.toNat)
    (h0 : rawStringFrom a j str ≠ 0) (hE : (rawStringFrom a j str).toNat ≤ s.toNat + b.size) :
    rawStringFrom b (j - s) str = rawStringFrom a j str - s := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hsm] at h0 hE ⊢
  rw [rawStringFrom_eq hbs]
  by_cases hn : j.toNat + 1 + str.utf8ByteSize < a.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 hE ⊢
  by_cases hc : a[j.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at hE ⊢
  have hu : (j.toNat + 1 + str.utf8ByteSize).toUSize.toNat = j.toNat + 1 + str.utf8ByteSize := toUSize_toNat_ws (by omega)
  have hus : ((j.toNat + 1 + str.utf8ByteSize).toUSize + 1).toNat = j.toNat + 1 + str.utf8ByteSize + 1 := by
    rw [USize.toNat_add, hu, USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  rw [hus] at hE
  have hjs := Win.sub_toNat h1
  have hn' : (j - s).toNat + 1 + str.utf8ByteSize < b.size := by omega
  rw [dite_eq_left hn']
  have hg := w.get _ hn'
  have e1 : s.toNat + ((j - s).toNat + 1 + str.utf8ByteSize) = j.toNat + 1 + str.utf8ByteSize := by omega
  simp only [e1] at hg
  have hj : j < a.usize := w.a_lt (by omega)
  rw [← Win.succ_sub, equalFrom_win w (j + 1) 0 (by have := toNat_succ hj; omega)
    (by have := toNat_succ hj; omega), hg, ite_eq_left hc]
  refine usub_eq_ws (by omega) ?_
  rw [hus, USize.toNat_add, toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

theorem rawStringFrom_bound_ws {a : ByteArray} {j : USize} {str : String} (hs : a.size < USize.size)
    (h0 : rawStringFrom a j str ≠ 0) : j.toNat < (rawStringFrom a j str).toNat := by
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hs] at h0 ⊢
  by_cases hn : j.toNat + 1 + str.utf8ByteSize < a.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 ⊢
  by_cases hc : a[j.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc, USize.toNat_add, toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

theorem textIs_nameIs_ws (a : ByteArray) (j : USize) (v : Nat) (str : String) : textIs a j v str = nameIs a j v str := rfl

/-- Where `stringIs` finds the string, the position after it is after `i` and not beyond the text. -/
theorem stringIs_bound {a : ByteArray} {i : USize} {str : String} (hs : a.size < USize.size) (h0 : stringIs a i str ≠ 0) :
    i.toNat < (stringIs a i str).toNat ∧ (stringIs a i str).toNat ≤ a.size := by
  obtain ⟨hj, -, hie, -, heq⟩ := stringIs_spec hs h0
  rw [heq]
  have hie' := USize.lt_iff_toNat_lt.1 hie
  have hV : stringEnd a (skipWs a i + 1) false ≠ 0 := by
    intro h; rw [h] at hie'; simp at hie'
  have bd := stringEnd_bound a _ false hV
  rw [toUSize_toNat_ws (by omega)] at hie' ⊢
  exact ⟨hie', bd.2⟩

/-- `stringIs` in the window: where the string `str` stands after `i` in the text, and ends inside the window, it stands there
in the window, with the position after it shifted by `s`. -/
theorem stringIs_win {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} {str : String} (h1 : s.toNat ≤ i.toNat)
    (h0 : stringIs a i str ≠ 0) (hE : (stringIs a i str).toNat ≤ s.toNat + b.size) :
    stringIs b (i - s) str = stringIs a i str - s := by
  have hsm := w.small
  have hle := w.le
  have bnd := stringIs_bound hsm h0
  unfold stringIs at h0 hE bnd ⊢
  have hJi := le_skipWs a i
  generalize hJ : skipWs a i = J at h0 hE hJi bnd ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE bnd ⊢
  by_cases hq : a.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 hE bnd ⊢
  have hJ' : skipWs a i = J := hJ
  have hsJ := toNat_succ hj
  by_cases hp : plainName str = true
  · rw [ite_eq_left hp] at h0 hE ⊢
    have := rawStringFrom_bound_ws hsm h0
    rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ite_eq_left hp]
    exact rawStringFrom_win w (by omega) h0 hE
  · rw [ite_eq_right hp] at h0 hE ⊢
    dsimp only at h0 hE ⊢
    generalize hV : stringEnd a (J + 1) false = V at h0 hE ⊢
    by_cases hc : i < (V / 2).toUSize ∧ textIs a J V str = true
    case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
    rw [ite_eq_left hc] at hE ⊢
    have hie := USize.lt_iff_toNat_lt.1 hc.1
    have hV0 : V ≠ 0 := by
      intro h; rw [h] at hie; simp at hie
    have bd := stringEnd_bound a (J + 1) false (by rw [hV]; exact hV0)
    rw [hV] at bd
    have heN : (V / 2).toUSize.toNat = V / 2 := toUSize_toNat_ws (by omega)
    rw [heN] at hE
    rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ite_eq_right hp]
    rw [← Win.succ_sub, stringEnd_win w (by omega) (by rw [hV]; exact hV0) (by rw [hV]; omega), hV]
    have heB : ((V - 2 * s.toNat) / 2).toUSize = (V / 2).toUSize - s :=
      usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega)
    have ht : textIs b (J - s) (V - 2 * s.toNat) str = true := by
      rw [textIs_nameIs_ws]; rw [textIs_nameIs_ws] at hc
      exact nameIs_win w J V (by omega) (by omega) (by omega) hc.2
    rw [heB, ite_eq_left ⟨usub_lt_ws h1 (by omega) hc.1, ht⟩]

/-- `exact str` reads in a window as in the text. -/
theorem exact_local (str : String) : Local (exact str) where
  bound := fun {o a i e x} h hs => by
    simp only [exact] at h
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have := stringIs_bound hs h0
    omega
  win := fun {o a b s i e x} w h1 h hE => by
    simp only [exact] at h ⊢
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have bd := stringIs_bound w.small h0
    rw [stringIs_win w h1 h0 hE]
    have hne : stringIs a i str - s ≠ 0 := by
      intro h; have := congrArg USize.toNat h; rw [Win.sub_toNat (by omega)] at this; simp at this; omega
    rw [ite_eq_right hne]

/-! ## The contents of a string -/

theorem sub_add_ws (x s c : USize) : x - s + c = x + c - s := by
  rw [USize.sub_eq_add_neg, USize.sub_eq_add_neg, USize.add_assoc, USize.add_comm (-s), ← USize.add_assoc]

/-- The bytes of the window between two positions inside it are those of the text. -/
theorem extract_win {a b : ByteArray} {s : USize} (w : Win a b s) {i j : Nat} (h1 : s.toNat ≤ i)
    (h2 : j ≤ s.toNat + b.size) : b.extract (i - s.toNat) (j - s.toNat) = a.extract i j := by
  have hle := w.le
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]; omega
  · intro k hk hk'
    simp only [ByteArray.size_extract] at hk hk'
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract, w.get _ (by omega)]
    congr 1; omega

/-- `escapeStart` in the window, up to a position `e` inside it. -/
theorem escapeStart_win {a b : ByteArray} {s : USize} (w : Win a b s) (p e : USize) (h1 : s.toNat ≤ p.toNat)
    (h2 : p.toNat ≤ e.toNat) (h3 : e.toNat ≤ s.toNat + b.size) : escapeStart b (p - s) (e - s) = escapeStart a p e - s := by
  fun_induction escapeStart a p e with
  | case1 i h hie hb =>
    have hi := USize.lt_iff_toNat_lt.1 hie
    have hb' := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
    rw [escapeStart, dite_eq_left hb', ite_eq_left (usub_lt_ws h1 (by omega) hie), w.uget h1 hb' h, ite_eq_left hb]
  | case2 i h hie hb ih =>
    have hi := USize.lt_iff_toNat_lt.1 hie
    have hs := toNat_succ h
    have hb' := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
    rw [escapeStart, dite_eq_left hb', ite_eq_left (usub_lt_ws h1 (by omega) hie), w.uget h1 hb' h, ite_eq_right hb,
      ← Win.succ_sub]
    exact ih (by omega) (by omega)
  | case3 i h hie =>
    have hi : i.toNat = e.toNat := by have := hie; rw [USize.lt_iff_toNat_lt] at this; omega
    have hie' : ¬ i - s < e - s := by rw [USize.lt_iff_toNat_lt, Win.sub_toNat h1, Win.sub_toNat (by omega)]; omega
    rw [escapeStart]
    split <;> first | rfl | rw [ite_eq_right hie']
  | case4 i h =>
    have hb' : ¬ i - s < b.usize := fun e => h (w.a_lt ((w.lt_iff h1).1 e))
    rw [escapeStart, dite_eq_right hb']

theorem plainEnd_noBs_ws (a : ByteArray) (p : USize) :
    ∀ m, p.toNat ≤ m → m < (plainEnd a p).toNat → ∀ hm : m < a.size, a[m] ≠ 0x5C := by
  fun_induction plainEnd a p with
  | case1 i h hp ih =>
    intro m h1 h2 hm
    have hs := toNat_succ h
    by_cases e : m = i.toNat
    · subst e
      intro hb
      have : a.uget i (lt_size h) = 0x5C := hb
      rw [this] at hp; exact absurd hp (by decide)
    · exact ih m (by omega) h2 hm
  | _ => intro m h1 h2; omega

theorem escapeStart_skip_ws {a : ByteArray} {e : USize} :
    ∀ (p k : USize), (∀ m, p.toNat ≤ m → m < k.toNat → ∀ hm : m < a.size, a[m] ≠ 0x5C) → p.toNat ≤ k.toNat →
      k.toNat ≤ e.toNat → escapeStart a p e = escapeStart a k e := by
  intro p
  fun_induction escapeStart a p e with
  | case1 i h hie hb =>
    intro k hn h1 h2
    by_cases e : i.toNat = k.toNat
    · have e' := USize.toNat_inj.1 e; subst e'
      rw [escapeStart.eq_1 a i, dite_eq_left h, ite_eq_left hie, ite_eq_left hb]
    · exact absurd hb (hn i.toNat (Nat.le_refl _) (by omega) (lt_size h))
  | case2 i h hie hb ih =>
    intro k hn h1 h2
    by_cases e : i.toNat = k.toNat
    · have e' := USize.toNat_inj.1 e; subst e'
      rw [escapeStart.eq_1 a i, dite_eq_left h, ite_eq_left hie, ite_eq_right hb]
    · have hs := toNat_succ h
      exact ih k (fun m h3 h4 hm => hn m (by omega) h4 hm) (by omega) h2
  | case3 i h hie =>
    intro k hn h1 h2
    have := hie; rw [USize.lt_iff_toNat_lt] at this
    have e1 : k = e := USize.toNat_inj.1 (by omega)
    subst e1
    rw [escapeStart.eq_1 a k]; split <;> first | rfl | rw [ite_eq_right (USize.lt_irrefl _)]
  | case4 i h =>
    intro k hn h1 h2
    have := h; rw [USize.lt_iff_toNat_lt] at this
    have := usize_le a
    have hk : ¬ k < a.usize := by rw [USize.lt_iff_toNat_lt]; omega
    rw [escapeStart.eq_1 a k, dite_eq_right hk]

theorem utf8Lead_lo_ws {c : UInt8} {n : Nat} {lo hi : UInt8} (h : utf8Lead c = some (.utf8 n lo hi)) : 0x80 ≤ lo := by
  unfold utf8Lead at h
  repeat' split at h
  all_goals
    first
    | (simp only [Option.some.injEq, StringState.utf8.injEq] at h; obtain ⟨-, rfl, -⟩ := h; decide)
    | cases h

theorem utf8Rest_noBs_ws (a : ByteArray) : ∀ (n : Nat) (i : USize) (lo hi : UInt8), 0x80 ≤ lo → utf8Rest a i lo hi n ≠ 0 →
    ∀ m, i.toNat ≤ m → m < (utf8Rest a i lo hi n).toNat → ∀ hm : m < a.size, a[m] ≠ 0x5C := by
  intro n
  induction n with
  | zero =>
    intro i lo hi hlo h0 m h1 h2 hm
    rw [utf8Rest_zero_ws] at h0 h2
    split at h0
    case isFalse => exact absurd rfl h0
    next h =>
    rw [dite_eq_left h] at h2
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    rw [ite_eq_left hc, toNat_succ h] at h2
    have e : m = i.toNat := by omega
    subst e
    intro hb
    have hb' : a.uget i (lt_size h) = 0x5C := hb
    have := hc.1; rw [hb'] at this
    rw [UInt8.le_iff_toNat_le] at hlo this; simp at hlo this; omega
  | succ n ih =>
    intro i lo hi hlo h0 m h1 h2 hm
    rw [utf8Rest_succ] at h0 h2
    split at h0
    case isFalse => exact absurd rfl h0
    next h =>
    rw [dite_eq_left h] at h2
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    rw [ite_eq_left hc] at h2
    have hs := toNat_succ h
    by_cases e : m = i.toNat
    · subst e
      intro hb
      have hb' : a.uget i (lt_size h) = 0x5C := hb
      have := hc.1; rw [hb'] at this
      rw [UInt8.le_iff_toNat_le] at hlo this; simp at hlo this; omega
    · exact ih (i + 1) 0x80 0xBF (by decide) h0 m (by omega) h2 hm

theorem utf8End_noBs_ws (a : ByteArray) (i : USize) (c : UInt8) (h0 : utf8End a i c ≠ 0) :
    ∀ m, i.toNat ≤ m → m < (utf8End a i c).toNat → ∀ hm : m < a.size, a[m] ≠ 0x5C := by
  unfold utf8End at h0 ⊢
  split at h0
  · next n lo hi e => exact utf8Rest_noBs_ws a n i lo hi (utf8Lead_lo_ws e) h0
  · exact absurd rfl h0

theorem escapeStart_self_ws (a : ByteArray) (e : USize) : escapeStart a e e = e := by
  rw [escapeStart]; split <;> first | rfl | rw [ite_eq_right (USize.lt_irrefl _)]

theorem plainEnd_self_ws {a : ByteArray} {j : USize} (h : j < a.usize) (hp : isPlain (a.uget j (lt_size h)) = false) :
    plainEnd a j = j := by
  rw [plainEnd, dite_eq_left h, ite_eq_right (by rw [hp]; decide)]

/-- From a place where `stringEnd` accepts a string ending at the quote `e`, `escapeStart` finds the quote, or an escape from
which `stringEnd` accepts the same string. -/
theorem escapeStart_walk_ws (a : ByteArray) (e : USize) (p : USize) (esc : Bool) (h0 : stringEnd a p esc ≠ 0)
    (he : stringEnd a p esc / 2 = e.toNat + 1) :
    escapeStart a p e = e ∨ (escapeStart a p e < e ∧ stringEnd a (escapeStart a p e) esc = stringEnd a p esc) := by
  fun_induction stringEnd a p esc with
  | case1 i esc j hj c hq =>
    left
    have hs := toNat_succ hj
    have hle : i.toNat ≤ j.toNat := le_plainEnd a i
    have hje : j.toNat = e.toNat := by cases esc <;> simp only [Bool.toNat_false, Bool.toNat_true] at he <;> omega
    rw [escapeStart_skip_ws i j (plainEnd_noBs_ws a i) hle (by omega), USize.toNat_inj.1 hje, escapeStart_self_ws]
  | case2 i esc j hj c hq hbs k hk ih =>
    right
    have hq' : ¬ a.uget (plainEnd a i) (lt_size hj) = 0x22 := hq
    have hbs' : a.uget (plainEnd a i) (lt_size hj) = 0x5C := hbs
    have hk' : i < escapeEnd a (plainEnd a i + 1) := hk
    have hs : (plainEnd a i + 1).toNat = (plainEnd a i).toNat + 1 := toNat_succ hj
    have hle := le_plainEnd a i
    have bd := stringEnd_bound a (escapeEnd a (plainEnd a i + 1)) true h0
    have he' : stringEnd a (escapeEnd a (plainEnd a i + 1)) true / 2 = e.toNat + 1 := he
    have hl : (plainEnd a i + 1).toNat < (escapeEnd a (plainEnd a i + 1)).toNat := by
      rcases later_escapeEnd (a := a) (plainEnd a i + 1) with e | e
      · exact absurd e (ne_zero_ws hk')
      · exact e.1
    have hje : plainEnd a i < e := USize.lt_iff_toNat_lt.2 (by omega)
    have hst : escapeStart a (plainEnd a i) e = plainEnd a i := by
      rw [escapeStart, dite_eq_left hj, ite_eq_left hje, ite_eq_left hbs']
    rw [escapeStart_skip_ws i (plainEnd a i) (plainEnd_noBs_ws a i) hle (by omega), hst]
    refine ⟨hje, ?_⟩
    rw [stringEnd.eq_1 a (plainEnd a i), plainEnd_self_ws hj (by rw [hbs']; decide)]
    dsimp only
    have hn : (escapeEnd a (j + 1)).toNat = (escapeEnd a (plainEnd a i + 1)).toNat := rfl
    rw [dite_eq_left hj, ite_eq_right hq', ite_eq_left hbs', ite_eq_left (USize.lt_iff_toNat_lt.2 (by omega))]
  | case5 i esc j hj c hq hbs hlt k hk ih =>
    have hbs' : ¬ a.uget (plainEnd a i) (lt_size hj) = 0x5C := hbs
    have hk' : i < utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) := hk
    have hkk : k = utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) := rfl
    have hs : (plainEnd a i + 1).toNat = (plainEnd a i).toNat + 1 := toNat_succ hj
    have hle := le_plainEnd a i
    have bd := stringEnd_bound a k esc h0
    have hl : (plainEnd a i + 1).toNat < k.toNat := by
      rcases later_utf8End (a := a) (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size hj)) with e | e
      · exact absurd e (ne_zero_ws hk')
      · exact e.1
    have hnb : ∀ m, i.toNat ≤ m → m < k.toNat → ∀ hm : m < a.size, a[m] ≠ 0x5C := by
      intro m h1 h2 hm
      by_cases c1 : m < (plainEnd a i).toNat
      · exact plainEnd_noBs_ws a i m h1 c1 hm
      by_cases c2 : m = (plainEnd a i).toNat
      · subst c2; exact hbs'
      · exact utf8End_noBs_ws a _ _ (ne_zero_ws hk') m (by omega) (by rw [← hkk]; exact h2) hm
    rw [escapeStart_skip_ws i k hnb (by omega) (by omega)]
    exact ih h0 he
  | _ => exact absurd rfl h0

/-! ## Escapes -/

theorem usz_ws {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

theorem add_toNat_ws {p c : USize} (h : p.toNat + c.toNat < USize.size) : (p + c).toNat = p.toNat + c.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

theorem hexEnd_val_ws (a : ByteArray) : ∀ (n : Nat) (i : USize), a.size < USize.size → hexEnd a i n ≠ 0 →
    (hexEnd a i n).toNat = i.toNat + n
  | 0, i, _, _ => by simp [hexEnd]
  | n + 1, i, hs, h => by
    simp only [hexEnd] at h ⊢
    split at h
    case isFalse => exact absurd rfl h
    next hi =>
    rw [dite_eq_left hi]
    split at h
    case isFalse => exact absurd rfl h
    next hx =>
    rw [ite_eq_left hx, hexEnd_val_ws a n (i + 1) hs h, toNat_succ hi]; omega

/-- At a `\`, `stringEnd` goes on after the escape. -/
theorem stringEnd_bs_ws {a : ByteArray} {p : USize} {esc : Bool} (hp : p < a.usize) (hbs : a.uget p (lt_size hp) = 0x5C) :
    stringEnd a p esc = if p < escapeEnd a (p + 1) then stringEnd a (escapeEnd a (p + 1)) true else 0 := by
  rw [stringEnd, plainEnd_self_ws hp (by rw [hbs]; decide)]
  dsimp only
  rw [dite_eq_left hp, ite_eq_right (by rw [hbs]; decide), ite_eq_left hbs]

theorem byteAt_pos_ws {a : ByteArray} {p : USize} (h : byteAt a p = 0x5C) : ∃ hp : p < a.usize, a.uget p (lt_size hp) = 0x5C := by
  by_cases hp : p < a.usize
  · exact ⟨hp, by rw [byteAt_of_lt hp] at h; exact h⟩
  · rw [byteAt, dite_eq_right hp] at h; exact absurd h (by decide)

theorem hex4_win {a b : ByteArray} {s : USize} (w : Win a b s) {x : USize} (h1 : s.toNat ≤ x.toNat)
    (h2 : x.toNat + 3 < s.toNat + b.size) : hex4 b (x - s) = hex4 a x := by
  have hsm := w.small; have hle := w.le
  have l1 : (1 : USize).toNat = 1 := usz_ws (by decide)
  have l2 : (2 : USize).toNat = 2 := usz_ws (by decide)
  have l3 : (3 : USize).toNat = 3 := usz_ws (by decide)
  have e1 := add_toNat_ws (p := x) (c := 1) (by omega)
  have e2 := add_toNat_ws (p := x) (c := 2) (by omega)
  have e3 := add_toNat_ws (p := x) (c := 3) (by omega)
  unfold hex4
  simp only [sub_add_ws]
  rw [byteAt_win w h1 (by omega), byteAt_win w (by omega) (by omega), byteAt_win w (by omega) (by omega),
    byteAt_win w (by omega) (by omega)]

/-- `escapeAt` in the window: at a `\\` from which `stringEnd` accepts a string that ends inside the window, the escape is read
in the window as in the text, and `stringEnd` accepts the same string after it. -/
theorem escapeAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {p : USize} {esc : Bool} (h1 : s.toNat ≤ p.toNat)
    (hbs : byteAt a p = 0x5C) (h0 : stringEnd a p esc ≠ 0) (hE : stringEnd a p esc / 2 ≤ s.toNat + b.size) :
    escapeAt b (p - s) = ((escapeAt a p).1, (escapeAt a p).2 - s) ∧ p.toNat < (escapeAt a p).2.toNat ∧
      stringEnd a (escapeAt a p).2 true = stringEnd a p esc := by
  have hsm := w.small; have hle := w.le
  obtain ⟨hp, hbs'⟩ := byteAt_pos_ws hbs
  rw [stringEnd_bs_ws hp hbs'] at h0 hE ⊢
  by_cases hk1 : p < escapeEnd a (p + 1)
  case neg => rw [ite_eq_right hk1] at h0; exact absurd rfl h0
  rw [ite_eq_left hk1] at h0 hE ⊢
  have bd1 := stringEnd_bound a _ true h0
  have hki := USize.lt_iff_toNat_lt.1 hk1
  have hps := lt_size hp
  have l1 : (1 : USize).toNat = 1 := usz_ws (by decide)
  have l2 : (2 : USize).toNat = 2 := usz_ws (by decide)
  have l6 : (6 : USize).toNat = 6 := usz_ws (by decide)
  have l7 : (7 : USize).toNat = 7 := usz_ws (by decide)
  have l8 : (8 : USize).toNat = 8 := usz_ws (by decide)
  have l12 : (12 : USize).toNat = 12 := usz_ws (by decide)
  have hp1 := toNat_succ hp
  have hlat : (p + 1).toNat < (escapeEnd a (p + 1)).toNat := by
    rcases later_escapeEnd (a := a) (p + 1) with e | e
    · exact absurd e (ne_zero_ws hk1)
    · exact e.1
  have hp1lt : p + 1 < a.usize := by rw [USize.lt_iff_toNat_lt, w.ausize_toNat]; omega
  have hB1 : byteAt b (p + 1 - s) = byteAt a (p + 1) := byteAt_win w (by omega) (by omega)
  have hB1a : byteAt a (p + 1) = a.uget (p + 1) (lt_size hp1lt) := byteAt_of_lt hp1lt
  have hK1 : escapeEnd a (p + 1) = if isSimpleEscape (a.uget (p + 1) (lt_size hp1lt)) then p + 1 + 1
      else if a.uget (p + 1) (lt_size hp1lt) = 0x75 then hexEnd a (p + 1 + 1) 4 else 0 := by
    rw [escapeEnd, dite_eq_left hp1lt]
  unfold escapeAt
  simp only [sub_add_ws]
  rw [hB1]
  by_cases hu : byteAt a (p + 1) = 0x75
  · simp only [hu, ↓reduceIte]
    rw [hB1a] at hu
    rw [ite_eq_right (by rw [hu]; decide), ite_eq_left hu] at hK1
    have hK1v := hexEnd_val_ws a 4 (p + 1 + 1) hsm (by rw [← hK1]; exact ne_zero_ws hk1)
    rw [← hK1, toNat_succ hp1lt] at hK1v
    have hK16 : escapeEnd a (p + 1) = p + 6 := USize.toNat_inj.1 (by rw [hK1v, add_toNat_ws (p := p) (c := 6) (by omega)]; omega)
    have e6 : (p + 6).toNat = p.toNat + 6 := by rw [← hK16, hK1v, hp1]
    rw [hK16] at h0 hE bd1 ⊢
    have e2 := add_toNat_ws (p := p) (c := 2) (by omega)
    rw [hex4_win w (by omega) (by omega)]
    generalize hex4 a (p + 2) = u
    by_cases hh : isHigh u = true
    · simp only [hh, ↓reduceIte]
      rw [byteAt_win w (i := p + 6) (by omega) (by omega)]
      by_cases c6 : byteAt a (p + 6) = 0x5C
      · obtain ⟨hp6, hbs6⟩ := byteAt_pos_ws c6
        rw [stringEnd_bs_ws hp6 hbs6] at h0 hE
        by_cases hk2 : p + 6 < escapeEnd a (p + 6 + 1)
        case neg => rw [ite_eq_right hk2] at h0; exact absurd rfl h0
        rw [ite_eq_left hk2] at h0 hE
        have h67 : p + 6 + 1 = p + 7 := USize.toNat_inj.1 (by rw [toNat_succ hp6, add_toNat_ws (p := p) (c := 7) (by omega)]; omega)
        rw [h67] at h0 hE hk2
        have bd2 := stringEnd_bound a _ true h0
        have e7 := add_toNat_ws (p := p) (c := 7) (by omega)
        have hlat2 : (p + 7).toNat < (escapeEnd a (p + 7)).toNat := by
          rcases later_escapeEnd (a := a) (p + 7) with e | e
          · exact absurd e (ne_zero_ws hk2)
          · exact e.1
        rw [byteAt_win w (i := p + 7) (by omega) (by omega)]
        by_cases c7 : byteAt a (p + 7) = 0x75
        · have hp7 : p + 7 < a.usize := by rw [USize.lt_iff_toNat_lt, w.ausize_toNat]; omega
          have hK2 : escapeEnd a (p + 7) = hexEnd a (p + 7 + 1) 4 := by
            rw [byteAt_of_lt hp7] at c7
            rw [escapeEnd, dite_eq_left hp7]; dsimp only
            rw [ite_eq_right (by rw [c7]; decide), ite_eq_left c7]
          have hK2v := hexEnd_val_ws a 4 (p + 7 + 1) hsm (by rw [← hK2]; exact ne_zero_ws hk2)
          rw [← hK2, toNat_succ hp7] at hK2v
          have hK212 : escapeEnd a (p + 7) = p + 12 := USize.toNat_inj.1 (by rw [hK2v, add_toNat_ws (p := p) (c := 12) (by omega)]; omega)
          have e12 : (p + 12).toNat = p.toNat + 12 := by rw [← hK212, hK2v, e7]; omega
          rw [hK212] at h0 hE bd2
          have e8 := add_toNat_ws (p := p) (c := 8) (by omega)
          rw [hex4_win w (x := p + 8) (by omega) (by omega)]
          by_cases hl : isLow (hex4 a (p + 8)) = true
          · simp only [c6, c7, hl, and_self, ↓reduceIte]
            refine ⟨trivial, by omega, ?_⟩
            rw [stringEnd_bs_ws (esc := true) hp6 hbs6, h67, ite_eq_left hk2, hK212]
          · simp only [c6, c7, hl, and_false, ↓reduceIte, Bool.false_eq_true]
            exact ⟨trivial, by omega, trivial⟩
        · simp only [c6, c7, false_and, and_false, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (dsimp only; omega) | omega
      · simp only [c6, false_and, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (dsimp only; omega) | omega
    · simp only [hh, ↓reduceIte, Bool.false_eq_true]
      split <;> (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (dsimp only; omega) | omega)
  · simp only [hu, ↓reduceIte]
    rw [hB1a] at hu
    by_cases hsim : isSimpleEscape (a.uget (p + 1) (lt_size hp1lt)) = true
    · rw [ite_eq_left hsim] at hK1
      have h2 : p + 1 + 1 = p + 2 := USize.toNat_inj.1 (by rw [toNat_succ hp1lt, add_toNat_ws (p := p) (c := 2) (by omega)]; omega)
      rw [hK1, h2] at h0 hE ⊢
      have e2 := add_toNat_ws (p := p) (c := 2) (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (dsimp only; omega) | omega
    · rw [ite_eq_right hsim, ite_eq_right hu] at hK1
      exact absurd hK1 (ne_zero_ws hk1)

/-! ## Decoding a string -/

/-- `decodeFrom` in the window: from a place where `stringEnd` accepts a string whose quote `e` is inside the window, the
string is decoded in the window as in the text. -/
theorem decodeFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) (r : Bool) (e : USize)
    (he : e.toNat < s.toNat + b.size) : ∀ (n : Nat) (p : USize) (esc : Bool) (acc : ByteArray), a.size - p.toNat ≤ n →
      s.toNat ≤ p.toNat → stringEnd a p esc ≠ 0 → stringEnd a p esc / 2 = e.toNat + 1 →
      decodeFrom b r (p - s) (e - s) acc = decodeFrom a r p e acc := by
  have hsm := w.small; have hle := w.le
  intro n
  induction n with
  | zero =>
    intro p esc acc hn h1 h0 hV
    have := stringEnd_bound a p esc h0; omega
  | succ n ih =>
    intro p esc acc hn h1 h0 hV
    have bd := stringEnd_bound a p esc h0
    have hpe : p.toNat ≤ e.toNat := by omega
    have hse : s.toNat ≤ e.toNat := by omega
    have hwalk := escapeStart_walk_ws a e p esc h0 hV
    have hge := escapeStart_ge (a := a) (e := e) (i := p) (USize.le_iff_toNat_le.2 hpe)
    have hp'e : (escapeStart a p e).toNat ≤ e.toNat := by
      rcases hwalk with h | h
      · rw [h]; exact Nat.le_refl _
      · exact Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h.1)
    rw [decodeFrom_skip r e a p acc, decodeFrom_skip r (e - s) b (p - s) acc,
      escapeStart_win w p e h1 hpe (by omega)]
    have m1 : min (escapeStart a p e).toNat a.usize.toNat = (escapeStart a p e).toNat := by
      rw [w.ausize_toNat]; omega
    have m2 : min (escapeStart a p e - s).toNat b.usize.toNat = (escapeStart a p e - s).toNat := by
      rw [w.usize_toNat, Win.sub_toNat (by omega)]; omega
    rw [m1, m2, Win.sub_toNat h1, Win.sub_toNat (by omega), extract_win w (by omega) (by omega)]
    generalize acc ++ a.extract p.toNat (escapeStart a p e).toNat = acc'
    rcases hwalk with hq | ⟨hlt, hse'⟩
    · rw [hq, decodeFrom.eq_1 a, decodeFrom.eq_1 b, dite_eq_right (fun h => USize.lt_irrefl _ h.2),
        dite_eq_right (fun h => USize.lt_irrefl _ h.2)]
    · obtain ⟨-, hpa, hbs⟩ := escapeStart_le hlt
      generalize hP : escapeStart a p e = P at hlt hse' hpa hbs hge hp'e
      have hPe := USize.lt_iff_toNat_lt.1 hlt
      have hP0 : stringEnd a P esc ≠ 0 := by rw [hse']; exact h0
      obtain ⟨hx1, hx2, hx3⟩ := escapeAt_win w (by omega) hbs hP0 (by rw [hse', hV]; omega)
      have hpb : P - s < b.usize := (w.lt_iff (by omega)).2 (by omega)
      rw [decodeFrom.eq_1 a, decodeFrom.eq_1 b, dite_eq_left (show P < a.usize ∧ P < e from ⟨hpa, hlt⟩),
        dite_eq_left (show P - s < b.usize ∧ P - s < e - s from ⟨hpb, usub_lt_ws (by omega) hse hlt⟩), byteAt_win w (by omega) (by omega), ite_eq_left hbs,
        ite_eq_left hbs, hx1]
      generalize hX : escapeAt a P = X at hx2 hx3
      obtain ⟨x, k⟩ := X
      simp only at hx2 hx3 ⊢
      have hk0 := bd
      have bdk := stringEnd_bound a k true (by rw [hx3, hse']; exact h0)
      have hkV : stringEnd a k true / 2 = e.toNat + 1 := by rw [hx3, hse', hV]
      have hx2' : P < k := USize.lt_iff_toNat_lt.2 hx2
      rw [dite_eq_left hx2', dite_eq_left (usub_lt_ws (by omega) (by omega) hx2')]
      cases x with
      | char c => exact ih k true _ (by omega) (by omega) (by rw [hx3, hse']; exact h0) hkV
      | lone u =>
        simp only
        cases r with
        | false => rfl
        | true => exact ih k true _ (by omega) (by omega) (by rw [hx3, hse']; exact h0) hkV

/-- `string?` in the window, for a string that `stringEnd` accepts and whose quote is inside the window. -/
theorem string?_win {a b : ByteArray} {s : USize} (w : Win a b s) (r : Bool) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h0 : stringEnd a i false ≠ 0) (hE : stringEnd a i false / 2 ≤ s.toNat + b.size) :
    string? b r (i - s) (stringEnd a i false - 2 * s.toNat) = string? a r i (stringEnd a i false) := by
  have hsm := w.small; have hle := w.le
  have bd := stringEnd_bound a i false h0
  generalize hV : stringEnd a i false = V at h0 hE bd
  have heN : (V / 2 - 1).toUSize.toNat = V / 2 - 1 := toUSize_toNat_ws (by omega)
  have heB : ((V - 2 * s.toNat) / 2 - 1).toUSize = (V / 2 - 1).toUSize - s :=
    usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega)
  unfold string?
  dsimp only
  rw [heB]
  by_cases hm : V % 2 = 0
  · rw [ite_eq_left hm, ite_eq_left (by omega)]
    simp only [slice]
    rw [Win.sub_toNat h1, Win.sub_toNat (by omega), extract_win w (by omega) (by omega)]
  · rw [ite_eq_right hm, ite_eq_right (by omega)]
    simp only [decode]
    rw [← hV] at h0
    exact decodeFrom_win w r _ (by omega) a.size i false _ (by omega) h1 h0 (by rw [hV, heN]; omega)

/-- `stringFromText` reads in a window as in the text. -/
theorem stringFromText_local : Local stringFromText where
  bound := fun {o a i e x} h hs => by
    simp only [stringFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hq =>
    split at h
    case isFalse => cases h
    next hie =>
    split at h
    case h_2 => cases h
    next => 
    cases h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have hV : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
    have bd := stringEnd_bound a _ false hV
    rw [toUSize_toNat_ws (by omega)] at hie' ⊢
    exact ⟨by omega, bd.2⟩
  win := fun {o a b s i e x} w h1 h hE => by
    have hsm := w.small; have hle := w.le
    simp only [stringFromText] at h ⊢
    have hJi := le_skipWs a i
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hq =>
    split at h
    case isFalse => cases h
    next hie =>
    rw [scanned?_eq] at h ⊢
    split at h
    case h_2 => cases h
    next str hstr =>
    cases h
    have hie' := USize.lt_iff_toNat_lt.1 hie
    have hV0 : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
    have bd := stringEnd_bound a _ false hV0
    have heN : (stringEnd a (skipWs a i + 1) false / 2).toUSize.toNat = stringEnd a (skipWs a i + 1) false / 2 :=
      toUSize_toNat_ws (by omega)
    rw [heN] at hE hie'
    have hsJ := toNat_succ hj
    rw [skipWs_eq_ws w h1 (by omega)]
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a i).toNat by omega)).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ← Win.succ_sub,
      stringEnd_win w (by omega) hV0 (by omega)]
    have heB : ((stringEnd a (skipWs a i + 1) false - 2 * s.toNat) / 2).toUSize =
        (stringEnd a (skipWs a i + 1) false / 2).toUSize - s :=
      usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega)
    rw [heB, ite_eq_left (usub_lt_ws h1 (by omega) hie)]
    rw [string?_win w _ (by omega) hV0 (by omega), hstr]

end JsonLib.Internal.Cursor
