/-
# Readers that read in a window of a text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`Win a b s`: `b` is the part of the text `a` from `s` on, as `a.extract s stop` is. A reader that reads from a position in the
window, and ends inside it, reads in `b` as in `a`, with its positions shifted by `s` (`Local`, part of `FromText`). This module
proves it for the steps of the readers from the text (white space, digits, strings, numbers, literals) and for the readers
of the
instances of `FromJson` of the library: strings, natural numbers, integers, Booleans, floats, `Option`, arrays and lists, pairs
(`stringFromText_local` and the others). The readers of derived types are in `JsonLib.Internal.FieldsWindow`.

For a string, from one escape to the next `stringEnd` accepts the same string, so that every byte that an escape looks at is
inside the string (`decodeFrom_win`).
-/
module

public import JsonLib.Internal.FromText

public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- `uget` is the indexing of the array. -/
theorem uget_eq_tw {a : ByteArray} {i : USize} (h : i < a.usize) : a.uget i (lt_size h) = a[i.toNat]'(lt_size h) := rfl



/-! ## A window of a text -/

namespace Win

variable {a b : ByteArray} {s : USize}

theorem usize_toNat (w : Win a b s) : b.usize.toNat = b.size := by
  have := w.le; have := w.small
  simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' (show b.size < USize.size by omega)]

theorem ausize_toNat (w : Win a b s) : a.usize.toNat = a.size := by
  have := w.small
  simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' this]

theorem sub_toNat {j : USize} (h : s.toNat ≤ j.toNat) : (j - s).toNat = j.toNat - s.toNat :=
  USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 h)

theorem lt_iff (w : Win a b s) {j : USize} (h : s.toNat ≤ j.toNat) : j - s < b.usize ↔ j.toNat < s.toNat + b.size := by
  rw [USize.lt_iff_toNat_lt, sub_toNat h, w.usize_toNat]; omega

theorem uget (w : Win a b s) {j : USize} (h : s.toNat ≤ j.toNat) (hb : j - s < b.usize) (ha : j < a.usize) :
    b.uget (j - s) (lt_size hb) = a.uget j (lt_size ha) := by
  have hb' := lt_size hb
  rw [sub_toNat h] at hb'
  have e := w.get (j.toNat - s.toNat) hb'
  rw [uget_eq_tw hb, uget_eq_tw ha]
  have e2 : s.toNat + (j.toNat - s.toNat) = j.toNat := by omega
  simp only [sub_toNat h, e, e2]

theorem succ_sub (j : USize) : j + 1 - s = j - s + 1 := by
  rw [USize.sub_eq_add_neg, USize.sub_eq_add_neg, USize.add_assoc, USize.add_comm 1, ← USize.add_assoc]

theorem a_lt (w : Win a b s) {j : USize} (h : j.toNat < s.toNat + b.size) : j < a.usize := by
  rw [USize.lt_iff_toNat_lt, w.ausize_toNat]; have := w.le; omega

/-- The window of `a` from `s` to `stop`. -/
theorem extract {stop : Nat} (hs : a.size < USize.size) (h1 : s.toNat ≤ stop) (h2 : stop ≤ a.size) : Win a (a.extract
    s.toNat stop) s where
  small := hs
  le := by simp only [ByteArray.size_extract]; omega
  get := fun k h => by
    simp only [ByteArray.size_extract] at h
    simp only [ByteArray.getElem_extract]

end Win

theorem byteAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat < s.toNat + b.size) : byteAt b (i - s) = byteAt a i := by
  have hb := (w.lt_iff h1).2 h2
  have ha := w.a_lt h2
  rw [byteAt_of_lt hb, byteAt_of_lt ha, w.uget h1 hb ha]

/-! ## White space -/

/-- `skipWs` in the window: it stops where it stops in the text, or at the end of the window. -/
theorem skipWs_win {a b : ByteArray} {s : USize} (w : Win a b s) (i : USize) (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat ≤ s.toNat + b.size) :
    (skipWs b (i - s)).toNat = min (skipWs a i).toNat (s.toNat + b.size) - s.toNat := by
  fun_induction skipWs a i with
  | case1 i h hw ih =>
    have hs := toNat_succ h
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [skipWs, dite_eq_left hb, w.uget h1 hb h, ite_eq_left hw, ← Win.succ_sub]
      exact ih (by omega) (by omega)
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      have := le_skipWs a (i + 1)
      rw [skipWs, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case2 i h hw =>
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [skipWs, dite_eq_left hb, w.uget h1 hb h, ite_eq_right hw, Win.sub_toNat h1]; omega
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      rw [skipWs, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case3 i h =>
    have hb : ¬ i - s < b.usize := fun e => h (w.a_lt ((w.lt_iff h1).1 e))
    rw [skipWs, dite_eq_right hb, Win.sub_toNat h1]
    have : ¬ i.toNat < s.toNat + b.size := fun e => h (w.a_lt e)
    omega

/-- `digitsEnd` in the window: it stops where it stops in the text, or at the end of the window. -/
theorem digitsEnd_win {a b : ByteArray} {s : USize} (w : Win a b s) (i : USize) (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat ≤ s.toNat + b.size) :
    (digitsEnd b (i - s)).toNat = min (digitsEnd a i).toNat (s.toNat + b.size) - s.toNat := by
  fun_induction digitsEnd a i with
  | case1 i h hd ih =>
    have hs := toNat_succ h
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [digitsEnd, dite_eq_left hb, w.uget h1 hb h, ite_eq_left hd, ← Win.succ_sub]
      exact ih (by omega) (by omega)
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      have := le_digitsEnd a (i + 1)
      rw [digitsEnd, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case2 i h hd =>
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [digitsEnd, dite_eq_left hb, w.uget h1 hb h, ite_eq_right hd, Win.sub_toNat h1]; omega
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      rw [digitsEnd, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case3 i h =>
    have hb : ¬ i - s < b.usize := fun e => h (w.a_lt ((w.lt_iff h1).1 e))
    rw [digitsEnd, dite_eq_right hb, Win.sub_toNat h1]
    have : ¬ i.toNat < s.toNat + b.size := fun e => h (w.a_lt e)
    omega

/-- `plainEnd` in the window: it stops where it stops in the text, or at the end of the window. -/
theorem plainEnd_win {a b : ByteArray} {s : USize} (w : Win a b s) (i : USize) (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat ≤ s.toNat + b.size) :
    (plainEnd b (i - s)).toNat = min (plainEnd a i).toNat (s.toNat + b.size) - s.toNat := by
  fun_induction plainEnd a i with
  | case1 i h hw ih =>
    have hs := toNat_succ h
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [plainEnd, dite_eq_left hb, w.uget h1 hb h, ite_eq_left hw, ← Win.succ_sub]
      exact ih (by omega) (by omega)
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      have := le_plainEnd a (i + 1)
      rw [plainEnd, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case2 i h hw =>
    by_cases hi : i.toNat < s.toNat + b.size
    · have hb := (w.lt_iff h1).2 hi
      rw [plainEnd, dite_eq_left hb, w.uget h1 hb h, ite_eq_right hw, Win.sub_toNat h1]; omega
    · have hb : ¬ i - s < b.usize := fun e => hi ((w.lt_iff h1).1 e)
      rw [plainEnd, dite_eq_right hb, Win.sub_toNat h1]; omega
  | case3 i h =>
    have hb : ¬ i - s < b.usize := fun e => h (w.a_lt ((w.lt_iff h1).1 e))
    rw [plainEnd, dite_eq_right hb, Win.sub_toNat h1]
    have : ¬ i.toNat < s.toNat + b.size := fun e => h (w.a_lt e)
    omega


/-! ## Strings -/

/-! ## Positions -/

/-- A `USize` whose value is `y - s` is `y - s`, where `s ≤ y`. -/
theorem usub_eq_ws {x y s : USize} (hs : s.toNat ≤ y.toNat) (h : x.toNat = y.toNat - s.toNat) : x = y - s :=
  USize.toNat_inj.1 (by rw [Win.sub_toNat hs]; exact h)

/-- Subtracting the same `s`, not above either side, keeps `<`. -/
theorem usub_lt_ws {x y s : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) (h : x < y) : x - s < y - s := by
  rw [USize.lt_iff_toNat_lt] at h ⊢; rw [Win.sub_toNat hx, Win.sub_toNat hy]; omega

/-- A `USize` above another is not 0. -/
theorem ne_zero_ws {e : USize} {i : USize} (h : i < e) : e ≠ 0 := by
  intro h0; rw [h0, USize.lt_iff_toNat_lt] at h; simp at h

/-! ## Escapes and UTF-8 sequences -/

section
variable {a b : ByteArray} {s : USize}

/-- Where `hexEnd` does not give up (0), it ends at or after its start. -/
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

/-- `plainEnd` in the window, where it stops inside the window: the position in the text, shifted. -/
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

/-- `skipWs` in the window, where it stops inside the window: the position in the text, shifted. -/
theorem skipWs_eq_ws {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h2 : (skipWs a i).toNat < s.toNat + b.size) : skipWs b (i - s) = skipWs a i - s := by
  have := le_skipWs a i
  have e := skipWs_win w i h1 (by omega)
  exact usub_eq_ws (by omega) (by rw [e]; omega)

/-- A number below `USize.size` is kept by `toUSize`. -/
theorem toUSize_toNat_ws {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt' h
/-! ## The contents of a string -/

/-- `x - s + c = x + c - s` on `USize`. -/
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

/-- The bytes before `plainEnd` are plain, so none is a backslash. -/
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

/-- `escapeStart` skips bytes that are no backslash: started anywhere before the first backslash, it gives the same. -/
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

/-- `escapeStart` from a position to itself is that position. -/
theorem escapeStart_self_ws (a : ByteArray) (e : USize) : escapeStart a e e = e := by
  rw [escapeStart]; split <;> first | rfl | rw [ite_eq_right (USize.lt_irrefl _)]

/-- `plainEnd` at a byte that is not plain is that position. -/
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

/-- A number below `2 ^ 32` is kept by `USize.ofNat`. -/
theorem usz_ws {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

/-- Addition on `USize` does not overflow where the sum of the values is below `USize.size`. -/
theorem add_toNat_ws {p c : USize} (h : p.toNat + c.toNat < USize.size) : (p + c).toNat = p.toNat + c.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

/-- Where `hexEnd` does not give up (0), it ends `n` bytes after its start. -/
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

/-- Where `byteAt` gives a backslash, the position is inside the text and the byte is there. -/
theorem byteAt_pos_ws {a : ByteArray} {p : USize} (h : byteAt a p = 0x5C) : ∃ hp : p < a.usize, a.uget p (lt_size hp) =
    0x5C := by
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
    have hK16 : escapeEnd a (p + 1) = p + 6 := USize.toNat_inj.1
        (by rw [hK1v, add_toNat_ws (p := p) (c := 6) (by omega)]; omega)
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
        have h67 : p + 6 + 1 = p + 7 := USize.toNat_inj.1
            (by rw [toNat_succ hp6, add_toNat_ws (p := p) (c := 7) (by omega)]; omega)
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
          have hK212 : escapeEnd a (p + 7) = p + 12 := USize.toNat_inj.1
              (by rw [hK2v, add_toNat_ws (p := p) (c := 12) (by omega)]; omega)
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
      have h2 : p + 1 + 1 = p + 2 := USize.toNat_inj.1
          (by rw [toNat_succ hp1lt, add_toNat_ws (p := p) (c := 2) (by omega)]; omega)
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
        dite_eq_left (show P - s < b.usize ∧ P - s < e - s from ⟨hpb, usub_lt_ws (by omega) hse hlt⟩), byteAt_win w
            (by omega) (by omega), ite_eq_left hbs,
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

/-! ## Numbers -/

section
variable {a b : ByteArray} {s : USize}

/-- A `USize` whose value is `y - s` is `y - s`, where `s ≤ y`. -/
theorem eq_sub_wn {x y : USize} (h : s.toNat ≤ y.toNat) (hx : x.toNat = y.toNat - s.toNat) : x = y - s :=
  USize.toNat_inj.1 (by rw [Win.sub_toNat h]; exact hx)

/-- Subtracting the same `s`, not above either side, keeps and reflects `<`. -/
theorem sub_lt_sub_wn {x y : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) : x - s < y - s ↔ x < y := by
  rw [USize.lt_iff_toNat_lt, USize.lt_iff_toNat_lt, Win.sub_toNat hx, Win.sub_toNat hy]; omega

/-- Subtracting the same `s`, not above either side, keeps and reflects `≤`. -/
theorem sub_le_sub_wn {x y : USize} (hx : s.toNat ≤ x.toNat) (hy : s.toNat ≤ y.toNat) : x - s ≤ y - s ↔ x ≤ y := by
  rw [USize.le_iff_toNat_le, USize.le_iff_toNat_le, Win.sub_toNat hx, Win.sub_toNat hy]; omega

/-- `(x - s) - (y - s) = x - y` on `USize`. -/
theorem sub_sub_sub_wn (x y s : USize) : x - s - (y - s) = x - y := by grind

/-- Subtracting the same `s` is injective on `USize`. -/
theorem sub_eq_sub_wn {x y : USize} : x - s = y - s ↔ x = y := by
  constructor
  · intro h; grind
  · intro h; rw [h]

/-! ## The end of an integer -/

/-- A position given by a reader that is not 0 lies after the start and inside the text. -/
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

/-- `digitsEnd` in the window, where it stops inside the window: the position in the text, shifted. -/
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
/-! ## The number between two positions -/

/-- `pointEnd` from a position not before its end is that end. -/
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
      rw [pointEnd.eq_1 b, dite_eq_left hb, ite_eq_left hlt', w.uget h1 hb ha, pointEnd.eq_1 a, dite_eq_left ha, ite_eq_left
          hlt]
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

/-- `toUSize` of a difference of numbers below `USize.size` is the difference of the `USize`. -/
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
  rw [digits_pieces (USize.le_iff_toNat_le.2 hij), digits_pieces ((sub_le_sub_wn h1 (by omega)).2 (USize.le_iff_toNat_le.2
      hij)),
    Win.sub_toNat h1, Win.sub_toNat (by omega)]
  exact pieces_win w _ rfl h1 hij hj

theorem allDigits_stop_wn (x : ByteArray) {i j : USize} (h : ¬ i < j) : allDigits x i j = true := by
  rw [allDigits, ite_eq_right h]

/-- `allDigits` inside the window. -/
theorem allDigits_win (w : Win a b s) : ∀ (n : Nat) {i j : USize}, j.toNat - i.toNat = n →
    s.toNat ≤ i.toNat → s.toNat ≤ j.toNat → j.toNat ≤ s.toNat + b.size →
    allDigits b (i - s) (j - s) = allDigits a i j
  | n, i, j, hn, h1, hj1, hj => by
    by_cases hlt : i < j
    · have hi' := USize.lt_iff_toNat_lt.1 hlt
      have hi : i.toNat < s.toNat + b.size := by omega
      have hb := (w.lt_iff h1).2 hi
      have ha := w.a_lt hi
      have hs := toNat_succ ha
      have hlt' : i - s < j - s := (sub_lt_sub_wn h1 hj1).2 hlt
      rw [allDigits.eq_1 b, ite_eq_left hlt', dite_eq_left hb, w.uget h1 hb ha, allDigits.eq_1 a, ite_eq_left hlt,
        dite_eq_left ha, ← Win.succ_sub]
      rw [allDigits_win w (n - 1) (by omega) (by omega) hj1 hj]
    · have : ¬ i - s < j - s := fun h => hlt ((sub_lt_sub_wn h1 hj1).1 h)
      rw [allDigits_stop_wn _ hlt, allDigits_stop_wn _ this]

/-- `plainAt` inside the window. -/
theorem plainAt_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : plainAt b (j - s) (e - s) = plainAt a j e := by
  have hsm := w.small
  have hsz := w.le
  unfold plainAt
  dsimp only
  rw [byteAt_win w h1 (by omega)]
  have hj1 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)
  generalize hk : (if (byteAt a j == 0x2D) = true then j + 1 else j) = k
  have hk' : (if (byteAt a j == 0x2D) = true then j - s + 1 else j - s) = k - s := by
    rw [← hk]; split <;> simp [Win.succ_sub]
  have hkj : j.toNat ≤ k.toNat ∧ k.toNat ≤ e.toNat := by rw [← hk]; split <;> omega
  simp only [hk']
  rw [show e - s - (k - s) = e - k from sub_sub_sub_wn _ _ _]
  rw [decide_eq_decide.2 (sub_lt_sub_wn (by omega) (by omega)), allDigits_win w _ rfl (by omega) (by omega) he]
  by_cases hke : k < e
  · have := USize.lt_iff_toNat_lt.1 hke
    rw [byteAt_win w (by omega) (by omega)]
  · simp [hke]

/-- `plainDigits` inside the window. -/
theorem plainDigits_win (w : Win a b s) : ∀ (n : Nat) {i j : USize} (acc : UInt64), j.toNat - i.toNat = n →
    s.toNat ≤ i.toNat → s.toNat ≤ j.toNat → j.toNat ≤ s.toNat + b.size →
    plainDigits b (i - s) (j - s) acc = plainDigits a i j acc
  | n, i, j, acc, hn, h1, hj1, hj => by
    by_cases hlt : i < j
    · have hi' := USize.lt_iff_toNat_lt.1 hlt
      have hi : i.toNat < s.toNat + b.size := by omega
      have hb := (w.lt_iff h1).2 hi
      have ha := w.a_lt hi
      have hs := toNat_succ ha
      have hlt' : i - s < j - s := (sub_lt_sub_wn h1 hj1).2 hlt
      rw [plainDigits.eq_1 b, ite_eq_left hlt', dite_eq_left hb, w.uget h1 hb ha, plainDigits.eq_1 a, ite_eq_left hlt,
        dite_eq_left ha, ← Win.succ_sub]
      dsimp only
      split
      · exact plainDigits_win w (n - 1) _ (by omega) (by omega) hj1 hj
      · rfl
    · have : ¬ i - s < j - s := fun h => hlt ((sub_lt_sub_wn h1 hj1).1 h)
      rw [plainDigits.eq_1 b, ite_eq_right this, plainDigits.eq_1 a, ite_eq_right hlt]

/-- `plainWordAt` inside the window. -/
theorem plainWordAt_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : plainWordAt b (j - s) (e - s) = plainWordAt a j e := by
  have hsm := w.small
  have hsz := w.le
  unfold plainWordAt
  dsimp only
  rw [byteAt_win w h1 (by omega)]
  have hj1 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)
  generalize hk : (if (byteAt a j == 0x2D) = true then j + 1 else j) = k
  have hk' : (if (byteAt a j == 0x2D) = true then j - s + 1 else j - s) = k - s := by
    rw [← hk]; split <;> simp [Win.succ_sub]
  have hkj : j.toNat ≤ k.toNat ∧ k.toNat ≤ e.toNat := by rw [← hk]; split <;> omega
  simp only [hk']
  rw [show e - s - (k - s) = e - k from sub_sub_sub_wn _ _ _, plainDigits_win w _ 0 rfl (by omega) (by omega) he]
  by_cases hke : k < e
  · have : k - s < e - s := (sub_lt_sub_wn (by omega) (by omega)).2 hke
    simp only [hke, this, true_and]
  · have : ¬ k - s < e - s := fun h => hke ((sub_lt_sub_wn (by omega) (by omega)).1 h)
    simp only [hke, this, false_and, ite_false]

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

/-- No digits between a position and itself. -/
theorem digits_self_wn (x : ByteArray) (e : USize) : digits x e e = 0 := by
  rw [digits, ite_eq_left (by rw [USize.sub_self]; decide), digits64_stop_wn _ _ (USize.lt_irrefl e)]
  rfl

/-- No digits from one after a position to that position. -/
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

/-- No exponent between a position and itself. -/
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
  unfold natWord natFromTextSlow natPlainSlow at h ⊢
  rw [sub_sub_sub_wn, wordAt_win w h1 hje he, number_win w h1 hje he, plainAt_win w h1 hje he, byteAt_win w h1 (by omega),
    digits_win w h1 (by omega) he, plainWordAt_win w h1 hje he]
  split at h
  · next hwh =>
    rw [ite_eq_left hwh]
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
  · next hwh =>
    rw [ite_eq_right hwh]
    dsimp only at h ⊢
    split at h
    · next hw => rw [ite_eq_left hw]; cases h; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next hp => rw [ite_eq_left hp]; cases h; rfl
      · cases h

/-- `plainInt` in the window. -/
theorem plainInt_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : plainInt b (j - s) (e - s) = plainInt a j e := by
  have hsm := w.small
  have hsz := w.le
  have hj1 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)
  unfold plainInt
  rw [byteAt_win w h1 (by omega), ← Win.succ_sub, digits_win w h1 (by omega) he, digits_win w (by omega) (by omega) he]

/-- `intWord` in the window: the same value, and the end shifted. -/
theorem intWord_win (w : Win a b s) {o : ReadOptions} {j e e' : USize} {x : Int} (h1 : s.toNat ≤ j.toNat)
    (hje : j.toNat < e.toNat) (he : e.toNat ≤ s.toNat + b.size) (h : intWord o a j e = .ok x e') :
    intWord o b (j - s) (e - s) = .ok x (e' - s) := by
  obtain ⟨rfl, -⟩ := intWord_spec h
  unfold intWord intFromTextSlow intPlainSlow at h ⊢
  rw [sub_sub_sub_wn, wordAt_win w h1 hje he, number_win w h1 hje he, plainAt_win w h1 hje he, plainInt_win w h1 hje he,
    plainWordAt_win w h1 hje he]
  split at h
  · next hwh =>
    rw [ite_eq_left hwh]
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
  · next hwh =>
    rw [ite_eq_right hwh]
    dsimp only at h ⊢
    split at h
    · next hw =>
      rw [ite_eq_left hw]
      split at h
      · next hp => rw [ite_eq_left hp]; cases h; rfl
      · cases h
    · next hw => rw [ite_eq_right hw]; cases h; rfl

/-! ## The readers of numbers -/

/-- Where a step ends inside the window after white space from `i`, the white space ends at the same place in the window. -/
theorem skipWs_eq_wn (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (hE : (skipWs a i).toNat < s.toNat + b.size) :
    skipWs b (i - s) = skipWs a i - s := by
  have := le_skipWs a i
  have := skipWs_win w i h1 (by omega)
  exact eq_sub_wn (by omega) (by omega)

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

/-- `floatAt` in the window: the same float. -/
theorem floatAt_win (w : Win a b s) {j e : USize} (h1 : s.toNat ≤ j.toNat) (hje : j.toNat < e.toNat)
    (he : e.toNat ≤ s.toNat + b.size) : floatAt b (j - s) (e - s) = floatAt a j e := by
  simp only [floatAt, inline, number_win w h1 hje he]

/-- `textIs` in the window, for a string that ends inside the window. -/
theorem textIs_win (w : Win a b s) {str : String} (j : USize) (v : Nat) (h1 : s.toNat ≤ j.toNat) (h2 : j.toNat + 2 ≤ v / 2)
    (h3 : v / 2 ≤ s.toNat + b.size) : textIs b (j - s) (v - 2 * s.toNat) str = textIs a j v str := by
  have hle := w.le
  have hj : j < a.usize := w.a_lt (by omega)
  have hs := toNat_succ hj
  have hb := (w.lt_iff h1).2 (show j.toNat < s.toNat + b.size by omega)
  have hs' := toNat_succ hb
  rw [Win.sub_toNat h1] at hs'
  unfold textIs
  have e1 : (v - 2 * s.toNat) % 2 = v % 2 := by omega
  have e2 : (v - 2 * s.toNat) / 2 - 1 - (j - s + 1).toNat = v / 2 - 1 - (j + 1).toNat := by rw [hs', hs]; omega
  rw [e1, e2]
  by_cases hl : v / 2 - 1 - (j + 1).toNat = str.utf8ByteSize
  · rw [← Win.succ_sub, equalFrom_win w (j + 1) 0 (by omega) (by omega)]
  · have hf : (v / 2 - 1 - (j + 1).toNat == str.utf8ByteSize) = false := by simpa using hl
    simp only [hf, Bool.and_false, Bool.false_and]

/-- `namedFloat` in the window, for a string that ends inside the window. -/
theorem namedFloat_win (w : Win a b s) (j : USize) (v : Nat) (h1 : s.toNat ≤ j.toNat) (h2 : j.toNat + 2 ≤ v / 2)
    (h3 : v / 2 ≤ s.toNat + b.size) : namedFloat b (j - s) (v - 2 * s.toNat) = namedFloat a j v := by
  simp only [namedFloat, textIs_win w j v h1 h2 h3]

/-- `floatFromText` reads in a window as in the text. -/
theorem floatFromText_local : Local floatFromText where
  bound := by
    intro o a i e x h hs
    unfold floatFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    have hw := le_skipWs a i
    split at h
    · next hd =>
      split at h
      case isFalse => cases h
      next hie =>
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie
      unfold numberEnd at hie' ⊢
      have h0 : integerEnd a (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) ≠ 0 := by
        intro h0; rw [h0] at hie'; simp at hie'
      have := (later_pos_wn (later_integerEnd (a := a) _) h0).2
      exact ⟨by omega, this⟩
    · split at h
      case isFalse => cases h
      split at h
      case isFalse => cases h
      next hie =>
      split at h
      case h_2 => cases h
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie
      have hV : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
      have bd := stringEnd_bound a _ false hV
      rw [toUSize_toNat_ws (by omega)] at hie' ⊢
      exact ⟨by omega, bd.2⟩
  win := by
    intro o a b s i e x w h1 h hE
    have hsm := w.small; have hle := w.le
    unfold floatFromText at h
    dsimp only at h
    split at h
    case isFalse => cases h
    next hj =>
    have hw := le_skipWs a i
    have hs1 := toNat_succ hj
    have hjs : s.toNat ≤ (skipWs a i).toNat := by omega
    split at h
    · next hd =>
      split at h
      case isFalse => cases h
      next hie =>
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie
      unfold numberEnd at hie' hE ⊢
      generalize hK : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = K at hie' hE
      have h0 : integerEnd a K ≠ 0 := by
        intro h0; rw [h0] at hie'; simp at hie'
      have hg := later_pos_wn (later_integerEnd (a := a) K) h0
      have hKj : (skipWs a i).toNat ≤ K.toNat := by
        rw [← hK]; split <;> omega
      have hsk := skipWs_eq_wn w h1 (by omega)
      have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
      have hKb : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i - s + 1 else skipWs a i - s) = K - s := by
        rw [← hK]; split
        · exact (Win.succ_sub _).symm
        · rfl
      unfold floatFromText numberEnd
      dsimp only
      rw [hsk, dite_eq_left hb, w.uget hjs hb hj, ite_eq_left hd, hKb, integerEnd_win w (by omega) h0 hE,
        ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 (USize.lt_iff_toNat_lt.2 hie')),
        floatAt_win w hjs (by omega) hE]
    · next hd =>
      split at h
      case isFalse => cases h
      next hq =>
      split at h
      case isFalse => cases h
      next hie =>
      split at h
      case h_2 => cases h
      next x' hx =>
      cases h
      have hie' := USize.lt_iff_toNat_lt.1 hie
      have hV0 : stringEnd a (skipWs a i + 1) false ≠ 0 := by intro h; rw [h] at hie'; simp at hie'
      have bd := stringEnd_bound a _ false hV0
      have heN : (stringEnd a (skipWs a i + 1) false / 2).toUSize.toNat = stringEnd a (skipWs a i + 1) false / 2 :=
        toUSize_toNat_ws (by omega)
      rw [heN] at hE hie'
      have hb := (w.lt_iff hjs).2 (show (skipWs a i).toNat < s.toNat + b.size by omega)
      unfold floatFromText
      dsimp only
      rw [skipWs_eq_ws w h1 (by omega), dite_eq_left hb, w.uget hjs hb hj, ite_eq_right hd, ite_eq_left hq,
        ← Win.succ_sub, stringEnd_win w (by omega) hV0 (by omega)]
      have heB : ((stringEnd a (skipWs a i + 1) false - 2 * s.toNat) / 2).toUSize =
          (stringEnd a (skipWs a i + 1) false / 2).toUSize - s :=
        usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega), heN]; omega)
      rw [heB, ite_eq_left (usub_lt_ws h1 (by omega) hie), namedFloat_win w _ _ hjs (by omega) (by omega), hx]

end


/-! ## Literals -/

section
variable {a b : ByteArray} {s : USize}


/-- `literalEnd` in the window, where the literal ends inside the window. -/
theorem literalEnd_win (w : Win a b s) : ∀ (r : List UInt8) {i : USize}, s.toNat ≤ i.toNat → literalEnd a i r ≠ 0 →
    (literalEnd a i r).toNat ≤ s.toNat + b.size → literalEnd b (i - s) r = literalEnd a i r - s
  | [], i, _, _, _ => by simp only [literalEnd]
  | x :: r, i, h1, h0, hE => by
    have hg := later_pos_wn (later_literalEnd (a := a) x r i) h0
    have hb := (w.lt_iff h1).2 (show i.toNat < s.toNat + b.size by omega)
    rw [literalEnd] at h0 hE
    rw [literalEnd, literalEnd]
    by_cases hi : i < a.usize
    case neg => rw [dite_eq_right hi] at h0; exact absurd rfl h0
    rw [dite_eq_left hi] at h0 hE ⊢
    by_cases hx : a.uget i (lt_size hi) = x
    case neg => rw [ite_eq_right hx] at h0; exact absurd rfl h0
    rw [ite_eq_left hx] at h0 hE ⊢
    rw [dite_eq_left hb, w.uget h1 hb hi, ite_eq_left hx, ← Win.succ_sub]
    exact literalEnd_win w r (by have := toNat_succ hi; omega) h0 hE

/-! ## A string, number or literal -/

/-- A position after `s`, shifted by `s`, is not 0. -/
theorem sub_ne_zero_wk {x s : USize} (hs : s.toNat ≤ x.toNat) (h : s.toNat < x.toNat) : x - s ≠ 0 := by
  intro e; have := congrArg USize.toNat e; rw [Win.sub_toNat hs] at this; simp at this; omega

/-- A number below `USize.size` is kept by `toUSize`. -/
theorem toUSize_toNat_wk {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt' h
/-- `boolFromText` reads in a window as in the text. -/
theorem boolFromText_local : Local boolFromText where
  bound := fun {o a i e x} h hs => by
    simp only [boolFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    have hJi := le_skipWs a i
    have hsJ := toNat_succ hj
    split at h
    · split at h
      case isFalse => cases h
      next hie =>
      cases h
      have := later_pos_wn (later_literalEnd (a := a) _ _ (skipWs a i + 1)) (ne_zero_ws hie)
      omega
    · split at h
      · split at h
        case isFalse => cases h
        next hie =>
        cases h
        have := later_pos_wn (later_literalEnd (a := a) _ _ (skipWs a i + 1)) (ne_zero_ws hie)
        omega
      · cases h
  win := fun {o a b s i e x} w h1 h hE => by
    simp only [boolFromText] at h ⊢
    have hJi := le_skipWs a i
    by_cases hj : skipWs a i < a.usize
    case neg => rw [dite_eq_right hj] at h; cases h
    rw [dite_eq_left hj] at h
    have hsJ := toNat_succ hj
    have lit : ∀ (y : Bool) (x0 : UInt8) (r : List UInt8),
        (if i < literalEnd a (skipWs a i + 1) (x0 :: r) then TextResult.ok y (literalEnd a (skipWs a i + 1) (x0 :: r))
          else .fail) = .ok x e →
        skipWs a i - s < b.usize ∧
        (if i - s < literalEnd b (skipWs a i - s + 1) (x0 :: r) then
          TextResult.ok y (literalEnd b (skipWs a i - s + 1) (x0 :: r)) else .fail) = .ok x (e - s) := by
      intro y x0 r h
      by_cases hie : i < literalEnd a (skipWs a i + 1) (x0 :: r)
      case neg => rw [ite_eq_right hie] at h; cases h
      rw [ite_eq_left hie] at h
      cases h
      have hg := later_pos_wn (later_literalEnd (a := a) x0 r (skipWs a i + 1)) (ne_zero_ws hie)
      refine ⟨(w.lt_iff (by omega)).2 (by omega), ?_⟩
      rw [← Win.succ_sub, literalEnd_win w _ (by omega) (ne_zero_ws hie) hE,
        ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]
    have hJE : (skipWs a i).toNat < s.toNat + b.size := by
      split at h
      · obtain ⟨hb, -⟩ := lit _ _ _ h; exact ((w.lt_iff (by omega)).1 hb)
      · split at h
        · obtain ⟨hb, -⟩ := lit _ _ _ h; exact ((w.lt_iff (by omega)).1 hb)
        · cases h
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a i).toNat by omega)).2 hJE
    rw [skipWs_eq_ws w h1 hJE, dite_eq_left hb, w.uget (by omega) hb hj]
    split at h
    · next c1 => rw [ite_eq_left c1]; exact (lit _ _ _ h).2
    · next c1 =>
      rw [ite_eq_right c1]
      split at h
      · next c2 => rw [ite_eq_left c2]; exact (lit _ _ _ h).2
      · cases h

end

/-! ## Arrays -/

section
variable {a b : ByteArray} {s : USize}

/-- A position after `s`, shifted by `s`, is not 0. -/
theorem sub_ne_zero_cl {x s : USize} (hs : s.toNat ≤ x.toNat) (h : s.toNat < x.toNat) : x - s ≠ 0 := by
  intro e; have := congrArg USize.toNat e; rw [Win.sub_toNat hs] at this; simp at this; omega

/-- A position inside the text plus one does not overflow. -/
theorem succ_toNat_cl {j : USize} (hj : j < a.usize) : (j + 1).toNat = j.toNat + 1 := toNat_succ hj

/-- After white space, a byte inside the window: the same position, shifted, and the same byte in the window. -/
theorem skipWs_byte_cl (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (hj : skipWs a i < a.usize)
    (hE : (skipWs a i).toNat < s.toNat + b.size) :
    ∃ hb : skipWs b (i - s) < b.usize, skipWs b (i - s) = skipWs a i - s ∧
      b.uget (skipWs b (i - s)) (lt_size hb) = a.uget (skipWs a i) (lt_size hj) := by
  have e := skipWs_eq_ws w h1 hE
  have h1' : s.toNat ≤ (skipWs a i).toNat := Nat.le_trans h1 (le_skipWs a i)
  have hb : skipWs a i - s < b.usize := (w.lt_iff h1').2 hE
  have hb' : skipWs b (i - s) < b.usize := by rw [e]; exact hb
  refine ⟨hb', e, ?_⟩
  have := w.uget h1' hb hj
  simp only [e]; exact this
/-- `TextReader.map` keeps `Local`. -/
theorem map_local {α β : Type} {f : TextReader α} (hf : Local f) (g : α → β) : Local (f.map g) where
  bound := fun {o a i e y} h hs => by
    simp only [TextReader.map] at h
    split at h
    next x e1 hx => cases h; exact hf.bound hx hs
    next => cases h
  win := fun {o a b s i e y} w h1 h hE => by
    simp only [TextReader.map] at h ⊢
    split at h
    next x e1 hx => cases h; rw [hf.win w h1 hx hE]
    next => cases h

/-! ## Arrays -/

theorem elems_bound {α : Type} {f : TextReader α} (hf : Local f) {o : ReadOptions} (hs : a.size < USize.size) :
    ∀ (n : Nat) (i : USize) (acc ys : Array α) (e : USize), a.size - i.toNat = n → elemsFromText f o a i acc = .ok ys e →
      i.toNat < e.toNat ∧ e.toNat ≤ a.size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i acc ys e hn h
  rw [elemsFromText] at h
  split at h
  case h_2 => cases h
  next x e1 hx =>
  have b1 := hf.bound hx hs
  by_cases hj : skipWs a e1 < a.usize
  case neg => rw [dite_eq_right hj] at h; cases h
  rw [dite_eq_left hj] at h
  by_cases hi : i < skipWs a e1 + 1
  case neg => rw [dite_eq_right hi] at h; cases h
  rw [dite_eq_left hi] at h
  have hsk := le_skipWs a e1
  have hl := lt_size hj
  have h1 := toNat_succ hj
  by_cases hc : a.uget (skipWs a e1) (lt_size hj) = 0x2C
  · rw [ite_eq_left hc] at h
    have := ih (a.size - (skipWs a e1 + 1).toNat) (by omega) _ _ _ _ rfl h
    omega
  · rw [ite_eq_right hc] at h
    by_cases hc2 : a.uget (skipWs a e1) (lt_size hj) = 0x5D
    · rw [ite_eq_left hc2] at h; cases h; omega
    · rw [ite_eq_right hc2] at h; cases h

theorem elems_win {α : Type} {f : TextReader α} (hf : Local f) {o : ReadOptions} (w : Win a b s) :
    ∀ (n : Nat) (i : USize) (acc ys : Array α) (e : USize), a.size - i.toNat = n → s.toNat ≤ i.toNat →
      elemsFromText f o a i acc = .ok ys e → e.toNat ≤ s.toNat + b.size →
      elemsFromText f o b (i - s) acc = .ok ys (e - s) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i acc ys e hn hs1 h hE
  have h' := h
  rw [elemsFromText] at h
  split at h
  case h_2 => cases h
  next x e1 hx =>
  have b1 := hf.bound hx w.small
  by_cases hj : skipWs a e1 < a.usize
  case neg => rw [dite_eq_right hj] at h; cases h
  rw [dite_eq_left hj] at h
  by_cases hi : i < skipWs a e1 + 1
  case neg => rw [dite_eq_right hi] at h; cases h
  rw [dite_eq_left hi] at h
  have hsk := le_skipWs a e1
  have hl := lt_size hj
  have hs1' := toNat_succ hj
  have bd := elems_bound hf w.small _ _ _ _ _ rfl h'
  have hjE : (skipWs a e1).toNat < s.toNat + b.size := by
    by_cases hc : a.uget (skipWs a e1) (lt_size hj) = 0x2C
    · rw [ite_eq_left hc] at h
      have := elems_bound hf w.small _ _ _ _ _ rfl h
      omega
    · rw [ite_eq_right hc] at h
      by_cases hc2 : a.uget (skipWs a e1) (lt_size hj) = 0x5D
      · rw [ite_eq_left hc2] at h; cases h; omega
      · rw [ite_eq_right hc2] at h; cases h
  rw [elemsFromText, hf.win w hs1 hx (by omega)]
  dsimp only
  obtain ⟨hb, ej, hu⟩ := skipWs_byte_cl w (i := e1) (by omega) hj hjE
  rw [dite_eq_left hb]
  have hi' : i - s < skipWs b (e1 - s) + 1 := by
    rw [ej, ← Win.succ_sub]; exact usub_lt_ws hs1 (by omega) hi
  rw [dite_eq_left hi', hu]
  by_cases hc : a.uget (skipWs a e1) (lt_size hj) = 0x2C
  · rw [ite_eq_left hc] at h ⊢
    rw [ej, ← Win.succ_sub]
    exact ih (a.size - (skipWs a e1 + 1).toNat) (by omega) _ _ _ _ rfl (by omega) h hE
  · rw [ite_eq_right hc] at h ⊢
    by_cases hc2 : a.uget (skipWs a e1) (lt_size hj) = 0x5D
    · rw [ite_eq_left hc2] at h ⊢; cases h; rw [ej, ← Win.succ_sub]
    · rw [ite_eq_right hc2] at h; cases h

/-- `arrayFromText` of a reader that reads in a window as in the text does so too. -/
theorem arrayFromText_local {α : Type} {f : TextReader α} (hf : Local f) : Local (arrayFromText f) where
  bound := fun {o a i e ys} h hs => by
    simp only [arrayFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hb =>
    split at h
    case isFalse => cases h
    next hk =>
    have := le_skipWs a i; have := le_skipWs a (skipWs a i + 1); have := toNat_succ hj; have := toNat_succ hk
    have := lt_size hk
    split at h
    · cases h; omega
    · have := elems_bound hf hs _ _ _ _ _ rfl h; omega
  win := fun {o a b s i e ys} w h1 h hE => by
    simp only [arrayFromText] at h ⊢
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hb =>
    split at h
    case isFalse => cases h
    next hk =>
    have := le_skipWs a i; have := le_skipWs a (skipWs a i + 1); have h2 := toNat_succ hj; have := toNat_succ hk
    have := lt_size hk
    have hkE : (skipWs a (skipWs a i + 1)).toNat < s.toNat + b.size := by
      split at h
      · cases h; omega
      · have := elems_bound hf w.small _ _ _ _ _ rfl h; omega
    obtain ⟨hjb, ej, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
    rw [dite_eq_left hjb, hu, ite_eq_left hb]
    have ek : skipWs b (skipWs b (i - s) + 1) = skipWs a (skipWs a i + 1) - s := by
      rw [ej, ← Win.succ_sub]; exact skipWs_eq_ws w (by omega) hkE
    obtain ⟨hkb, ek', hu'⟩ := skipWs_byte_cl w (i := skipWs a i + 1) (by omega) hk hkE
    simp only [ej, ← Win.succ_sub]
    rw [dite_eq_left hkb, hu']
    split at h
    · next hc => cases h; rw [ite_eq_left hc, ek', Win.succ_sub]
    · next hc =>
      rw [ite_eq_right hc, ek']
      exact elems_win hf w _ _ _ _ _ rfl (by omega) h hE


/-- `optionFromText` of a reader that reads in a window as in the text does so too. -/
theorem optionFromText_local {α : Type} {f : TextReader α} (hf : Local f) : Local (optionFromText f) where
  bound := fun {o a i e x} h hs => by
    simp only [optionFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    have hJi := le_skipWs a i
    have hsJ := toNat_succ hj
    split at h
    · split at h
      case isFalse => cases h
      next hie =>
      cases h
      have := later_pos_wn (later_literalEnd (a := a) _ _ (skipWs a i + 1)) (ne_zero_ws hie)
      omega
    · split at h
      · next y e' hy =>
        split at h
        case isFalse => cases h
        cases h
        exact hf.bound hy hs
      · cases h
  win := fun {o a b s i e x} w h1 h hE => by
    simp only [optionFromText] at h ⊢
    have hJi := le_skipWs a i
    by_cases hj : skipWs a i < a.usize
    case neg => rw [dite_eq_right hj] at h; cases h
    rw [dite_eq_left hj] at h
    have hsJ := toNat_succ hj
    have hJE : (skipWs a i).toNat < s.toNat + b.size := by
      split at h
      · split at h
        case isFalse => cases h
        next hie =>
        cases h
        have := later_pos_wn (later_literalEnd (a := a) _ _ (skipWs a i + 1)) (ne_zero_ws hie)
        omega
      · split at h
        · next y e' hy =>
          split at h
          case isFalse => cases h
          next hje =>
          cases h
          have := USize.lt_iff_toNat_lt.1 hje
          omega
        · cases h
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a i).toNat by omega)).2 hJE
    rw [skipWs_eq_ws w h1 hJE, dite_eq_left hb, w.uget (by omega) hb hj]
    split at h
    · next c1 =>
      rw [ite_eq_left c1]
      split at h
      case isFalse => cases h
      next hie =>
      cases h
      have hg := later_pos_wn (later_literalEnd (a := a) _ _ (skipWs a i + 1)) (ne_zero_ws hie)
      rw [← Win.succ_sub, literalEnd_win w _ (by omega) (ne_zero_ws hie) hE,
        ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]
    · next c1 =>
      rw [ite_eq_right c1]
      split at h
      · next y e' hy =>
        split at h
        case isFalse => cases h
        next hje =>
        cases h
        rw [hf.win w h1 hy hE]
        dsimp only
        rw [ite_eq_left ((sub_lt_sub_wn (by omega) (by have := USize.lt_iff_toNat_lt.1 hje; omega)).2 hje)]
      · cases h


/-- `pairFromText` of readers that read in a window as in the text does so too. -/
theorem pairFromText_local {α β : Type} {f : TextReader α} {g : TextReader β} (hf : Local f) (hg : Local g) :
    Local (pairFromText f g) where
  bound := fun {o a i e x} h hs => by
    simp only [pairFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    split at h
    case isFalse => cases h
    next hk =>
    split at h
    · cases h
    split at h
    case h_2 => cases h
    next x1 e1 hx1 =>
    split at h
    case isFalse => cases h
    next hc =>
    split at h
    case isFalse => cases h
    split at h
    case h_2 => cases h
    next y1 e2 hy1 =>
    split at h
    case isFalse => cases h
    next hm =>
    split at h
    case isFalse => cases h
    cases h
    have := le_skipWs a i
    have := le_skipWs a (skipWs a i + 1)
    have := toNat_succ hj
    have b1 := hf.bound hx1 hs
    have := le_skipWs a e1
    have := toNat_succ hc
    have b2 := hg.bound hy1 hs
    have := le_skipWs a e2
    have := toNat_succ hm
    have := lt_size hm
    omega
  win := fun {o a b s i e x} w h1 h hE => by
    have hs := w.small
    simp only [pairFromText] at h
    split at h
    case isFalse => cases h
    next hj =>
    split at h
    case isFalse => cases h
    next hjb =>
    split at h
    case isFalse => cases h
    next hk =>
    split at h
    · cases h
    next hkb =>
    split at h
    case h_2 => cases h
    next x1 e1 hx1 =>
    split at h
    case isFalse => cases h
    next hc =>
    split at h
    case isFalse => cases h
    next hcb =>
    split at h
    case h_2 => cases h
    next y1 e2 hy1 =>
    split at h
    case isFalse => cases h
    next hm =>
    split at h
    case isFalse => cases h
    next hmb =>
    cases h
    have := le_skipWs a i
    have := le_skipWs a (skipWs a i + 1)
    have hj1 := toNat_succ hj
    have b1 := hf.bound hx1 hs
    have := le_skipWs a e1
    have hc1 := toNat_succ hc
    have b2 := hg.bound hy1 hs
    have := le_skipWs a e2
    have hm1 := toNat_succ hm
    obtain ⟨hjb', ej, uj⟩ := skipWs_byte_cl w h1 hj (by omega)
    obtain ⟨hkb', ek, uk⟩ := skipWs_byte_cl w (i := skipWs a i + 1) (by omega) hk (by omega)
    have hf' := hf.win w (by omega) hx1 (by omega)
    obtain ⟨hcb', ec, uc⟩ := skipWs_byte_cl w (i := e1) (by omega) hc (by omega)
    have hg' := hg.win w (i := skipWs a e1 + 1) (by omega) hy1 (by omega)
    obtain ⟨hmb', em, um⟩ := skipWs_byte_cl w (i := e2) (by omega) hm (by omega)
    simp only [pairFromText]
    rw [dite_eq_left hjb', uj, ite_eq_left hjb, ej, ← Win.succ_sub, dite_eq_left hkb', uk, ite_eq_right hkb, ek, hf']
    dsimp only
    rw [dite_eq_left hcb', uc, ite_eq_left hcb, ec, ← Win.succ_sub, hg']
    dsimp only
    rw [dite_eq_left hmb', um, ite_eq_left hmb]
    simp only [em, ← Win.succ_sub]

end

end JsonLib.Internal
