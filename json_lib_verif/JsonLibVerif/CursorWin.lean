/-
# Reading in a window of a text

`Win a b s`: `b` is the part of the text `a` from `s` on, as `a.extract s stop` is. A step of the cursor that reads from a
position in the window, and ends inside it, reads in `b` as in `a`, with its positions shifted by `s` (`Local` for readers,
`LocalK` for the rest of an object reader). This is what `Cursor.line` needs to read a line inside a larger text as it would
read a copy of the line (`JsonLibVerif.CursorLine`).
-/
module

public import JsonLibVerif.Cursor

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

/-! ## A window of a text -/

/-- `b` is the part of `a` from `s` on, of the size of `b`: the bytes of `b` are those of `a` from `s`. -/
structure Win (a b : ByteArray) (s : USize) : Prop where
  small : a.size < USize.size
  le : s.toNat + b.size ≤ a.size
  get : ∀ k (h : k < b.size), b[k] = a[s.toNat + k]'(by omega)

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
  rw [uget_eq hb, uget_eq ha]
  have e2 : s.toNat + (j.toNat - s.toNat) = j.toNat := by omega
  simp only [sub_toNat h, e, e2]

theorem succ_sub (j : USize) : j + 1 - s = j - s + 1 := by
  rw [USize.sub_eq_add_neg, USize.sub_eq_add_neg, USize.add_assoc, USize.add_comm 1, ← USize.add_assoc]

theorem a_lt (w : Win a b s) {j : USize} (h : j.toNat < s.toNat + b.size) : j < a.usize := by
  rw [USize.lt_iff_toNat_lt, w.ausize_toNat]; have := w.le; omega

/-- The window of `a` from `s` to `stop`. -/
theorem extract {stop : Nat} (hs : a.size < USize.size) (h1 : s.toNat ≤ stop) (h2 : stop ≤ a.size) : Win a (a.extract s.toNat stop) s where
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

/-! ## Readers that read in a window as in the text -/

/-- A reader that reads in a window as in the text where it ends inside the window: its end is not before where it starts, nor
beyond the text, and in the window `b` of `a` from `s` it reads the same value, with the positions shifted by `s`. -/
structure Local {α : Type} (f : TextReader α) : Prop where
  bound : ∀ {o : ReadOptions} {a : ByteArray} {i e : USize} {x : α}, f o a i = .ok x e → a.size < USize.size →
    i.toNat ≤ e.toNat ∧ e.toNat ≤ a.size
  win : ∀ {o : ReadOptions} {a b : ByteArray} {s i e : USize} {x : α}, Win a b s → s.toNat ≤ i.toNat → f o a i = .ok x e →
    e.toNat ≤ s.toNat + b.size → f o b (i - s) = .ok x (e - s)

/-- `Local` for the rest of an object reader, a function of the text and a position. -/
structure LocalK {β : Type} (k : ByteArray → USize → TextResult β) : Prop where
  bound : ∀ {a : ByteArray} {cur e : USize} {y : β}, k a cur = .ok y e → a.size < USize.size →
    cur.toNat ≤ e.toNat ∧ e.toNat ≤ a.size
  win : ∀ {a b : ByteArray} {s cur e : USize} {y : β}, Win a b s → s.toNat ≤ cur.toNat → k a cur = .ok y e →
    e.toNat ≤ s.toNat + b.size → k b (cur - s) = .ok y (e - s)

end JsonLib.Internal.Cursor
