/-
# The cursor in a window of a text

`Win a b s`: `b` is the part of the text `a` from `s` on, as `a.extract s stop` is. A reader that reads in a window as in the
text where it ends inside it is `Local` (`JsonLib.Internal.Local`, part of each `FromText` of the library); its steps and the
readers of the instances of `FromJson` are proved `Local` in the library (`JsonLib.Internal.TextWindow`,
`JsonLib.Internal.FieldsWindow`). Here the steps of the cursor that are not in the library are: `exact` and the comparison
`stringIs` of a given string (`exact_local`), `plainEnd?` and the readers `natAt` and `intAt` (`natAt_local`, `intAt_local`),
and `skip` (`skip_local`: the fuel of `skipAt` is `2 * a.size + 2`, smaller in the window, but a value that is skipped from `i`
to `p` needs a fuel of only `p - i + 1`, `skipFrom_fuel`). `LocalK` is `Local` for the rest of an object reader. This is what
`Cursor.line` needs to read a line inside a larger text as it would read a copy of the line (`JsonLibVerif.CursorLine`).
-/
module

public import JsonLibVerif.Cursor

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName


/-- `Local` for the rest of an object reader, a function of the text and a position. -/
structure LocalK {β : Type} (k : ByteArray → USize → TextResult β) : Prop where
  bound : ∀ {a : ByteArray} {cur e : USize} {y : β}, k a cur = .ok y e → a.size < USize.size →
    cur.toNat ≤ e.toNat ∧ e.toNat ≤ a.size
  win : ∀ {a b : ByteArray} {s cur e : USize} {y : β}, Win a b s → s.toNat ≤ cur.toNat → k a cur = .ok y e →
    e.toNat ≤ s.toNat + b.size → k b (cur - s) = .ok y (e - s)


/-! ## A given string -/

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


/-! ## Numbers -/

section
variable {a b : ByteArray} {s : USize}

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

/-! ## Any value -/

section
variable {a b : ByteArray} {s : USize}

/-- `skipAt` in the window, where the value ends inside the window: the fuel in the window, smaller than in the text, is
enough. -/
theorem skipAt_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : skipAt a i ≠ 0)
    (hE : (skipAt a i).toNat ≤ s.toNat + b.size) : skipAt b (i - s) = skipAt a i - s := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  unfold skipAt at h0 hE ⊢
  have bd := skipFrom_bound hsm _ _ _ _ h0
  generalize hp : skipFrom a (2 * a.size + 2) 1023 .value i = p at h0 hE bd
  have ef := skipFrom_fuel hsm _ _ _ _ (p.toNat - i.toNat + 1) (by rw [hp]; exact h0) (by rw [hp]; omega)
  rw [hp] at ef
  have ew := skipFrom_win w _ _ _ _ h1 (by rw [ef]; exact h0) (by rw [ef]; exact hE)
  rw [ef] at ew
  have hps : (p - s).toNat = p.toNat - s.toNat := Win.sub_toNat (by omega)
  have his : (i - s).toNat = i.toNat - s.toNat := Win.sub_toNat h1
  have e2 := skipFrom_fuel hbs _ _ _ _ (2 * b.size + 2) (by rw [ew]; exact sub_ne_zero_wk (by omega) (by omega))
    (by rw [ew, hps, his]; omega)
  rw [e2, ew]

/-- `skip` reads in a window as in the text. -/
theorem skip_local : Local skip where
  bound := fun {o a i e x} h hs => by
    simp only [skip] at h
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have := skipFrom_bound hs _ _ _ _ h0
    simp only [skipAt] at this ⊢; omega
  win := fun {o a b s i e x} w h1 h hE => by
    simp only [skip] at h ⊢
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have bd := skipFrom_bound w.small _ _ _ _ h0
    rw [skipAt_win w h1 h0 hE, ite_eq_right (sub_ne_zero_wk (by simp only [skipAt] at bd ⊢; omega)
      (by simp only [skipAt] at bd ⊢; omega))]


end

end JsonLib.Internal.Cursor
