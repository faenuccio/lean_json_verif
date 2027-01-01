/-
# Skipping a value in a window of a text

`skipAt` skips any value, and `skip` is it as a reader. Both read in a window of a text (`Win`) as in the text, where the value
ends inside the window (`skip_local`). The fuel of `skipAt` is `2 * a.size + 2`, so it is smaller in the window; but a value
that is skipped from `i` to `p` needs a fuel of only `p - i + 1` (`skipFrom_fuel`), and that is at most the size of the window
plus one. The literals `true`, `false` and `null` are compared byte by byte in the window as in the text (`literalEnd_win`),
and so `boolFromText` reads in the window as in the text too (`boolFromText_local`).
-/
module

public import JsonLibVerif.CursorWinString
public import JsonLibVerif.CursorWinNumber

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a b : ByteArray} {s : USize}

/-! ## Literals -/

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

theorem sub_ne_zero_wk {x s : USize} (hs : s.toNat ≤ x.toNat) (h : s.toNat < x.toNat) : x - s ≠ 0 := by
  intro e; have := congrArg USize.toNat e; rw [Win.sub_toNat hs] at this; simp at this; omega

theorem toUSize_toNat_wk {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := USize.toNat_ofNat_of_lt' h

/-- Where `skipScalar` skips a value, it ends after the white space before it, and not beyond the text. -/
theorem skipScalar_bound (hs : a.size < USize.size) {i : USize} (h0 : skipScalar a i ≠ 0) :
    (skipWs a i).toNat < (skipScalar a i).toNat ∧ (skipScalar a i).toNat ≤ a.size := by
  unfold skipScalar at h0 ⊢
  dsimp only at h0 ⊢
  generalize hJ : skipWs a i = J at h0 ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  have hsJ := toNat_succ hj
  by_cases c1 : a.uget J (lt_size hj) = 0x22
  · rw [ite_eq_left c1] at h0 ⊢
    by_cases hie : i < (stringEnd a (J + 1) false / 2).toUSize
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie]
    have hV0 : stringEnd a (J + 1) false ≠ 0 := by
      intro h; rw [h] at hie; simp [USize.lt_iff_toNat_lt] at hie
    have bd := stringEnd_bound a (J + 1) false hV0
    rw [toUSize_toNat_wk (by omega)]; omega
  rw [ite_eq_right c1] at h0 ⊢
  by_cases c2 : a.uget J (lt_size hj) = 0x2D ∨ isDigit (a.uget J (lt_size hj)) = true
  · rw [ite_eq_left c2] at h0 ⊢
    by_cases hie : i < numberEnd a J (a.uget J (lt_size hj))
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie]
    have hne := ne_zero_ws hie
    unfold numberEnd at hne ⊢
    by_cases hm : a.uget J (lt_size hj) = 0x2D
    · simp only [hm, ite_true] at hne ⊢
      have := later_pos_wn (later_integerEnd (a := a) _) hne; omega
    · simp only [hm, ite_false] at hne ⊢
      have := later_pos_wn (later_integerEnd (a := a) _) hne; omega
  rw [ite_eq_right c2] at h0 ⊢
  have lit : ∀ (x : UInt8) (r : List UInt8), (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0) ≠ 0 →
      J.toNat < (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ∧
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ≤ a.size := by
    intro x r h
    by_cases hie : i < literalEnd a (J + 1) (x :: r)
    case neg => rw [ite_eq_right hie] at h; exact absurd rfl h
    rw [ite_eq_left hie]
    have := later_pos_wn (later_literalEnd (a := a) x r (J + 1)) (ne_zero_ws hie)
    omega
  by_cases c3 : a.uget J (lt_size hj) = 0x6E
  · rw [ite_eq_left c3] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c3] at h0 ⊢
  by_cases c4 : a.uget J (lt_size hj) = 0x74
  · rw [ite_eq_left c4] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c4] at h0 ⊢
  by_cases c5 : a.uget J (lt_size hj) = 0x66
  · rw [ite_eq_left c5] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c5] at h0; exact absurd rfl h0

/-- `if i < e then e else 0` in the window, where `e` is shifted. -/
theorem ite_lt_win_wk {i e e' : USize} (h1 : s.toNat ≤ i.toNat) (hie : i < e) (he : e' = e - s) :
    (if i - s < e' then e' else 0) = (if i < e then e else 0) - s := by
  have := USize.lt_iff_toNat_lt.1 hie
  rw [he, ite_eq_left hie, ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]

/-- `skipScalar` in the window, where the value ends inside the window. -/
theorem skipScalar_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : skipScalar a i ≠ 0)
    (hE : (skipScalar a i).toNat ≤ s.toNat + b.size) : skipScalar b (i - s) = skipScalar a i - s := by
  have hsm := w.small
  have hle := w.le
  have bd := skipScalar_bound hsm h0
  have hJi := le_skipWs a i
  unfold skipScalar at h0 hE bd ⊢
  dsimp only at h0 hE bd ⊢
  generalize hJ : skipWs a i = J at h0 hE bd hJi ⊢
  have hJ' : skipWs a i = J := hJ
  rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE bd ⊢
  have hsJ := toNat_succ hj
  have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb, w.uget (by omega) hb hj]
  by_cases c1 : a.uget J (lt_size hj) = 0x22
  · rw [ite_eq_left c1] at h0 hE bd; rw [ite_eq_left c1, ite_eq_left c1]
    by_cases hie : i < (stringEnd a (J + 1) false / 2).toUSize
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie] at hE bd
    have hV0 : stringEnd a (J + 1) false ≠ 0 := by
      intro h; rw [h] at hie; simp [USize.lt_iff_toNat_lt] at hie
    have sb := stringEnd_bound a (J + 1) false hV0
    rw [toUSize_toNat_wk (by omega)] at hE
    refine ite_lt_win_wk h1 hie ?_
    rw [← Win.succ_sub, stringEnd_win w (by omega) hV0 (by omega)]
    exact usub_eq_ws (by rw [toUSize_toNat_wk (by omega)]; omega)
      (by rw [toUSize_toNat_wk (by omega), toUSize_toNat_wk (by omega)]; omega)
  rw [ite_eq_right c1] at h0 hE bd; rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : a.uget J (lt_size hj) = 0x2D ∨ isDigit (a.uget J (lt_size hj)) = true
  · rw [ite_eq_left c2] at h0 hE bd; rw [ite_eq_left c2, ite_eq_left c2]
    by_cases hie : i < numberEnd a J (a.uget J (lt_size hj))
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie] at hE bd
    refine ite_lt_win_wk h1 hie ?_
    have hne := ne_zero_ws hie
    unfold numberEnd at hne hE ⊢
    by_cases hm : a.uget J (lt_size hj) = 0x2D
    · simp only [hm, ite_true] at hne hE ⊢
      rw [← Win.succ_sub]; exact integerEnd_win w (by omega) hne hE
    · simp only [hm, ite_false] at hne hE ⊢
      exact integerEnd_win w (by omega) hne hE
  rw [ite_eq_right c2] at h0 hE bd; rw [ite_eq_right c2, ite_eq_right c2]
  have lit : ∀ (x : UInt8) (r : List UInt8), (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0) ≠ 0 →
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ≤ s.toNat + b.size →
      (if i - s < literalEnd b (J - s + 1) (x :: r) then literalEnd b (J - s + 1) (x :: r) else 0) =
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0) - s := by
    intro x r h h'
    by_cases hie : i < literalEnd a (J + 1) (x :: r)
    case neg => rw [ite_eq_right hie] at h; exact absurd rfl h
    rw [ite_eq_left hie] at h'
    refine ite_lt_win_wk h1 hie ?_
    rw [← Win.succ_sub]; exact literalEnd_win w _ (by omega) (ne_zero_ws hie) h'
  by_cases c3 : a.uget J (lt_size hj) = 0x6E
  · rw [ite_eq_left c3] at h0 hE; rw [ite_eq_left c3, ite_eq_left c3]; exact lit _ _ h0 hE
  rw [ite_eq_right c3] at h0 hE; rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : a.uget J (lt_size hj) = 0x74
  · rw [ite_eq_left c4] at h0 hE; rw [ite_eq_left c4, ite_eq_left c4]; exact lit _ _ h0 hE
  rw [ite_eq_right c4] at h0 hE; rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : a.uget J (lt_size hj) = 0x66
  · rw [ite_eq_left c5] at h0 hE; rw [ite_eq_left c5, ite_eq_left c5]; exact lit _ _ h0 hE
  rw [ite_eq_right c5] at h0; exact absurd rfl h0

/-! ## Any value -/

/-- One step of `skipFrom`, with the calls one step further given as `rec`: `skipFrom a (n + 1)` is this step with
`rec := skipFrom a n` (`skipFrom_succ_wk`). -/
def skipBody_wk (a : ByteArray) (rec : Nat → SkipMode → USize → USize) (depth : Nat) (m : SkipMode) (i : USize) : USize :=
  match m with
  | .value =>
    let j := skipWs a i
    if h : j < a.usize then
      let b := a.uget j (lt_size h)
      if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x5D then k + 1
          else if depth = 0 then 0 else rec (depth - 1) .elems k
        else 0
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x7D then k + 1
          else if depth = 0 then 0 else rec (depth - 1) .members k
        else 0
      else skipScalar a i
    else 0
  | .elems =>
    let c := rec depth .value i
    if c = 0 then 0
    else
      let j := skipWs a c
      if h : j < a.usize then
        let b := a.uget j (lt_size h)
        if b = 0x2C then rec depth .elems (j + 1)
        else if b = 0x5D then j + 1 else 0
      else 0
  | .members =>
    let c := memberFrom a i fun _ _ => true
    if c = 0 then 0
    else
      let c := rec depth .value c
      if c = 0 then 0
      else
        let j := skipWs a c
        if h : j < a.usize then
          let b := a.uget j (lt_size h)
          if b = 0x2C then rec depth .members (j + 1)
          else if b = 0x7D then j + 1 else 0
        else 0

theorem skipFrom_succ_wk (a : ByteArray) (n d : Nat) (m : SkipMode) (i : USize) :
    skipFrom a (n + 1) d m i = skipBody_wk a (skipFrom a n) d m i := by
  cases m <;> rw [skipFrom] <;> rfl

/-- A step of `skipFrom` in the window, where the calls one step further read in the window as in the text: those that the
step makes after `i`, or that end before the step ends. -/
theorem skipBody_win (w : Win a b s) {ra rb : Nat → SkipMode → USize → USize} {d : Nat} {m : SkipMode} {i : USize}
    (hbd : ∀ d' m' j, ra d' m' j ≠ 0 → j.toNat < (ra d' m' j).toNat ∧ (ra d' m' j).toNat ≤ a.size)
    (hrec : ∀ d' m' j, i.toNat ≤ j.toNat → ra d' m' j ≠ 0 → (ra d' m' j).toNat ≤ (skipBody_wk a ra d m i).toNat →
      (i.toNat < j.toNat ∨ (ra d' m' j).toNat < (skipBody_wk a ra d m i).toNat) → rb d' m' (j - s) = ra d' m' j - s)
    (h1 : s.toNat ≤ i.toNat) (h0 : skipBody_wk a ra d m i ≠ 0)
    (hE : (skipBody_wk a ra d m i).toNat ≤ s.toNat + b.size) :
    skipBody_wk b rb d m (i - s) = skipBody_wk a ra d m i - s := by
  have hsm := w.small
  have hle := w.le
  generalize hP : skipBody_wk a ra d m i = P at hrec h0 hE ⊢
  cases m with
  | value =>
    simp only [skipBody_wk] at hP ⊢
    have hJi := le_skipWs a i
    generalize hJ : skipWs a i = J at hP hJi
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hopen : ∀ (o c : UInt8) (m' : SkipMode), a.uget J (lt_size hj) = o →
        (let k := skipWs a (J + 1)
         if h' : k < a.usize then
           if a.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else ra (d - 1) m' k
         else 0) = P →
        (let k := skipWs b (J - s + 1)
         if h' : k < b.usize then
           if b.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else rb (d - 1) m' k
         else 0) = P - s := by
      intro o c m' _ hP
      dsimp only at hP ⊢
      have hKi := le_skipWs a (J + 1)
      generalize hK : skipWs a (J + 1) = K at hP hKi
      by_cases hk : K < a.usize
      case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
      rw [dite_eq_left hk] at hP
      have hsK := toNat_succ hk
      have hKP : K.toNat < P.toNat := by
        by_cases c2 : a.uget K (lt_size hk) = c
        · rw [ite_eq_left c2] at hP; rw [← hP]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; exact this.1
      rw [← Win.succ_sub, skipWs_eq_ws w (by omega) (by rw [hK]; omega), hK]
      have hb2 := (w.lt_iff (show s.toNat ≤ K.toNat by omega)).2 (show K.toNat < s.toNat + b.size by omega)
      rw [dite_eq_left hb2, w.uget (by omega) hb2 hk]
      by_cases c2 : a.uget K (lt_size hk) = c
      · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
      rw [ite_eq_right c2] at hP; rw [ite_eq_right c2]
      by_cases hd : d = 0
      · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
      rw [ite_eq_right hd] at hP; rw [ite_eq_right hd, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x5B
      · rw [ite_eq_left c1] at hP
        have hKi := le_skipWs a (J + 1)
        generalize hK : skipWs a (J + 1) = K at hP hKi
        by_cases hk : K < a.usize
        case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
        rw [dite_eq_left hk] at hP
        by_cases c2 : a.uget K (lt_size hk) = 0x5D
        · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c3 : a.uget J (lt_size hj) = 0x7B
      · rw [ite_eq_left c3] at hP
        have hKi := le_skipWs a (J + 1)
        generalize hK : skipWs a (J + 1) = K at hP hKi
        by_cases hk : K < a.usize
        case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
        rw [dite_eq_left hk] at hP
        by_cases c2 : a.uget K (lt_size hk) = 0x7D
        · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c3] at hP
      have := skipScalar_bound hsm (by rw [hP]; exact h0)
      rw [hP, hJ] at this; exact this.1
    rw [skipWs_eq_ws w h1 (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x5B
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1]; exact hopen _ _ _ c1 hP
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c3 : a.uget J (lt_size hj) = 0x7B
    · rw [ite_eq_left c3] at hP; rw [ite_eq_left c3]; exact hopen _ _ _ c3 hP
    rw [ite_eq_right c3] at hP; rw [ite_eq_right c3, ← hP]
    exact skipScalar_win w h1 (by rw [hP]; exact h0) (by rw [hP]; exact hE)
  | elems =>
    simp only [skipBody_wk] at hP ⊢
    by_cases hc : ra d .value i = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    have hrc := hrec d .value i (Nat.le_refl _) hc
    generalize hC : ra d .value i = C at hP hci hc hrc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x2C
      · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c2 : a.uget J (lt_size hj) = 0x5D
      · rw [ite_eq_left c2] at hP; rw [← hP]; omega
      rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
    have eC : rb d .value (i - s) = C - s := hrc (by omega) (.inr (by omega))
    rw [eC, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    rw [skipWs_eq_ws w (by omega) (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1, ← Win.succ_sub, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c2 : a.uget J (lt_size hj) = 0x5D
    · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
  | members =>
    simp only [skipBody_wk] at hP ⊢
    by_cases hm : memberFrom a i (fun _ _ => true) = 0
    · rw [ite_eq_left hm] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hm] at hP
    have hmi := memberFrom_bound a i _ hm
    generalize hM : memberFrom a i (fun _ _ => true) = M at hP hmi hm
    by_cases hc : ra d .value M = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    have hrc := hrec d .value M (by omega) hc
    generalize hC : ra d .value M = C at hP hci hc hrc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x2C
      · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c2 : a.uget J (lt_size hj) = 0x7D
      · rw [ite_eq_left c2] at hP; rw [← hP]; omega
      rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
    have eM : memberFrom b (i - s) (fun _ _ => true) = M - s := by
      rw [← hM]
      exact memberFrom_win w (fun _ _ _ _ _ _ => rfl) h1 (by rw [hM]; exact hm) (by rw [hM]; omega)
    rw [eM, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    have eC : rb d .value (M - s) = C - s := hrc (by omega) (.inr (by omega))
    rw [eC, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    rw [skipWs_eq_ws w (by omega) (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1, ← Win.succ_sub, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c2 : a.uget J (lt_size hj) = 0x7D
    · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0

/-- A step of `skipFrom`: where it skips something, it ends after `i` and not beyond the text, if the calls one step further do. -/
theorem skipBody_bound (hs : a.size < USize.size) {ra : Nat → SkipMode → USize → USize} {d : Nat} {m : SkipMode} {i : USize}
    (hbd : ∀ d' m' j, ra d' m' j ≠ 0 → j.toNat < (ra d' m' j).toNat ∧ (ra d' m' j).toNat ≤ a.size)
    (h0 : skipBody_wk a ra d m i ≠ 0) :
    i.toNat < (skipBody_wk a ra d m i).toNat ∧ (skipBody_wk a ra d m i).toNat ≤ a.size := by
  generalize hP : skipBody_wk a ra d m i = P at h0 ⊢
  cases m with
  | value =>
    simp only [skipBody_wk] at hP
    have hJi := le_skipWs a i
    generalize hJ : skipWs a i = J at hP hJi
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hopen : ∀ (c : UInt8) (m' : SkipMode),
        (let k := skipWs a (J + 1)
         if h' : k < a.usize then
           if a.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else ra (d - 1) m' k
         else 0) = P → i.toNat < P.toNat ∧ P.toNat ≤ a.size := by
      intro c m' hP
      dsimp only at hP
      have hKi := le_skipWs a (J + 1)
      generalize hK : skipWs a (J + 1) = K at hP hKi
      by_cases hk : K < a.usize
      case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
      rw [dite_eq_left hk] at hP
      by_cases c2 : a.uget K (lt_size hk) = c
      · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; have := lt_size hk; omega
      rw [ite_eq_right c2] at hP
      by_cases hd : d = 0
      · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
      rw [ite_eq_right hd] at hP
      have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    by_cases c1 : a.uget J (lt_size hj) = 0x5B
    · rw [ite_eq_left c1] at hP; exact hopen _ _ hP
    rw [ite_eq_right c1] at hP
    by_cases c3 : a.uget J (lt_size hj) = 0x7B
    · rw [ite_eq_left c3] at hP; exact hopen _ _ hP
    rw [ite_eq_right c3] at hP
    have := skipScalar_bound hs (by rw [hP]; exact h0)
    rw [hP] at this; have := le_skipWs a i; omega
  | elems =>
    simp only [skipBody_wk] at hP
    by_cases hc : ra d .value i = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    generalize hC : ra d .value i = C at hP hci hc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have := lt_size hj
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    rw [ite_eq_right c1] at hP
    by_cases c2 : a.uget J (lt_size hj) = 0x5D
    · rw [ite_eq_left c2] at hP; rw [← hP]; omega
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
  | members =>
    simp only [skipBody_wk] at hP
    by_cases hm : memberFrom a i (fun _ _ => true) = 0
    · rw [ite_eq_left hm] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hm] at hP
    have hmi := memberFrom_bound a i _ hm
    generalize hM : memberFrom a i (fun _ _ => true) = M at hP hmi hm
    by_cases hc : ra d .value M = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    generalize hC : ra d .value M = C at hP hci hc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have := lt_size hj
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    rw [ite_eq_right c1] at hP
    by_cases c2 : a.uget J (lt_size hj) = 0x7D
    · rw [ite_eq_left c2] at hP; rw [← hP]; omega
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0

/-- Where `skipFrom` skips something, it ends after `i` and not beyond the text. -/
theorem skipFrom_bound (hs : a.size < USize.size) : ∀ (n d : Nat) (m : SkipMode) (i : USize), skipFrom a n d m i ≠ 0 →
    i.toNat < (skipFrom a n d m i).toNat ∧ (skipFrom a n d m i).toNat ≤ a.size
  | 0, d, m, i, h0 => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, h0 => by
    rw [skipFrom_succ_wk] at h0 ⊢
    exact skipBody_bound hs (fun d' m' j h => skipFrom_bound hs n d' m' j h) h0

/-- `skipFrom` in the window, with the same fuel, where what it skips ends inside the window. -/
theorem skipFrom_win (w : Win a b s) : ∀ (n d : Nat) (m : SkipMode) (i : USize), s.toNat ≤ i.toNat →
    skipFrom a n d m i ≠ 0 → (skipFrom a n d m i).toNat ≤ s.toNat + b.size →
    skipFrom b n d m (i - s) = skipFrom a n d m i - s
  | 0, d, m, i, _, h0, _ => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, h1, h0, hE => by
    rw [skipFrom_succ_wk] at h0 hE ⊢
    rw [skipFrom_succ_wk]
    exact skipBody_win w (fun d' m' j h => skipFrom_bound w.small n d' m' j h)
      (fun d' m' j hij hj hle _ => skipFrom_win w n d' m' j (by omega) hj (by omega)) h1 h0 hE

/-- The window of a text that is the whole text. -/
theorem win_self_wk (hs : a.size < USize.size) : Win a a 0 where
  small := hs
  le := by simp
  get := fun k h => by simp

/-- `skipFrom` needs no more fuel than the number of bytes it skips, plus one: with any fuel from there on, it gives the same. -/
theorem skipFrom_fuel (hs : a.size < USize.size) : ∀ (n d : Nat) (m : SkipMode) (i : USize) (n' : Nat),
    skipFrom a n d m i ≠ 0 → (skipFrom a n d m i).toNat - i.toNat + 1 ≤ n' → skipFrom a n' d m i = skipFrom a n d m i
  | 0, d, m, i, _, h0, _ => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, n', h0, hn => by
    have bd := skipFrom_bound hs (n + 1) d m i h0
    cases n' with
    | zero => omega
    | succ n' =>
      rw [skipFrom_succ_wk] at h0 hn bd ⊢
      rw [skipFrom_succ_wk]
      have e := skipBody_win (win_self_wk hs) (ra := skipFrom a n) (rb := skipFrom a n')
        (fun d' m' j h => skipFrom_bound hs n d' m' j h)
        (fun d' m' j hij hj hle hor => by
          rw [USize.sub_zero, USize.sub_zero]
          exact skipFrom_fuel hs n d' m' j n' hj (by omega)) (by simp) h0 (by simp; omega)
      simpa using e

/-! ## The readers -/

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

end JsonLib.Internal.Cursor
