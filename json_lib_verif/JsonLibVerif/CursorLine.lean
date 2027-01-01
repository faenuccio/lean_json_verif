/-
# The cursor on a line inside a larger text

`Cursor.line r o a start stop` runs the reader `r` in place on the part of the text `a` from `start` to `stop`. Where it gives a
value, it gives what it gives on a copy of that part, `a.extract start stop`, read from 0 to its end (`line_extract`); so
`Doc.parseBytes` accepts the copy, and its root has the property of the reader (`line_inside`). The bytes from `stop` on are read
only where they end a token or are white space, so that they can only make the reader give up, never change a value.

This holds for every reader that reads in a window as in the text (`Local`, from `JsonLibVerif.CursorWin`): here for the steps
of the cursor (`openObj`, `key`, `closeObj`) and its composition (`obj_local`, `field_local`, `optField_local`, `close_local`),
and for the values `natAt`, `intAt`, `natsAt`, `listAt` of such a reader, `exact`, the readers of strings, Booleans and numbers
of `FromText`, and `arrayFromText` of such a reader.
-/
module

public import JsonLibVerif.CursorWinString
public import JsonLibVerif.CursorWinNumber
public import JsonLibVerif.CursorWinSkip
public import JsonLibVerif.CursorKeyAt
public import JsonLibVerif.CursorUnwin

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a b : ByteArray} {s : USize}

theorem sub_ne_zero_cl {x s : USize} (hs : s.toNat ≤ x.toNat) (h : s.toNat < x.toNat) : x - s ≠ 0 := by
  intro e; have := congrArg USize.toNat e; rw [Win.sub_toNat hs] at this; simp at this; omega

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

/-! ## Structure -/

/-- `openObj` in the window. -/
theorem openObj_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : openObj a i ≠ 0)
    (hE : (openObj a i).toNat ≤ s.toNat + b.size) : openObj b (i - s) = openObj a i - s := by
  unfold openObj at h0 hE ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7B
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at hE ⊢
  rw [toNat_succ hj] at hE
  obtain ⟨hb, e, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
  rw [dite_eq_left hb, hu, ite_eq_left hc, e, Win.succ_sub]

theorem openObj_bound {i : USize} (h0 : openObj a i ≠ 0) : i.toNat < (openObj a i).toNat ∧ (openObj a i).toNat ≤ a.size := by
  unfold openObj at h0 ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7B
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc, toNat_succ hj]
  have := le_skipWs a i; have := lt_size hj; omega

/-- `closeAt` in the window. -/
theorem closeAt_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : closeAt a i ≠ 0)
    (hE : (closeAt a i).toNat ≤ s.toNat + b.size) : closeAt b (i - s) = closeAt a i - s := by
  unfold closeAt at h0 hE ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7D
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at hE ⊢
  rw [toNat_succ hj] at hE
  obtain ⟨hb, e, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
  rw [dite_eq_left hb, hu, ite_eq_left hc, e, Win.succ_sub]

theorem closeAt_bound {i : USize} (h0 : closeAt a i ≠ 0) : i.toNat < (closeAt a i).toNat ∧ (closeAt a i).toNat ≤ a.size := by
  unfold closeAt at h0 ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7D
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc, toNat_succ hj]
  have := le_skipWs a i; have := lt_size hj; omega

/-! ## Names compared byte for byte -/

/-- `rawNameFrom` is `rawStringFrom`, then a colon. -/
theorem rawNameFrom_split (q : USize) (str : String) :
    rawNameFrom a q str =
      if rawStringFrom a q str = 0 then 0
      else
        let c := skipWs a (rawStringFrom a q str)
        if hc : c < a.usize then (if a.uget c (lt_size hc) = 0x3A then c + 1 else 0) else 0 := by
  unfold rawNameFrom rawStringFrom
  dsimp only
  by_cases h : str.utf8ByteSize < a.size ∧ q < q + 1 + str.utf8ByteSize.toUSize ∧ q + 1 + str.utf8ByteSize.toUSize < a.usize
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hc : a.uget (q + 1 + str.utf8ByteSize.toUSize) (lt_size h.2.2) = 0x22 ∧ equalFrom a (q + 1) str 0 = true
    · have hne : q + 1 + str.utf8ByteSize.toUSize + 1 ≠ 0 := by
        intro e; have := toNat_succ h.2.2; rw [e] at this; simp at this
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hne]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_left rfl]

theorem rawNameFrom_bound {q : USize} {str : String} (hs : a.size < USize.size) (h0 : rawNameFrom a q str ≠ 0) :
    q.toNat < (rawNameFrom a q str).toNat ∧ (rawNameFrom a q str).toNat ≤ a.size := by
  rw [rawNameFrom_split] at h0 ⊢
  by_cases hr : rawStringFrom a q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hc : skipWs a (rawStringFrom a q str) < a.usize
  case neg => rw [dite_eq_right hc] at h0; exact absurd rfl h0
  rw [dite_eq_left hc] at h0 ⊢
  by_cases hk : a.uget (skipWs a (rawStringFrom a q str)) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hk] at h0; exact absurd rfl h0
  rw [ite_eq_left hk, toNat_succ hc]
  have := rawStringFrom_bound_ws hs hr
  have := le_skipWs a (rawStringFrom a q str); have := lt_size hc; omega

/-- `rawNameFrom` in the window. -/
theorem rawNameFrom_win (w : Win a b s) {q : USize} {str : String} (h1 : s.toNat ≤ q.toNat) (h0 : rawNameFrom a q str ≠ 0)
    (hE : (rawNameFrom a q str).toNat ≤ s.toNat + b.size) : rawNameFrom b (q - s) str = rawNameFrom a q str - s := by
  rw [rawNameFrom_split] at h0 hE ⊢
  rw [rawNameFrom_split]
  by_cases hr : rawStringFrom a q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 hE ⊢
  dsimp only at h0 hE ⊢
  by_cases hc : skipWs a (rawStringFrom a q str) < a.usize
  case neg => rw [dite_eq_right hc] at h0; exact absurd rfl h0
  rw [dite_eq_left hc] at h0 hE ⊢
  by_cases hk : a.uget (skipWs a (rawStringFrom a q str)) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hk] at h0; exact absurd rfl h0
  rw [ite_eq_left hk] at hE ⊢
  rw [toNat_succ hc] at hE
  have hq := rawStringFrom_bound_ws w.small hr
  have hsk := le_skipWs a (rawStringFrom a q str)
  have er := rawStringFrom_win w h1 hr (by omega)
  have hr' : rawStringFrom b (q - s) str ≠ 0 := by rw [er]; exact sub_ne_zero_cl (by omega) (by omega)
  rw [ite_eq_right hr', er]
  obtain ⟨hb, e, hu⟩ := skipWs_byte_cl w (i := rawStringFrom a q str) (by omega) hc (by omega)
  rw [dite_eq_left hb, hu, ite_eq_left hk, e, Win.succ_sub]

/-! ## Keys -/

theorem key_bound {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size) (h0 : key a cur first str ≠ 0) :
    cur.toNat < (key a cur first str).toNat ∧ (key a cur first str).toNat ≤ a.size := by
  have e := key_eq hs h0
  rw [e] at h0 ⊢
  exact nameAt_bound a cur first str h0

/-- `key` in the window. -/
theorem key_win (w : Win a b s) {cur : USize} {first : Bool} {str : String} (h1 : s.toNat ≤ cur.toNat)
    (h0 : key a cur first str ≠ 0) (hE : (key a cur first str).toNat ≤ s.toNat + b.size) :
    key b (cur - s) first str = key a cur first str - s := by
  by_cases hp : plainName str = true
  case neg =>
    simp only [key, plainNameAt, hp, Bool.false_eq_true, ite_false] at h0 hE ⊢
    exact nameAt_win w h1 h0 hE
  have bd := key_bound w.small h0
  simp only [key, plainNameAt, hp, ite_true] at h0 hE bd ⊢
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE bd ⊢
  have hsj := le_skipWs a cur
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 hE bd ⊢
  generalize hQ : (if first = true then skipWs a cur else skipWs a (skipWs a cur + 1)) = Q at h0 hE bd
  by_cases hq : Q < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 hE bd ⊢
  by_cases hb : a.uget Q (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  rw [ite_eq_left hb] at h0 hE bd ⊢
  have hrb := rawNameFrom_bound w.small h0
  have hjQ : (skipWs a cur).toNat ≤ Q.toNat := by
    subst hQ; split
    · exact Nat.le_refl _
    · have := le_skipWs a (skipWs a cur + 1); have := toNat_succ hj; omega
  obtain ⟨hjb, ej, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
  rw [dite_eq_left hjb, hu, ite_eq_left hf]
  have eQ : (if first = true then skipWs b (cur - s) else skipWs b (skipWs b (cur - s) + 1)) = Q - s := by
    subst hQ
    cases first
    · simp only [Bool.false_eq_true, ite_false] at hq hrb hE hjQ ⊢
      rw [ej, ← Win.succ_sub]
      have := toNat_succ hj
      exact skipWs_eq_ws w (by omega) (by omega)
    · simp only [ite_true]; exact ej
  have hQs : s.toNat ≤ Q.toNat := by omega
  have hqb : Q - s < b.usize := (w.lt_iff hQs).2 (by omega)
  simp only [eQ]
  rw [dite_eq_left hqb, w.uget hQs hqb hq, ite_eq_left hb]
  exact rawNameFrom_win w hQs h0 hE

/-! ## Composition -/

/-- `close` reads in a window as in the text. -/
theorem close_local {β : Type} (x : β) : LocalK (fun a cur => close a cur x) where
  bound := fun {a cur e y} h _ => by
    simp only [close] at h
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have := closeAt_bound (a := a) (i := cur) h0
    simp only [closeObj]; omega
  win := fun {a b s cur e y} w h1 h hE => by
    simp only [close] at h ⊢
    split at h
    case isTrue => cases h
    next h0 =>
    cases h
    have bd := closeAt_bound (a := a) (i := cur) h0
    have e : closeObj b (cur - s) = closeObj a cur - s := closeAt_win w h1 h0 hE
    rw [e, ite_eq_right (sub_ne_zero_cl (by simp only [closeObj]; omega) (by simp only [closeObj]; omega))]

/-- `field` reads in a window as in the text, where its reader and the rest do. -/
theorem field_local {α β : Type} {r : TextReader α} (hr : Local r) {o : ReadOptions} {first : Bool} {str : String}
    {K : ByteArray → α → USize → TextResult β} (hk : ∀ x, LocalK (fun a => K a x)) :
    LocalK (fun a cur => field r o a cur first str (K a)) where
  bound := fun {a cur e y} h hs => by
    simp only [field] at h
    split at h
    case isTrue => cases h
    next hp =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    have b1 := key_bound hs hp
    have b2 := hr.bound hx hs
    have b3 := (hk x).bound h hs
    omega
  win := fun {a b s cur e y} w h1 h hE => by
    simp only [field] at h ⊢
    split at h
    case isTrue => cases h
    next hp =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    have b1 := key_bound w.small hp
    have b2 := hr.bound hx w.small
    have b3 := (hk x).bound h w.small
    rw [key_win w h1 hp (by omega), ite_eq_right (sub_ne_zero_cl (by omega) (by omega)),
      hr.win w (by omega) hx (by omega)]
    exact (hk x).win w (by omega) h hE

/-- An object reader reads in a window as in the text, where the rest of it does. -/
theorem obj_local {β : Type} {K : ReadOptions → ByteArray → USize → TextResult β} (hk : ∀ o, LocalK (K o)) :
    Local (fun o a i => obj a i (K o a)) where
  bound := fun {o a i e y} h hs => by
    simp only [obj] at h
    split at h
    case isTrue => cases h
    next hp =>
    have b1 := openObj_bound (a := a) (i := i) hp
    have b2 := (hk o).bound h hs
    omega
  win := fun {o a b s i e y} w h1 h hE => by
    simp only [obj] at h ⊢
    split at h
    case isTrue => cases h
    next hp =>
    have b1 := openObj_bound (a := a) (i := i) hp
    have b2 := (hk o).bound h w.small
    rw [openObj_win w h1 hp (by omega), ite_eq_right (sub_ne_zero_cl (by omega) (by omega))]
    exact (hk o).win w (by omega) h hE

/-- Where `key` finds no member named `str` in the text, it finds none in the window either, from a position inside it. -/
theorem key_zero_win (w : Win a b s) {cur : USize} {first : Bool} {str : String} (h1 : s.toNat ≤ cur.toNat)
    (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : key a cur first str = 0) : key b (cur - s) first str = 0 := by
  by_cases hb0 : key b (cur - s) first str = 0
  · exact hb0
  exfalso
  have hb := hb0
  have hbs : b.size < USize.size := by have := w.le; have := w.small; omega
  have bd := key_bound (a := b) hbs hb
  have e := key_unwin w h1 h2 hb
  rw [h0] at e
  have := congrArg USize.toNat e
  rw [USize.toNat_add, USize.toNat_zero] at this
  have hp : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [Nat.mod_eq_of_lt (by have := w.le; have := w.small; omega)] at this
  omega

/-- `optField` reads in a window as in the text, where its reader and the rest do. -/
theorem optField_local {α β : Type} {r : TextReader α} (hr : Local r) {o : ReadOptions} {first : Bool} {str : String}
    {K : ByteArray → Option α → USize → Bool → TextResult β} (hnone : LocalK (fun a c => K a none c first))
    (hsome : ∀ x, LocalK (fun a c => K a (some x) c false)) :
    LocalK (fun a cur => optField r o a cur first str (K a)) where
  bound := fun {a cur e y} h hs => by
    simp only [optField] at h
    split at h
    case isTrue => exact hnone.bound h hs
    next hp =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    have b1 := key_bound hs hp
    have b2 := hr.bound hx hs
    have b3 := (hsome x).bound h hs
    omega
  win := fun {a b s cur e y} w h1 h hE => by
    simp only [optField] at h ⊢
    split at h
    case isTrue =>
      next hp =>
      have b0 := hnone.bound h w.small
      rw [ite_eq_left (key_zero_win w h1 (by omega) hp)]
      exact hnone.win w h1 h hE
    next hp =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    have b1 := key_bound w.small hp
    have b2 := hr.bound hx w.small
    have b3 := (hsome x).bound h w.small
    rw [key_win w h1 hp (by omega), ite_eq_right (sub_ne_zero_cl (by omega) (by omega)),
      hr.win w (by omega) hx (by omega)]
    exact (hsome x).win w (by omega) h hE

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

/-- `listAt` of a reader that reads in a window as in the text does so too. -/
theorem listAt_local {α : Type} {f : TextReader α} (hf : Local f) : Local (listAt f) :=
  map_local (arrayFromText_local hf) _

/-- `natsAt` reads in a window as in the text. -/
theorem natsAt_local : Local natsAt := map_local (arrayFromText_local natAt_local) _

/-! ## A line inside a larger text -/

theorem skipWs_le_cl (a : ByteArray) (i : USize) : (skipWs a i).toNat ≤ max i.toNat a.size := by
  fun_induction skipWs a i with
  | case1 i h _ ih => have := toNat_succ h; have := lt_size h; omega
  | _ => omega

/-- Where `line` reads a value on the part of a text from `start` to `stop`, that part lies in the text, and `line` reads the
same value on a copy of it, from 0 to its end. -/
theorem line_extract {α : Type} {f : TextReader α} (hf : Local f) {o : ReadOptions} {a : ByteArray} {start stop : USize}
    {x : α} (h : line f o a start stop = some x) :
    start.toNat ≤ stop.toNat ∧ stop.toNat ≤ a.size ∧
      line f o (a.extract start.toNat stop.toNat) 0 (a.extract start.toNat stop.toNat).usize = some x := by
  simp only [line, lineUnchecked] at h
  split at h
  case isFalse => cases h
  next hfits =>
  split at h
  case h_2 => cases h
  next x' e hx =>
  split at h
  case isFalse => cases h
  next hends =>
  cases h
  have hfit := fits_iff.1 hfits
  have hs : a.size < USize.size := hfit.2.2.2.2.2.2.2
  simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at hends
  obtain ⟨he, hst⟩ := hends
  rw [USize.le_iff_toNat_le] at he hst
  have bd := hf.bound hx hs
  have hsk := skipWs_le_cl a e
  have h1 : start.toNat ≤ stop.toNat := by omega
  have h2 : stop.toNat ≤ a.size := by omega
  refine ⟨h1, h2, ?_⟩
  have w := Win.extract hs h1 h2
  have hbs : (a.extract start.toNat stop.toNat).size = stop.toNat - start.toNat := by
    simp only [ByteArray.size_extract]; omega
  have hx' := hf.win w (Nat.le_refl _) hx (by omega)
  rw [USize.sub_self] at hx'
  have hfb : fits o (a.extract start.toNat stop.toNat) = true := by
    refine fits_iff.2 ⟨hfit.1, hfit.2.1, hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2.1, hfit.2.2.2.2.2.1, hfit.2.2.2.2.2.2.1, ?_⟩
    omega
  have hw := skipWs_win w e bd.1 (by omega)
  simp only [line, lineUnchecked, hfb, ite_true, hx', ends, Bool.and_eq_true, decide_eq_true_eq,
    USize.le_iff_toNat_le, Win.sub_toNat bd.1, w.usize_toNat, hbs, hw]
  exact ite_eq_left (by omega)

/-- `line` on a line inside a larger text: where a reader that reads in a window as in the text (`Local`) and has the property
`P` (`TextProp`) reads a value on the part of the text from `start` to `stop`, `Doc.parseBytes` accepts a copy of that part, and
the root of the document has the property of the reader with the value read. -/
theorem line_inside {α : Type} {P : (d : Doc) → d.Node → α → Prop} {f : TextReader α} (hl : Local f) (hf : TextProp P f)
    {o : ReadOptions} {a : ByteArray} {start stop : USize} {x : α} (h : line f o a start stop = some x) :
    ∃ d : Doc, Doc.parseBytes (a.extract start.toNat stop.toNat) o = .ok d ∧ P d d.root x :=
  line_whole hf (line_extract hl h).2.2

/-! ## The example of `JsonLibVerif.Cursor` -/

/-- The reader of the example, a record of five members, reads in a window as in the text. -/
theorem demo_local : Local demo :=
  obj_local (K := demoBody) fun o => by
    refine field_local natAt_local fun a => ?_
    refine field_local stringFromText_local fun b => ?_
    refine field_local natsAt_local fun c => ?_
    refine optField_local boolFromText_local ?_ fun dd => ?_
    · refine field_local intAt_local fun e => ?_
      exact close_local _
    · refine field_local intAt_local fun e => ?_
      exact close_local _

/-- Where the reader of the example reads a line inside a larger text, `Doc.parseBytes` accepts a copy of the line, and its root
is as `demo_law` says. -/
theorem demo_inside {o : ReadOptions} {a : ByteArray} {start stop : USize} {y : Demo} (h : line demo o a start stop = some y) :
    ∃ d : Doc, Doc.parseBytes (a.extract start.toNat stop.toNat) o = .ok d ∧ d.root.code = kObject ∧
    FieldD (fun _ n x => n.nat? = .ok x) "a" (fun a =>
    FieldD (fun _ n x => n.str? = .ok x) "b" (fun b =>
    FieldD (fun _ n x => FromJson.read (α := List Nat) n = .ok x) "c" (fun c =>
    OptFieldD (fun _ n x => n.bool? = .ok x) "d" (fun dd =>
    FieldD (fun _ n x => n.int? = .ok x) "e" (fun e =>
    CloseD (Demo.mk a b c dd e))))))
      d (d.root.slot + 1) (d.root.slot + 1 + d.root.entriesInside) y := by
  obtain ⟨d, h1, h2⟩ := line_inside demo_local demo_law h
  exact ⟨d, h1, h2⟩

end

end JsonLib.Internal.Cursor
