/-
# The cursor on a line inside a larger text

`Cursor.line r o a start stop` runs the reader `r` in place on the part of the text `a` from `start` to `stop`. Where it gives a
value, it gives what it gives on a copy of that part, `a.extract start stop`, read from 0 to its end (`line_extract`); so
`Doc.parseBytes` accepts the copy, and its root has the property of the reader (`line_inside`). The bytes from `stop` on are
read
only where they end a token or are white space, so that they can only make the reader give up, never change a value.

This holds for every reader that reads in a window as in the text (`Local`, a field of `FromText` in the library, which proves
it for its readers and for derived ones in `JsonLib.Internal.TextWindow`, `FieldsWindow` and `DerivedWindow`). Here it is proved
for the steps of the cursor (`openObj`, `key`, `closeObj`) and its composition (`obj_local`, `field_local`, `optField_local`,
`close_local`); `natAt`, `intAt`, `exact` and `skip` are in `JsonLibVerif.CursorWin`, and `natsAt` and `listAt` here. A caller
that tests `fits` once and then calls `lineUnchecked` has the same (`lineUnchecked_line`, `lineUnchecked_inside`).
-/
module

public import JsonLibVerif.CursorWin
public import JsonLibVerif.CursorKeyAt

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a b : ByteArray} {s : USize}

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


/-- `listAt` of a reader that reads in a window as in the text does so too. -/
theorem listAt_local {α : Type} {f : TextReader α} (hf : Local f) : Local (listAt f) :=
  map_local (arrayFromText_local hf) _

/-- `natsAt` reads in a window as in the text. -/
theorem natsAt_local : Local natsAt := map_local (arrayFromText_local natAt_local) _

/-! ## A line inside a larger text -/

/-- `skipWs` ends at its start or inside the text. -/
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

/-- `line_extract` and `line_inside` for `lineUnchecked`, which a caller that reads many lines of one text calls after it has
tested `fits` once: with the test passed, `lineUnchecked` is `line`. -/
theorem lineUnchecked_line {α : Type} {f : TextReader α} {o : ReadOptions} {a : ByteArray} {start stop : USize} {x : α}
    (hfits : fits o a = true) (h : lineUnchecked f o a start stop = some x) : line f o a start stop = some x := by
  simp only [line, hfits, ite_true]; exact h

/-- `line_inside` for `lineUnchecked`, once `fits` has been tested. -/
theorem lineUnchecked_inside {α : Type} {P : (d : Doc) → d.Node → α → Prop} {f : TextReader α} (hl : Local f)
    (hf : TextProp P f) {o : ReadOptions} {a : ByteArray} {start stop : USize} {x : α} (hfits : fits o a = true)
    (h : lineUnchecked f o a start stop = some x) :
    ∃ d : Doc, Doc.parseBytes (a.extract start.toNat stop.toNat) o = .ok d ∧ P d d.root x :=
  line_inside hl hf (lineUnchecked_line hfits h)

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
