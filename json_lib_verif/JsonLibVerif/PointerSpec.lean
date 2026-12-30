/-
# JSON Pointer against the specification of RFC 6901

`JsonSpec.Spec.Rfc6901` states the grammar of RFC 6901 and the evaluation of a pointer on what a JSON text says. This file
relates the library to it:

* `Pointer.parse?_eq_some_iff`, `Pointer.parse?_eq_none_iff`: `Pointer.parse?` accepts exactly the texts of the grammar, and
  gives their tokens, decoded; `Pointer.jsonPointer_toString`: `toString` writes the text that the grammar gives to the tokens;
* `Json.evaluates_atPointer?`: `Json.atPointer?` evaluates a pointer as §4 says, in the value of the tree, for every choice for
  names that are not unique (a tree has none);
* `Doc.Node.evaluates_atPointer?`: `Doc.Node.atPointer?` evaluates a pointer as §4 says, in what the node says, with the choice
  that the options make (`ReadOptions.nonUniqueNames`), if lone surrogates are not replaced.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Pointer
public import JsonLibVerif.Strings
public import JsonLibVerif.Tree
public import JsonSpec.Proofs.Rfc6901

public section

namespace JsonLib

open JsonSpec Internal

/-- **The choice for names that are not unique** (`Rfc6901.NonUniqueNames`) that a document makes, by its option for repeated
names. `keepAll` fails, as RFC 6901 says; `keepFirst` takes the first member of the name, `keepLast` the last. Under
`reject` a text with a repeated name is refused, so the choice of the last, named here for it, is never used. -/
@[expose] def ReadOptions.nonUniqueNames (o : ReadOptions) : Rfc6901.NonUniqueNames :=
  match o.repeatedNames with
  | .keepFirst => .first
  | .keepAll => .fail
  | .keepLast | .reject => .last

/-! ## The text of a pointer -/

namespace Internal

theorem escapeToken_eq_encode : ∀ l : List Char, escapeToken l = Rfc6901.encode l
  | [] => rfl
  | c :: l => by
    rw [escapeToken, Rfc6901.encode_eq, List.flatMap_cons, ← Rfc6901.encode_eq, ← escapeToken_eq_encode l,
      Rfc6901.encodeChar]
    split
    · rfl
    · split <;> rfl

theorem pointerChars_eq_text (ts : List String) : pointerChars ts = Rfc6901.text (ts.map String.toList) := by
  rw [pointerChars, Rfc6901.text, List.flatMap_map]
  congr 1
  funext t
  rw [escapeToken_eq_encode]

end Internal

namespace Pointer

/-- The decoded tokens of a pointer, as lists of characters. -/
abbrev chars (p : Pointer) : List (List Char) := p.tokens.toList.map String.toList

theorem toList_toString (p : Pointer) : (toString p).toList = Rfc6901.text p.chars := by
  show (String.ofList (pointerChars p.tokens.toList)).toList = _
  rw [String.toList_ofList, pointerChars_eq_text]

/-- **`toString` writes the text that the grammar gives to the tokens.** -/
theorem jsonPointer_toString (p : Pointer) : JsonPointer (toString p).toList p.chars :=
  Rfc6901.jsonPointer_iff.mpr (toList_toString p)

/-- **`parse?` reads exactly the texts of the grammar**, with their tokens, decoded. -/
theorem parse?_eq_some_iff {s : String} {p : Pointer} : parse? s = some p ↔ JsonPointer s.toList p.chars := by
  rw [Rfc6901.jsonPointer_iff, ← toList_toString]
  constructor
  · intro h; rw [toString_parse? h]
  · intro h
    rw [show s = toString p from String.toList_inj.mp h]
    exact parse?_toString p

theorem parse?_eq_none_iff {s : String} : parse? s = none ↔ ¬ IsJsonPointer s.toList := by
  constructor
  · rintro h ⟨ts, hts⟩
    have e : (⟨(ts.map String.ofList).toArray⟩ : Pointer).chars = ts := by
      simp [chars, List.map_map, Function.comp_def, String.toList_ofList]
    rw [← e, ← parse?_eq_some_iff] at hts
    rw [h] at hts; cases hts
  · intro h
    cases e : parse? s with
    | none => rfl
    | some p => exact absurd ⟨_, parse?_eq_some_iff.mp e⟩ h

end Pointer

/-! ## Array indices -/

theorem Internal.pointerIndex?_eq_arrayIndex? (t : String) : pointerIndex? t = Rfc6901.arrayIndex? t.toList := by
  cases e : Rfc6901.arrayIndex? t.toList with
  | some i =>
    have := Rfc6901.arrayIndex_iff.mp (Rfc6901.arrayIndex?_eq_some.mp e)
    exact pointerIndex?_eq_some.mpr (String.toList_inj.mp this)
  | none =>
    cases e' : pointerIndex? t with
    | none => rfl
    | some i =>
      have := Rfc6901.arrayIndex?_eq_some.mpr (Rfc6901.arrayIndex_iff.mpr (congrArg String.toList (pointerIndex?_eq_some.mp e')))
      rw [this] at e; cases e

/-! ## Trees -/

namespace Json

theorem filter_of_mem {t : String} {v : Json} : ∀ {ms : List (String × Json)}, (names ms).Nodup → (t, v) ∈ ms →
    ms.filter (fun m => m.1 = t) = [(t, v)]
  | [], _, h => by cases h
  | (k, w) :: ms, hn, h => by
    rw [names, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e | h
    · cases e
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro m hm e
      simp only [decide_eq_true_eq] at e
      exact hn.1 (List.mem_map.mpr ⟨m, hm, e⟩)
    · have hk : k ≠ t := fun e => hn.1 (List.mem_map.mpr ⟨(t, v), h, e.symm⟩)
      rw [List.filter_cons_of_neg (by simpa using hk)]
      exact filter_of_mem hn.2 h

theorem value_obj_eq (ns : Names) (vs : Array Json) :
    (Json.obj ns vs).value = .object ((Json.obj ns vs).members.toList.map member) := by
  rw [value_obj, members_obj, List.zip_map]
  rfl

theorem step_value (n : Rfc6901.NonUniqueNames) (j : Json) (t : String) :
    Rfc6901.step n j.value.content t.toList =
      match treeStep j t with
      | some v => .value v.value.content
      | none => .nonexistent := by
  cases j with
  | obj ns vs =>
    have hj : treeStep (Json.obj ns vs) t = (Json.obj ns vs).get? t := rfl
    rw [hj, value_obj_eq, Value.content, Rfc6901.step, Rfc6901.named_memberContents, List.filter_map]
    have key : (fun m : String × Json => decide ((member m).1 = t.toList)) = fun m => decide (m.1 = t) := by
      funext m; simp [member, toList_inj]
    rw [Function.comp_def, show (fun m : String × Json => decide ((member m).1 = t.toList)) = _ from key]
    cases hg : (Json.obj ns vs).get? t with
    | some v =>
      rw [filter_of_mem (members_nodup _) (get?_iff.mp hg)]
      rfl
    | none =>
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro m hm e
        simp only [decide_eq_true_eq] at e
        have : (Json.obj ns vs).get? t = some m.2 := get?_iff.mpr (by rw [← e]; exact hm)
        rw [hg] at this; cases this
  | arr es =>
    have hj : treeStep (Json.arr es) t = (pointerIndex? t).bind (Json.arr es).at? := rfl
    rw [hj, value_arr, Value.content, Value.contents_eq_map, Rfc6901.step, ← pointerIndex?_eq_arrayIndex?]
    cases pointerIndex? t with
    | none => rfl
    | some i =>
      simp only [Option.bind_some, Json.at?, List.map_map, List.getElem?_map, Array.getElem?_toList]
      cases es[i]? <;> rfl
  | null => rfl
  | bool b => rfl
  | num => rfl
  | str s => rfl

/-- **`atPointer?` evaluates a pointer as RFC 6901 says**, in the value of the tree. -/
theorem evaluate_atPointer? (n : Rfc6901.NonUniqueNames) (j : Json) (p : Pointer) :
    Rfc6901.evaluate n j.value.content p.chars =
      match j.atPointer? p with
      | some v => .value v.value.content
      | none => .nonexistent := by
  obtain ⟨⟨l⟩⟩ := p
  simp only [Pointer.chars]
  induction l generalizing j with
  | nil => rfl
  | cons t ts ih =>
    rw [atPointer?_cons, List.map_cons, Rfc6901.evaluate, step_value]
    cases treeStep j t with
    | none => rfl
    | some v => exact ih v

theorem evaluates_atPointer? (n : Rfc6901.NonUniqueNames) (j : Json) (p : Pointer) :
    Rfc6901.Evaluates n j.value.content p.chars
      (match j.atPointer? p with
        | some v => .value v.value.content
        | none => .nonexistent) :=
  Rfc6901.evaluate_iff.mp (evaluate_atPointer? n j p)

end Json

/-! ## Documents -/

namespace Doc.Node

variable {d : Doc}

theorem mapM_id_eq_some {α : Type} : ∀ {l : List (Option α)} {l' : List α}, l.mapM id = some l' ↔ l = l'.map some
  | [], l' => by cases l' <;> simp
  | x :: l, l' => by
    rw [List.mapM_cons]
    cases x with
    | none => cases l' <;> simp
    | some a =>
      cases l' with
      | nil => cases l.mapM id <;> simp
      | cons b l' =>
        cases h : l.mapM id with
        | none =>
          have : ¬ l = l'.map some := fun e => by rw [mapM_id_eq_some.mpr e] at h; cases h
          simp [this]
        | some r =>
          have e := mapM_id_eq_some.mp h
          subst e
          simp [List.map_inj_right (fun _ _ h => Option.some.inj h)]

theorem stringOf_eq_some {us : List UInt16} {k : String} (hs : d.options.loneSurrogates ≠ .replace) :
    d.stringOf us = some k ↔ characters us = k.toList.map some := by
  simp only [stringOf, hs, ↓reduceIte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨l, h, rfl⟩; rw [mapM_id_eq_some.mp h, String.toList_ofList]
  · intro h; exact ⟨k.toList, mapM_id_eq_some.mpr h, String.ofList_toList⟩

theorem named_eq (hs : d.options.loneSurrogates ≠ .replace) (k : String) (ms : List (List UInt16 × Content)) :
    d.named k ms = Rfc6901.named k.toList ms := by
  unfold Doc.named Rfc6901.named
  congr 1
  apply List.filter_congr
  intro m _
  simp only [stringOf_eq_some hs]

theorem codeOf_ne {c : Content} (ha : ∀ es, c ≠ .array es) (ho : ∀ ms, c ≠ .object ms) :
    codeOf c ≠ kArray ∧ codeOf c ≠ kObject := by
  cases c with
  | array es => exact absurd rfl (ha es)
  | object ms => exact absurd rfl (ho ms)
  | bool b => cases b <;> decide
  | _ => simp [codeOf, kNull, kNumber, kString, kArray, kObject]

theorem answers_some_none {x : Except d.Error (Option d.Node)} (h : Answers x (some none)) : x = .ok none := by
  rcases x with e | _ | m <;> simp_all [Answers]

theorem answers_some_some {x : Except d.Error (Option d.Node)} {c : Content} (h : Answers x (some (some c))) :
    ∃ m, x = .ok (some m) ∧ m.Says c := by
  rcases x with e | _ | m <;> simp_all [Answers]

theorem answers_of_none {x : Except d.Error (Option d.Node)} (h : Answers x none) : ∃ e, x = .error e := by
  rcases x with e | _ | m <;> simp_all [Answers]

/-- What one token gives in a node, against what it refers to in what the node says. -/
@[expose] def StepAnswers (x : Except d.Error (Option d.Node)) : Rfc6901.Result → Prop
  | .value c => ∃ m, x = .ok (some m) ∧ m.Says c
  | .nonexistent => x = .ok none
  | .nonUnique => ∃ e, x = .error e

theorem nodeStep_answers {m : d.Node} {c : Content} (h : m.Says c) (hs : d.options.loneSurrogates ≠ .replace)
    (t : String) : StepAnswers (nodeStep m t) (Rfc6901.step d.options.nonUniqueNames c t.toList) := by
  have hc := h.code
  cases c with
  | array cs =>
    have ha : m.code = kArray := hc
    unfold nodeStep
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha), Rfc6901.step, ← pointerIndex?_eq_arrayIndex?]
    cases pointerIndex? t with
    | none => rfl
    | some i =>
      dsimp only
      by_cases hi : i < cs.length
      · obtain ⟨m', e, hm'⟩ := (h.at? i).2 hi
        rw [List.getElem?_eq_getElem hi]
        exact ⟨m', e, hm'⟩
      · rw [List.getElem?_eq_none (by omega)]
        exact (h.at? i).1 (by omega)
  | object ms =>
    have ho : m.code = kObject := hc
    have hna : m.code ≠ kArray := by rw [ho]; decide
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false hna), ite_eq_left_of_eq_true _ _ (eq_true ho)]
    have hg := h.get? t
    simp only [Doc.step] at hg
    rw [named_eq hs] at hg
    rw [Rfc6901.step]
    unfold Doc.select at hg
    unfold ReadOptions.nonUniqueNames
    generalize Rfc6901.named t.toList ms = L at hg ⊢
    generalize m.get? t = x at hg ⊢
    rcases L with _ | ⟨c, _ | ⟨c', rest⟩⟩
    · have : Answers x (some none) := by cases hr : d.options.repeatedNames <;> simp_all
      exact answers_some_none this
    · have : Answers x (some (some c)) := by cases hr : d.options.repeatedNames <;> simp_all
      exact answers_some_some this
    · have hlen : ¬ (c :: c' :: rest).length ≤ 1 := by simp
      cases hr : d.options.repeatedNames with
      | keepFirst => simp only [hr] at hg ⊢; exact answers_some_some hg
      | keepAll =>
        simp only [hr] at hg ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlen)] at hg
        exact answers_of_none hg
      | keepLast =>
        simp only [hr] at hg ⊢
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)] at hg
        exact answers_some_some hg
      | reject =>
        simp only [hr] at hg ⊢
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)] at hg
        exact answers_some_some hg
  | null =>
    have := codeOf_ne (c := .null) nofun nofun
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.2))]
    rfl
  | bool b =>
    have := codeOf_ne (c := .bool b) nofun nofun
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.2))]
    rfl
  | number x =>
    have := codeOf_ne (c := .number x) nofun nofun
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.2))]
    rfl
  | string us =>
    have := codeOf_ne (c := .string us) nofun nofun
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ this.2))]
    rfl

/-- What `atPointer?` gives, against what the pointer refers to by RFC 6901. -/
@[expose] def PointerAnswers (x : Except d.Error (Option d.Node)) (ts : List (List Char)) (c : Content) : Prop :=
  match x with
  | .ok (some m) => ∃ c', m.Says c' ∧ Rfc6901.Evaluates d.options.nonUniqueNames c ts (.value c')
  | .ok none => Rfc6901.Evaluates d.options.nonUniqueNames c ts .nonexistent
  | .error _ => Rfc6901.Evaluates d.options.nonUniqueNames c ts .nonUnique

theorem evaluate_atPointer?_list (hs : d.options.loneSurrogates ≠ .replace) :
    ∀ (l : List String) {m : d.Node} {c : Content}, m.Says c →
      StepAnswers (l.foldlM (fun (x : Option d.Node) t => match x with
        | none => .ok none
        | some m => nodeStep m t) (some m)) (Rfc6901.evaluate d.options.nonUniqueNames c (l.map String.toList))
  | [], m, c, h => ⟨m, rfl, h⟩
  | t :: ts, m, c, h => by
    simp only [List.foldlM_cons, List.map_cons, Rfc6901.evaluate]
    have hst := nodeStep_answers h hs t
    generalize Rfc6901.step d.options.nonUniqueNames c t.toList = r at hst ⊢
    cases r with
    | value c' =>
      obtain ⟨m', e, hm'⟩ := hst
      rw [e]
      exact evaluate_atPointer?_list hs ts hm'
    | nonexistent =>
      rw [show nodeStep m t = .ok none from hst]
      show StepAnswers (ts.foldlM _ none) _
      have : ∀ l : List String, l.foldlM (fun (x : Option d.Node) t => match x with
          | none => .ok none
          | some m => nodeStep m t) none = (.ok none : Except d.Error (Option d.Node)) := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [this]; rfl
    | nonUnique =>
      obtain ⟨e, he⟩ := hst
      rw [he]
      exact ⟨e, rfl⟩

theorem atPointer?_eq_foldlM (m : d.Node) (l : List String) :
    m.atPointer? ⟨l.toArray⟩ = l.foldlM (fun (x : Option d.Node) t => match x with
      | none => .ok none
      | some m => nodeStep m t) (some m) := by
  rw [Node.atPointer?, ← Array.foldlM_toList]
  congr 1
  funext x t
  cases x <;> rfl

/-- **`atPointer?` evaluates a pointer as RFC 6901 says**, in what the node says, with the choice for names that are not unique
that the options make, if lone surrogates are not replaced. -/
theorem evaluates_atPointer? {m : d.Node} {c : Content} (h : m.Says c) (hs : d.options.loneSurrogates ≠ .replace)
    (p : Pointer) : PointerAnswers (m.atPointer? p) p.chars c := by
  obtain ⟨⟨l⟩⟩ := p
  have key := evaluate_atPointer?_list hs l h
  rw [← atPointer?_eq_foldlM] at key
  have hr := Rfc6901.evaluate_iff.mp
    (rfl : Rfc6901.evaluate d.options.nonUniqueNames c (l.map String.toList) = _)
  simp only [Pointer.chars]
  generalize Rfc6901.evaluate d.options.nonUniqueNames c (l.map String.toList) = r at key hr
  cases r with
  | value c' =>
    obtain ⟨m', e, hm'⟩ := key
    unfold PointerAnswers; rw [e]; exact ⟨c', hm', hr⟩
  | nonexistent =>
    have e : m.atPointer? ⟨l.toArray⟩ = .ok none := key
    unfold PointerAnswers; rw [e]; exact hr
  | nonUnique =>
    obtain ⟨e, he⟩ := key
    unfold PointerAnswers; rw [he]; exact hr

end Doc.Node

end JsonLib
