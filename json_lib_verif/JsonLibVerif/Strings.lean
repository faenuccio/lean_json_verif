/-
# Strings and names of a document

What `str?`, `units?`, `get?` and `find?` return for a node, in terms of what the node says
(`Doc.Node.Says`).
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Doc
public import JsonLibVerif.Text

public section

namespace JsonLib

open JsonSpec Internal

namespace Doc

/-- The string that stands for the code units `us`: each lone surrogate is replaced by U+FFFD if the option
`loneSurrogates` is `replace`; otherwise there is no string if there is one. -/
@[expose] def stringOf (d : Doc) (us : List UInt16) : Option String :=
  if d.options.loneSurrogates = .replace then some (String.ofList ((characters us).map (·.getD '�')))
  else ((characters us).mapM id).map String.ofList

theorem stringOf_eq (d : Doc) (us : List UInt16) : d.stringOf us = (charsOf d.replaces us).map String.ofList := by
  unfold stringOf replaces
  cases h : d.options.loneSurrogates <;> rfl

/-- There is no string exactly if a surrogate stands alone and is not to be replaced. -/
theorem stringOf_eq_none {d : Doc} {us : List UInt16} :
    d.stringOf us = none ↔ d.options.loneSurrogates ≠ .replace ∧ none ∈ characters us := by
  have key : ∀ l : List (Option Char), l.mapM id = none ↔ none ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      cases x with
      | none => simp
      | some c =>
        rw [List.mapM_cons]
        cases h : l.mapM id with
        | none => simpa [h] using ih
        | some => simpa [h] using ih
  unfold stringOf
  split
  · simp [*]
  · rename_i h; simp [h, key]

/-- Without lone surrogates the string consists of the characters that are written, whatever the option. -/
theorem stringOf_utf16String (d : Doc) (s : String) : d.stringOf (utf16String s.toList) = some s := by
  rw [stringOf_eq, charsOf_utf16String, Option.map_some, String.ofList_toList]

namespace Node

variable {d : Doc} {n : d.Node}

theorem Says.saysString {us : List UInt16} (h : n.Says (.string us)) : n.SaysString us := by
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k₁, k₂, rfl, hk⟩ := h.string_inv
  have h0 := (entryAt_prefix hl (i := 0) (by simp)).2
  have h1 := (entryAt_prefix hl (i := 1) (by simp)).2
  simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
  refine ⟨T, hT, ?_⟩
  rw [StringIn, h0, h1]; exact hk

/-- A name is a string like any other: its entry has the same form. -/
theorem SaysString.says {us : List UInt16} (h : n.SaysString us) : n.Says (.string us) := by
  obtain ⟨T, hT, h⟩ := h
  have hs := h
  obtain ⟨A, x, B, _, hx, h1, h2⟩ := h
  have inside : ∀ {i}, entryAt d.index i ≠ 0 → i < d.index.size := fun h => by
    apply Classical.byContradiction; intro h'
    exact h (by unfold entryAt; split <;> simp_all)
  have i0 : n.entry < d.index.size := inside (by rw [h1, kString]; omega)
  have i1 : n.entry + 1 < d.index.size := inside (by
    have : pos (A ++ x) ≠ 0 := fun h0 => by
      obtain ⟨_, e, _⟩ := Rfc8259.matches_string_iff.1 hx
      have := pos_eq_zero h0
      simp [e] at this
    rw [h2]; omega)
  refine ⟨T, hT, _, ?_, .string _ hs⟩
  rw [List.drop_eq_getElem_cons (by simpa using i0), List.drop_eq_getElem_cons (by simpa using i1)]
  simp [entryAt, i0, i1]

theorem SaysString.code {us : List UInt16} (h : n.SaysString us) : n.code = kString := by
  obtain ⟨T, _, A, x, B, _, _, h, _⟩ := h
  rw [n.code_eq, h, kString]; omega

/-- The numbers of a string or name, as the accessors give them. -/
theorem SaysString.second_eq {us : List UInt16} (h : n.SaysString us) : n.second = entryAt d.index (n.entry + 1) :=
  Node.second_eq (n.code_eq.symm.trans h.code)

theorem SaysString.string? {us : List UInt16} (h : n.SaysString us) :
    Internal.string? d.bytes d.replaces (n.start + 1).toUSize n.second = d.stringOf us := by
  rw [n.start_eq, h.second_eq]
  obtain ⟨T, hT, h⟩ := h
  rw [stringOf_eq]; exact string?_eq h d.small hT _

/-- **The string of a node**, of a value or a name. The error occurs exactly if a surrogate stands alone and is
not to be replaced (`stringOf_eq_none`). -/
theorem SaysString.str? {us : List UInt16} (h : n.SaysString us) :
    n.str? = match d.stringOf us with | some s => .ok s | none => n.fail .loneSurrogate := by
  rw [Node.str?, ite_eq_left h.code, h.string?]
  cases d.stringOf us <;> rfl

/-- **When `str?` is an error on a string**: exactly if a surrogate stands alone and is not to be replaced. -/
theorem SaysString.str?_error {us : List UInt16} (h : n.SaysString us) :
    n.str? = n.fail .loneSurrogate ↔ d.options.loneSurrogates ≠ .replace ∧ none ∈ characters us := by
  rw [h.str?, ← stringOf_eq_none]
  cases d.stringOf us <;> simp [fail]

theorem SaysString.units? {us : List UInt16} (h : n.SaysString us) : n.units? = .ok us.toArray := by
  have hc := h.code
  have h' := h
  obtain ⟨T, hT, h⟩ := h
  rw [Node.units?, ite_eq_left hc, n.start_eq, h'.second_eq]
  exact congrArg _ (units_entry h d.small hT)

/-- `str?` succeeds exactly for strings, with the string that they stand for. -/
theorem Says.str?_ok {c : Content} (h : n.Says c) {s : String} :
    n.str? = .ok s ↔ ∃ us, c = .string us ∧ d.stringOf us = some s := by
  cases c with
  | string us =>
    rw [h.saysString.str?]
    cases e : d.stringOf us with
    | none => simp [fail, e]
    | some s' => simp [e]
  | bool b => cases b <;> simp [Node.str?, h.code, codeOf, kTrue, kFalse, kString, wrongType, fail]
  | _ => simp [Node.str?, h.code, codeOf, kNumber, kString, kArray, kObject, kNull, wrongType, fail]

theorem Says.units?_ok {c : Content} (h : n.Says c) {us : Array UInt16} :
    n.units? = .ok us ↔ c = .string us.toList := by
  cases c with
  | string us' =>
    rw [h.saysString.units?, Except.ok.injEq, Content.string.injEq]
    exact ⟨fun h => h ▸ rfl, fun h => by rw [h]⟩
  | bool b => cases b <;> simp [Node.units?, h.code, codeOf, kTrue, kFalse, kString, wrongType, fail]
  | _ => simp [Node.units?, h.code, codeOf, kNumber, kString, kArray, kObject, kNull, wrongType, fail]

/-- A name is compared as it is decoded. -/
theorem SaysString.isString {us : List UInt16} (h : n.SaysString us) {s : String} :
    n.isString s = true ↔ d.stringOf us = some s := by
  rw [Node.isString, n.start_eq, h.second_eq]
  obtain ⟨T, hT, h⟩ := h
  refine (stringIs_iff h d.small hT).trans ?_
  rw [stringOf_eq]
  cases charsOf d.replaces us with
  | none => simp
  | some cs =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => by rw [h, String.ofList_toList], fun h => by rw [← h, String.toList_ofList]⟩

end Node

/-! ## Members by name -/

/-- What the members named `name` say, in the order of the text. -/
@[expose] def named (d : Doc) (name : String) (ms : List (List UInt16 × Content)) : List Content :=
  (ms.filter fun m => d.stringOf m.1 = some name).map (·.2)

/-- The member that counts, by the option for repeated names. `none`: an error. -/
@[expose] def select (d : Doc) (cs : List Content) : Option (Option Content) :=
  match d.options.repeatedNames with
  | .keepFirst => some cs.head?
  | .keepAll => if cs.length ≤ 1 then some cs.head? else none
  | .keepLast | .reject => some cs.getLast?

/-- What a step of a path leads to. `none`: an error; `some none`: there is nothing at this place. -/
@[expose] def step (d : Doc) (c : Content) : PathSegment → Option (Option Content)
  | .name k => match c with | .object ms => d.select (d.named k ms) | _ => none
  | .index i => match c with | .array cs => some cs[i]? | _ => none

/-- What a path leads to. -/
@[expose] def walk (d : Doc) : List PathSegment → Content → Option (Option Content)
  | [], c => some (some c)
  | s :: path, c => match d.step c s with
    | some (some c') => d.walk path c'
    | r => r

/-- The answer `x` is the one described by `y`: an error, nothing, or a node that says the content. -/
@[expose] def Answers {d : Doc} (x : Except d.Error (Option d.Node)) (y : Option (Option Content)) : Prop :=
  match x, y with
  | .error _, none => True
  | .ok none, some none => True
  | .ok (some m), some (some c) => m.Says c
  | _, _ => False

namespace Node

variable {d : Doc} {n : d.Node}

/-- The result of the fold of `get?`: 0 stands for "none". -/
@[expose] def ofEntry (d : Doc) (p : Nat) : Option d.Node := if p = 0 then none else some (Internal.node d p)

/-- The step of `get?`. -/
@[expose] def pick (name : String) (old : Nat) (m : d.Node × d.Node) : Except d.Error Nat :=
  if m.1.isString name then m.1.choose old m.2 else .ok old

/-- The fold of `get?`: `old` is 0, or the entry of the member that counts among those before. -/
theorem get_fold {name : String} : ∀ {ms : List (List UInt16 × Content)} {ns : List (d.Node × d.Node)}
    {before : List (List UInt16 × Content)} {old : Nat}, ns.length = ms.length →
    (∀ i (h : i < ns.length) (h' : i < ms.length),
      ns[i].1.SaysString ms[i].1 ∧ ns[i].2.Says ms[i].2 ∧ ns[i].2.slot ≠ 0) →
    Answers (d := d) (.ok (ofEntry d old)) (d.select (d.named name before)) →
    (old = 0 ↔ d.named name before = []) →
    Answers (d := d) ((ns.foldlM (pick name) old).map
      (ofEntry d)) (d.select (d.named name (before ++ ms))) := by
  intro ms
  induction ms with
  | nil =>
    intro ns before old hl _ h _
    cases List.eq_nil_of_length_eq_zero hl
    rw [List.append_nil]; exact h
  | cons m ms ih =>
    intro ns before old hl hns h h0
    cases ns with
    | nil => cases hl
    | cons n ns =>
      obtain ⟨h1, h2, h3⟩ := hns 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h1 h2 h3
      have hns' : ∀ i (h : i < ns.length) (h' : i < ms.length),
          ns[i].1.SaysString ms[i].1 ∧ ns[i].2.Says ms[i].2 ∧ ns[i].2.slot ≠ 0 :=
        fun i h h' => hns (i + 1) (by simpa using h) (by simpa using h')
      have hl' : ns.length = ms.length := by simpa using hl
      rw [List.foldlM_cons, show before ++ m :: ms = (before ++ [m]) ++ ms by simp]
      have happ : ∀ l l', d.named name (l ++ l') = d.named name l ++ d.named name l' := by simp [named]
      by_cases hm : d.stringOf m.1 = some name
      · have hone : d.named name [m] = [m.2] := by simp [named, hm]
        rw [pick, ite_eq_left (h1.isString.2 hm)]
        by_cases ho : old = 0
        · have e : n.1.choose old n.2 = .ok n.2.slot := by rw [choose, ite_eq_left ho]
          rw [e]
          refine ih hl' hns' ?_ ?_
          · rw [happ, h0.1 ho, hone, List.nil_append]
            have : d.select [m.2] = some (some m.2) := by
              unfold select; cases d.options.repeatedNames <;> rfl
            rw [this, ofEntry, ite_eq_right h3]; exact h2
          · rw [happ, hone]; simp [h3]
        · have hne : d.named name before ≠ [] := fun e => ho (h0.2 e)
          have last : (d.options.repeatedNames = .keepLast ∨ d.options.repeatedNames = .reject) →
              Answers (d := d) ((n.1.choose old n.2 >>= fun old => ns.foldlM (pick name) old).map
                (ofEntry d)) (d.select (d.named name ((before ++ [m]) ++ ms))) := by
            intro hk
            have e : n.1.choose old n.2 = .ok n.2.slot := by
              rw [choose, ite_eq_right ho]; rcases hk with hk | hk <;> rw [hk]
            rw [e]
            refine ih hl' hns' ?_ ?_
            · rw [happ, hone]
              have : d.select (d.named name before ++ [m.2]) = some (some m.2) := by
                unfold select; rcases hk with hk | hk <;> rw [hk] <;> simp
              rw [this, ofEntry, ite_eq_right h3]; exact h2
            · rw [happ, hone]; simp [h3]
          cases hk : d.options.repeatedNames with
          | keepLast => exact last (.inl hk)
          | reject => exact last (.inr hk)
          | keepFirst =>
            have e : n.1.choose old n.2 = .ok old := by rw [choose, ite_eq_right ho, hk]
            rw [e]
            refine ih hl' hns' ?_ ?_
            · rw [happ, hone]
              have : d.select (d.named name before ++ [m.2]) = d.select (d.named name before) := by
                unfold select; rw [hk]; simp only [List.head?_append]
                cases hb : d.named name before with
                | nil => exact absurd hb hne
                | cons => rfl
              rw [this]; exact h
            · rw [happ, hone]; simp [ho]
          | keepAll =>
            have e : ∃ x, n.1.choose old n.2 = .error x := by
              rw [choose, ite_eq_right ho, hk]; exact ⟨_, rfl⟩
            obtain ⟨x, e⟩ := e
            rw [e]
            have : d.select (d.named name (before ++ [m] ++ ms)) = none := by
              unfold select; rw [hk]
              refine ite_eq_right ?_
              rw [happ, happ, hone]
              have := List.length_pos_iff.2 hne
              simp; omega
            rw [this]; trivial
      · have hone : d.named name [m] = [] := by simp [named, hm]
        rw [pick, ite_eq_right (fun h => hm (h1.isString.1 h))]
        refine ih hl' hns' ?_ ?_ <;> rw [happ, hone, List.append_nil] <;> assumption

/-- **The member with a name.** An error exactly if the node is no object, or the name is repeated and the option is
`keepAll`. -/
theorem Says.get? {c : Content} (h : n.Says c) (name : String) : Answers (n.get? name) (d.step c (.name name)) := by
  have no : n.code ≠ kObject → d.step c (.name name) = none → Answers (n.get? name) (d.step c (.name name)) := by
    intro hc he
    rw [he, Node.get?, Node.foldMembers, ite_eq_right hc]; trivial
  cases c with
  | object ms =>
    obtain ⟨ns, h1, h2, h3⟩ := h.foldMembers
    have e : n.get? name = (ns.foldlM (pick name) 0).map
        (ofEntry d) := by
      rw [Node.get?, h3]
      show (ns.foldlM (pick name) 0).bind _ = _
      cases ns.foldlM (pick name) 0 <;> rfl
    rw [e]
    refine get_fold (before := []) h1 h2 ?_ (by simp [named])
    show Answers _ (d.select [])
    unfold select
    cases d.options.repeatedNames <;> trivial
  | bool b => exact no (by rw [h.code]; cases b <;> decide) rfl
  | _ => exact no (by rw [h.code]; simp [codeOf, kNumber, kString, kArray, kObject, kNull]) rfl

/-- The step of `find?`. -/
@[expose] def go : Option d.Node → PathSegment → Except d.Error (Option d.Node)
  | none, _ => .ok none
  | some n, .name k => n.get? k
  | some n, .index i => n.at? i

theorem Says.step {c : Content} (h : n.Says c) (s : PathSegment) : Answers (go (some n) s) (d.step c s) := by
  cases s with
  | name k => exact h.get? k
  | index i =>
    have no : n.code ≠ kArray → d.step c (.index i) = none → Answers (n.at? i) (d.step c (.index i)) := by
      intro hc he
      rw [he, Node.at?, ite_eq_right hc]; trivial
    show Answers (n.at? i) _
    cases c with
    | array cs =>
      obtain ⟨h1, h2⟩ := h.at? i
      by_cases hi : i < cs.length
      · obtain ⟨m, e, hm⟩ := h2 hi
        simp only [Doc.step, e, List.getElem?_eq_getElem hi]; exact hm
      · simp only [Doc.step, h1 (by omega), List.getElem?_eq_none (Nat.le_of_not_lt hi)]; trivial
    | bool b => exact no (by rw [h.code]; cases b <;> decide) rfl
    | _ => exact no (by rw [h.code]; simp [codeOf, kNumber, kString, kArray, kObject, kNull]) rfl

/-- **The value at the end of a path.** -/
theorem Says.find? {c : Content} (h : n.Says c) (path : Array PathSegment) :
    Answers (n.find? path) (d.walk path.toList c) := by
  have e : n.find? path = path.toList.foldlM go (some n) := by
    rw [Node.find?, ← Array.foldlM_toList]
    congr 1
  rw [e]
  generalize path.toList = path
  clear e
  have absent : ∀ path : List PathSegment, path.foldlM (go (d := d)) none = .ok none := by
    intro path
    induction path with
    | nil => rfl
    | cons s path ih => rw [List.foldlM_cons]; exact ih
  induction path generalizing n c with
  | nil => exact h
  | cons s path ih =>
    have hs := h.step s
    rw [List.foldlM_cons, walk]
    generalize go (some n) s = x at hs
    cases hy : d.step c s with
    | none =>
      rw [hy] at hs
      cases x with
      | error => trivial
      | ok x => cases x <;> exact hs.elim
    | some y =>
      rw [hy] at hs
      cases x with
      | error => exact hs.elim
      | ok x =>
        cases x with
        | none =>
          cases y with
          | none => exact (congrArg (Answers · _) (absent path)).mpr trivial
          | some => exact hs.elim
        | some m =>
          cases y with
          | none => exact hs.elim
          | some c' => exact ih hs

end Node

end Doc

end JsonLib
