/-
# Navigation in a document agrees with the tree

`get?`, `at?` and `find?` on the nodes of a `Doc` return what `Json.get?`, `Json.at?` and `Json.find?` return in the tree of the
node (`Doc.Node.toJson`), and so do the elements of an array and the values of strings, numbers, Booleans and `null`. A value
can thus be looked up in a document without the tree being built. Trees are compared with `==`, which says that two trees mean the
same JSON value (`Json.beq_iff`).
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Build
public import JsonLibVerif.Edit
public import JsonLibVerif.LawfulFields
public import JsonLibVerif.Numbers

public section

namespace JsonLib

open JsonSpec Internal

/-! ## Trees for contents -/

namespace ReadOptions

variable {o : ReadOptions} {c : Content} {j : Json}

/-- The tree of an array has a tree for each element. -/
theorem Gives.array {cs : List Content} (hg : o.Gives (.array cs) j) :
    ∃ es, j = .arr es ∧ es.size = cs.length ∧ ∀ i (h : i < cs.length) (h' : i < es.size), o.Gives cs[i] es[i] := by
  obtain ⟨v, hv, he⟩ := hg
  simp only [Content.value?, Option.map_eq_some_iff] at hv
  obtain ⟨vs, hvs, rfl⟩ := hv
  obtain ⟨hl, hi⟩ := contents_values hvs
  cases j with
  | arr es =>
    rw [Json.value_arr] at he
    cases he with
    | array hlen h =>
      simp only [List.length_map, Array.length_toList] at hlen
      refine ⟨es, rfl, by omega, fun i h1 h2 => ⟨vs[i], hi i h1 (by omega), ?_⟩⟩
      have := h i (by omega) (by simpa using h2)
      simpa using this
  | obj ns vs' => rw [Json.value_obj] at he; cases he
  | _ => cases he

/-- The element `i` of the tree of an array. -/
theorem Gives.at? {cs : List Content} (hg : o.Gives (.array cs) j) (i : Nat) :
    match cs[i]? with
    | some c' => ∃ j', j.at? i = some j' ∧ o.Gives c' j'
    | none => j.at? i = none := by
  obtain ⟨es, rfl, hl, h⟩ := hg.array
  by_cases hi : i < cs.length
  · rw [List.getElem?_eq_getElem hi]
    exact ⟨es[i], by simp [Json.at?, hi, hl], h i hi (by omega)⟩
  · rw [List.getElem?_eq_none (by omega)]
    simp [Json.at?, hl, Nat.le_of_not_lt hi]

/-- The member `k` of the tree of an object: that of the member which the options keep. -/
theorem Gives.get? {ms : List (List UInt16 × Content)} (hg : o.Gives (.object ms) j) (k : String) :
    match o.member (.object ms) k with
    | some (some c') => ∃ j', j.get? k = some j' ∧ o.Gives c' j'
    | some none => j.get? k = none
    | none => False := by
  obtain ⟨v, hv, he⟩ := hg
  obtain ⟨ms', rfl⟩ : ∃ ms', v = .object ms' := by
    simp only [Content.value?, Option.map_eq_some_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact ⟨_, rfl⟩
  have hm := ReadOptions.member_value hv k
  have hgv := Json.get?_value j k
  generalize j.value = w at he hgv
  cases he with
  | @object _ ms'' hdom hl =>
    simp only at hgv
    generalize o.member (.object ms) k = r at hm ⊢
    match r with
    | some (some c') =>
      obtain ⟨v', h1, h2⟩ := hm
      obtain ⟨w', hw⟩ := Option.isSome_iff_exists.1 ((hdom k.toList).1 (by rw [h2]; rfl))
      rw [hw] at hgv
      obtain ⟨j', h3, h4⟩ := Option.map_eq_some_iff.1 hgv
      exact ⟨j', h3, v', h1, h4 ▸ hl _ _ _ h2 hw⟩
    | some none =>
      have : Value.lookup ms'' k.toList = none := by
        cases e : Value.lookup ms'' k.toList with
        | none => rfl
        | some _ => have := (hdom k.toList).2 (by rw [e]; rfl); rw [hm] at this; cases this
      rw [this] at hgv
      exact Option.map_eq_none_iff.1 hgv
    | none => exact hm.elim

/-- No member in the tree of what is no object. -/
theorem Gives.get?_none (hg : o.Gives c j) (hc : ∀ ms, c ≠ .object ms) (k : String) : j.get? k = none := by
  obtain ⟨v, hv, he⟩ := hg
  have hgv := Json.get?_value j k
  generalize j.value = w at he hgv
  cases he with
  | object =>
    cases c with
    | object ms => exact absurd rfl (hc ms)
    | string us => simp [Content.value?, Option.map_eq_some_iff] at hv
    | array cs => simp [Content.value?, Option.map_eq_some_iff] at hv
    | bool b => simp [Content.value?] at hv
    | _ => simp [Content.value?] at hv
  | _ => exact Option.map_eq_none_iff.1 hgv

/-- No element in the tree of what is no array. -/
theorem Gives.at?_none (hg : o.Gives c j) (hc : ∀ cs, c ≠ .array cs) (i : Nat) : j.at? i = none := by
  obtain ⟨v, hv, he⟩ := hg
  have hav := Json.at?_value j i
  generalize j.value = w at he hav
  cases he with
  | array =>
    cases c with
    | array cs => exact absurd rfl (hc cs)
    | string us => simp [Content.value?, Option.map_eq_some_iff] at hv
    | object ms => simp [Content.value?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    | bool b => simp [Content.value?] at hv
    | _ => simp [Content.value?] at hv
  | _ => exact Option.map_eq_none_iff.1 hav

end ReadOptions

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content} {j : Json}

/-- The tree of a node is a tree for what it says. -/
theorem Says.gives (h : n.Says c) (hj : n.toJson = .ok j) : d.options.Gives c j := h.toJson_ok hj

/-- A node has a tree that means the same as any tree for what it says. -/
theorem Says.toJson_beq (h : n.Says c) (hg : d.options.Gives c j) : ∃ t, n.toJson = .ok t ∧ (t == j) = true := by
  obtain ⟨v, hv, he⟩ := hg
  rcases h.toJson with ⟨v', t, h1, h2, h3⟩ | ⟨h1, _⟩
  · rw [hv] at h1; cases h1
    exact ⟨t, h2, Json.beq_iff.2 (h3.symm.trans he)⟩
  · rw [hv] at h1; cases h1

/-- The answer `x` of a step in a document and the answer `y` of the same step in a tree agree: both find a value, and the
node says what the tree is for; or neither finds one (the document may also give an error). -/
@[expose] def Agrees (x : Except d.Error (Option d.Node)) (y : Option Json) : Prop :=
  match x, y with
  | .ok (some m), some j' => ∃ c', m.Says c' ∧ d.options.Gives c' j'
  | .ok none, none => True
  | .error _, none => True
  | _, _ => False

/-- What a document and a tree return for the same step or path: the same value (`==`), or none. Where the tree has none, the
document may also give an error, for instance for a name in what is no object. -/
@[expose] def SameResult (x : Except d.Error (Option d.Node)) (y : Option Json) : Prop :=
  match x, y with
  | .ok (some m), some j' => ∃ t, m.toJson = .ok t ∧ (t == j') = true
  | .ok none, none => True
  | .error _, none => True
  | _, _ => False

theorem Agrees.same {x : Except d.Error (Option d.Node)} {y : Option Json} (h : Agrees x y) : SameResult x y := by
  unfold Agrees at h
  unfold SameResult
  split at h
  · obtain ⟨c', hm, hg⟩ := h; exact hm.toJson_beq hg
  · trivial
  · trivial
  · exact h.elim

theorem Says.agrees_step (h : n.Says c) (hg : d.options.Gives c j) (s : PathSegment) : Agrees (go (some n) s) (j.child? s) := by
  have hs := h.step s
  generalize go (some n) s = x at hs
  cases s with
  | name k =>
    show Agrees x (j.get? k)
    rw [step_name] at hs
    cases c with
    | object ms =>
      have hm := hg.get? k
      generalize d.options.member (.object ms) k = r at hs hm
      match r, x with
      | some (some c'), .ok (some m) => obtain ⟨j', e, hg'⟩ := hm; rw [e]; exact ⟨c', hs, hg'⟩
      | some none, .ok none => rw [hm]; trivial
      | none, _ => exact hm.elim
      | some (some _), .ok none => exact hs.elim
      | some (some _), .error _ => exact hs.elim
      | some none, .ok (some _) => exact hs.elim
      | some none, .error _ => exact hs.elim
    | _ =>
      rw [hg.get?_none (by simp) k]
      cases x with
      | error => trivial
      | ok x => cases x <;> exact hs.elim
  | index i =>
    show Agrees x (j.at? i)
    cases c with
    | array cs =>
      have ha := hg.at? i
      change Answers x (some cs[i]?) at hs
      generalize cs[i]? = r at hs ha
      match r, x with
      | some c', .ok (some m) => obtain ⟨j', e, hg'⟩ := ha; rw [e]; exact ⟨c', hs, hg'⟩
      | none, .ok none => rw [ha]; trivial
      | some _, .ok none => exact hs.elim
      | some _, .error _ => exact hs.elim
      | none, .ok (some _) => exact hs.elim
      | none, .error _ => exact hs.elim
    | _ =>
      rw [hg.at?_none (by simp) i]
      cases x with
      | error => trivial
      | ok x => cases x <;> exact hs.elim

theorem foldlM_go_none (path : List PathSegment) : path.foldlM (go (d := d)) none = .ok none := by
  induction path with
  | nil => rfl
  | cons s path ih => rw [List.foldlM_cons]; exact ih

theorem Says.agrees_find? (h : n.Says c) (hg : d.options.Gives c j) (path : List PathSegment) :
    Agrees (path.foldlM go (some n)) (j.find? path.toArray) := by
  induction path generalizing n c j with
  | nil => exact ⟨c, h, hg⟩
  | cons s path ih =>
    have hs := h.agrees_step hg s
    rw [List.foldlM_cons, Json.find?_cons]
    generalize go (some n) s = x at hs
    generalize j.child? s = y at hs
    match x, y with
    | .ok (some m), some j' => obtain ⟨c', hm, hg'⟩ := hs; exact ih hm hg'
    | .ok none, none => show Agrees (path.foldlM go none) none; rw [foldlM_go_none]; trivial
    | .error _, none => trivial
    | .ok (some _), none => exact hs.elim
    | .ok none, some _ => exact hs.elim
    | .error _, some _ => exact hs.elim

/-! ## Looking up -/

/-- **A name looked up in a document** gives what it gives in the tree: the same value, or none. The document gives an error
where the tree has none: for a name in what is no object. -/
theorem Says.get?_toJson (h : n.Says c) (hj : n.toJson = .ok j) (k : String) :
    SameResult (n.get? k) (j.get? k) :=
  (h.agrees_step (h.gives hj) (.name k)).same

/-- **An element of an array in a document** is the element of the tree. -/
theorem Says.at?_toJson (h : n.Says c) (hj : n.toJson = .ok j) (i : Nat) :
    SameResult (n.at? i) (j.at? i) :=
  (h.agrees_step (h.gives hj) (.index i)).same

/-- **A path in a document** leads to what it leads to in the tree. -/
theorem Says.find?_toJson (h : n.Says c) (hj : n.toJson = .ok j) (path : Array PathSegment) :
    SameResult (n.find? path) (j.find? path) := by
  obtain ⟨l⟩ := path
  have e : n.find? ⟨l⟩ = l.foldlM go (some n) := by
    rw [Node.find?, ← Array.foldlM_toList]
    congr 1
  rw [e]
  exact (h.agrees_find? (h.gives hj) l).same

/-! ## Elements, size and leaves -/

/-- **The elements of an array** in a document are those of the tree, in the same order. -/
theorem Says.elems?_toJson {cs : List Content} (h : n.Says (.array cs)) (hj : n.toJson = .ok j) :
    ∃ ns es, n.elems? = .ok ns ∧ j = .arr es ∧ ns.size = es.size ∧
      ∀ i (h : i < ns.size) (h' : i < es.size), ∃ t, ns[i].toJson = .ok t ∧ (t == es[i]) = true := by
  obtain ⟨ns, h1, h2, h3⟩ := h.elems?
  obtain ⟨es, rfl, h4, h5⟩ := (h.gives hj).array
  exact ⟨ns, es, h1, rfl, by omega, fun i hi hi' => (h3 i hi (by omega)).toJson_beq (h5 i (by omega) hi')⟩

theorem foldlM_count {α ε : Type} (l : List α) (k : Nat) :
    l.foldlM (fun k _ => (.ok (k + 1) : Except ε Nat)) k = .ok (k + l.length) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rw [List.foldlM_cons]; exact (ih _).trans (by simp; omega)

/-- The size of an array is the number of its elements. -/
theorem Says.size_array {cs : List Content} (h : n.Says (.array cs)) : n.size = cs.length := by
  obtain ⟨ns, h1, _, h3⟩ := h.foldElems
  unfold size
  rw [ite_eq_left (by rw [h.code]; rfl), h3, foldlM_count]
  simp [h1]

/-- The size of an object is the number of its members as they are written, those with repeated names included. -/
theorem Says.size_object {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) : n.size = ms.length := by
  obtain ⟨ns, h1, _, h3⟩ := h.foldMembers
  unfold size
  rw [ite_eq_right (by rw [h.code]; simp [codeOf, kArray, kObject])]
  have := h3 (fun k _ _ => (.ok (k + 1) : Except d.Error Nat)) 0
  rw [this, foldlM_count (ε := d.Error) ns 0]
  simp [h1]

/-- The size of an array is that in the tree. -/
theorem Says.size_toJson {es : Array Json} (h : n.Says c) (hj : n.toJson = .ok (.arr es)) : n.size = es.size := by
  have hg := h.gives hj
  cases c with
  | array cs => obtain ⟨es', e, h1, _⟩ := hg.array; cases e; rw [h.size_array, h1]
  | object ms =>
    obtain ⟨v, hv, he⟩ := hg
    simp only [Content.value?, Option.map_eq_some_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    rw [Json.value_arr] at he; cases he
  | string us => obtain ⟨v, hv, he⟩ := hg; simp only [Content.value?, Option.map_eq_some_iff] at hv
                 obtain ⟨_, _, rfl⟩ := hv; rw [Json.value_arr] at he; cases he
  | _ => obtain ⟨v, hv, he⟩ := hg; simp only [Content.value?, Option.some.injEq] at hv; subst hv
         rw [Json.value_arr] at he; cases he

theorem equiv_string {a b : List Char} (h : Value.Equiv (.string a) (.string b)) : a = b := by cases h; rfl
theorem equiv_number {a b : Decimal} (h : Value.Equiv (.number a) (.number b)) : a = b := by cases h; rfl
theorem equiv_bool {a b : Bool} (h : Value.Equiv (.bool a) (.bool b)) : a = b := by cases h; rfl

/-- The value of a content that is no array or object, and the tree for it. -/
theorem gives_leaf (hg : d.options.Gives c j) :
    (c = .null ↔ j = .null) ∧ (∀ b, c = .bool b ↔ j = .bool b) ∧ (∀ x : JsonNumber, c = .number x.decimal ↔ j = .num x) ∧
      ∀ s : String, (∃ us, c = .string us ∧ d.stringOf us = some s) ↔ j = .str s := by
  obtain ⟨v, hv, he⟩ := hg
  have hs : ∀ us, d.stringOf us = (d.options.policy.loneSurrogates.apply us).map String.ofList := by
    intro us
    unfold Doc.stringOf ReadOptions.policy
    cases d.options.loneSurrogates <;> rfl
  cases c with
  | null =>
    cases hv
    cases j <;> first | (cases he; done) | (rw [Json.value_arr] at he; cases he) | (rw [Json.value_obj] at he; cases he) | simp
  | bool b =>
    cases hv
    cases j with
    | bool b' => have := equiv_bool he; subst this; simp
    | arr es => rw [Json.value_arr] at he; cases he
    | obj ns vs => rw [Json.value_obj] at he; cases he
    | _ => cases he
  | number y =>
    cases hv
    cases j with
    | num x =>
      have := equiv_number he
      refine ⟨by simp, by simp, fun z => ?_, by simp⟩
      simp only [Content.number.injEq, Json.num.injEq]
      rw [this, JsonNumber.decimal_inj]
    | arr es => rw [Json.value_arr] at he; cases he
    | obj ns vs => rw [Json.value_obj] at he; cases he
    | _ => cases he
  | string us =>
    simp only [Content.value?, Option.map_eq_some_iff] at hv
    obtain ⟨cs, h1, rfl⟩ := hv
    cases j with
    | str s' =>
      have := equiv_string he
      refine ⟨by simp, by simp, by simp, fun s => ?_⟩
      simp only [Content.string.injEq, exists_eq_left', hs, h1, Option.map_some, Option.some.injEq, Json.str.injEq, this,
        String.ofList_toList]
    | arr es => rw [Json.value_arr] at he; cases he
    | obj ns vs => rw [Json.value_obj] at he; cases he
    | _ => cases he
  | array cs =>
    simp only [Content.value?, Option.map_eq_some_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    cases j with
    | arr es => simp
    | obj ns vs => rw [Json.value_obj] at he; cases he
    | _ => cases he
  | object ms =>
    simp only [Content.value?, Option.map_eq_some_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    cases j with
    | obj ns vs => simp
    | arr es => rw [Json.value_arr] at he; cases he
    | _ => cases he

/-- **A string** in a document is the string in the tree. -/
theorem Says.str?_toJson (h : n.Says c) (hj : n.toJson = .ok j) {s : String} : n.str? = .ok s ↔ j = .str s := by
  rw [h.str?_ok]; exact (gives_leaf (h.gives hj)).2.2.2 s

/-- **A number**, exactly. -/
theorem Says.num?_toJson (h : n.Says c) (hj : n.toJson = .ok j) {x : JsonNumber} : n.num? = .ok x ↔ j = .num x := by
  rw [h.num?_ok]; exact (gives_leaf (h.gives hj)).2.2.1 x

/-- **A Boolean.** -/
theorem Says.bool?_toJson (h : n.Says c) (hj : n.toJson = .ok j) {b : Bool} : n.bool? = .ok b ↔ j = .bool b := by
  rw [h.bool?]; exact (gives_leaf (h.gives hj)).2.1 b

/-- **`null`.** -/
theorem Says.isNull_toJson (h : n.Says c) (hj : n.toJson = .ok j) : n.isNull = true ↔ j = .null := by
  rw [h.isNull]; exact (gives_leaf (h.gives hj)).1

/-- Names and indices of a path can be written as they are. -/
example (d : Doc) : d.root.find? #["statuses", 0, "user"] = d.root.find? #[.name "statuses", .index 0, .name "user"] := rfl

/-! ## The root -/

/-- For the root no content needs to be named: a path in a document leads to what it leads to in the tree of the document. -/
theorem _root_.JsonLib.Doc.find?_toJson {d : Doc} {j : Json} (hj : d.root.toJson = .ok j) (path : Array PathSegment) :
    SameResult (d.root.find? path) (j.find? path) :=
  let ⟨_, h⟩ := d.exists_root_says
  h.find?_toJson hj path

/-- The tree that `Json.parseBytes` reads is that of the root of the document that `Doc.parse` reads. -/
theorem _root_.JsonLib.Doc.parse_toJson {b : ByteArray} {o : ReadOptions} {d : Doc} {j : Json} (hd : Doc.parse b o = .ok d)
    (hj : Json.parseBytes b o = .ok j) : d.root.toJson = .ok j := by
  unfold Json.parseBytes at hj
  rw [hd] at hj
  simp only at hj
  split at hj
  · next v e => rw [e]; cases hj; rfl
  · split at hj <;> cases hj

end Doc.Node

end JsonLib
