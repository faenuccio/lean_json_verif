/-
# Typed data from a node, and lookups by a path

`Doc.Node.decode?` reads typed data from any node, `Doc.Node.lookup?` and `Doc.Node.decodeAt?` look up a path. They are made of
`FromJson.read` and `find?`, so what is proved of those carries over, for every node that says a content (`Says`):

* `decode?_ok`, `decode?_exists`: what `decode?` returns is right for the content (`Means`), and something is returned
  wherever something is right; `decode?_error`: for a value of the document, an error is true (`Doc.Error.Holds`), and its
  path and position are those that `locate` computes for its node;
* `Says.find?_holds`: an error of `find?` from a value of the document is true;
* `lookup?_eq_some`: `lookup?` finds what `find?` finds; `lookup?_says`: the node found says what the content has at the
  end of the path (`Doc.walk`); `lookup?_eq_none_iff`: it finds a node wherever the content has something there;
* `decodeAt?_none`, `decodeAt?_ok`, `decodeAt?_exists`, `decodeAt?_error`: the same for `decodeAt?`, which is `decode?` at the end of the
  path.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Kinds

public section

namespace JsonLib

open JsonSpec Internal

namespace Doc

variable {d : Doc} {n m : d.Node} {c : Content}

/-! ## The values of a document are closed under `find?` -/

namespace IsValue

theorem at? (hn : d.IsValue n) {i : Nat} (h : n.at? i = .ok (some m)) : d.IsValue m := by
  obtain ⟨_, hl⟩ := hn
  obtain ⟨⟨c, hc⟩, _⟩ := hl.pathTo
  have hk : ∃ cs, c = .array cs := by
    have := hc.code
    unfold Node.at? at h
    split at h
    · next hk =>
      rw [hk] at this
      cases c with
      | array cs => exact ⟨cs, rfl⟩
      | bool b => cases b <;> cases this
      | _ => cases this
    · cases h
  obtain ⟨cs, rfl⟩ := hk
  obtain ⟨ns, hns, hsz, _⟩ := hc.elems?
  have hi : i < ns.size := by
    apply Classical.byContradiction; intro hi
    rw [(hc.at? i).1 (by omega)] at h; cases h
  rw [Node.at?_elems hns i hi] at h
  cases h
  exact IsValue.element ⟨_, hl⟩ hns (Array.getElem_mem hi)

theorem get? (hn : d.IsValue n) {k : String} (h : n.get? k = .ok (some m)) : d.IsValue m := by
  have hk : ∃ ms, n.allMembers? = .ok ms := by
    rw [allMembers?_starts]
    by_cases hk : n.code = kObject
    · exact ⟨_, ite_eq_left hk⟩
    · rw [Node.get?, Node.foldMembers, ite_eq_right hk] at h; cases h
  obtain ⟨ms, hms⟩ := hk
  obtain ⟨v, hv, rfl, _⟩ := Node.get?_member hms h
  exact hn.value hms hv

/-- What `find?` finds from a value of the document is a value of the document. -/
theorem find? (hn : d.IsValue n) {path : Array PathSegment} (hm : n.find? path = .ok (some m)) : d.IsValue m := by
  suffices ∀ (l : List PathSegment) {m : d.Node}, n.find? l.reverse.toArray = .ok (some m) → d.IsValue m by
    exact this path.toList.reverse (by simpa using hm)
  intro l
  induction l with
  | nil => intro m h; cases h; exact hn
  | cons s l ih =>
    intro m h
    have e : (s :: l).reverse.toArray = l.reverse.toArray.push s := by simp
    rw [e, Node.find?_push] at h
    cases hq : n.find? l.reverse.toArray with
    | error e => rw [hq] at h; cases h
    | ok x =>
      rw [hq] at h
      cases x with
      | none => cases h
      | some q =>
        have hv := ih hq
        cases s with
        | index i => exact hv.at? (show q.at? i = _ from h)
        | name k => exact hv.get? (show q.get? k = _ from h)

end IsValue

namespace Node

/-! ## `decode?` -/

/-- `decode?` is the reader, with the error located. -/
theorem decode?_eq {α : Type} [FromJson α] : n.decode? α = (FromJson.read n).mapError (·.locate) := by
  unfold decode?
  cases FromJson.read (α := α) n <;> rfl

/-- `Doc.decode?` reads the root. -/
theorem _root_.JsonLib.Doc.decode?_eq_root {α : Type} [FromJson α] : d.decode? α = d.root.decode? α := rfl

/-- What `decode?` returns is right for what the node says. -/
theorem decode?_ok {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) {x : α}
    (hx : n.decode? α = .ok x) : Means d.options c x := by
  unfold decode? at hx
  split at hx
  · next y hy => cases hx; exact FromJsonSpec.reads_ok h hy
  · cases hx

/-- `decode?` returns something wherever something is right, if the integers of the document are written as the option
`integers` asks. -/
theorem decode?_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) (hp : d.PlainIntegers)
    (hx : ∃ x : α, Means d.options c x) : ∃ x : α, n.decode? α = .ok x := by
  obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists h hp hx
  exact ⟨x, by unfold decode?; rw [hx]⟩

/-- An error of `decode?` on a value of the document is true of a node of the document, and its path and position are
those of this node (`Error.locate`; `Leads.locate_value` and `locate_position` say what they are). -/
theorem decode?_error {α : Type} [FromJson α] [FromJsonErrors α] (h : n.Says c) (hn : d.IsValue n) {e : DecodeError}
    (he : n.decode? α = .error e) : ∃ e' : d.Error, e = e'.locate ∧ e'.Holds := by
  unfold decode? at he
  split at he
  · cases he
  · next e' h' => cases he; exact ⟨e', rfl, FromJsonErrors.read_error h hn h'⟩

/-! ## `Answers`, unpacked -/

/-- `find?` finds a node exactly where the content has something, and the node says it. -/
theorem answers_some {y : Option (Option Content)} :
    Answers (.ok (some m)) y ↔ ∃ c', y = some (some c') ∧ m.Says c' := by
  rcases y with _ | _ | c' <;> simp [Answers]

/-- `find?` finds nothing exactly where the content has nothing. -/
theorem answers_none {y : Option (Option Content)} : Answers (d := d) (.ok none) y ↔ y = some none := by
  rcases y with _ | _ | c' <;> simp [Answers]

/-- `find?` gives an error exactly where the path does not fit the content. -/
theorem answers_error {e : d.Error} {y : Option (Option Content)} : Answers (.error e) y ↔ y = none := by
  rcases y with _ | _ | c' <;> simp [Answers]

/-! ## The errors of `find?` -/

/-- An error of `find?` from a value of the document is true. -/
theorem Says.find?_holds (h : n.Says c) (hn : d.IsValue n) {path : Array PathSegment} {e : d.Error}
    (he : n.find? path = .error e) : e.Holds := by
  suffices ∀ (l : List PathSegment) {e : d.Error}, n.find? l.reverse.toArray = .error e → e.Holds by
    exact this path.toList.reverse (by simpa using he)
  intro l
  induction l with
  | nil => intro e h; cases h
  | cons s l ih =>
    intro e he
    have eq : (s :: l).reverse.toArray = l.reverse.toArray.push s := by simp
    rw [eq, find?_push] at he
    cases hq : n.find? l.reverse.toArray with
    | error e0 => rw [hq] at he; cases he; exact ih hq
    | ok x =>
      rw [hq] at he
      cases x with
      | none => cases he
      | some q =>
        have hv := hn.find? hq
        have ha := h.find? l.reverse.toArray
        rw [hq] at ha
        obtain ⟨c', -, hs⟩ := answers_some.1 ha
        cases s with
        | name k => exact hs.get?_holds hv (show q.get? k = _ from he)
        | index i =>
          have he' : q.at? i = .error e := he
          unfold Node.at? at he'
          split at he'
          · cases he'
          · next hk => exact wrongType_holds hv (hs.not_named hk (by simp)) he'

/-! ## `lookup?` -/

/-- `lookup?` finds exactly what `find?` finds. -/
theorem lookup?_eq_some {path : Array PathSegment} : n.lookup? path = some m ↔ n.find? path = .ok (some m) := by
  unfold lookup?
  cases n.find? path with
  | ok x => cases x <;> simp
  | error e => simp

/-- The node that `lookup?` finds says what the content has at the end of the path. -/
theorem lookup?_says (h : n.Says c) {path : Array PathSegment} (hm : n.lookup? path = some m) :
    ∃ c', d.walk path.toList c = some (some c') ∧ m.Says c' := by
  have ha := h.find? path
  rw [lookup?_eq_some.1 hm] at ha
  exact answers_some.1 ha

/-- `lookup?` gives `none` exactly where the content has nothing at the end of the path, or the path does not fit it. -/
theorem lookup?_eq_none_iff (h : n.Says c) {path : Array PathSegment} :
    n.lookup? path = none ↔ ∀ c', d.walk path.toList c ≠ some (some c') := by
  have ha := h.find? path
  unfold lookup?
  revert ha
  cases n.find? path with
  | error e => intro ha; rw [answers_error.1 ha]; simp
  | ok x =>
    cases x with
    | none => intro ha; rw [answers_none.1 ha]; simp
    | some m => intro ha; obtain ⟨c', hw, -⟩ := answers_some.1 ha; simp [hw]

/-! ## `decodeAt?` -/

/-- `decodeAt?` is `decode?` at the end of the path. -/
theorem decodeAt?_some {α : Type} [FromJson α] {path : Array PathSegment} {x : α} :
    n.decodeAt? α path = .ok (some x) ↔ ∃ m, n.find? path = .ok (some m) ∧ m.decode? α = .ok x := by
  unfold decodeAt?
  split
  · next h => simp [h]
  · next m h =>
    simp only [h, Except.ok.injEq, Option.some.injEq, exists_eq_left']
    cases m.decode? α <;> simp [Except.map]
  · next e h => simp [h]

/-- `decodeAt?` gives `none` exactly where `find?` does. -/
theorem decodeAt?_none {α : Type} [FromJson α] {path : Array PathSegment} :
    n.decodeAt? α path = .ok none ↔ n.find? path = .ok none := by
  unfold decodeAt?
  split
  · next h => simp [h]
  · next m h =>
    simp only [h]
    cases m.decode? α <;> simp [Except.map]
  · next e h => simp [h]

/-- What `decodeAt?` returns is right for what the content has at the end of the path. -/
theorem decodeAt?_ok {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) {path : Array PathSegment}
    {x : α} (hx : n.decodeAt? α path = .ok (some x)) :
    ∃ c', d.walk path.toList c = some (some c') ∧ Means d.options c' x := by
  obtain ⟨m, hm, hd⟩ := decodeAt?_some.1 hx
  obtain ⟨c', hw, hs⟩ := lookup?_says h (lookup?_eq_some.2 hm)
  exact ⟨c', hw, decode?_ok hs hd⟩

/-- `decodeAt?` gives `none` exactly where the content has nothing at the end of the path. -/
theorem decodeAt?_none_iff {α : Type} [FromJson α] (h : n.Says c) {path : Array PathSegment} :
    n.decodeAt? α path = .ok none ↔ d.walk path.toList c = some none := by
  rw [decodeAt?_none]
  have ha := h.find? path
  revert ha
  cases n.find? path with
  | error e => intro ha; rw [answers_error.1 ha]; simp
  | ok x =>
    cases x with
    | none => intro ha; rw [answers_none.1 ha]; simp
    | some m => intro ha; obtain ⟨c', hw, -⟩ := answers_some.1 ha; simp [hw]

/-- `decodeAt?` returns something wherever the content has something at the end of the path and something is right for it, if
the integers of the document are written as the option `integers` asks. -/
theorem decodeAt?_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) (hp : d.PlainIntegers) {path : Array PathSegment}
    {c' : Content} (hw : d.walk path.toList c = some (some c')) (hx : ∃ x : α, Means d.options c' x) :
    ∃ x : α, n.decodeAt? α path = .ok (some x) := by
  have ha := h.find? path
  rw [hw] at ha
  revert ha
  cases hf : n.find? path with
  | error e => intro ha; cases answers_error.1 ha
  | ok y =>
    cases y with
    | none => intro ha; cases answers_none.1 ha
    | some m =>
      intro ha
      obtain ⟨_, he, hs⟩ := answers_some.1 ha
      cases he
      obtain ⟨x, hx⟩ := decode?_exists hs hp hx
      exact ⟨x, decodeAt?_some.2 ⟨m, hf, hx⟩⟩

/-- An error of `decodeAt?` from a value of the document is true of a node of the document: an error of `find?` on the way,
or of `decode?` at the end of the path. It is located as `locate` does. -/
theorem decodeAt?_error {α : Type} [FromJson α] [FromJsonErrors α] (h : n.Says c) (hn : d.IsValue n)
    {path : Array PathSegment} {e : DecodeError} (he : n.decodeAt? α path = .error e) :
    ∃ e' : d.Error, e = e'.locate ∧ e'.Holds := by
  unfold decodeAt? at he
  split at he
  · cases he
  · next m hm =>
    cases hd : m.decode? α with
    | ok x => rw [hd] at he; cases he
    | error e2 =>
      rw [hd] at he
      cases he
      obtain ⟨c', _, hs⟩ := lookup?_says h (lookup?_eq_some.2 hm)
      exact decode?_error hs (hn.find? hm) hd
  · next e' hf => cases he; exact ⟨e', rfl, h.find?_holds hn hf⟩

end Node

end Doc

end JsonLib
