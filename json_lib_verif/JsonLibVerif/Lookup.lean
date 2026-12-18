/-
# Typed data from a node, and lookups by a path

`Doc.Node.decode?` reads typed data from any node, `Doc.Node.lookup?` and `Doc.Node.value?` look up a path. They are made of
`FromJson.read` and `find?`, so what is proved of those carries over, for every node that says a content (`Says`):

* `decode?_ok`, `decode?_exists`: what `decode?` returns is right for the content (`Means`), and something is returned
  wherever something is right; `decode?_error`: for a value of the document, an error is true (`Doc.Error.Holds`), and its
  path and position are those that `locate` computes for its node;
* `lookup?_eq_some`: `lookup?` finds what `find?` finds; `lookup?_says`: the node found says what the content has at the
  end of the path (`Doc.walk`);
* `value?_none`, `value?_ok`, `value?_exists`, `value?_error`: the same for `value?`, which is `decode?` at the end of the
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

/-- `decode?` returns something wherever something is right. -/
theorem decode?_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c)
    (hx : ∃ x : α, Means d.options c x) : ∃ x : α, n.decode? α = .ok x := by
  obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists h hx
  exact ⟨x, by unfold decode?; rw [hx]⟩

/-- An error of `decode?` on a value of the document is true of a node of the document, and its path and position are
those of this node (`Error.locate`; `Leads.locate_value` and `locate_position` say what they are). -/
theorem decode?_error {α : Type} [FromJson α] [FromJsonErrors α] (h : n.Says c) (hn : d.IsValue n) {e : DecodeError}
    (he : n.decode? α = .error e) : ∃ e' : d.Error, e = e'.locate ∧ e'.Holds := by
  unfold decode? at he
  split at he
  · cases he
  · next e' h' => cases he; exact ⟨e', rfl, FromJsonErrors.read_error h hn h'⟩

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
  revert ha
  cases d.walk path.toList c with
  | none => intro ha; exact ha.elim
  | some x =>
    cases x with
    | none => intro ha; exact ha.elim
    | some c' => intro ha; exact ⟨c', rfl, ha⟩

/-! ## `value?` -/

/-- `value?` is `decode?` at the end of the path. -/
theorem value?_some {α : Type} [FromJson α] {path : Array PathSegment} {x : α} :
    n.value? α path = .ok (some x) ↔ ∃ m, n.find? path = .ok (some m) ∧ m.decode? α = .ok x := by
  unfold value?
  split
  · next h => simp [h]
  · next m h =>
    simp only [h, Except.ok.injEq, Option.some.injEq, exists_eq_left']
    cases m.decode? α <;> simp [Except.map]
  · next e h => simp [h]

/-- `value?` gives `none` exactly where `find?` does. -/
theorem value?_none {α : Type} [FromJson α] {path : Array PathSegment} :
    n.value? α path = .ok none ↔ n.find? path = .ok none := by
  unfold value?
  split
  · next h => simp [h]
  · next m h =>
    simp only [h]
    cases m.decode? α <;> simp [Except.map]
  · next e h => simp [h]

/-- What `value?` returns is right for what the content has at the end of the path. -/
theorem value?_ok {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) {path : Array PathSegment}
    {x : α} (hx : n.value? α path = .ok (some x)) :
    ∃ c', d.walk path.toList c = some (some c') ∧ Means d.options c' x := by
  obtain ⟨m, hm, hd⟩ := value?_some.1 hx
  obtain ⟨c', hw, hs⟩ := lookup?_says h (lookup?_eq_some.2 hm)
  exact ⟨c', hw, decode?_ok hs hd⟩

/-- `value?` gives `none` exactly where the content has nothing at the end of the path. -/
theorem value?_none_iff {α : Type} [FromJson α] (h : n.Says c) {path : Array PathSegment} :
    n.value? α path = .ok none ↔ d.walk path.toList c = some none := by
  rw [value?_none]
  have ha := h.find? path
  revert ha
  cases n.find? path with
  | error e => cases d.walk path.toList c <;> simp [Answers]
  | ok x =>
    cases x with
    | none =>
      cases hw : d.walk path.toList c with
      | none => simp [Answers]
      | some y => cases y <;> simp [Answers]
    | some m =>
      cases hw : d.walk path.toList c with
      | none => simp [Answers]
      | some y => cases y <;> simp [Answers]

/-- `value?` returns something wherever the content has something at the end of the path and something is right for it. -/
theorem value?_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) {path : Array PathSegment}
    {c' : Content} (hw : d.walk path.toList c = some (some c')) (hx : ∃ x : α, Means d.options c' x) :
    ∃ x : α, n.value? α path = .ok (some x) := by
  have ha := h.find? path
  rw [hw] at ha
  revert ha
  cases hf : n.find? path with
  | error e => intro ha; exact ha.elim
  | ok y =>
    cases y with
    | none => intro ha; exact ha.elim
    | some m =>
      intro ha
      obtain ⟨x, hx⟩ := decode?_exists ha hx
      exact ⟨x, value?_some.2 ⟨m, hf, hx⟩⟩

/-- An error of `value?` from a value of the document is an error of `find?`, or else true of a node of the document; it is
located as `locate` does. -/
theorem value?_error {α : Type} [FromJson α] [FromJsonErrors α] (h : n.Says c) (hn : d.IsValue n)
    {path : Array PathSegment} {e : DecodeError} (he : n.value? α path = .error e) :
    ∃ e' : d.Error, e = e'.locate ∧ (n.find? path = .error e' ∨ e'.Holds) := by
  unfold value? at he
  split at he
  · cases he
  · next m hm =>
    cases hd : m.decode? α with
    | ok x => rw [hd] at he; cases he
    | error e2 =>
      rw [hd] at he
      cases he
      obtain ⟨c', _, hs⟩ := lookup?_says h (lookup?_eq_some.2 hm)
      obtain ⟨e', rfl, ht⟩ := decode?_error hs (hn.find? hm) hd
      exact ⟨e', rfl, .inr ht⟩
  · next e' hf => cases he; exact ⟨e', rfl, .inl hf⟩

end Node

end Doc

end JsonLib
