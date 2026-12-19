/-
# The path and the position of an error

`Doc.Leads path m`: going down from the root by the numbers and names in `path` one comes to the value `m`. A name is written
in a path as errors show it, each lone surrogate as U+FFFD (`shown`).

* `locate_value`, `locate_name`: the path that `Error.locate` computes is the one that leads to the node of the error,
  or if this is a name, to its object;
* `Reached.find?_locate`: a node that was reached by `find?`, `get?`, `at?` or `elems?` is found again by `find?` with this
  path;
* `Leads.of_find?`: what `find?` finds with a path is a value with this path. If names are repeated, it need not be the
  node of the error: it is in the member that the option `repeatedNames` keeps, and if this one has no such place, `find?`
  finds nothing;
* `locate_position`: the position is that of the text of the node.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Source

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

/-- A string of code units as errors show it: each lone surrogate as U+FFFD. -/
@[expose] def shown (us : List UInt16) : String := String.ofList ((characters us).map (·.getD '�'))

section
variable {t : Array Nat} {T : List Char}

theorem EntryAt.after {p : Nat} {c : Content} (h : EntryAt T (unpack t) (2 * p) c) (k : Nat) :
    Internal.after t p = p + (nodesOf k c).length ∧ p < t.size := by
  obtain ⟨es, hl, h⟩ := h
  have h1 := after_eq h hl
  have h2 := (walk_lists h hl k).1
  have h3 := (entryAt_prefix hl (i := 0) (by have := h.two_le; omega)).1
  rw [size_unpack] at h3
  omega

/-- The search among the elements of an array for the one that contains the entry `e`. -/
theorem child_starts {e stop : Nat} : ∀ (j : Nat) {p i fuel : Nat} (hj : j < (starts t p stop).length), t.size - p ≤ fuel →
    (starts t p stop)[j] ≤ e → e < Internal.after t (starts t p stop)[j] →
    Doc.pathTo.child e (Internal.after t) p i fuel = (i + j, (starts t p stop)[j]) := by
  intro j
  induction j with
  | zero =>
    intro p i fuel hj hf h1 h2
    have e0 : ∃ r, starts t p stop = p :: r ∧ p < t.size := by
      rw [starts] at hj ⊢
      split at hj
      · split at hj
        · next h h' => rw [ite_eq_left h, dite_eq_left h']; exact ⟨_, rfl, h'.2⟩
        · cases hj
      · cases hj
    obtain ⟨r, e0, hp⟩ := e0
    simp only [e0, List.getElem_cons_zero] at h2 ⊢
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Doc.pathTo.child, h2, ite_true, Nat.add_zero]
  | succ j ih =>
    intro p i fuel hj hf h1 h2
    have e0 : starts t p stop = p :: starts t (Internal.after t p) stop ∧ p < Internal.after t p ∧ p < t.size := by
      rw [starts] at hj
      split at hj
      · split at hj
        · next h h' => rw [starts, ite_eq_left h, dite_eq_left h']; exact ⟨rfl, h'⟩
        · cases hj
      · cases hj
    obtain ⟨e0, hp, hp'⟩ := e0
    simp only [e0, List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at h1 h2 hj ⊢
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := le_starts _ (List.getElem_mem hj)
    rw [Doc.pathTo.child]
    simp only
    rw [ite_eq_right (by omega), ih hj (by omega) h1 h2]
    congr 1; omega

/-- The same among the members of an object; the entry is that of the name, or is in the value. -/
theorem child_memberStarts {e stop : Nat} : ∀ (j : Nat) {p i fuel : Nat} (hj : j < (memberStarts t p stop).length),
    t.size - p ≤ fuel → (memberStarts t p stop)[j] ≤ e → e < Internal.after t ((memberStarts t p stop)[j] + 1) →
    Doc.pathTo.child e (fun q => Internal.after t (q + 1)) p i fuel = (i + j, (memberStarts t p stop)[j]) := by
  intro j
  induction j with
  | zero =>
    intro p i fuel hj hf h1 h2
    have e0 : ∃ r, memberStarts t p stop = p :: r ∧ p < t.size := by
      rw [memberStarts] at hj ⊢
      split at hj
      · split at hj
        · next h h' => rw [ite_eq_left h, dite_eq_left h']; exact ⟨_, rfl, h'.2⟩
        · cases hj
      · cases hj
    obtain ⟨r, e0, hp⟩ := e0
    simp only [e0, List.getElem_cons_zero] at h2 ⊢
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Doc.pathTo.child, h2, ite_true, Nat.add_zero]
  | succ j ih =>
    intro p i fuel hj hf h1 h2
    have e0 : memberStarts t p stop = p :: memberStarts t (Internal.after t (p + 1)) stop ∧
        p < Internal.after t (p + 1) ∧ p < t.size := by
      rw [memberStarts] at hj
      split at hj
      · split at hj
        · next h h' => rw [memberStarts, ite_eq_left h, dite_eq_left h']; exact ⟨rfl, h'⟩
        · cases hj
      · cases hj
    obtain ⟨e0, hp, hp'⟩ := e0
    simp only [e0, List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at h1 h2 hj ⊢
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := le_memberStarts _ (List.getElem_mem hj)
    rw [Doc.pathTo.child]
    simp only
    rw [ite_eq_right (by omega), ih hj (by omega) h1 h2]
    congr 1; omega

/-- An element of an array has its entries among those of the array. -/
theorem element_range {p : Nat} {c : Content} (h : EntryAt T (unpack t) (2 * p) c) (hc : kindAt t p = kArray) {q : Nat}
    (hq : q ∈ starts t (p + 1) (stopAt t p)) :
    p + 1 ≤ q ∧ q < Internal.after t q ∧ Internal.after t q ≤ Internal.after t p ∧ ∃ x, EntryAt T (unpack t) (2 * q) x := by
  obtain ⟨es, hl, he⟩ := id h
  obtain ⟨_, h1, _⟩ := walk_children he hl 0
  obtain ⟨L₁, L₂, x, h2, h3, h4⟩ := h1 (h.code.symm.trans ((kindAt_eq t p).symm.trans hc)) q hq
  have h5 := (h.after 0).1
  have h6 := (h4.after 1).1
  have h7 := congrArg List.length h2
  have h8 : 0 < (nodesOf 1 x).length := by cases x <;> simp [nodesOf]
  simp only [List.length_append] at h7
  simp only [Nat.zero_add] at h7
  exact ⟨le_starts q hq, by omega, by omega, x, h4⟩

/-- The same for a member of an object. -/
theorem member_range {p : Nat} {c : Content} (h : EntryAt T (unpack t) (2 * p) c) (hc : kindAt t p = kObject) {q : Nat}
    (hq : q ∈ memberStarts t (p + 1) (stopAt t p)) :
    p + 1 ≤ q ∧ q + 1 < Internal.after t (q + 1) ∧ Internal.after t (q + 1) ≤ Internal.after t p ∧
      (∃ us, StringIn T (unpack t) (2 * q) us) ∧ ∃ x, EntryAt T (unpack t) (2 * (q + 1)) x := by
  obtain ⟨es, hl, he⟩ := id h
  obtain ⟨_, _, h1⟩ := walk_children he hl 0
  obtain ⟨L₁, L₂, us, x, h2, h3, h3', h4⟩ := h1 (h.code.symm.trans ((kindAt_eq t p).symm.trans hc)) q hq
  have h5 := (h.after 0).1
  have h6 := (h4.after 1).1
  have h7 := congrArg List.length h2
  have h8 : 0 < (nodesOf 1 x).length := by cases x <;> simp [nodesOf]
  simp only [List.length_append, List.length_cons, Nat.zero_add] at h7
  exact ⟨le_memberStarts q hq, by omega, by omega, ⟨us, h3'⟩, x, h4⟩

end

end Internal

/-! ## Paths -/

/-- `d.Leads path m`: from the root one comes to the value `m` by the numbers and names in `path`. All elements and
members count, whatever the option for repeated names. -/
inductive Doc.Leads (d : Doc) : Array PathSegment → d.Node → Prop
  | root : d.Leads #[] d.root
  | element {path : Array PathSegment} {n : d.Node} {ns : Array d.Node} (h : d.Leads path n) (hn : n.elems? = .ok ns)
      (i : Nat) (hi : i < ns.size) : d.Leads (path.push (.index i)) ns[i]
  | member {path : Array PathSegment} {n : d.Node} {ms : Array (d.Node × d.Node)} (h : d.Leads path n)
      (hn : n.allMembers? = .ok ms) {m : d.Node × d.Node} (hm : m ∈ ms) {us : List UInt16} (hs : m.1.SaysString us) :
      d.Leads (path.push (.name (shown us))) m.2

namespace Doc

variable {d : Doc}

theorem Node.name_shown {m : d.Node} {us : List UInt16} (h : m.SaysString us) :
    (Internal.string? d.bytes true (m.start + 1).toUSize m.second).getD "" = shown us := by
  obtain ⟨T, hT, h⟩ := h
  have := string?_eq h d.small hT true
  rw [charsOf_true] at this
  rw [m.start_eq, Node.second_eq h.kind]
  exact (congrArg (·.getD "") this).trans rfl

/-- The search for the entry `e` goes down to the value that contains it. -/
theorem Leads.pathTo {path : Array PathSegment} {m : d.Node} (h : d.Leads path m) :
    (∃ c, m.Says c) ∧ ∀ e, m.slot ≤ e → e < Internal.after d.packed m.slot → ∃ fuel, d.packed.size ≤ fuel + m.slot ∧
      d.pathTo e 0 #[] d.packed.size = d.pathTo e m.slot path fuel := by
  induction h with
  | root => exact ⟨d.exists_root_says, fun e _ _ => ⟨d.packed.size, Nat.le_refl _, rfl⟩⟩
  | @element path n ns _ hn i hi ih =>
    obtain ⟨⟨c, T, hT, hc⟩, ih⟩ := ih
    obtain ⟨hk, rfl⟩ := Node.elems?_code hn
    have hi' : i < (starts d.packed (n.slot + 1) n.stopSlot).length := by simpa using hi
    obtain ⟨h1, h2, h3, x, hx⟩ := element_range hc hk (List.getElem_mem hi')
    have hp := (hc.after 0).2
    simp only [List.getElem_toArray, List.getElem_map, node_slot]
    refine ⟨⟨x, T, hT, hx⟩, fun e h4 h5 => ?_⟩
    obtain ⟨fuel, h6, h7⟩ := ih e (by omega) (by omega)
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨fuel, by omega, ?_⟩
    have hch := child_starts (e := e) i (i := 0) (fuel := d.packed.size) hi' (by omega) h4 h5
    rw [h7, Doc.pathTo]
    simp only
    rw [ite_eq_right (by omega), ite_eq_left (show Node.code (d := d) (Internal.node d n.slot) = kArray from hk)]
    show (match Doc.pathTo.child e (Internal.after d.packed) (n.slot + 1) 0 d.packed.size with | (i, q) => _) = _
    rw [hch, Nat.zero_add]
  | @member path n ms _ hn m hm us hs ih =>
    obtain ⟨⟨c, T, hT, hc⟩, ih⟩ := ih
    obtain ⟨hk, rfl⟩ := Node.allMembers?_code hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
    obtain ⟨h1, h2, h3, _, x, hx⟩ := member_range hc hk hq
    have hp := (hc.after 0).2
    refine ⟨⟨x, T, hT, hx⟩, fun e h4 h5 => ?_⟩
    have h4 : q + 1 ≤ e := h4
    have h5 : e < Internal.after d.packed (q + 1) := h5
    obtain ⟨fuel, h6, h7⟩ := ih e (by omega) (by omega)
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨fuel, by show _ ≤ fuel + (q + 1); omega, ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
    have hch := child_memberStarts (e := e) j (i := 0) (fuel := d.packed.size) hj (by omega) (by omega) h5
    have hk' : Node.code (d := d) (Internal.node d n.slot) = kObject := hk
    rw [h7, Doc.pathTo]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by rw [hk']; decide), ite_eq_left hk']
    show (match Doc.pathTo.child e (fun q => Internal.after d.packed (q + 1)) (n.slot + 1) 0 d.packed.size with | (_, q) => _) = _
    rw [hch]
    simp only
    rw [ite_eq_right (by omega), ← Node.name_shown hs]
    rfl

/-- **The path of an error at a value** leads from the root to this value. -/
theorem Leads.locate_value {path : Array PathSegment} {m : d.Node} (h : d.Leads path m) (k : DecodeError.Kind) :
    (Error.locate ⟨m, k⟩).path = path := by
  obtain ⟨⟨c, T, hT, hc⟩, h⟩ := h.pathTo
  have h1 := hc.after 0
  have h2 : 0 < (nodesOf 0 c).length := by cases c <;> simp [nodesOf]
  obtain ⟨fuel, _, h3⟩ := h m.slot (Nat.le_refl _) (by omega)
  show d.pathTo m.slot 0 #[] d.packed.size = path
  rw [h3]
  cases fuel with
  | zero => rfl
  | succ fuel => rw [Doc.pathTo]; simp only [Nat.le_refl, ite_true]

/-- **The path of an error at a name** leads from the root to the object that has a member with this name. -/
theorem Leads.locate_name {path : Array PathSegment} {n : d.Node} (h : d.Leads path n) {ms : Array (d.Node × d.Node)}
    (hn : n.allMembers? = .ok ms) {m : d.Node × d.Node} (hm : m ∈ ms) (k : DecodeError.Kind) :
    (Error.locate ⟨m.1, k⟩).path = path := by
  obtain ⟨⟨c, T, hT, hc⟩, h⟩ := h.pathTo
  obtain ⟨hk, rfl⟩ := Node.allMembers?_code hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
  obtain ⟨h1, h2, h3, _⟩ := member_range hc hk hq
  have hp := (hc.after 0).2
  obtain ⟨fuel, h6, h7⟩ := h q (by omega) (by omega)
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  show d.pathTo q 0 #[] d.packed.size = path
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  have hch := child_memberStarts (e := (memberStarts d.packed (n.slot + 1) n.stopSlot)[j]) j (i := 0)
    (fuel := d.packed.size) hj (by omega) (Nat.le_refl _) (Nat.lt_trans (by omega) h2)
  have hk' : Node.code (d := d) (Internal.node d n.slot) = kObject := hk
  rw [h7, Doc.pathTo]
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by rw [hk']; decide), ite_eq_left hk']
  rw [hch]
  exact ite_eq_left (by omega)

theorem Leads.name {path : Array PathSegment} {n : d.Node} (hl : d.Leads path n) {ms : Array (d.Node × d.Node)}
    (hn : n.allMembers? = .ok ms) {m : d.Node × d.Node} (hm : m ∈ ms) : ∃ us, m.1.SaysString us := by
  obtain ⟨⟨c, T, hT, hc⟩, _⟩ := hl.pathTo
  obtain ⟨hk, rfl⟩ := Node.allMembers?_code hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
  obtain ⟨_, _, _, ⟨us, hu⟩, _⟩ := member_range hc hk hq
  exact ⟨us, T, hT, hu⟩

/-- Every node of the document is a value to which a path leads, or the name of a member of such a value. -/
theorem Contains.leads {k : Nat} {m : d.Node} (h : d.Contains k m) : (∃ path, d.Leads path m) ∨
    ∃ path n ms v, d.Leads path n ∧ n.allMembers? = .ok ms ∧ (m, v) ∈ ms := by
  induction h with
  | root => exact .inl ⟨_, .root⟩
  | @element k n m ns _ hn hm ih =>
    rcases ih with ⟨path, hl⟩ | ⟨path, n', ms, v, hl, hn', hm'⟩
    · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hm
      exact .inl ⟨_, hl.element hn i hi⟩
    · obtain ⟨us, hu⟩ := hl.name hn' hm'
      have := (Node.elems?_code hn).1
      rw [hu.code] at this; cases this
  | @name k n m ms _ hn hm ih =>
    rcases ih with ⟨path, hl⟩ | ⟨path, n', ms', v, hl, hn', hm'⟩
    · exact .inr ⟨path, n, ms, m.2, hl, hn, hm⟩
    · obtain ⟨us, hu⟩ := hl.name hn' hm'
      have := (Node.allMembers?_code hn).1
      rw [hu.code] at this; cases this
  | @value k n m ms _ hn hm ih =>
    rcases ih with ⟨path, hl⟩ | ⟨path, n', ms', v, hl, hn', hm'⟩
    · obtain ⟨us, hu⟩ := hl.name hn hm
      exact .inl ⟨_, hl.member hn hm hu⟩
    · obtain ⟨us, hu⟩ := hl.name hn' hm'
      have := (Node.allMembers?_code hn).1
      rw [hu.code] at this; cases this

/-- The path is as long as the value is deep. -/
theorem Leads.depth {path : Array PathSegment} {m : d.Node} (h : d.Leads path m) : d.Contains path.size m := by
  induction h with
  | root => exact .root
  | element _ hn i hi ih => rw [Array.size_push]; exact ih.element hn (Array.getElem_mem hi)
  | member _ hn hm _ ih => rw [Array.size_push]; exact ih.value hn hm

theorem Leads.contains {path : Array PathSegment} {m : d.Node} (h : d.Leads path m) : ∃ k, d.Contains k m := ⟨_, h.depth⟩

theorem Contains.depth_unique {k k' : Nat} {m : d.Node} (h : d.Contains k m) (h' : d.Contains k' m) : k = k' := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  obtain ⟨i, _, h1, h2⟩ := h.index hc
  obtain ⟨j, _, h3, h4⟩ := h'.index hc
  cases show i = j by omega
  exact h2.symm.trans h4

/-- The node `m` is a value of the document, and not the name of a member: a path leads to it. -/
@[expose] def IsValue (d : Doc) (m : d.Node) : Prop := ∃ path, d.Leads path m

namespace IsValue

variable {n : d.Node}

theorem root : d.IsValue d.root := ⟨_, .root⟩

theorem contains : d.IsValue n → ∃ k, d.Contains k n := fun ⟨_, h⟩ => h.contains

theorem element {ns : Array d.Node} {m : d.Node} : d.IsValue n → n.elems? = .ok ns → m ∈ ns → d.IsValue m := by
  rintro ⟨_, h⟩ hn hm
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hm
  exact ⟨_, h.element hn i hi⟩

theorem value {ms : Array (d.Node × d.Node)} {m : d.Node × d.Node} :
    d.IsValue n → n.allMembers? = .ok ms → m ∈ ms → d.IsValue m.2 := by
  rintro ⟨_, h⟩ hn hm
  obtain ⟨_, hu⟩ := h.name hn hm
  exact ⟨_, h.member hn hm hu⟩

theorem name {ms : Array (d.Node × d.Node)} {m : d.Node × d.Node} :
    d.IsValue n → n.allMembers? = .ok ms → m ∈ ms → ∃ k, d.Contains k m.1 :=
  fun ⟨_, h⟩ hn hm => ⟨_, h.depth.name hn hm⟩

/-- **A value is not a name**, though a name is a string for every accessor (`Node.SaysString.says`). Both would have the path
of the object, but the value would be less deep. -/
theorem ne_name {v : d.Node} (hv : d.IsValue v) {k : Nat} (h : d.Contains k n) {ms : Array (d.Node × d.Node)}
    (hn : n.allMembers? = .ok ms) {m : d.Node × d.Node} (hm : m ∈ ms) : v ≠ m.1 := by
  rintro rfl
  obtain ⟨path, hv⟩ := hv
  rcases h.leads with ⟨path', hl⟩ | ⟨_, _, _, _, hl, hn', hm'⟩
  · have e := (hv.locate_value .impossible).symm.trans (hl.locate_name hn hm .impossible)
    have := hv.depth.depth_unique (hl.depth.name hn hm)
    rw [e] at this; omega
  · obtain ⟨_, hu⟩ := hl.name hn' hm'
    have := (Node.allMembers?_code hn).1
    rw [hu.code] at this; cases this

end IsValue

/-! ## The path and `find?` -/

namespace Node

variable {n m : d.Node}

theorem find_starts : ∀ (i : Nat) {p : Nat} (hi : i < (starts d.packed p n.stopSlot).length),
    at?.find n p i = some (Internal.node d (starts d.packed p n.stopSlot)[i]) := by
  intro i
  induction i with
  | zero =>
    intro p hi
    rw [starts] at hi
    split at hi
    · next h =>
      split at hi
      · next h' =>
        have e : starts d.packed p n.stopSlot = p :: starts d.packed (Internal.after d.packed p) n.stopSlot := by
          rw [starts, ite_eq_left h, dite_eq_left h']
        simp only [e, List.getElem_cons_zero]
        rw [at?.find.eq_def, ite_eq_left h]
      · cases hi
    · cases hi
  | succ i ih =>
    intro p hi
    rw [starts] at hi
    split at hi
    · next h =>
      split at hi
      · next h' =>
        have e : starts d.packed p n.stopSlot = p :: starts d.packed (Internal.after d.packed p) n.stopSlot := by
          rw [starts, ite_eq_left h, dite_eq_left h']
        simp only [e, List.getElem_cons_succ]
        rw [at?.find.eq_def, ite_eq_left h]
        exact ih (by simpa using hi)
      · cases hi
    · cases hi

/-- `at?` gives the nodes of `elems?`. -/
theorem at?_elems {ns : Array d.Node} (h : n.elems? = .ok ns) (i : Nat) (hi : i < ns.size) :
    n.at? i = .ok (some ns[i]) := by
  obtain ⟨hc, rfl⟩ := elems?_code h
  rw [Node.at?, ite_eq_left hc, find_starts i (by simpa using hi)]
  simp

/-- Every function that goes through the members sees those of `allMembers?`. -/
theorem foldMembers_all {ms : Array (d.Node × d.Node)} (h : n.allMembers? = .ok ms) {β : Type}
    (f : β → d.Node → d.Node → Except d.Error β) (x : β) :
    n.foldMembers f x = ms.toList.foldlM (fun x m => f x m.1 m.2) x := by
  obtain ⟨hc, rfl⟩ := allMembers?_code h
  rw [Node.foldMembers, ite_eq_left hc, entriesInside_eq, foldMembersFrom_starts _ (Nat.le_refl _), List.foldlM_map]

/-- `get?` gives the value of a member with this name. -/
theorem get?_member {ms : Array (d.Node × d.Node)} (h : n.allMembers? = .ok ms) {k : String}
    (hk : n.get? k = .ok (some m)) : ∃ v ∈ ms, v.2 = m ∧ v.1.isString k = true := by
  have key : ∀ {l : List (d.Node × d.Node)} {old p : Nat}, l.foldlM (pick k) old = .ok p →
      p = old ∨ ∃ v ∈ l, v.2.slot = p ∧ v.1.isString k = true := by
    intro l
    induction l with
    | nil => intro old p h; cases h; exact .inl rfl
    | cons v l ih =>
      intro old p h
      rw [List.foldlM_cons] at h
      have step : ∀ {p'}, pick k old v = .ok p' → p' = old ∨ p' = v.2.slot ∧ v.1.isString k = true := by
        intro p' h
        unfold pick at h
        split at h
        · next hv =>
          unfold choose at h
          split at h
          · cases h; exact .inr ⟨rfl, hv⟩
          · split at h <;> first | (cases h; exact .inl rfl) | (cases h; exact .inr ⟨rfl, hv⟩) | cases h
        · cases h; exact .inl rfl
      cases hp : pick k old v with
      | error e => rw [hp] at h; cases h
      | ok p' =>
        rw [hp] at h
        rcases ih (show l.foldlM (pick k) p' = _ from h) with rfl | ⟨w, hw, h1⟩
        · rcases step hp with rfl | ⟨h1, h2⟩
          · exact .inl rfl
          · exact .inr ⟨v, by simp, h1.symm, h2⟩
        · exact .inr ⟨w, by simp [hw], h1⟩
  have e : n.get? k = (ms.toList.foldlM (pick k) 0).map (ofEntry d) := by
    rw [Node.get?, foldMembers_all h]
    show (ms.toList.foldlM (pick k) 0).bind _ = _
    cases ms.toList.foldlM (pick k) 0 <;> rfl
  rw [e] at hk
  cases hp : ms.toList.foldlM (pick k) 0 with
  | error e => rw [hp] at hk; cases hk
  | ok p =>
    rw [hp] at hk
    have hk : ofEntry d p = some m := Except.ok.inj hk
    unfold ofEntry at hk
    split at hk
    · cases hk
    · next h0 =>
      cases hk
      rcases key hp with h1 | ⟨v, hv, h1, h2⟩
      · exact absurd h1 h0
      · exact ⟨v, by simpa using hv, by rw [← h1, node_eta], h2⟩

theorem shown_of_string {us : List UInt16} {k : String} (h : d.stringOf us = some k) : shown us = k := by
  have key : ∀ {l : List (Option Char)} {cs : List Char}, l.mapM id = some cs → l.map (·.getD '\uFFFD') = cs := by
    intro l
    induction l with
    | nil => intro cs h; cases h; rfl
    | cons x l ih =>
      intro cs h
      rw [List.mapM_cons] at h
      cases x with
      | none => cases h
      | some c =>
        cases hl : l.mapM id with
        | none => rw [hl] at h; cases h
        | some cs' => rw [hl] at h; cases h; rw [List.map_cons, ih hl]; rfl
  unfold stringOf at h
  split at h
  · exact Option.some.inj h
  · cases hl : (characters us).mapM id with
    | none => rw [hl] at h; cases h
    | some cs => rw [hl] at h; cases h; rw [shown, key hl]

theorem find?_push {path : Array PathSegment} {s : PathSegment} :
    n.find? (path.push s) = (n.find? path).bind (go · s) := by
  have e : ∀ path : Array PathSegment, n.find? path = path.toList.foldlM go (some n) := by
    intro path
    rw [Node.find?, ← Array.foldlM_toList]
    congr 1
  rw [e, e, Array.toList_push, List.foldlM_append]
  show Except.bind _ _ = _
  congr 1
  funext x
  rw [List.foldlM_cons]
  show Except.bind _ _ = _
  cases go x s <;> rfl

end Node

/-- What `find?` finds is at the end of a path with the same numbers and names. -/
theorem Leads.of_find? {path : Array PathSegment} {m : d.Node} (h : d.root.find? path = .ok (some m)) :
    d.Leads path m := by
  suffices ∀ (l : List PathSegment) {m : d.Node}, d.root.find? l.reverse.toArray = .ok (some m) →
      d.Leads l.reverse.toArray m by simpa using this path.toList.reverse (by simpa using h)
  intro l
  induction l with
  | nil => intro m h; cases h; exact .root
  | cons s l ih =>
    intro m h
    have e : (s :: l).reverse.toArray = l.reverse.toArray.push s := by simp
    rw [e] at h ⊢
    rw [Node.find?_push] at h
    cases hn : d.root.find? l.reverse.toArray with
    | error e => rw [hn] at h; cases h
    | ok x =>
      rw [hn] at h
      cases x with
      | none => cases h
      | some n =>
        have h : Node.go (some n) s = .ok (some m) := h
        have hl := ih hn
        obtain ⟨⟨c, hc⟩, _⟩ := hl.pathTo
        cases s with
        | index i =>
          have h : n.at? i = .ok (some m) := h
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
          exact hl.element hns i hi
        | name k =>
          have h : n.get? k = .ok (some m) := h
          have hk : ∃ ms, n.allMembers? = .ok ms := by
            rw [allMembers?_starts]
            by_cases hk : n.code = kObject
            · exact ⟨_, ite_eq_left hk⟩
            · rw [Node.get?, Node.foldMembers, ite_eq_right hk] at h; cases h
          obtain ⟨ms, hms⟩ := hk
          obtain ⟨v, hv, rfl, hvk⟩ := Node.get?_member hms h
          have hs : ∃ us, v.1.SaysString us := by
            obtain ⟨ms', e⟩ : ∃ ms', c = .object ms' := by
              have := hc.code.symm.trans (Node.allMembers?_code hms).1
              cases c with
              | object ms' => exact ⟨ms', rfl⟩
              | bool b => cases b <;> cases this
              | _ => cases this
            subst e
            obtain ⟨ms'', e, h1, h2⟩ := hc.allMembers?
            rw [hms] at e; cases e
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hv
            exact ⟨_, (h2 j hj (by omega)).1⟩
          obtain ⟨us, hus⟩ := hs
          have := hl.member hms hv hus
          rwa [Node.shown_of_string (hus.isString.1 hvk)] at this

/-- A node that the accessors give, starting from the root: the elements of arrays, and of the members of an object those
that the option for repeated names keeps. -/
inductive Reached (d : Doc) : d.Node → Prop
  | root : d.Reached d.root
  | elems? {n m : d.Node} {ns : Array d.Node} (h : d.Reached n) (hn : n.elems? = .ok ns) (hm : m ∈ ns) : d.Reached m
  | at? {n m : d.Node} {i : Nat} (h : d.Reached n) (hm : n.at? i = .ok (some m)) : d.Reached m
  | get? {n m : d.Node} {k : String} (h : d.Reached n) (hm : n.get? k = .ok (some m)) : d.Reached m
  | find? {n m : d.Node} {path : Array PathSegment} (h : d.Reached n) (hm : n.find? path = .ok (some m)) : d.Reached m

/-- **The path of an error finds its node again**, if the accessors gave this node. -/
theorem Reached.find?_locate {m : d.Node} (h : d.Reached m) (k : DecodeError.Kind) :
    d.root.find? (Error.locate ⟨m, k⟩).path = .ok (some m) := by
  suffices ∃ path, d.root.find? path = .ok (some m) by
    obtain ⟨path, h⟩ := this
    rw [(Leads.of_find? h).locate_value]; exact h
  induction h with
  | root => exact ⟨#[], rfl⟩
  | @elems? n m ns _ hn hm ih =>
    obtain ⟨path, ih⟩ := ih
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hm
    exact ⟨path.push (.index i), by rw [Node.find?_push, ih]; exact Node.at?_elems hn i hi⟩
  | @at? n m i _ hm ih =>
    obtain ⟨path, ih⟩ := ih
    exact ⟨path.push (.index i), by rw [Node.find?_push, ih]; exact hm⟩
  | @get? n m k _ hm ih =>
    obtain ⟨path, ih⟩ := ih
    exact ⟨path.push (.name k), by rw [Node.find?_push, ih]; exact hm⟩
  | @find? n m path' _ hm ih =>
    obtain ⟨path, ih⟩ := ih
    refine ⟨path ++ path', ?_⟩
    rw [Node.find?, Array.foldlM_append]
    show Except.bind (d.root.find? path) _ = _
    rw [ih]; exact hm

/-- **The position of an error** is that of the text of its node (`Contains.stands` says what this is). -/
theorem locate_position {m : d.Node} {k : DecodeError.Kind} :
    (Error.locate ⟨m, k⟩).pos = some m.position ∧ (Error.locate ⟨m, k⟩).kind = k := ⟨rfl, rfl⟩

end Doc

end JsonLib
