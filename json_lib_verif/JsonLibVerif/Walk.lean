/-
# The nodes of a document, in their order

`Doc.Contains k m`: the node `m`, a value or a name, stands inside `k` arrays and objects of the document. The nodes are
exactly the entries of the index, and `nodesOf` lists what they say, in this order, with the depths
(`Doc.contains_entry`, `Doc.Contains.index`).
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Strings
public import JsonLibVerif.Limit
public import JsonLibVerif.Order
public import JsonLib.Fields

public section

namespace JsonLib
open JsonLib.Internal.Doc.Node

open JsonSpec Internal

/-- The node `m` of the document is reached through `k` arrays and objects. The names of members are nodes, too. -/
inductive Doc.Contains (d : Doc) : Nat → d.Node → Prop
  | root : d.Contains 0 d.root
  | element {k : Nat} {n m : d.Node} {ns : Array d.Node} (h : d.Contains k n) (hn : n.elems? = .ok ns) (hm : m ∈ ns) :
      d.Contains (k + 1) m
  | name {k : Nat} {n : d.Node} {m : d.Node × d.Node} {ms : Array (d.Node × d.Node)} (h : d.Contains k n)
      (hn : n.allMembers? = .ok ms) (hm : m ∈ ms) : d.Contains (k + 1) m.1
  | value {k : Nat} {n : d.Node} {m : d.Node × d.Node} {ms : Array (d.Node × d.Node)} (h : d.Contains k n)
      (hn : n.allMembers? = .ok ms) (hm : m ∈ ms) : d.Contains (k + 1) m.2

namespace Internal

/-- What an entry says. -/
inductive Item where
  | name (us : List UInt16)
  | value (c : Content)

/-- An array or object. -/
@[expose] def Item.opens : Item → Bool
  | .value (.array _) | .value (.object _) => true
  | _ => false

mutual
/-- The value `c` at depth `k` and all that is in it, with the depths, in the order of the text. -/
@[expose] def nodesOf (k : Nat) : Content → List (Nat × Item)
  | .array cs => (k, .value (.array cs)) :: walkElements (k + 1) cs
  | .object ms => (k, .value (.object ms)) :: walkMembers (k + 1) ms
  | .null => [(k, .value .null)]
  | .bool b => [(k, .value (.bool b))]
  | .number x => [(k, .value (.number x))]
  | .string us => [(k, .value (.string us))]
@[expose] def walkElements (k : Nat) : List Content → List (Nat × Item)
  | [] => []
  | c :: cs => nodesOf k c ++ walkElements k cs
@[expose] def walkMembers (k : Nat) : List (List UInt16 × Content) → List (Nat × Item)
  | [] => []
  | (us, c) :: ms => (k, .name us) :: (nodesOf k c ++ walkMembers k ms)
end

/-- The entry `p` says this. -/
@[expose] def ItemAt (T : List Char) (t : Array Nat) (p : Nat) : Item → Prop
  | .name us => StringIn T (unpack t) (2 * p) us
  | .value c => EntryAt T (unpack t) (2 * p) c

/-- The entries from `p` on are those of the list `l`. -/
@[expose] def Lists (T : List Char) (t : Array Nat) (p : Nat) (l : List (Nat × Item)) : Prop :=
  ∀ i (h : i < l.length), ItemAt T t (p + i) l[i].2

theorem Lists.nil {T : List Char} {t : Array Nat} {p : Nat} : Lists T t p [] := fun i h => by simp at h

theorem Lists.append {T : List Char} {t : Array Nat} {p : Nat} {l l' : List (Nat × Item)} (h : Lists T t p l)
    (h' : Lists T t (p + l.length) l') : Lists T t p (l ++ l') := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hl : i < l.length
  · rw [List.getElem_append_left hl]; exact h i hl
  · rw [List.getElem_append_right (by omega)]
    have := h' (i - l.length) (by omega)
    rwa [show p + l.length + (i - l.length) = p + i by omega] at this

theorem Lists.cons {T : List Char} {t : Array Nat} {p k : Nat} {x : Item} {l : List (Nat × Item)} (h : ItemAt T t p x)
    (h' : Lists T t (p + 1) l) : Lists T t p ((k, x) :: l) := by
  rintro (_ | i) hi
  · exact h
  · have := h' i (by simpa using hi)
    rwa [show p + 1 + i = p + (i + 1) by omega] at this

variable {t : Array Nat} {T : List Char}

/-- The entry of a name, from the two numbers at the beginning of a list. -/
theorem stringIn_of_prefix {p k₁ k₂ : Nat} {r : List Nat} {us : List UInt16} (hl : k₁ :: k₂ :: r <+: t.toList.drop p)
    (hk : StringEntry T k₁ k₂ us) : StringIn T t p us ∧ p < t.size := by
  have hp := entryAt_prefix hl (i := 0) (by simp)
  have hp' := entryAt_prefix hl (i := 1) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at hp hp'
  exact ⟨by rw [StringIn, hp.2, hp'.2]; exact hk, hp.1⟩

/-- A leaf has one entry. -/
theorem walk_leaf {k : Nat} {c : Content} (ha : codeOf c ≠ kArray) (ho : codeOf c ≠ kObject) :
    nodesOf k c = [(k, .value c)] ∧ (Item.value c).opens = false := by
  cases c with
  | array => exact absurd rfl ha
  | object => exact absurd rfl ho
  | _ => exact ⟨by rw [nodesOf], rfl⟩

/-- Induction on an index, for values, elements and members at once: `P p l c` is to hold if the entries of `c` are the
`l` from `p` on. -/
theorem entry_induction {P : Nat → Nat → Content → Prop} {Q : Nat → Nat → List Content → Prop}
    {R : Nat → Nat → List (List UInt16 × Content) → Prop}
    (leaf : ∀ {p c}, codeOf c ≠ kArray → codeOf c ≠ kObject → EntryAt T (unpack t) (2 * p) c → p < t.size → P p 1 c)
    (array : ∀ {p l cs}, EntryAt T (unpack t) (2 * p) (.array cs) → p < t.size → stopAt t p = p + 1 + l → Q (p + 1) l cs →
      P p (1 + l) (.array cs))
    (object : ∀ {p l ms}, EntryAt T (unpack t) (2 * p) (.object ms) → p < t.size → stopAt t p = p + 1 + l → R (p + 1) l ms →
      P p (1 + l) (.object ms))
    (nil : ∀ {p}, Q p 0 []) (cons : ∀ {p l l' c cs}, 1 ≤ l → EntryAt T (unpack t) (2 * p) c → p < t.size → after t p = p + l →
      P p l c → Q (p + l) l' cs → Q p (l + l') (c :: cs))
    (nil' : ∀ {p}, R p 0 []) (cons' : ∀ {p l l' us c ms}, 1 ≤ l → StringIn T (unpack t) (2 * p) us → p < t.size →
      EntryAt T (unpack t) (2 * (p + 1)) c → after t (p + 1) = p + 1 + l → P (p + 1) l c → R (p + 1 + l) l' ms →
      R p (1 + l + l') ((us, c) :: ms)) :
    ∀ {p es c}, Entry T (2 * p) es c → es <+: (unpack t).toList.drop (2 * p) → ∀ l, es.length = 2 * l → P p l c := by
  have main : ∀ (n : Nat) {p : Nat} {es : List Nat} {c : Content}, es.length ≤ n → Entry T (2 * p) es c →
      es <+: (unpack t).toList.drop (2 * p) → ∀ l, es.length = 2 * l → P p l c := by
    intro n
    induction n with
    | zero => intro p es c hn h; have := h.two_le; omega
    | succ n ih =>
      have elems : ∀ {cs : List Content} {p : Nat} {es : List Nat}, es.length ≤ n → Elements T (2 * p) es cs →
          es <+: (unpack t).toList.drop (2 * p) → ∀ l, es.length = 2 * l → Q p l cs := by
        intro cs
        induction cs with
        | nil =>
          intro p es _ h _ l hs
          rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
          · cases (show l = 0 by simp at hs; omega); exact nil
          · cases e
        | cons c cs ih' =>
          intro p es hn h hl l hs
          rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
          · cases e
          cases hc
          have hl1 := (List.prefix_append e r).trans hl
          have := h1.two_le
          have hp := (entryAt_prefix hl1 (i := 0) (by omega)).1
          have ha := sizeAt_eq h1 hl1
          have hl2 := prefix_tail hl
          rw [show 2 * p + e.length = 2 * (p + sizeAt t p) by omega] at h2 hl2
          rw [List.length_append] at hn hs
          rw [size_unpack] at hp
          rw [show l = sizeAt t p + (l - sizeAt t p) by omega]
          exact cons (by omega) ⟨e, hl1, h1⟩ (by omega) rfl (ih (by omega) h1 hl1 _ ha) (ih' (by omega) h2 hl2 _ (by omega))
      have membs : ∀ {ms : List (List UInt16 × Content)} {p : Nat} {es : List Nat}, es.length ≤ n → Members T (2 * p) es ms →
          es <+: (unpack t).toList.drop (2 * p) → ∀ l, es.length = 2 * l → R p l ms := by
        intro ms
        induction ms with
        | nil =>
          intro p es _ h _ l hs
          rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
          · cases (show l = 0 by simp at hs; omega); exact nil'
          · cases e
        | cons c ms ih' =>
          intro p es hn h hl l hs
          rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
          · cases e
          cases hc
          have hl1 : e ++ r <+: (unpack t).toList.drop (2 * (p + 1)) := prefix_tail (l := [k₁, k₂]) hl
          have hl2 := (List.prefix_append e r).trans hl1
          have := h1.two_le
          have ha := sizeAt_eq (p := p + 1) h1 hl2
          have hl3 := prefix_tail hl1
          rw [show 2 * (p + 1) + e.length = 2 * (p + 1 + sizeAt t (p + 1)) by omega] at hl3
          rw [show 2 * p + 2 + e.length = 2 * (p + 1 + sizeAt t (p + 1)) by omega] at h2
          simp only [List.length_cons, List.length_append] at hn hs
          obtain ⟨h3, h4⟩ := stringIn_of_prefix hl hk
          rw [size_unpack] at h4
          rw [show l = 1 + sizeAt t (p + 1) + (l - 1 - sizeAt t (p + 1)) by omega]
          exact cons' (by omega) h3 (by omega) ⟨e, hl2, h1⟩ rfl (ih (by omega) h1 hl2 _ ha)
            (ih' (by omega) h2 hl3 _ (by omega))
      intro p es c hn h hl l hs
      have he : EntryAt T (unpack t) (2 * p) c := ⟨es, hl, h⟩
      have hp := (entryAt_prefix hl (i := 0) (by have := h.two_le; omega)).1
      have hp : p < t.size := by rw [size_unpack] at hp; omega
      by_cases ha : codeOf c = kArray
      · cases c with
        | array cs =>
          obtain ⟨k, r, rfl, h2⟩ := h.array_inv
          have h1 := (container_eq he (.inl rfl) hl).1
          simp only [List.length_cons] at hn hs
          rw [show l = 1 + (l - 1) by omega]
          exact array he hp (by omega) (elems (p := p + 1) (by omega) h2 (prefix_tail (l := [k, _]) hl) _ (by omega))
        | bool b => cases b <;> cases ha
        | _ => cases ha
      by_cases ho : codeOf c = kObject
      · cases c with
        | object ms =>
          obtain ⟨k, r, rfl, h2⟩ := h.object_inv
          have h1 := (container_eq he (.inr rfl) hl).1
          simp only [List.length_cons] at hn hs
          rw [show l = 1 + (l - 1) by omega]
          exact object he hp (by omega) (membs (p := p + 1) (by omega) h2 (prefix_tail (l := [k, _]) hl) _ (by omega))
        | bool b => cases b <;> cases ho
        | _ => cases ho
      have := h.leaf ha ho
      cases (show l = 1 by omega)
      exact leaf ha ho he hp
  intro p es c h hl
  exact main _ (Nat.le_refl _) h hl

/-- The entries of a value are those that `nodesOf` lists. -/
theorem walk_lists {p : Nat} {es : List Nat} {c : Content} (h : Entry T (2 * p) es c) (hl : es <+: (unpack t).toList.drop (2 * p)) :
    ∀ k, es.length = 2 * (nodesOf k c).length ∧ Lists T t p (nodesOf k c) := by
  have hs := sizeAt_eq h hl
  suffices ∀ k, sizeAt t p = (nodesOf k c).length ∧ Lists T t p (nodesOf k c) from fun k => ⟨by have := (this k).1; omega, (this k).2⟩
  refine entry_induction (P := fun p l c => ∀ k, l = (nodesOf k c).length ∧ Lists T t p (nodesOf k c))
    (Q := fun p l cs => ∀ k, l = (walkElements k cs).length ∧ Lists T t p (walkElements k cs))
    (R := fun p l ms => ∀ k, l = (walkMembers k ms).length ∧ Lists T t p (walkMembers k ms))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hl _ hs
  · intro p c ha ho he _ k
    rw [(walk_leaf ha ho).1]
    exact ⟨rfl, .cons he .nil⟩
  · intro p l cs he _ _ h k
    obtain ⟨h1, h2⟩ := h (k + 1)
    rw [nodesOf]
    exact ⟨by rw [List.length_cons]; omega, .cons he h2⟩
  · intro p l cs he _ _ h k
    obtain ⟨h1, h2⟩ := h (k + 1)
    rw [nodesOf]
    exact ⟨by rw [List.length_cons]; omega, .cons he h2⟩
  · intro p k; rw [walkElements]; exact ⟨rfl, .nil⟩
  · intro p l l' c cs _ _ _ _ h h' k
    obtain ⟨h1, h2⟩ := h k
    obtain ⟨h3, h4⟩ := h' k
    rw [walkElements]
    exact ⟨by rw [List.length_append]; omega, .append h2 (h1 ▸ h4)⟩
  · intro p k; rw [walkMembers]; exact ⟨rfl, .nil⟩
  · intro p l l' us c cs _ hs _ _ _ h h' k
    obtain ⟨h1, h2⟩ := h k
    obtain ⟨h3, h4⟩ := h' k
    rw [walkMembers]
    exact ⟨by rw [List.length_cons, List.length_append]; omega, .cons hs (.append h2 (h1 ▸ h4))⟩

/-! ## The search for what is too deep -/

/-- An array or object inside `n` others. -/
@[expose] def tooDeep (n : Nat) (x : Nat × Item) : Bool := x.2.opens && decide (n ≤ x.1)

/-- The result of a search through the list, whose entries begin at `p`; `r` is that of the search behind it. -/
@[expose] def found (p : Nat) (r : Option Nat) (l : List (Nat × Item)) (f : Nat × Item → Bool) : Option Nat :=
  match l.findIdx? f with
  | some i => some (p + i)
  | none => r

theorem found_append {p : Nat} {r : Option Nat} {l l' : List (Nat × Item)} {f : Nat × Item → Bool} :
    found p r (l ++ l') f = found p (found (p + l.length) r l' f) l f := by
  unfold found
  rw [List.findIdx?_append]
  cases l.findIdx? f with
  | some i => rfl
  | none =>
    cases l'.findIdx? f with
    | none => rfl
    | some i => simp only [Option.none_or, Option.map_some]; congr 1; omega

theorem found_cons {p : Nat} {r : Option Nat} {x : Nat × Item} {l : List (Nat × Item)} {f : Nat × Item → Bool} :
    found p r (x :: l) f = if f x then some p else found (p + 1) r l f := by
  unfold found
  rw [List.findIdx?_cons]
  cases f x with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases l.findIdx? f with
    | none => rfl
    | some i => exact congrArg some (show p + (i + 1) = p + 1 + i by omega)

theorem deep?_walk {n p : Nat} {es : List Nat} {c : Content} (h : Entry T (2 * p) es c)
    (hl : es <+: (unpack t).toList.drop (2 * p)) :
    ∀ stops : List Nat, (∀ s ∈ stops.head?, p < s) → sizeAt t p = (nodesOf stops.length c).length ∧
      deep? t n p stops stops.length =
        found p (deep? t n (p + sizeAt t p) stops stops.length) (nodesOf stops.length c) (tooDeep n) := by
  refine entry_induction
    (P := fun p l c => ∀ stops : List Nat, (∀ s ∈ stops.head?, p < s) → l = (nodesOf stops.length c).length ∧
      deep? t n p stops stops.length =
        found p (deep? t n (p + l) stops stops.length) (nodesOf stops.length c) (tooDeep n))
    (Q := fun p l cs => ∀ stops : List Nat, (∀ s ∈ stops.head?, p + l ≤ s) →
      l = (walkElements stops.length cs).length ∧ deep? t n p stops stops.length =
        found p (deep? t n (p + l) stops stops.length) (walkElements stops.length cs) (tooDeep n))
    (R := fun p l ms => ∀ stops : List Nat, (∀ s ∈ stops.head?, p + l ≤ s) →
      l = (walkMembers stops.length ms).length ∧ deep? t n p stops stops.length =
        found p (deep? t n (p + l) stops stops.length) (walkMembers stops.length ms) (tooDeep n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hl _ (sizeAt_eq h hl)
  · intro p c ha ho he hp stops hs
    rw [(walk_leaf ha ho).1]
    refine ⟨rfl, ?_⟩
    rw [found_cons, ite_eq_right (by simp [tooDeep, (walk_leaf (k := 0) ha ho).2]), deep?, ite_eq_left hp, leave_of_lt hs]
    simp only [(kindAt_eq t _).trans he.code, ha, ho, or_self, ite_false]
    rfl
  · intro p l cs he hp h2 h stops hs
    obtain ⟨h3, h4⟩ := h ((p + 1 + l) :: stops) (by simp)
    rw [List.length_cons] at h3 h4
    rw [nodesOf]
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    rw [found_cons, deep?, ite_eq_left hp, leave_of_lt hs]
    simp only [(kindAt_eq t _).trans he.code, codeOf, true_or, ite_true, h2, tooDeep, Item.opens, Bool.true_and, decide_eq_true_eq]
    split
    · rfl
    · rw [h4, deep?_leave, Nat.add_assoc p 1 l]
  · intro p l cs he hp h2 h stops hs
    obtain ⟨h3, h4⟩ := h ((p + 1 + l) :: stops) (by simp)
    rw [List.length_cons] at h3 h4
    rw [nodesOf]
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    rw [found_cons, deep?, ite_eq_left hp, leave_of_lt hs]
    simp only [(kindAt_eq t _).trans he.code, codeOf, or_true, ite_true, h2, tooDeep, Item.opens, Bool.true_and, decide_eq_true_eq]
    split
    · rfl
    · rw [h4, deep?_leave, Nat.add_assoc p 1 l]
  · intro p stops _; rw [walkElements]; exact ⟨rfl, rfl⟩
  · intro p l l' c cs h2 he _ _ h h' stops hs
    obtain ⟨h3, h4⟩ := h stops (fun s hm => by have := hs s hm; omega)
    obtain ⟨h5, h6⟩ := h' stops (fun s hm => by have := hs s hm; omega)
    rw [walkElements]
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    rw [found_append, ← h3, h4, h6, Nat.add_assoc]
  · intro p stops _; rw [walkMembers]; exact ⟨rfl, rfl⟩
  · intro p l l' us c cs h2 hk hp _ _ h h' stops hs
    obtain ⟨h3, h4⟩ := h stops (fun s hm => by have := hs s hm; omega)
    obtain ⟨h5, h6⟩ := h' stops (fun s hm => by have := hs s hm; omega)
    rw [walkMembers]
    refine ⟨by rw [List.length_cons, List.length_append]; omega, ?_⟩
    rw [found_cons, ite_eq_right (by simp [tooDeep, Item.opens]), found_append, ← h3, deep?, ite_eq_left hp,
      leave_of_lt (fun s hm => by have := hs s hm; omega)]
    simp only [(kindAt_eq t _).trans hk.kind, show (kString = kArray ∨ kString = kObject) = False by simp [kString, kArray, kObject],
        ite_false]
    rw [h4, h6, show p + (1 + l + l') = p + 1 + l + l' by omega]

/-! ## Nodes and entries -/

/-- The entries of the values from `p` to `stop`. -/
@[expose] def starts (t : Array Nat) (p stop : Nat) : List Nat :=
  if p < stop then
    if _ : p < after t p ∧ p < t.size then p :: starts t (after t p) stop else []
  else []
termination_by t.size - p

/-- The entries of the members from `p` to `stop`. -/
@[expose] def memberStarts (t : Array Nat) (p stop : Nat) : List Nat :=
  if p < stop then
    if _ : p < after t (p + 1) ∧ p < t.size then p :: memberStarts t (after t (p + 1)) stop else []
  else []
termination_by t.size - p

theorem foldFrom_starts {β ε : Type} {f : β → Nat → Except ε β} {stop : Nat} : ∀ (n : Nat) {p : Nat} {x : β},
    t.size - p ≤ n → Doc.Node.foldFrom t f p (stop - p) x = (starts t p stop).foldlM f x := by
  intro n
  induction n with
  | zero =>
    intro p x h
    rw [Doc.Node.foldFrom, starts]
    by_cases h1 : p < stop
    · rw [ite_eq_left (by omega), ite_eq_left h1, dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h1]; rfl
  | succ n ih =>
    intro p x h
    rw [Doc.Node.foldFrom, starts]
    by_cases h1 : p < stop
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      by_cases h2 : 0 < sizeAt t p ∧ p < t.size
      · rw [dite_eq_left h2, dite_eq_left ⟨by rw [after]; omega, h2.2⟩, List.foldlM_cons]
        cases f x p with
        | error => rfl
        | ok y =>
          have := ih (p := p + sizeAt t p) (x := y) (by omega)
          rwa [show stop - (p + sizeAt t p) = stop - p - sizeAt t p by omega] at this
      · rw [dite_eq_right h2, dite_eq_right (by rw [after]; omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h1]; rfl

theorem foldMembersFrom_starts {β ε : Type} {f : β → Nat → Except ε β} {stop : Nat} : ∀ (n : Nat) {p : Nat} {x : β},
    t.size - p ≤ n → Doc.Node.foldMembersFrom t f p (stop - p) x = (memberStarts t p stop).foldlM f x := by
  intro n
  induction n with
  | zero =>
    intro p x h
    rw [Doc.Node.foldMembersFrom, memberStarts]
    by_cases h1 : p < stop
    · rw [ite_eq_left (by omega), ite_eq_left h1, dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h1]; rfl
  | succ n ih =>
    intro p x h
    rw [Doc.Node.foldMembersFrom, memberStarts]
    by_cases h1 : p < stop
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      by_cases h2 : p < t.size
      · rw [dite_eq_left h2, dite_eq_left ⟨by rw [after]; omega, h2⟩, List.foldlM_cons]
        cases f x p with
        | error => rfl
        | ok y =>
          have := ih (p := p + 1 + sizeAt t (p + 1)) (x := y) (by omega)
          rwa [show stop - (p + 1 + sizeAt t (p + 1)) = stop - p - 1 - sizeAt t (p + 1) by omega] at this
      · rw [dite_eq_right h2, dite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h1]; rfl

/-- What the accessors count down when they go through an array or object. -/
theorem entriesInside_eq {d : Doc} (n : d.Node) : n.entriesInside = n.stopSlot - (n.slot + 1) := by
  rw [Doc.Node.entriesInside, Doc.Node.stopSlot, stopAt]; omega

theorem elems?_starts {d : Doc} {n : d.Node} : n.elems? =
    if n.code = kArray then .ok ((starts d.packed (n.slot + 1) n.stopSlot).map (Internal.node d)).toArray
    else n.wrongType "array" := by
  rw [Doc.Node.elems?, Doc.Node.foldElems]
  split
  · rw [entriesInside_eq, foldFrom_starts _ (Nat.le_refl _)]
    have := Doc.Node.foldlM_push (ε := d.Error) ((starts d.packed (n.slot + 1) n.stopSlot).map (Internal.node d)) #[]
    rw [List.foldlM_map] at this
    rw [this]; simp
  · rfl

theorem allMembers?_starts {d : Doc} {n : d.Node} : n.allMembers? =
    if n.code = kObject then
      .ok ((memberStarts d.packed (n.slot + 1) n.stopSlot).map fun p =>
          ((Internal.node d p, Internal.node d (p + 1)) : d.Node × d.Node)).toArray
    else n.wrongType "object" := by
  rw [Doc.Node.allMembers?, Doc.Node.foldMembers]
  split
  · rw [entriesInside_eq, foldMembersFrom_starts _ (Nat.le_refl _)]
    have := Doc.Node.foldlM_push (ε := d.Error)
      ((memberStarts d.packed (n.slot + 1) n.stopSlot).map fun p => ((Internal.node d p, Internal.node d (p + 1)) : d.Node × d.Node)) #[]
    rw [List.foldlM_map] at this
    rw [this]; simp
  · rfl

theorem starts_end {p : Nat} : starts t p p = [] := by rw [starts, ite_eq_right (Nat.lt_irrefl _)]
theorem memberStarts_end {p : Nat} : memberStarts t p p = [] := by rw [memberStarts, ite_eq_right (Nat.lt_irrefl _)]

/-- The elements and members of a value stand in the list of `nodesOf`, each followed by all that is in it. -/
theorem walk_children {p : Nat} {es : List Nat} {c : Content} (h : Entry T (2 * p) es c)
    (hl : es <+: (unpack t).toList.drop (2 * p)) :
    ∀ k, sizeAt t p = (nodesOf k c).length ∧
      (codeOf c = kArray → ∀ q ∈ starts t (p + 1) (stopAt t p), ∃ L₁ L₂ x,
        nodesOf k c = L₁ ++ nodesOf (k + 1) x ++ L₂ ∧ q = p + L₁.length ∧ EntryAt T (unpack t) (2 * q) x) ∧
      (codeOf c = kObject → ∀ q ∈ memberStarts t (p + 1) (stopAt t p), ∃ L₁ L₂ us x,
        nodesOf k c = L₁ ++ (k + 1, .name us) :: nodesOf (k + 1) x ++ L₂ ∧ q = p + L₁.length ∧ StringIn T (unpack t) (2 * q) us ∧
          EntryAt T (unpack t) (2 * (q + 1)) x) := by
  refine entry_induction
    (P := fun p l c => ∀ k, l = (nodesOf k c).length ∧
      (codeOf c = kArray → ∀ q ∈ starts t (p + 1) (stopAt t p), ∃ L₁ L₂ x,
        nodesOf k c = L₁ ++ nodesOf (k + 1) x ++ L₂ ∧ q = p + L₁.length ∧ EntryAt T (unpack t) (2 * q) x) ∧
      (codeOf c = kObject → ∀ q ∈ memberStarts t (p + 1) (stopAt t p), ∃ L₁ L₂ us x,
        nodesOf k c = L₁ ++ (k + 1, .name us) :: nodesOf (k + 1) x ++ L₂ ∧ q = p + L₁.length ∧ StringIn T (unpack t) (2 * q) us ∧
          EntryAt T (unpack t) (2 * (q + 1)) x))
    (Q := fun p l cs => ∀ k, l = (walkElements k cs).length ∧ ∀ q ∈ starts t p (p + l), ∃ L₁ L₂ x,
        walkElements k cs = L₁ ++ nodesOf k x ++ L₂ ∧ q = p + L₁.length ∧ EntryAt T (unpack t) (2 * q) x)
    (R := fun p l ms => ∀ k, l = (walkMembers k ms).length ∧ ∀ q ∈ memberStarts t p (p + l), ∃ L₁ L₂ us x,
        walkMembers k ms = L₁ ++ (k, .name us) :: nodesOf k x ++ L₂ ∧ q = p + L₁.length ∧ StringIn T (unpack t) (2 * q) us ∧
          EntryAt T (unpack t) (2 * (q + 1)) x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hl _ (sizeAt_eq h hl)
  · intro p c ha ho _ _ k
    rw [(walk_leaf ha ho).1]
    exact ⟨rfl, fun h => absurd h ha, fun h => absurd h ho⟩
  · intro p l cs _ _ h2 h k
    obtain ⟨h3, h4⟩ := h (k + 1)
    rw [nodesOf, h2]
    refine ⟨by rw [List.length_cons]; omega, fun _ q hq => ?_, fun h => (by cases h)⟩
    obtain ⟨L₁, L₂, x, h5, h6, h7⟩ := h4 q hq
    exact ⟨_ :: L₁, L₂, x, by rw [h5]; rfl, by rw [List.length_cons]; omega, h7⟩
  · intro p l cs _ _ h2 h k
    obtain ⟨h3, h4⟩ := h (k + 1)
    rw [nodesOf, h2]
    refine ⟨by rw [List.length_cons]; omega, fun h => (by cases h), fun _ q hq => ?_⟩
    obtain ⟨L₁, L₂, us, x, h5, h6, h7⟩ := h4 q hq
    exact ⟨_ :: L₁, L₂, us, x, by rw [h5]; rfl, by rw [List.length_cons]; omega, h7⟩
  · intro p k
    rw [walkElements]
    exact ⟨rfl, fun q hq => by rw [Nat.add_zero, starts_end] at hq; cases hq⟩
  · intro p l l' c cs h2 he hp ha h h' k
    obtain ⟨h3, _⟩ := h k
    obtain ⟨h4, h5⟩ := h' k
    rw [walkElements]
    refine ⟨by rw [List.length_append]; omega, fun q hq => ?_⟩
    rw [starts, ite_eq_left (by omega), dite_eq_left ⟨by omega, hp⟩, ha, ← Nat.add_assoc] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨[], walkElements k cs, c, rfl, rfl, he⟩
    · obtain ⟨L₁, L₂, x, h5, h6, h7⟩ := h5 q hq
      exact ⟨nodesOf k c ++ L₁, L₂, x, by rw [h5]; simp, by rw [List.length_append]; omega, h7⟩
  · intro p k
    rw [walkMembers]
    exact ⟨rfl, fun q hq => by rw [Nat.add_zero, memberStarts_end] at hq; cases hq⟩
  · intro p l l' us c cs h2 hk hp he ha h h' k
    obtain ⟨h3, _⟩ := h k
    obtain ⟨h4, h5⟩ := h' k
    rw [walkMembers]
    refine ⟨by rw [List.length_cons, List.length_append]; omega, fun q hq => ?_⟩
    rw [memberStarts, ite_eq_left (by omega), dite_eq_left ⟨by omega, hp⟩, ha,
      show p + (1 + l + l') = p + 1 + l + l' by omega] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨[], walkMembers k cs, us, c, rfl, rfl, hk, he⟩
    · obtain ⟨L₁, L₂, us', x, h5, h6, h7⟩ := h5 q hq
      exact ⟨(k, .name us) :: (nodesOf k c ++ L₁), L₂, us', x, by rw [h5]; simp,
        by rw [List.length_cons, List.length_append]; omega, h7⟩

end Internal

namespace Doc

variable {d : Doc}

/-- A node of the document has an entry of the index, and the list of `nodesOf` gives its depth. -/
theorem Contains.index {c : Content} (hc : d.root.Says c) {k : Nat} {m : d.Node} (h : d.Contains k m) :
    ∃ i, ∃ h : i < (nodesOf 0 c).length, m.slot = i ∧ (nodesOf 0 c)[i].1 = k := by
  obtain ⟨T, hT, hc⟩ := hc
  suffices ∃ L₁ L₂ x, nodesOf 0 c = L₁ ++ (match x with | .name us => [(k, .name us)] | .value c => nodesOf k c) ++ L₂ ∧
      m.slot = L₁.length ∧ ItemAt T d.packed m.slot x by
    obtain ⟨L₁, L₂, x, h1, h2, _⟩ := this
    have : ∃ y r, (match x with | .name us => [(k, .name us)] | .value c => nodesOf k c : List (Nat × Item)) = (k, y) :: r := by
      cases x with
      | name us => exact ⟨_, _, rfl⟩
      | value c => cases c <;> exact ⟨_, _, by simp only [nodesOf]; rfl⟩
    obtain ⟨y, r, e⟩ := this
    rw [e] at h1
    have hl : L₁.length < (nodesOf 0 c).length := by rw [h1]; simp
    exact ⟨L₁.length, hl, h2, by simp only [h1]; simp⟩
  have code : ∀ {m : d.Node} {x : Item}, ItemAt T d.packed m.slot x → (m.code = kArray ∨ m.code = kObject) →
      ∃ c, x = .value c := by
    intro m x hx hm
    cases x with
    | value c => exact ⟨c, rfl⟩
    | name us =>
      have : m.code = kString := (kindAt_eq ..).trans hx.kind
      rw [this] at hm; rcases hm with hm | hm <;> cases hm
  induction h with
  | root => exact ⟨[], [], .value c, by simp, rfl, hc⟩
  | @element k n m ns _ hn hm ih =>
    obtain ⟨L₁, L₂, x, h1, h2, h3⟩ := ih
    rw [elems?_starts] at hn
    split at hn
    · next hcode =>
      cases hn
      obtain ⟨c', rfl⟩ := code h3 (.inl hcode)
      obtain ⟨es, hl, he⟩ := h3
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
      obtain ⟨M₁, M₂, x, h4, h5, h6⟩ := (walk_children he hl k).2.1 (((kindAt_eq ..).trans (EntryAt.code ⟨es, hl, he⟩)).symm.trans hcode)
          q hq
      exact ⟨L₁ ++ M₁, M₂ ++ L₂, .value x, by simp only [h1, h4]; simp, by rw [List.length_append]; show q = _; omega, h6⟩
    · cases hn
  | @name k n m ms _ hn hm ih =>
    obtain ⟨L₁, L₂, x, h1, h2, h3⟩ := ih
    rw [allMembers?_starts] at hn
    split at hn
    · next hcode =>
      cases hn
      obtain ⟨c', rfl⟩ := code h3 (.inr hcode)
      obtain ⟨es, hl, he⟩ := h3
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
      obtain ⟨M₁, M₂, us, x, h4, h5, h6, _⟩ :=
        (walk_children he hl k).2.2 (((kindAt_eq ..).trans (EntryAt.code ⟨es, hl, he⟩)).symm.trans hcode) q hq
      exact ⟨L₁ ++ M₁, nodesOf (k + 1) x ++ M₂ ++ L₂, .name us, by simp only [h1, h4]; simp,
        by rw [List.length_append]; show q = _; omega, h6⟩
    · cases hn
  | @value k n m ms _ hn hm ih =>
    obtain ⟨L₁, L₂, x, h1, h2, h3⟩ := ih
    rw [allMembers?_starts] at hn
    split at hn
    · next hcode =>
      cases hn
      obtain ⟨c', rfl⟩ := code h3 (.inr hcode)
      obtain ⟨es, hl, he⟩ := h3
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
      obtain ⟨M₁, M₂, us, x, h4, h5, _, h6⟩ :=
        (walk_children he hl k).2.2 (((kindAt_eq ..).trans (EntryAt.code ⟨es, hl, he⟩)).symm.trans hcode) q hq
      exact ⟨L₁ ++ M₁ ++ [(k + 1, .name us)], M₂ ++ L₂, .value x, by simp only [h1, h4]; simp,
        by simp only [List.length_append, List.length_cons, List.length_nil]; show q + 1 = _; omega, h6⟩
    · cases hn

/-- Every entry of the index is a node of the document, at the depth that the list of `nodesOf` gives. -/
theorem contains_entry {c : Content} (hc : d.root.Says c) :
    d.packed.size = (nodesOf 0 c).length ∧
    ∀ i (h : i < (nodesOf 0 c).length), d.Contains (nodesOf 0 c)[i].1 (Internal.node d i) := by
  obtain ⟨T, c', hT, hj, he⟩ := index_describes d.small d.valid
  cases hc.unique (d.root_says.2 ⟨T, hT, hj⟩)
  have key := entry_induction (T := T) (t := d.packed) (p := 0)
    (P := fun p l c => ∀ k, d.Contains k (Internal.node d p) → l = (nodesOf k c).length ∧
      ∀ i (h : i < (nodesOf k c).length), d.Contains (nodesOf k c)[i].1 (Internal.node d (p + i)))
    (Q := fun p l cs => ∀ k, (∀ q ∈ starts d.packed p (p + l), d.Contains k (Internal.node d q)) → l = (walkElements k cs).length ∧
      ∀ i (h : i < (walkElements k cs).length), d.Contains (walkElements k cs)[i].1 (Internal.node d (p + i)))
    (R := fun p l ms => ∀ k, (∀ q ∈ memberStarts d.packed p (p + l), d.Contains k (Internal.node d q) ∧ d.Contains k
        (Internal.node d (q + 1))) →
      l = (walkMembers k ms).length ∧
      ∀ i (h : i < (walkMembers k ms).length), d.Contains (walkMembers k ms)[i].1 (Internal.node d (p + i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ he (by simp) d.packed.size (by simp) 0 .root
  · refine ⟨key.1, fun i h => ?_⟩
    have := key.2 i h
    rwa [Nat.zero_add] at this
  · intro p c ha ho _ _ k hk
    simp only [(walk_leaf ha ho).1]
    refine ⟨rfl, fun i h => ?_⟩
    cases (show i = 0 by simpa using h)
    exact hk
  · intro p l cs he _ h2 h k hk
    obtain ⟨h3, h4⟩ := h (k + 1) fun q hq => by
      refine .element hk (by rw [elems?_starts, ite_eq_left
          (show Node.code (d := d) (Internal.node d p) = kArray from (kindAt_eq d.packed _).trans he.code)]) ?_
      show _ ∈ (List.map _ (starts d.packed (p + 1) (stopAt d.packed p))).toArray
      rw [h2]; simpa using hq
    simp only [nodesOf]
    refine ⟨by rw [List.length_cons]; omega, fun i h => ?_⟩
    cases i with
    | zero => exact hk
    | succ i =>
      have := h4 i (by simpa using h)
      rwa [show p + 1 + i = p + (i + 1) by omega] at this
  · intro p l cs he _ h2 h k hk
    obtain ⟨h3, h4⟩ := h (k + 1) fun q hq => by
      have hn := allMembers?_starts (d := d) (n := Internal.node d p)
      rw [ite_eq_left (show Node.code (d := d) (Internal.node d p) = kObject from (kindAt_eq d.packed _).trans he.code)] at hn
      have hm : ((Internal.node d q, Internal.node d (q + 1)) : d.Node × d.Node) ∈ ((memberStarts d.packed (p + 1) (stopAt d.packed p)).map
          fun p => ((Internal.node d p, Internal.node d (p + 1)) : d.Node × d.Node)).toArray := by rw [h2]; simpa using hq
      exact ⟨.name hk hn hm, .value hk hn hm⟩
    simp only [nodesOf]
    refine ⟨by rw [List.length_cons]; omega, fun i h => ?_⟩
    cases i with
    | zero => exact hk
    | succ i =>
      have := h4 i (by simpa using h)
      rwa [show p + 1 + i = p + (i + 1) by omega] at this
  · intro p k _; simp [walkElements]
  · intro p l l' c cs h2 _ hp ha h h' k hk
    rw [starts, ite_eq_left (by omega), dite_eq_left ⟨by omega, hp⟩, ha, ← Nat.add_assoc] at hk
    obtain ⟨h3, h4⟩ := h k (hk p (by simp))
    obtain ⟨h5, h6⟩ := h' k fun q hq => hk q (by simp [hq])
    simp only [walkElements]
    refine ⟨by rw [List.length_append]; omega, fun i hi => ?_⟩
    rw [List.length_append] at hi
    by_cases hlt : i < (nodesOf k c).length
    · rw [List.getElem_append_left hlt]; exact h4 i hlt
    · rw [List.getElem_append_right (by omega)]
      have := h6 (i - (nodesOf k c).length) (by omega)
      rwa [show p + l + (i - (nodesOf k c).length) = p + i by omega] at this
  · intro p k _; simp [walkMembers]
  · intro p l l' us c cs h2 _ hp _ ha h h' k hk
    rw [memberStarts, ite_eq_left (by omega), dite_eq_left ⟨by omega, hp⟩, ha,
      show p + (1 + l + l') = p + 1 + l + l' by omega] at hk
    obtain ⟨h3, h4⟩ := h k (hk p (by simp)).2
    obtain ⟨h5, h6⟩ := h' k fun q hq => hk q (by simp [hq])
    simp only [walkMembers]
    refine ⟨by rw [List.length_cons, List.length_append]; omega, fun i hi => ?_⟩
    cases i with
    | zero => exact (hk p (by simp)).1
    | succ i =>
      rw [List.length_cons, List.length_append] at hi
      rw [List.getElem_cons_succ]
      by_cases hlt : i < (nodesOf k c).length
      · rw [List.getElem_append_left hlt]
        have := h4 i hlt
        rwa [show p + 1 + i = p + (i + 1) by omega] at this
      · rw [List.getElem_append_right (by omega)]
        have := h6 (i - (nodesOf k c).length) (by omega)
        rwa [show p + 1 + l + (i - (nodesOf k c).length) = p + (i + 1) by omega] at this

theorem Node.elems?_code {n : d.Node} {ns : Array d.Node} (h : n.elems? = .ok ns) : n.code = kArray ∧
    ns = ((starts d.packed (n.slot + 1) n.stopSlot).map (Internal.node d)).toArray := by
  rw [elems?_starts] at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

theorem Node.allMembers?_code {n : d.Node} {ms : Array (d.Node × d.Node)} (h : n.allMembers? = .ok ms) :
    n.code = kObject ∧
    ms = ((memberStarts d.packed (n.slot + 1) n.stopSlot).map fun p =>
        ((Internal.node d p, Internal.node d (p + 1)) : d.Node × d.Node)).toArray := by
  rw [allMembers?_starts] at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

end Doc

/-! ## What is inside a node -/

namespace Internal
variable {t : Array Nat}

theorem le_starts {stop : Nat} {p : Nat} : ∀ q ∈ starts t p stop, p ≤ q := by
  fun_induction starts t p stop with
  | case1 p h h' ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · have := ih q hq; omega
  | _ => intro q hq; cases hq

theorem le_memberStarts {stop : Nat} {p : Nat} : ∀ q ∈ memberStarts t p stop, p ≤ q := by
  fun_induction memberStarts t p stop with
  | case1 p h h' ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · have := ih q hq; omega
  | _ => intro q hq; cases hq

end Internal

namespace Doc.Node

variable {d : Doc} {n m : d.Node} {c : Content}

theorem Says.lt_size (h : n.Says c) : n.slot < d.packed.size := by
  obtain ⟨_, _, es, hl, h⟩ := h
  have := (entryAt_prefix hl (i := 0) (by have := h.two_le; omega)).1
  rw [Doc.index, size_unpack, Node.entry] at this; omega

/-- A node after `n` has fewer entries from it on. -/
theorem Says.rest_lt (h : n.Says c) (hm : n.slot < m.slot) : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) := by
  have := h.lt_size
  unfold rest; omega

theorem elems?_inside {ns : Array d.Node} (hn : n.elems? = .ok ns) (hm : m ∈ ns) : n.slot < m.slot := by
  obtain ⟨_, rfl⟩ := elems?_code hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
  have := le_starts q hq
  show n.slot < q; omega

theorem allMembers?_inside {ms : Array (d.Node × d.Node)} (hn : n.allMembers? = .ok ms) {m : d.Node × d.Node} (hm : m ∈ ms) :
    n.slot < m.2.slot := by
  obtain ⟨_, rfl⟩ := allMembers?_code hn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hm)
  have := le_memberStarts q hq
  show n.slot < q + 1; omega

end Doc.Node

end JsonLib
