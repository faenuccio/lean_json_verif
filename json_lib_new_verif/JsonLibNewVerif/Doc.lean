/-
# Documents and the specification

* `parse_conforms`: `Doc.parse` with the default options is a conforming JSON parser in the sense of the
  specification, and returns all that the text says.
* `parse_error`: where it reports an error.
* `Doc.Node.Says`: what a node says, read from the index. The theorems after it are about the accessors
  that need only the index: `kind`, `isNull`, `bool?`, the elements of arrays and the members of objects.
-/
module

public import JsonLibNewVerif.Parse
public import JsonLibNew.Doc
public import JsonSpec.Proofs.Conformance
import JsonSpec.Proofs.Complete

public section

namespace JsonLib

open JsonSpec

namespace Internal

/-! ## Reading an entry from the front -/

theorem Entry.two_le {T : List Char} {b : Nat} {es : List Nat} {c : Content} (h : Entry T b es c) :
    2 ≤ es.length := by cases h <;> simp

theorem Elements.uncons {T : List Char} {b : Nat} {es : List Nat} {cs : List Content} :
    Elements T b es cs → (es = [] ∧ cs = []) ∨
      ∃ e es' c cs', es = e ++ es' ∧ cs = c :: cs' ∧ Entry T b e c ∧ Elements T (b + e.length) es' cs'
  | .nil .. => .inl ⟨rfl, rfl⟩
  | .snoc (e := e) (c := c) h h' => by
    rcases h.uncons with ⟨rfl, rfl⟩ | ⟨e₁, es₁, c₁, cs₁, rfl, rfl, h₁, h₂⟩
    · exact .inr ⟨e, [], c, [], by simp, rfl, h', .nil ..⟩
    · refine .inr ⟨e₁, es₁ ++ e, c₁, cs₁ ++ [c], by simp, rfl, h₁, h₂.snoc ?_⟩
      simpa [Nat.add_assoc] using h'

theorem Members.uncons {T : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)} :
    Members T b es ms → (es = [] ∧ ms = []) ∨
      ∃ k₁ k₂ e es' k c ms', es = k₁ :: k₂ :: (e ++ es') ∧ ms = (k, c) :: ms' ∧ StringEntry T k₁ k₂ k ∧
        Entry T (b + 2) e c ∧ Members T (b + 2 + e.length) es' ms'
  | .nil .. => .inl ⟨rfl, rfl⟩
  | .snoc (e := e) (c := c) (k := k) (k₁ := k₁) (k₂ := k₂) h hk h' => by
    rcases h.uncons with ⟨rfl, rfl⟩ | ⟨l₁, l₂, e₁, es₁, k', c₁, ms₁, rfl, rfl, hk', h₁, h₂⟩
    · exact .inr ⟨k₁, k₂, e, [], k, c, [], by simp, rfl, hk, h', .nil ..⟩
    · refine .inr ⟨l₁, l₂, e₁, es₁ ++ k₁ :: k₂ :: e, k', c₁, ms₁ ++ [(k, c)], by simp, rfl, hk', h₁, h₂.snoc hk ?_⟩
      have e' : b + (l₁ :: l₂ :: (e₁ ++ es₁)).length + 2 = b + 2 + e₁.length + es₁.length + 2 := by
        simp only [List.length_cons, List.length_append]; omega
      rwa [e'] at h'

/-! ## An index says one thing only -/

/-- The kind that stands in the entry of a content. -/
@[expose] def codeOf : Content → Nat
  | .null => kNull | .bool true => kTrue | .bool false => kFalse | .number _ => kNumber
  | .string _ => kString | .array _ => kArray | .object _ => kObject

theorem codeOf_lt (c : Content) : codeOf c < 8 := by
  cases c with | bool b => cases b <;> decide | _ => simp [codeOf, kNull, kNumber, kString, kArray, kObject]

theorem Entry.head {T : List Char} {b : Nat} {es : List Nat} {c : Content} (h : Entry T b es c) :
    ∃ i k r, es = (8 * i + codeOf c) :: k :: r := by
  cases h with
  | string _ h => obtain ⟨T₁, x, T₂, _, _, rfl, _⟩ := h; exact ⟨_, _, _, rfl⟩
  | _ => exact ⟨_, _, _, rfl⟩

theorem pos_eq_zero {A : List Char} (h : pos A = 0) : A = [] :=
  utf8String_inj.1 ((List.eq_nil_of_length_eq_zero h).trans rfl)

/-- A place in a text is determined by the number of bytes before it. -/
theorem cut_unique {A B A' B' : List Char} (h : A ++ B = A' ++ B') (hp : pos A = pos A') : A = A' ∧ B = B' := by
  rcases List.append_eq_append_iff.1 h with ⟨C, rfl, rfl⟩ | ⟨C, rfl, rfl⟩
  all_goals
    rw [pos_append] at hp
    cases pos_eq_zero (show pos C = 0 by omega)
    simp

theorem piece_unique {A x B A' x' B' : List Char} (h : A ++ x ++ B = A' ++ x' ++ B') (hp : pos A = pos A')
    (hq : pos (A ++ x) = pos (A' ++ x')) : x = x' := by
  obtain ⟨h, _⟩ := cut_unique h hq
  exact (cut_unique h hp).2

theorem StringEntry.unique {T : List Char} {k₁ k₂ : Nat} {us us' : List UInt16} (h : StringEntry T k₁ k₂ us)
    (h' : StringEntry T k₁ k₂ us') : us = us' := by
  obtain ⟨A, x, B, rfl, hx, rfl, rfl⟩ := h
  obtain ⟨A', x', B', e, hx', e₁, e₂⟩ := h'
  have : ∀ b : Bool, b.toNat < 2 := by decide
  have h₁ := this (decide ('\\' ∈ x)); have h₂ := this (decide ('\\' ∈ x'))
  cases piece_unique e (by omega) (by omega)
  exact hx.unique hx'

theorem Entry.number_inv {T : List Char} {b : Nat} {es : List Nat} {d : Decimal} (h : Entry T b es (.number d)) :
    ∃ A x B, T = A ++ x ++ B ∧ NumberText .none x d ∧ es = [8 * pos A + kNumber, pos (A ++ x)] := by
  cases h with | number _ h => exact ⟨_, _, _, rfl, h, rfl⟩

theorem Entry.string_inv {T : List Char} {b : Nat} {es : List Nat} {us : List UInt16} (h : Entry T b es (.string us)) :
    ∃ k₁ k₂, es = [k₁, k₂] ∧ StringEntry T k₁ k₂ us := by
  cases h with | string _ h => exact ⟨_, _, rfl, h⟩

theorem Entry.array_inv {T : List Char} {b : Nat} {es : List Nat} {cs : List Content} (h : Entry T b es (.array cs)) :
    ∃ k es', es = k :: (b + 2 + es'.length) :: es' ∧ Elements T (b + 2) es' cs := by
  cases h with | array h => exact ⟨_, _, rfl, h⟩

theorem Entry.object_inv {T : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)}
    (h : Entry T b es (.object ms)) :
    ∃ k es', es = k :: (b + 2 + es'.length) :: es' ∧ Members T (b + 2) es' ms := by
  cases h with | object h => exact ⟨_, _, rfl, h⟩

theorem Entry.leaf {T : List Char} {b : Nat} {es : List Nat} {c : Content} (h : Entry T b es c)
    (ha : codeOf c ≠ kArray) (ho : codeOf c ≠ kObject) : es.length = 2 := by
  cases h <;> first | rfl | exact absurd rfl ha | exact absurd rfl ho

/-- Entries that begin at the same place of an index are equal and say the same, if those of at most `n`
numbers do. -/
private def UniqueBelow (n : Nat) : Prop :=
  ∀ {T : List Char} {b : Nat} {e e' l : List Nat} {c c' : Content}, e.length ≤ n → Entry T b e c →
    Entry T b e' c' → e <+: l → e' <+: l → e = e' ∧ c = c'

private theorem Elements.unique_of {n : Nat} (H : UniqueBelow n) {T : List Char} : ∀ {cs cs' : List Content} {b : Nat}
    {es : List Nat}, es.length ≤ n → Elements T b es cs → Elements T b es cs' → cs = cs' := by
  intro cs
  induction cs with
  | nil =>
    intro cs' b es _ h h'
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · rcases h'.uncons with ⟨_, rfl⟩ | ⟨e, _, _, _, h0, _, h1, _⟩
      · rfl
      · have := h1.two_le; have := congrArg List.length h0; simp at this; omega
    · cases e
  | cons c cs ih =>
    intro cs' b es hn h h'
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    rcases h'.uncons with ⟨h0, _⟩ | ⟨e', r', c', cs', he, rfl, h1', h2'⟩
    · have := h1.two_le; have := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at this; omega
    simp only [List.length_append] at hn
    obtain ⟨rfl, rfl⟩ := H (by omega) h1 h1' (List.prefix_append ..) ⟨r', he.symm⟩
    cases List.append_cancel_left he
    rw [ih (by omega) h2 h2']

private theorem Members.unique_of {n : Nat} (H : UniqueBelow n) {T : List Char} :
    ∀ {cs cs' : List (List UInt16 × Content)} {b : Nat}
    {es : List Nat}, es.length ≤ n → Members T b es cs → Members T b es cs' → cs = cs' := by
  intro cs
  induction cs with
  | nil =>
    intro cs' b es _ h h'
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · rcases h'.uncons with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
      · rfl
      · cases h0
    · cases e
  | cons c cs ih =>
    intro cs' b es hn h h'
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    rcases h'.uncons with ⟨h0, _⟩ | ⟨_, _, e', r', k', c', cs', he, rfl, hk', h1', h2'⟩
    · cases h0
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    simp only [List.length_cons, List.length_append] at hn
    obtain ⟨rfl, rfl⟩ := H (by omega) h1 h1' (List.prefix_append ..) ⟨r', he.symm⟩
    cases List.append_cancel_left he
    rw [ih (by omega) h2 h2', hk.unique hk']

private theorem uniqueBelow : ∀ n, UniqueBelow n
  | 0 => fun hn h => by have := h.two_le; omega
  | n + 1 => by
    intro hn h h' hl hl'
    rename_i T b e e' l c c'
    obtain ⟨i, k, r, rfl⟩ := h.head
    obtain ⟨i', k', r', rfl⟩ := h'.head
    obtain ⟨s, rfl⟩ := hl
    obtain ⟨s', hs⟩ := hl'
    simp only [List.cons_append, List.cons.injEq] at hs
    obtain ⟨h1, rfl, hs⟩ := hs
    have h2 := codeOf_lt c
    have h3 := codeOf_lt c'
    have hi : i' = i := by omega
    have hc : codeOf c' = codeOf c := by omega
    subst hi
    cases c with
    | array cs =>
      cases c' with
      | array cs' =>
        obtain ⟨_, q, e1, hq⟩ := h.array_inv
        obtain ⟨_, q', e1', hq'⟩ := h'.array_inv
        simp only [List.cons.injEq] at e1 e1'
        obtain ⟨_, e2, rfl⟩ := e1
        obtain ⟨_, e2', rfl⟩ := e1'
        obtain ⟨rfl, _⟩ := List.append_inj hs (by omega)
        simp only [List.length_cons] at hn
        rw [Elements.unique_of (uniqueBelow n) (by omega) hq hq']
        exact ⟨rfl, rfl⟩
      | bool b => cases b <;> cases hc
      | _ => cases hc
    | object cs =>
      cases c' with
      | object cs' =>
        obtain ⟨_, q, e1, hq⟩ := h.object_inv
        obtain ⟨_, q', e1', hq'⟩ := h'.object_inv
        simp only [List.cons.injEq] at e1 e1'
        obtain ⟨_, e2, rfl⟩ := e1
        obtain ⟨_, e2', rfl⟩ := e1'
        obtain ⟨rfl, _⟩ := List.append_inj hs (by omega)
        simp only [List.length_cons] at hn
        rw [Members.unique_of (uniqueBelow n) (by omega) hq hq']
        exact ⟨rfl, rfl⟩
      | bool b => cases b <;> cases hc
      | _ => cases hc
    | number d =>
      cases c' with
      | number d' =>
        obtain ⟨A, x, B, rfl, hx, e1⟩ := h.number_inv
        obtain ⟨A', x', B', e, hx', e1'⟩ := h'.number_inv
        simp only [List.cons.injEq] at e1 e1'
        obtain ⟨e2, e3, rfl⟩ := e1
        obtain ⟨e2', e3', rfl⟩ := e1'
        cases piece_unique e (by omega) (by omega)
        cases hx.unique hx'
        exact ⟨by simp_all, rfl⟩
      | bool b => cases b <;> cases hc
      | _ => cases hc
    | string us =>
      cases c' with
      | string us' =>
        obtain ⟨_, _, e1, hx⟩ := h.string_inv
        obtain ⟨_, _, e1', hx'⟩ := h'.string_inv
        simp only [List.cons.injEq] at e1 e1'
        obtain ⟨rfl, rfl, rfl⟩ := e1
        obtain ⟨rfl, rfl, rfl⟩ := e1'
        cases hx.unique hx'
        exact ⟨rfl, rfl⟩
      | bool b => cases b <;> cases hc
      | _ => cases hc
    | null =>
      cases c' with
      | null =>
        have h4 := h.leaf (by decide) (by decide)
        have h5 := h'.leaf (by decide) (by decide)
        simp only [List.length_cons] at h4 h5
        cases List.eq_nil_of_length_eq_zero (show r.length = 0 by omega)
        cases List.eq_nil_of_length_eq_zero (show r'.length = 0 by omega)
        exact ⟨rfl, rfl⟩
      | bool b => cases b <;> cases hc
      | _ => cases hc
    | bool b =>
      have h4 := h.leaf (by cases b <;> decide) (by cases b <;> decide)
      cases c' with
      | bool b' =>
        have h5 := h'.leaf (by cases b' <;> decide) (by cases b' <;> decide)
        simp only [List.length_cons] at h4 h5
        cases List.eq_nil_of_length_eq_zero (show r.length = 0 by omega)
        cases List.eq_nil_of_length_eq_zero (show r'.length = 0 by omega)
        cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | cases hc
      | _ => cases b <;> cases hc

theorem Entry.unique {T : List Char} {b : Nat} {e e' l : List Nat} {c c' : Content} (h : Entry T b e c)
    (h' : Entry T b e' c') (hl : e <+: l) (hl' : e' <+: l) : e = e' ∧ c = c' :=
  uniqueBelow _ (Nat.le_refl _) h h' hl hl'

/-! ## Going through an index -/

theorem numAt_prefix {t : Array Nat} {p : Nat} {l : List Nat} (h : l <+: t.toList.drop p) {i : Nat}
    (hi : i < l.length) : p + i < t.size ∧ numAt t (p + i) = l[i] := by
  have hl := h.length_le
  simp only [List.length_drop, Array.length_toList] at hl
  have h' : p + i < t.size := by omega
  refine ⟨h', ?_⟩
  rw [numAt, dite_eq_left h', h.getElem hi, List.getElem_drop, Array.getElem_toList]

/-- The value at entry `p` of the index `t` says `c`. -/
@[expose] def EntryAt (T : List Char) (t : Array Nat) (p : Nat) (c : Content) : Prop :=
  ∃ es, es <+: t.toList.drop p ∧ Entry T p es c

/-- The entry `p` of the index `t` is that of the string or name `us`. -/
@[expose] def StringIn (T : List Char) (t : Array Nat) (p : Nat) (us : List UInt16) : Prop :=
  StringEntry T (numAt t p) (numAt t (p + 1)) us

theorem EntryAt.unique {T : List Char} {t : Array Nat} {p : Nat} {c c' : Content} (h : EntryAt T t p c)
    (h' : EntryAt T t p c') : c = c' :=
  let ⟨_, hl, h⟩ := h
  let ⟨_, hl', h'⟩ := h'
  (h.unique h' hl hl').2

theorem EntryAt.code {T : List Char} {t : Array Nat} {p : Nat} {c : Content} (h : EntryAt T t p c) :
    numAt t p % 8 = codeOf c := by
  obtain ⟨es, hl, h⟩ := h
  obtain ⟨i, k, r, rfl⟩ := h.head
  have := (numAt_prefix hl (i := 0) (by simp)).2
  have := codeOf_lt c
  simp only [Nat.add_zero, List.getElem_cons_zero] at *
  omega

theorem after_eq {T : List Char} {t : Array Nat} {p : Nat} {es : List Nat} {c : Content} (h : Entry T p es c)
    (hl : es <+: t.toList.drop p) : after t p = p + es.length := by
  have hc := EntryAt.code ⟨es, hl, h⟩
  have h1 := (numAt_prefix hl (i := 1) (by have := h.two_le; omega)).2
  rw [after, hc]
  cases c with
  | array cs =>
    obtain ⟨k, r, rfl, _⟩ := h.array_inv
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    simp only [codeOf, true_or, ite_true, h1, List.length_cons]; omega
  | object cs =>
    obtain ⟨k, r, rfl, _⟩ := h.object_inv
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    simp only [codeOf, or_true, ite_true, h1, List.length_cons]; omega
  | bool b => rw [h.leaf (by cases b <;> decide) (by cases b <;> decide)]; cases b <;> rfl
  | null => rw [h.leaf (by decide) (by decide)]; rfl
  | number => rw [h.leaf (by simp [codeOf, kNumber, kArray]) (by simp [codeOf, kNumber, kObject])]; rfl
  | string => rw [h.leaf (by simp [codeOf, kString, kArray]) (by simp [codeOf, kString, kObject])]; rfl

theorem prefix_tail {l r s : List Nat} {p : Nat} (h : l ++ r <+: s.drop p) : r <+: s.drop (p + l.length) := by
  obtain ⟨u, h⟩ := h
  refine ⟨u, ?_⟩
  rw [← List.drop_drop, ← h, List.append_assoc, List.drop_left]

open Doc.Node (foldFrom foldMembersFrom)

theorem foldFrom_eq {T : List Char} {t : Array Nat} : ∀ {cs : List Content} {p : Nat} {es : List Nat},
    Elements T p es cs → es <+: t.toList.drop p →
    ∃ ps : List Nat, ps.length = cs.length ∧
      (∀ i (h : i < ps.length) (h' : i < cs.length), EntryAt T t ps[i] cs[i]) ∧
      ∀ {β ε : Type} (f : β → Nat → Except ε β) (x : β), foldFrom t f p (p + es.length) x = ps.foldlM f x := by
  intro cs
  induction cs with
  | nil =>
    intro p es h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · refine ⟨[], rfl, fun i h => by simp at h, fun f x => ?_⟩
      rw [foldFrom, ite_eq_right (by simp)]; rfl
    · cases e
  | cons c cs ih =>
    intro p es h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    have hl1 := (List.prefix_append e r).trans hl
    obtain ⟨ps, h3, h4, h5⟩ := ih h2 (prefix_tail hl)
    refine ⟨p :: ps, by simp [h3], ?_, fun f x => ?_⟩
    · rintro (_ | i) hi hi'
      · exact ⟨e, hl1, h1⟩
      · exact h4 i _ _
    · have := h1.two_le
      have hp := (numAt_prefix hl1 (i := 0) (by omega)).1
      rw [foldFrom, ite_eq_left (by simp only [List.length_append]; omega), after_eq h1 hl1,
        dite_eq_left ⟨by omega, by omega⟩, List.foldlM_cons]
      cases f x p with
      | error => rfl
      | ok y =>
        have := h5 f y
        rw [List.length_append, ← Nat.add_assoc]; exact this

theorem foldMembersFrom_eq {T : List Char} {t : Array Nat} : ∀ {ms : List (List UInt16 × Content)} {p : Nat}
    {es : List Nat}, Members T p es ms → es <+: t.toList.drop p →
    ∃ ps : List Nat, ps.length = ms.length ∧
      (∀ i (h : i < ps.length) (h' : i < ms.length), StringIn T t ps[i] ms[i].1 ∧ EntryAt T t (ps[i] + 2) ms[i].2) ∧
      ∀ {β ε : Type} (f : β → Nat → Except ε β) (x : β),
        foldMembersFrom t f p (p + es.length) x = ps.foldlM f x := by
  intro ms
  induction ms with
  | nil =>
    intro p es h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · refine ⟨[], rfl, fun i h => by simp at h, fun f x => ?_⟩
      rw [foldMembersFrom, ite_eq_right (by simp)]; rfl
    · cases e
  | cons c cs ih =>
    intro p es h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    have hl1 : e ++ r <+: t.toList.drop (p + 2) := prefix_tail (l := [k₁, k₂]) hl
    have hl2 := (List.prefix_append e r).trans hl1
    obtain ⟨ps, h3, h4, h5⟩ := ih h2 (prefix_tail hl1)
    have hp := numAt_prefix hl (i := 0) (by simp)
    have hp' := numAt_prefix hl (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at hp hp'
    refine ⟨p :: ps, by simp [h3], ?_, fun f x => ?_⟩
    · rintro (_ | i) hi hi'
      · refine ⟨?_, e, hl2, h1⟩
        simp only [StringIn, List.getElem_cons_zero, hp.2, hp'.2]; exact hk
      · exact h4 i _ _
    · have e' : p + (k₁ :: k₂ :: (e ++ r)).length = p + 2 + e.length + r.length := by
        simp only [List.length_cons, List.length_append]; omega
      rw [e', foldMembersFrom, ite_eq_left (by omega), after_eq h1 hl2, dite_eq_left ⟨by omega, hp.1⟩,
        List.foldlM_cons]
      cases f x p with
      | error => rfl
      | ok y => exact h5 f y

end Internal

open Internal

/-! ## What a node says -/

namespace Doc

/-- The characters of the document. -/
@[expose] def HasText (d : Doc) (T : List Char) : Prop := utf8String T = d.bytes.data.toList

namespace Node

variable {d : Doc}

/-- The entry of the value `n` in the index describes a piece of the text that says `c`. -/
@[expose] def Says (n : d.Node) (c : Content) : Prop := ∃ T, d.HasText T ∧ EntryAt T d.index n.entry c

/-- The entry of the string or name `n` describes a piece of the text that says `us`. -/
@[expose] def SaysString (n : d.Node) (us : List UInt16) : Prop := ∃ T, d.HasText T ∧ StringIn T d.index n.entry us

theorem Says.unique {n : d.Node} {c c' : Content} (h : n.Says c) (h' : n.Says c') : c = c' := by
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨T', hT', h'⟩ := h'
  cases utf8String_inj.1 (hT.trans hT'.symm)
  exact h.unique h'

theorem Says.code {n : d.Node} {c : Content} (h : n.Says c) : n.code = codeOf c := let ⟨_, _, h⟩ := h; h.code

end Node

/-- The root says what the text says. -/
theorem root_says (d : Doc) {c : Content} : d.root.Says c ↔ JsonBytes .none d.bytes.data.toList c := by
  have key : ∀ {c}, JsonBytes .none d.bytes.data.toList c → d.root.Says c := by
    rintro c ⟨T, hT, hc⟩
    exact ⟨T, hT, _, List.prefix_refl _, index_entry d.small d.valid hT hc⟩
  refine ⟨fun h => ?_, key⟩
  obtain ⟨T, c', hT, hc, _⟩ := index_describes d.small d.valid
  cases h.unique (key ⟨T, hT, hc⟩)
  exact ⟨T, hT, hc⟩

theorem exists_root_says (d : Doc) : ∃ c, d.root.Says c :=
  let ⟨T, c, hT, hc, _⟩ := index_describes d.small d.valid
  ⟨c, d.root_says.2 ⟨T, hT, hc⟩⟩

/-! ## Accessors -/

namespace Node

variable {d : Doc} {n : d.Node}

/-- The kind of a content. -/
@[expose] def kindOfContent : Content → JsonKind
  | .null => .null | .bool _ => .bool | .number _ => .number | .string _ => .string | .array _ => .array
  | .object _ => .object

theorem Says.kind {c : Content} (h : n.Says c) : n.kind = kindOfContent c := by
  rw [Node.kind, h.code]
  cases c with | bool b => cases b <;> rfl | _ => rfl

theorem Says.isNull {c : Content} (h : n.Says c) : n.isNull = true ↔ c = .null := by
  rw [Node.isNull, h.code]
  cases c with
  | bool b => cases b <;> simp [codeOf, kTrue, kFalse, kNull]
  | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull]

theorem Says.bool? {c : Content} (h : n.Says c) {b : Bool} : n.bool? = .ok b ↔ c = .bool b := by
  simp only [Node.bool?, h.code]
  cases c with
  | bool b' => cases b <;> cases b' <;> simp [codeOf, kTrue, kFalse]
  | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull, kTrue, kFalse, wrongType, fail]

/-- **The elements of an array.** `ns` are their nodes, and every function that goes through the array sees
them in this order. -/
theorem Says.foldElems {cs : List Content} (h : n.Says (.array cs)) :
    ∃ ns : List d.Node, ns.length = cs.length ∧
      (∀ i (h : i < ns.length) (h' : i < cs.length), ns[i].Says cs[i]) ∧
      ∀ {β : Type} (f : β → d.Node → Except d.Error β) (x : β), n.foldElems f x = ns.foldlM f x := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k, r, rfl, hr⟩ := h.array_inv
  have h1 := (numAt_prefix hl (i := 1) (by simp)).2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
  obtain ⟨ps, h2, h3, h4⟩ := foldFrom_eq hr (prefix_tail (l := [k, _]) hl)
  refine ⟨ps.map (⟨·⟩), by simp [h2], fun i hi hi' => ?_, fun f x => ?_⟩
  · rw [List.getElem_map]; exact ⟨T, hT, h3 i _ _⟩
  · rw [Node.foldElems, hc, ite_eq_left (show codeOf (.array cs) = kArray from rfl), second, h1, h4, List.foldlM_map]

/-- The members of an object, in the order of the text, those with repeated names included. -/
theorem Says.foldMembers {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) :
    ∃ ns : List (d.Node × d.Node), ns.length = ms.length ∧
      (∀ i (h : i < ns.length) (h' : i < ms.length), ns[i].1.SaysString ms[i].1 ∧ ns[i].2.Says ms[i].2) ∧
      ∀ {β : Type} (f : β → d.Node → d.Node → Except d.Error β) (x : β),
        n.foldMembers f x = ns.foldlM (fun x m => f x m.1 m.2) x := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k, r, rfl, hr⟩ := h.object_inv
  have h1 := (numAt_prefix hl (i := 1) (by simp)).2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
  obtain ⟨ps, h2, h3, h4⟩ := foldMembersFrom_eq hr (prefix_tail (l := [k, _]) hl)
  refine ⟨ps.map fun p => (⟨p⟩, ⟨p + 2⟩), by simp [h2], fun i hi hi' => ?_, fun f x => ?_⟩
  · rw [List.getElem_map]
    have hi : i < ps.length := by simpa using hi
    exact ⟨⟨T, hT, (h3 i hi hi').1⟩, ⟨T, hT, (h3 i hi hi').2⟩⟩
  · rw [Node.foldMembers, hc, ite_eq_left (show codeOf (.object ms) = kObject from rfl), second, h1, h4, List.foldlM_map]

theorem foldlM_push {α ε : Type} (l : List α) (a : Array α) :
    l.foldlM (fun a x => (.ok (a.push x) : Except ε (Array α))) a = .ok (a ++ l.toArray) := by
  induction l generalizing a with
  | nil => simp [pure, Except.pure]
  | cons x l ih => rw [List.foldlM_cons]; exact (ih _).trans (by simp)

theorem Says.elems? {cs : List Content} (h : n.Says (.array cs)) :
    ∃ ns, n.elems? = .ok ns ∧ ns.size = cs.length ∧
      ∀ i (h : i < ns.size) (h' : i < cs.length), ns[i].Says cs[i] := by
  obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
  exact ⟨ns.toArray, by rw [Node.elems?, h3, foldlM_push]; simp, by simpa using h1, by simpa using h2⟩

theorem find_eq {T : List Char} : ∀ {cs : List Content} {p : Nat} {es : List Nat} (i : Nat),
    Elements T p es cs → es <+: d.index.toList.drop p → n.second = p + es.length →
    (cs.length ≤ i → at?.find n p i = none) ∧
      ∀ h : i < cs.length, ∃ m : d.Node, at?.find n p i = some m ∧ EntryAt T d.index m.entry cs[i] := by
  intro cs
  induction cs with
  | nil =>
    intro p es i h _ hs
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · refine ⟨fun _ => ?_, fun h => by simp at h⟩
      rw [at?.find.eq_def, ite_eq_right (by simp [hs])]
    · cases e
  | cons c cs ih =>
    intro p es i h hl hs
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    have hl1 := (List.prefix_append e r).trans hl
    have := h1.two_le
    rw [List.length_append] at hs
    rw [at?.find.eq_def, ite_eq_left (by omega)]
    cases i with
    | zero => exact ⟨fun h => by simp at h, fun _ => ⟨⟨p⟩, rfl, e, hl1, h1⟩⟩
    | succ i =>
      simp only [after_eq h1 hl1, List.length_cons, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right,
        List.getElem_cons_succ]
      exact ih i h2 (prefix_tail hl) (by omega)

/-- The element `i` of an array. -/
theorem Says.at? {cs : List Content} (h : n.Says (.array cs)) (i : Nat) :
    (cs.length ≤ i → n.at? i = .ok none) ∧
      ∀ h : i < cs.length, ∃ m, n.at? i = .ok (some m) ∧ m.Says cs[i] := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k, r, rfl, hr⟩ := h.array_inv
  have h1 := (numAt_prefix hl (i := 1) (by simp)).2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
  obtain ⟨h2, h3⟩ := find_eq (n := n) i hr (prefix_tail (l := [k, _]) hl) h1
  rw [Node.at?, hc, ite_eq_left (show codeOf (.array cs) = kArray from rfl)]
  exact ⟨fun h => by rw [h2 h], fun h => let ⟨m, e, hm⟩ := h3 h; ⟨m, by rw [e], T, hT, hm⟩⟩

theorem Says.allMembers? {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) :
    ∃ ns, n.allMembers? = .ok ns ∧ ns.size = ms.length ∧
      ∀ i (h : i < ns.size) (h' : i < ms.length), ns[i].1.SaysString ms[i].1 ∧ ns[i].2.Says ms[i].2 := by
  obtain ⟨ns, h1, h2, h3⟩ := h.foldMembers
  exact ⟨ns.toArray, by rw [Node.allMembers?, h3, foldlM_push]; simp, by simpa using h1, by simpa using h2⟩

end Node

/-! ## `Doc.parse` -/

/-- The declaration of `Doc.parse` with the default options. Nothing is refused but a text that does not fit into
the memory: its size is limited by the machine. -/
@[expose] def declaration : ParserDeclaration ByteArray where
  encoding := .utf8Array
  limits := { size := some (USize.size - 1) }

/-- The answer in the form of the specification. -/
@[expose] def outcome : Except ParseError Doc → Outcome Doc
  | .ok d => .accepted d
  | .error ⟨_, .overLimit ..⟩ => .refused
  | .error _ => .notJson

open Classical in
/-- What a document says: what its root says. -/
noncomputable def content? (d : Doc) : Option Content :=
  if h : ∃ c, d.root.Says c then some h.choose else none

theorem content?_eq (d : Doc) {c : Content} : d.content? = some c ↔ d.root.Says c := by
  have h := d.exists_root_says
  rw [content?, dite_eq_left h, Option.some.injEq]
  exact ⟨fun e => e ▸ h.choose_spec, fun h' => h.choose_spec.unique h'⟩

theorem parse_default (a : ByteArray) : parse a = parseFrom a {} 0 := rfl

theorem parseFrom_ok {a : ByteArray} {d : Doc} (h : parseFrom a {} 0 = .ok d) : d.bytes = a := by
  unfold parseFrom at h
  split at h
  · split at h
    · cases h
    · rw [ite_eq_right (by decide)] at h; cases h; rfl
  · cases h

theorem parseFrom_of_json {a : ByteArray} (hs : a.size < USize.size) (h : IsJsonBytes .none a.data.toList) :
    ∃ d, parseFrom a {} 0 = .ok d := by
  have h := (index_isSome hs).2 h
  unfold parseFrom
  rw [dite_eq_left hs]
  split
  · rename_i e; rw [e] at h; cases h
  · rw [ite_eq_right (by decide)]; exact ⟨_, rfl⟩

/-- The error is the one that the machine finds. -/
theorem parseFrom_error {a : ByteArray} (hs : a.size < USize.size) {e : ParseError}
    (h : parseFrom a {} 0 = .error e) :
    ∃ i k, run a 0 .init = .error (i, k) ∧ e = ⟨Internal.position a 0 i, convertKind a i k⟩ := by
  unfold parseFrom at h
  rw [dite_eq_left hs] at h
  split at h
  · rename_i hi
    rw [index_eq hs] at hi
    cases h
    unfold parseError
    cases hr : run a 0 .init with
    | ok t => rw [hr] at hi; cases hi
    | error x => exact ⟨x.1, x.2, rfl, rfl⟩
  · rw [ite_eq_right (by decide)] at h; cases h

theorem utf8Array_eq {T : List Char} {a : ByteArray} :
    Encoding.utf8Array.encode T = a ↔ utf8String T = a.data.toList := by
  constructor
  · rintro rfl; simp [Encoding.encode]
  · intro h; rw [Encoding.encode, h]

theorem declaration_says {a : ByteArray} {T : List Char} {c : Content} :
    declaration.Says a T c ↔ utf8String T = a.data.toList ∧ JsonText .none T c := by
  simp [ParserDeclaration.Says, declaration, utf8Array_eq]

mutual
theorem treat?_keepAll : ∀ c : Content, c.treat? .keepAll = some c
  | .null | .bool _ | .number _ | .string _ => rfl
  | .array es => by simp [Content.treat?, treatElements?_keepAll es]
  | .object ms => by rw [Content.treat?, treatMembers?_keepAll ms]; rfl
theorem treatElements?_keepAll : ∀ es : List Content, Content.treatElements? .keepAll es = some es
  | [] => rfl
  | c :: es => by simp [Content.treatElements?, treat?_keepAll c, treatElements?_keepAll es]
theorem treatMembers?_keepAll : ∀ ms : List (List UInt16 × Content), Content.treatMembers? .keepAll ms = some ms
  | [] => rfl
  | (k, c) :: ms => by
    rw [Content.treatMembers?, treat?_keepAll c, treatMembers?_keepAll ms]; rfl
end

/-- **`Doc.parse` is a conforming JSON parser**: with the default options it accepts exactly the JSON texts
that are smaller than `USize.size`, and the document says what the text says, repeated names and lone
surrogates included. -/
theorem parse_conforms : Parser.Conforms declaration content? (fun a => outcome (parse a)) where
  accepts {a T c c'} h hl _ := by
    obtain ⟨hT, h⟩ := declaration_says.1 h
    have hs : a.size < USize.size := by
      have h1 : (utf8String T).length ≤ USize.size - 1 := hl.size _ rfl
      rw [hT, Array.length_toList] at h1
      have := USize.size_pos
      exact Nat.lt_of_le_of_lt h1 (by omega)
    obtain ⟨d, hd⟩ := parseFrom_of_json hs ⟨c, T, hT, h⟩
    exact ⟨d, by rw [parse_default, hd]; rfl⟩
  returns {a T c d} h hd := by
    obtain ⟨hT, h⟩ := declaration_says.1 h
    have hd : parseFrom a {} 0 = .ok d := by
      simp only [parse_default] at hd; unfold outcome at hd; split at hd <;> first | (cases hd; assumption) | cases hd
    have hb := parseFrom_ok hd
    refine ⟨c, c, treat?_keepAll c, d.content?_eq.2 (d.root_says.2 ⟨T, by rw [hT, hb], h⟩), ?_⟩
    exact .refl (fun _ => rfl) c
  extends_ {a d} h hd := by
    have hd : parseFrom a {} 0 = .ok d := by
      simp only [parse_default] at hd; unfold outcome at hd; split at hd <;> first | (cases hd; assumption) | cases hd
    obtain ⟨c, hc⟩ := d.exists_root_says
    obtain ⟨T, hT, hc⟩ := d.root_says.1 hc
    exact absurd ⟨T, c, declaration_says.2 ⟨by rw [hT, parseFrom_ok hd], hc⟩⟩ h
  truthful {a} h hj := by
    obtain ⟨T, c, hj⟩ := hj
    obtain ⟨hT, hj⟩ := declaration_says.1 hj
    by_cases hs : a.size < USize.size
    · obtain ⟨d, hd⟩ := parseFrom_of_json hs ⟨c, T, hT, hj⟩
      rw [parse_default, hd] at h; cases h
    · rw [parse_default, parseFrom, dite_eq_right hs] at h; cases h

/-- It refuses what is over its limit. -/
theorem parse_enforces : Parser.Enforces declaration (fun a => outcome (parse a)) := by
  rintro a T c d (h | ⟨_, h, _⟩) hd
  · obtain ⟨hT, h⟩ := declaration_says.1 h
    have hd : parseFrom a {} 0 = .ok d := by
      simp only [parse_default] at hd; unfold outcome at hd; split at hd <;> first | (cases hd; assumption) | cases hd
    refine ⟨fun n hn => ?_, fun _ h => (nomatch h), fun _ _ _ _ => trivial, fun _ _ => trivial⟩
    cases hn
    have := d.small
    rw [parseFrom_ok hd] at this
    rw [hT, Array.length_toList]
    exact Nat.le_sub_one_of_lt this
  · exact h.elim

/-- **Where an error is reported**, for a text smaller than `USize.size`: the bytes before the position can be
continued to a JSON text, and with the next byte they cannot; or the position is the end of the text, which is
not JSON. -/
theorem parse_error {a : ByteArray} (hs : a.size < USize.size) {e : ParseError} (h : parse a = .error e) :
    e.pos.offset ≤ a.size ∧ (∃ R, IsJsonBytes .none (a.data.toList.take e.pos.offset ++ R)) ∧
      (e.pos.offset < a.size → ∀ R, ¬ IsJsonBytes .none (a.data.toList.take (e.pos.offset + 1) ++ R)) ∧
      (e.pos.offset = a.size → ¬ IsJsonBytes .none a.data.toList) := by
  rw [parse_default] at h
  obtain ⟨i, k, hr, rfl⟩ := parseFrom_error hs h
  have e' : (Internal.position a 0 i).offset = i := Nat.zero_add i
  simp only [e']
  exact run_error hr

end Doc

end JsonLib
