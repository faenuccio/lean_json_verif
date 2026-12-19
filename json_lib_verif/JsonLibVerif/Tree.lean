/-
# The tree

`Doc.Node.Says.toJson_ok`, `toJson_error`: `toJson` returns a tree exactly if the policy that belongs to the options
gives a value to what the node says, and then the tree is this value.
-/
module

public import JsonLib.Json
public import Std.Data.TreeMap.Lemmas
public import Std.Data.TreeSet.Lemmas
public import JsonLibVerif.Strings
public import JsonLibVerif.Numbers
public import JsonSpec.Proofs.Properties

public section

namespace JsonLib
open JsonLib.Internal.Names

open JsonSpec

/-! ## What a tree means -/

mutual
/-- The value that a tree stands for. -/
@[expose] def Json.value : Json → Value
  | .null => .null
  | .bool b => .bool b
  | .number n c x h => .number (JsonNumber.mk n c x h).decimal
  | .str s => .string s.toList
  | .arr ⟨es⟩ => .array (Json.values es)
  | .obj names ⟨vs⟩ => .object ((names.keys.toList.map String.toList).zip (Json.values vs))
@[expose] def Json.values : List Json → List Value
  | [] => []
  | v :: vs => v.value :: Json.values vs
end

@[simp] theorem Json.value_num (n : JsonNumber) : (Json.num n).value = .number n.decimal := by
  cases n; rfl

theorem Json.values_eq_map (vs : List Json) : values vs = vs.map value := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [values, ih]; rfl

theorem Json.value_arr (es : Array Json) : (Json.arr es).value = .array (es.toList.map value) := by
  obtain ⟨es⟩ := es; rw [value, values_eq_map]

theorem Json.value_obj (names : Names) (vs : Array Json) :
    (Json.obj names vs).value = .object ((names.keys.toList.map String.toList).zip (vs.toList.map value)) := by
  obtain ⟨vs⟩ := vs; rw [value, values_eq_map]

/-- The choices that a tree is read with. Where an option leaves a choice to the caller, a tree has none to leave,
and the text is refused. -/
@[expose] def ReadOptions.policy (o : ReadOptions) : Policy where
  loneSurrogates := if o.loneSurrogates == .replace then .replace else .reject
  repeatedNames := match o.repeatedNames with
    | .keepFirst => .keepFirst
    | .keepLast => .keepLast
    | _ => .reject

/-! ## Distinct names -/

namespace Names

theorem ofKeys?_eq (ks : Array String) : (∃ n, ofKeys? ks = some n ∧ n.keys = ks ∧ ks.toList.Nodup) ∨
    (ofKeys? ks = none ∧ ¬ ks.toList.Nodup) := by
  unfold ofKeys?
  split
  · next h => exact .inl ⟨_, rfl, rfl, distinctKeys_iff.1 h⟩
  · next h => exact .inr ⟨rfl, fun h' => h (distinctKeys_iff.2 h')⟩

theorem ofKeysLike?_eq (g : Names) (ks : Array String) :
    (∃ n, ofKeysLike? g ks = some n ∧ n.keys = ks ∧ ks.toList.Nodup) ∨
    (ofKeysLike? g ks = none ∧ ¬ ks.toList.Nodup) := by
  unfold ofKeysLike?
  split
  · next h =>
    have h := eq_of_beq h
    exact .inl ⟨g, rfl, h, h ▸ g.distinct⟩
  · exact ofKeys?_eq ks

end Names

namespace Internal

/-! ## The members that are kept -/

/-- A member in the terms of the specification. -/
@[expose] def member (m : String × Json) : List Char × Value := (m.1.toList, m.2.value)

theorem toList_inj {s s' : String} : s.toList = s'.toList ↔ s = s' :=
  ⟨fun h => by rw [← String.ofList_toList (s := s), h, String.ofList_toList], congrArg _⟩

theorem names_member (ms : List (String × Json)) : names (ms.map member) = (ms.map (·.1)).map String.toList := by
  simp [names, member]

theorem nodup_toList {ks : List String} : (ks.map String.toList).Nodup ↔ ks.Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [ih, toList_inj]

/-- The members read so far, in the order in which a search finds the one to be kept first. -/
@[expose] def order (last : Bool) (l : List (String × Json)) : List (List Char × Value) :=
  if last then (l.map member).reverse else l.map member

structure Selected (last : Bool) (l : List (String × Json))
    (s : Array String × Array Json × Std.TreeMap String Nat) : Prop where
  size : s.1.size = s.2.1.size
  place : ∀ (k : String) (i : Nat), s.2.2[k]? = some i ↔ s.1[i]? = some k
  value : ∀ (k : String) (i : Nat), s.1[i]? = some k →
    Value.lookup (order last l) k.toList = (s.2.1[i]?).map Json.value
  other : ∀ k : String, s.2.2[k]? = none → Value.lookup (order last l) k.toList = none

theorem order_snoc (last : Bool) (l : List (String × Json)) (m : String × Json) (k : List Char) :
    Value.lookup (order last (l ++ [m])) k =
      if last then (if m.1.toList = k then some m.2.value else Value.lookup (order last l) k)
      else (Value.lookup (order last l) k).or (if m.1.toList = k then some m.2.value else none) := by
  cases last
  · simp only [order, Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil,
      Value.lookup_append, Value.lookup_cons]; rfl
  · simp only [order, ite_true, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Value.lookup_cons]; rfl

theorem Selected.step {last : Bool} {l : List (String × Json)} {s} (h : Selected last l s) (m : String × Json) :
    Selected last (l ++ [m]) (selectStep last s m) := by
  obtain ⟨ks, vs, at_⟩ := s
  obtain ⟨k, v⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold selectStep
  cases hk : at_[k]? with
  | none =>
    have hn : ∀ i, ks[i]? ≠ some k := fun i hi => by rw [(h2 k i).2 hi] at hk; cases hk
    simp only [hk]
    refine ⟨by simp [h1], fun k' i => ?_, fun k' i hi => ?_, fun k' hi => ?_⟩
    · simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, Array.getElem?_push]
      by_cases e : k = k'
      · subst e
        by_cases hi : i = ks.size
        · simp [hi]
        · have := hn i; simp [hi, this, Ne.symm hi]
      · rw [ite_eq_right e, h2]
        by_cases hi : i = ks.size
        · subst hi; simp [e]
        · simp [hi]
    · simp only [Array.getElem?_push] at hi ⊢
      rw [order_snoc]
      by_cases e : i = ks.size
      · subst e
        simp only [ite_true, Option.some.injEq] at hi
        subst hi
        have := h4 k hk
        cases last <;> simp [this, h1]
      · rw [ite_eq_right e] at hi
        have hne : k ≠ k' := by rintro rfl; exact hn i hi
        have := h3 k' i hi
        rw [h1] at e
        cases last <;> simp [toList_inj, hne, this, e]
    · simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hi
      split at hi
      · cases hi
      · next e =>
        rw [order_snoc]
        have := h4 k' hi
        cases last <;> simp [toList_inj, e, this]
  | some j =>
    have hj := (h2 k j).1 hk
    have hj' : j < vs.size := by rw [← h1]; exact (Array.getElem?_eq_some_iff.1 hj).1
    simp only [hk]
    refine ⟨by cases last <;> simp [h1], h2, fun k' i hi => ?_, fun k' hi => ?_⟩
    · rw [order_snoc]
      by_cases e : k = k'
      · subst e
        have := (h2 k i).2 hi
        rw [hk] at this; cases this
        have := h3 k j hj
        cases last
        · simp [this, Array.getElem?_eq_getElem hj']
        · simp [hj']
      · have hne : j ≠ i := by
          rintro rfl; rw [hj] at hi; exact e (Option.some.inj hi)
        have := h3 k' i hi
        cases last <;> simp [toList_inj, e, this, hne]
    · have e : k ≠ k' := by rintro rfl; rw [hk] at hi; cases hi
      rw [order_snoc]
      have := h4 k' hi
      cases last <;> simp [toList_inj, e, this]

theorem selected (last : Bool) (l : List (String × Json)) :
    Selected last l (l.foldl (selectStep last) (#[], #[], {})) := by
  suffices h : ∀ (l l' : List (String × Json)) s, Selected last l' s →
      Selected last (l' ++ l) (l.foldl (selectStep last) s) by
    have := h l [] (#[], #[], {}) ⟨rfl, by simp, by simp, fun k _ => by cases last <;> rfl⟩
    simpa using this
  intro l
  induction l with
  | nil => intro l' s h; simpa using h
  | cons m l ih =>
    intro l' s h
    have := ih _ _ (h.step m)
    simpa using this

theorem lookup_zip {ks : List String} {vs : List Json} (hl : ks.length = vs.length) (hn : ks.Nodup) {i : Nat}
    {k : String} (hi : ks[i]? = some k) :
    Value.lookup ((ks.map String.toList).zip (vs.map Json.value)) k.toList = (vs[i]?).map Json.value := by
  induction ks generalizing vs i with
  | nil => simp at hi
  | cons k' ks ih =>
    cases vs with
    | nil => cases hl
    | cons v vs =>
      obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, Value.lookup_cons]
      cases i with
      | zero => simp at hi; subst hi; simp
      | succ i =>
        have hi : ks[i]? = some k := by simpa using hi
        have : k' ≠ k := by rintro rfl; exact hm (List.mem_of_getElem? hi)
        rw [ite_eq_right (by simpa [toList_inj] using this), ih (by simpa using hl) hn hi]; simp

/-- What `selectMembers` returns: distinct names, with the values that are to be kept. -/
theorem selectMembers_spec (last : Bool) {ks : Array String} {vs : Array Json} :
    (selectMembers last ks vs).1.toList.Nodup ∧ ∀ k,
      Value.lookup (((selectMembers last ks vs).1.toList.map String.toList).zip
        ((selectMembers last ks vs).2.toList.map Json.value)) k =
      Value.lookup (order last (ks.toList.zip vs.toList)) k := by
  rw [selectMembers_eq]
  have h := selected last (ks.toList.zip vs.toList)
  generalize (ks.toList.zip vs.toList).foldl (selectStep last) (#[], #[], {}) = s at h
  obtain ⟨ks', vs', at_⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4 ⊢
  have hn : ks'.toList.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    have e1 := (h2 ks'.toList[i] i).2 (by simp at hi ⊢)
    have e2 := (h2 ks'.toList[i] j).2 (by rw [e]; simp at hj ⊢)
    rw [e1] at e2
    cases e2; omega
  refine ⟨hn, fun k => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ s : String, k = s.toList := ⟨String.ofList k, String.toList_ofList.symm⟩
  cases hk : at_[k]? with
  | some i =>
    have hi := (h2 k i).1 hk
    rw [h3 k i hi, lookup_zip (i := i) (by simpa using h1) hn (by simpa using hi)]; simp
  | none =>
    rw [h4 k hk, Value.lookup_eq_none_iff, names]
    intro hm
    obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
    have := (List.of_mem_zip (a := m.1) (b := m.2) hm).1
    rw [e] at this
    obtain ⟨k', hk', e⟩ := List.mem_map.1 this
    cases toList_inj.1 e
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk'
    have := (h2 k i).2 (by simpa using hi)
    rw [hk] at this; cases this

end Internal

end JsonLib
