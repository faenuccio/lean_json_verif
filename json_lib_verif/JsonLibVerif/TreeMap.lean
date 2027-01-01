/-
# Maps with strings as keys

What the reader of `Std.TreeMap String α` returns, in terms of the content; and that a map which is written and read back
has the same members (`Std.TreeMap.Equiv`: the trees may differ in shape, which is why there is no `LawfulJson`).
-/
module

import all JsonLib.Doc
public import JsonLibVerif.FromTree
public import JsonLibVerif.Fields
public import JsonLib.TreeMap

public section

namespace JsonLib

open JsonSpec Internal

/-! ## The member with a name -/

theorem ReadOptions.apply_eq (o : ReadOptions) (us : List UInt16) :
    o.policy.loneSurrogates.apply us = (o.text us).map String.toList := by
  unfold ReadOptions.text ReadOptions.policy
  cases hl : o.loneSurrogates <;> simp [LoneSurrogates.apply, Function.comp_def]

namespace Internal

theorem named_cons {o : ReadOptions} {name : String} {m : List UInt16 × Content} {ms : List (List UInt16 × Content)} :
    o.named name (m :: ms) = if o.text m.1 = some name then m.2 :: o.named name ms else o.named name ms := by
  unfold ReadOptions.named
  by_cases h : o.text m.1 = some name <;> simp [h]

/-- The values of the members with a name, the first and the last one. -/
theorem named_values {o : ReadOptions} (name : String) : ∀ {ms : List (List UInt16 × Content)}
    {ms' : List (List Char × Value)}, Content.members? o.policy ms = some ms' →
    (match (o.named name ms).head? with
      | some c => ∃ v, c.value? o.policy = some v ∧ Value.lookup ms' name.toList = some v
      | none => Value.lookup ms' name.toList = none) ∧
    (match (o.named name ms).getLast? with
      | some c => ∃ v, c.value? o.policy = some v ∧ Value.lookup ms'.reverse name.toList = some v
      | none => Value.lookup ms'.reverse name.toList = none) ∧
    ((names ms').Nodup → (o.named name ms).length ≤ 1)
  | [], ms', h => by
    rw [Content.members?_nil_iff.1 h]
    exact ⟨rfl, rfl, fun _ => Nat.zero_le _⟩
  | (us, c) :: ms, ms', h => by
    obtain ⟨s, v, ms'', h1, h2, h3, rfl⟩ := Content.members?_cons_iff.1 h
    obtain ⟨i1, i2, i3⟩ := named_values name h3
    rw [ReadOptions.apply_eq] at h1
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h1
    rw [named_cons, Value.lookup_cons, List.reverse_cons, Value.lookup_append, Value.lookup_cons]
    simp only [ht, Option.some.injEq]
    by_cases e : t = name
    · subst e
      simp only [ite_true]
      refine ⟨⟨v, h2, rfl⟩, ?_, fun hd => ?_⟩
      · rw [List.getLast?_cons]
        cases hl : (o.named t ms).getLast? with
        | none => rw [hl] at i2; simp only at i2; rw [i2]; exact ⟨v, h2, rfl⟩
        | some c' =>
          rw [hl] at i2
          obtain ⟨w, h4, h5⟩ := i2
          rw [h5]; exact ⟨w, h4, rfl⟩
      · rw [names, List.map_cons, List.nodup_cons] at hd
        have h0 : Value.lookup ms'' t.toList = none := Value.lookup_eq_none_iff.2 hd.1
        cases hl : o.named t ms with
        | nil => simp
        | cons c' l =>
          rw [hl] at i1
          obtain ⟨w, _, h5⟩ := i1
          rw [h0] at h5; cases h5
    · have e' : t.toList ≠ name.toList := fun h => e (toList_inj.1 h)
      simp only [e, e', ite_false]
      refine ⟨i1, ?_, fun hd => i3 ?_⟩
      · have : Value.lookup ([] : List (List Char × Value)) name.toList = none := rfl
        rw [this, Option.or_none]; exact i2
      · rw [names, List.map_cons, List.nodup_cons] at hd; exact hd.2

end Internal

/-- **The member with a name has the value that the object has for it**, if the options give the object a value. -/
theorem ReadOptions.member_value {o : ReadOptions} {ms : List (List UInt16 × Content)} {ms' : List (List Char × Value)}
    (h : (Content.object ms).value? o.policy = some (.object ms')) (name : String) :
    match o.member (.object ms) name with
    | some (some c) => ∃ v, c.value? o.policy = some v ∧ Value.lookup ms' name.toList = some v
    | some none => Value.lookup ms' name.toList = none
    | none => False := by
  obtain ⟨ms₁, ms₂, h1, h2, h3⟩ := Content.value?_object_iff.1 h
  cases h3
  obtain ⟨i1, i2, i3⟩ := named_values name h1
  have distinct : o.policy.repeatedNames = .reject → ms' = ms₁ ∧ (names ms₁).Nodup := by
    intro e
    rw [e] at h2
    obtain ⟨rfl, hd⟩ := JsonSpec.RepeatedNames.reject_apply_iff.1 h2
    exact ⟨rfl, hd⟩
  unfold ReadOptions.member
  cases hr : o.repeatedNames with
  | keepFirst =>
    have : o.policy.repeatedNames = .keepFirst := by simp [ReadOptions.policy, hr]
    rw [this] at h2
    cases h2
    simp only [Value.lookup_selectFirst]
    cases hh : (o.named name ms).head? <;> rw [hh] at i1 <;> exact i1
  | keepLast =>
    have : o.policy.repeatedNames = .keepLast := by simp [ReadOptions.policy, hr]
    rw [this] at h2
    cases h2
    simp only [Value.lookup_selectLast]
    cases hh : (o.named name ms).getLast? <;> rw [hh] at i2 <;> exact i2
  | keepAll =>
    obtain ⟨rfl, hd⟩ := distinct (by simp [ReadOptions.policy, hr])
    simp only [ite_eq_left (i3 hd)]
    cases hh : (o.named name ms).head? <;> rw [hh] at i1 <;> exact i1
  | reject =>
    obtain ⟨rfl, hd⟩ := distinct (by simp [ReadOptions.policy, hr])
    have e : (o.named name ms).getLast? = (o.named name ms).head? := by
      have := i3 hd
      match h : o.named name ms, this with
      | [], _ => rfl
      | [c], _ => rfl
    simp only [e]
    cases hh : (o.named name ms).head? <;> rw [hh] at i1 <;> exact i1

/-- Every name is a string, if the options give the object a value. -/
theorem ReadOptions.text_isSome {o : ReadOptions} {v : Value} : ∀ {ms : List (List UInt16 × Content)},
    (Content.object ms).value? o.policy = some v → ∀ m ∈ ms, (o.text m.1).isSome := by
  intro ms h
  obtain ⟨ms₁, ms₂, h1, h2, h3⟩ := Content.value?_object_iff.1 h
  clear h h2 h3
  induction ms generalizing ms₁ with
  | nil => exact fun _ h => nomatch h
  | cons m ms ih =>
    obtain ⟨us, c⟩ := m
    obtain ⟨s, v, ms'', h2, _, h3, rfl⟩ := Content.members?_cons_iff.1 h1
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [ReadOptions.apply_eq] at h2
      obtain ⟨t, ht, _⟩ := Option.map_eq_some_iff.1 h2
      simp [ht]
    · exact ih _ h3 m hm

/-! ## Reading -/

namespace Internal

open JsonLib.Doc.Node (pick ofEntry)

variable {d : Doc}

theorem choose_ne {old p : Nat} {k v : d.Node} (hv : v.slot ≠ 0) (h : k.choose old v = .ok p) : p ≠ 0 := by
  unfold Doc.Node.choose at h
  split at h
  · cases h; exact hv
  · next h0 => split at h <;> cases h <;> assumption

/-- The map that `noteMember` makes has for each name the entry that `get?` finds. -/
theorem notes_ok : ∀ {ns : List (d.Node × d.Node)} {at_ at' : Std.TreeMap String Nat},
    (∀ m ∈ ns, (∃ us, m.1.SaysString us) ∧ m.2.slot ≠ 0) → (∀ (k : String) (p : Nat), at_[k]? = some p → p ≠ 0) →
    ns.foldlM (fun x m => noteMember x m.1 m.2) at_ = .ok at' →
    (∀ m ∈ ns, ∃ s, m.1.str? = .ok s) ∧ (∀ (k : String) (p : Nat), at'[k]? = some p → p ≠ 0) ∧
      ∀ name, ns.foldlM (pick name) (at_.getD name 0) = .ok (at'.getD name 0)
  | [], at_, at', _, h0, h => by cases h; exact ⟨fun _ h => (nomatch h), h0, fun _ => rfl⟩
  | m :: ns, at_, at', hn, h0, h => by
    obtain ⟨⟨us, hus⟩, hm⟩ := hn m (by simp)
    rw [List.foldlM_cons] at h
    cases hs : m.1.str? with
    | error e => simp only [noteMember, hs] at h; cases h
    | ok s =>
      cases hp : m.1.choose (at_.getD s 0) m.2 with
      | error e => simp only [noteMember, hs, hp] at h; cases h
      | ok p =>
        simp only [noteMember, hs, hp] at h
        have h : ns.foldlM (fun x m => noteMember x m.1 m.2) (at_.insert s p) = .ok at' := h
        obtain ⟨h1, h2, h3⟩ := notes_ok (fun m hm => hn m (by simp [hm])) (fun k q hq => by
          rw [Std.TreeMap.getElem?_insert] at hq
          split at hq
          · cases hq; exact choose_ne hm hp
          · exact h0 k q hq) h
        refine ⟨fun m' hm' => ?_, h2, fun name => ?_⟩
        · rcases List.mem_cons.1 hm' with rfl | hm'
          · exact ⟨s, hs⟩
          · exact h1 m' hm'
        · have e := h3 name
          rw [Std.TreeMap.getD_insert] at e
          rw [List.foldlM_cons, pick]
          rw [hus.str?] at hs
          have hs : d.stringOf us = some s := by
            cases h : d.stringOf us with
            | none => rw [h] at hs; cases hs
            | some t => rw [h] at hs; cases hs; rfl
          by_cases en : s = name
          · subst en
            rw [ite_eq_left (hus.isString.2 hs), hp]
            show ns.foldlM (pick s) p = _
            simpa using e
          · rw [ite_eq_right (fun h => en (by simpa [hs] using hus.isString.1 h))]
            rw [ite_eq_right (by simpa using en)] at e
            exact e

theorem notes_error : ∀ {ns : List (d.Node × d.Node)} {at_ : Std.TreeMap String Nat} {e : d.Error},
    (∀ m ∈ ns, ∃ us, m.1.SaysString us) → ns.foldlM (fun x m => noteMember x m.1 m.2) at_ = .error e →
    (∃ m ∈ ns, m.1.str? = .error e) ∨ ∃ name, ns.foldlM (pick name) (at_.getD name 0) = .error e
  | [], at_, e, _, h => by cases h
  | m :: ns, at_, e, hn, h => by
    obtain ⟨us, hus⟩ := hn m (by simp)
    rw [List.foldlM_cons] at h
    cases hs : m.1.str? with
    | error e' => simp only [noteMember, hs] at h; cases h; exact .inl ⟨m, by simp, hs⟩
    | ok s =>
      have ht : d.stringOf us = some s := by
        rw [hus.str?] at hs
        cases h : d.stringOf us with
        | none => rw [h] at hs; cases hs
        | some t => rw [h] at hs; cases hs; rfl
      cases hp : m.1.choose (at_.getD s 0) m.2 with
      | error e' => simp only [noteMember, hs, hp] at h; cases h; exact .inr ⟨s, by rw [List.foldlM_cons, pick, ite_eq_left (hus.isString.2 ht), hp]; rfl⟩
      | ok p =>
        simp only [noteMember, hs, hp] at h
        have h : ns.foldlM (fun x m => noteMember x m.1 m.2) (at_.insert s p) = .error e := h
        rcases notes_error (fun m hm => hn m (by simp [hm])) h with ⟨m', hm', h⟩ | ⟨name, h⟩
        · exact .inl ⟨m', by simp [hm'], h⟩
        · refine .inr ⟨name, ?_⟩
          rw [Std.TreeMap.getD_insert] at h
          rw [List.foldlM_cons, pick]
          by_cases en : s = name
          · subst en
            rw [ite_eq_left (hus.isString.2 ht), hp]
            show ns.foldlM (pick s) p = _
            simpa using h
          · rw [ite_eq_right (fun h => en (by simpa [ht] using hus.isString.1 h))]
            rw [ite_eq_right (by simpa using en)] at h
            exact h

/-- The loop that decodes the values. -/
theorem decode_fold {α : Type} [FromJson α] :
    ∀ {l : List (String × Nat)} {m : Std.TreeMap String α}, (l.map (·.1)).Nodup →
    (∀ {m'}, l.foldlM (fun m p => decodeMember d m p.1 p.2) m = Except.ok m' →
      (∀ p ∈ l, ∃ x, FromJson.read (d := d) (Internal.node d p.2) = .ok x ∧ m'[p.1]? = some x) ∧ ∀ k, k ∉ l.map (·.1) → m'[k]? = m[k]?) ∧
    ((∀ p ∈ l, ∃ x : α, FromJson.read (d := d) (Internal.node d p.2) = .ok x) →
      ∃ m', l.foldlM (fun m p => decodeMember d m p.1 p.2) m = Except.ok m')
  | [], m, _ => ⟨fun h => by cases h; exact ⟨fun _ h => (nomatch h), fun _ _ => rfl⟩, fun _ => ⟨m, rfl⟩⟩
  | p :: l, m, hd => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldlM_cons]
    cases hg : FromJson.read (α := α) (d := d) (Internal.node d p.2) with
    | error e =>
      simp only [decodeMember, hg]
      exact ⟨fun h => (by cases h), fun h => by obtain ⟨x, hx⟩ := h p (by simp); rw [hg] at hx; cases hx⟩
    | ok x =>
      obtain ⟨h1, h2⟩ := decode_fold (l := l) (m := m.insert p.1 x) hd.2
      have e : decodeMember d m p.1 p.2 = .ok (m.insert p.1 x) := by simp only [decodeMember, hg]
      rw [e]
      refine ⟨fun {m'} h => ?_, fun h => h2 fun p hp => h p (by simp [hp])⟩
      obtain ⟨h3, h4⟩ := h1 h
      refine ⟨fun p' hp' => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · exact ⟨x, hg, by rw [h4 _ hd.1]; simp⟩
        · exact h3 p' hp'
      · rw [List.map_cons, List.mem_cons, not_or] at hk
        rw [h4 k hk.2, Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using Ne.symm hk.1)]

theorem decode_error {α : Type} [FromJson α] {e : d.Error} : ∀ {l : List (String × Nat)}
    {m : Std.TreeMap String α}, l.foldlM (fun m p => decodeMember d m p.1 p.2) m = .error e →
    ∃ p ∈ l, FromJson.read (α := α) (d := d) (Internal.node d p.2) = .error e
  | [], m, h => by cases h
  | p :: l, m, h => by
    rw [List.foldlM_cons] at h
    cases hg : FromJson.read (α := α) (d := d) (Internal.node d p.2) with
    | error e' => simp only [decodeMember, hg] at h; cases h; exact ⟨p, by simp, hg⟩
    | ok x =>
      have e : decodeMember d m p.1 p.2 = .ok (m.insert p.1 x) := by simp only [decodeMember, hg]
      rw [e] at h
      obtain ⟨q, hq, h⟩ := decode_error (m := m.insert p.1 x) h
      exact ⟨q, by simp [hq], h⟩

end Internal

namespace Doc.Node

open Internal

variable {d : Doc} {n : d.Node} {c : Content}

/-- The pass over the members: it succeeds for an object whose names are strings, none of them an error for `get?`, and
gives the entries that `get?` finds. -/
theorem Says.notes (h : n.Says c) :
    (∀ {at_}, n.foldMembers noteMember ({} : Std.TreeMap String Nat) = .ok at_ →
      ∃ ms, c = .object ms ∧ (∀ m ∈ ms, (d.options.text m.1).isSome) ∧ (∀ (k : String) (p : Nat), at_[k]? = some p → p ≠ 0) ∧
        ∀ k, n.get? k = .ok (ofEntry d (at_.getD k 0))) ∧
    (∀ ms, c = .object ms → (∀ m ∈ ms, (d.options.text m.1).isSome) → (∀ k, d.options.member c k ≠ none) →
      ∃ at_, n.foldMembers noteMember ({} : Std.TreeMap String Nat) = .ok at_) := by
  by_cases hc : ∃ ms, c = .object ms
  · obtain ⟨ms, rfl⟩ := hc
    obtain ⟨ns, h1, h2, h3⟩ := h.foldMembers
    have hn : ∀ m ∈ ns, (∃ us, m.1.SaysString us) ∧ m.2.slot ≠ 0 := fun m hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact ⟨⟨_, (h2 i hi (by omega)).1⟩, (h2 i hi (by omega)).2.2⟩
    have hg : ∀ name, n.get? name = (ns.foldlM (pick name) 0).map (ofEntry d) := fun name => by
      rw [Node.get?, h3]
      show (ns.foldlM (pick name) 0).bind _ = _
      cases ns.foldlM (pick name) 0 <;> rfl
    have h0 : ∀ name, (({} : Std.TreeMap String Nat).getD name 0) = 0 := fun _ => Std.TreeMap.getD_emptyc
    rw [h3]
    constructor
    · intro at_ ha
      obtain ⟨a1, a2, a3⟩ := notes_ok hn (fun k p hp => by simp at hp) ha
      refine ⟨ms, rfl, fun m hm => ?_, a2, fun k => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        obtain ⟨s, hs⟩ := a1 ns[i] (List.getElem_mem _)
        rw [((h2 i (by omega) hi).1).str?] at hs
        show (d.stringOf _).isSome
        cases h : d.stringOf ms[i].1 with
        | none => rw [h] at hs; cases hs
        | some t => rfl
      · have := a3 k
        rw [h0] at this
        rw [hg, this]; rfl
    · intro ms' e ht hm
      cases e
      cases ha : ns.foldlM (fun x m => noteMember x m.1 m.2) ({} : Std.TreeMap String Nat) with
      | ok at_ => exact ⟨at_, rfl⟩
      | error e =>
        rcases notes_error (fun m hm => (hn m hm).1) ha with ⟨m, hm', he⟩ | ⟨name, he⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm'
          have hs := (h2 i hi (by omega)).1
          obtain ⟨t, hs'⟩ := Option.isSome_iff_exists.1 (ht ms[i] (List.getElem_mem _))
          have hs' : d.stringOf ms[i].1 = some t := hs'
          rw [hs.str?, hs'] at he; cases he
        · rw [h0] at he
          have := h.get? name
          rw [hg, he, step_name] at this
          cases hk : d.options.member (.object ms) name with
          | none => exact absurd hk (hm name)
          | some x => rw [hk] at this; exact this.elim
  · have hk : n.code ≠ kObject := by
      rw [h.code]
      cases c with
      | object ms => exact absurd ⟨ms, rfl⟩ hc
      | bool b => cases b <;> decide
      | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull]
    rw [Node.foldMembers, ite_eq_right hk]
    exact ⟨fun h => (by cases h), fun ms e => absurd ⟨ms, e⟩ hc⟩

/-- The errors of the pass over the members are true: the node is no object, a name is not a string, or a name is repeated. -/
theorem Says.notes_holds (h : n.Says c) (hn : d.IsValue n) {e : d.Error}
    (he : n.foldMembers noteMember ({} : Std.TreeMap String Nat) = .error e) : e.Holds := by
  by_cases hk : n.code = kObject
  · obtain ⟨cs, rfl⟩ := h.isObject hk
    obtain ⟨ms, hms, _, _⟩ := h.allMembers?
    rw [foldMembers_all hms] at he
    have hs := h.names hms
    rcases notes_error (fun m hm => hs m (by simpa using hm)) he with ⟨m, hm, he⟩ | ⟨name, he⟩
    · have hm : m ∈ ms := by simpa using hm
      obtain ⟨us, hu⟩ := hs m hm
      rw [hu.str?] at he
      split at he
      · cases he
      · next ht =>
        cases he
        obtain ⟨h1, h2⟩ := stringOf_eq_none.1 ht
        exact ⟨⟨h1, us, hu, h2⟩, hn.name hms hm⟩
    · rw [Std.TreeMap.getD_emptyc] at he
      refine h.get?_holds hn (name := name) ?_
      rw [Node.get?, foldMembers_all hms]
      show (ms.toList.foldlM (pick name) 0).bind _ = _
      rw [he]; rfl
  · exact h.foldMembers_wrongType hn hk he

end Doc.Node

/-- Every name is a string, and for each string the map has what is right for the member with this name, which the option for
repeated names chooses, or nothing if there is none. -/
instance {α : Type} [JsonMeans α] : JsonMeans (Std.TreeMap String α) where
  Means o c m := ∃ ms, c = .object ms ∧ (∀ m ∈ ms, (o.text m.1).isSome) ∧ ∀ k : String,
    match o.member c k with
    | some (some c') => ∃ x, m[k]? = some x ∧ Means o c' x
    | some none => m[k]? = none
    | none => False

instance {b : Nat} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpecBelow b α] :
    FromJsonSpecBelow b (Std.TreeMap String α) where
  reads_ok {d n c} h hb {m} hm := by
    simp only [FromJson.read] at hm
    split at hm
    · cases hm
    · next at_ ha =>
      obtain ⟨ms, hc, h1, h2, h3⟩ := h.notes.1 ha
      refine ⟨ms, hc, h1, fun k => ?_⟩
      rw [Std.TreeMap.foldlM_eq_foldlM_toList] at hm
      have hd : (at_.toList.map (·.1)).Nodup := by
        rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
      obtain ⟨h4, h5⟩ := (decode_fold (m := ({} : Std.TreeMap String α)) hd).1 hm
      have hg := h.get? k
      rw [h3 k, Doc.step_name] at hg
      cases hp : at_[k]? with
      | none =>
        rw [Std.TreeMap.getD_eq_getD_getElem?, hp] at hg
        rw [Doc.Answers.none hg]
        rw [h5 k (by
          rw [Std.TreeMap.map_fst_toList_eq_keys, Std.TreeMap.mem_keys]
          intro hk
          rw [Std.TreeMap.mem_iff_isSome_getElem?, hp] at hk; cases hk)]
        simp
      | some p =>
        rw [Std.TreeMap.getD_eq_getD_getElem?, hp, Option.getD_some, Doc.Node.ofEntry, ite_eq_right (h2 k p hp)] at hg
        obtain ⟨c', e, hs⟩ := Doc.Answers.some hg
        obtain ⟨x, hx, hx'⟩ := h4 (k, p) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 hp)
        rw [e]
        have hi := h.get?_inside (m := Internal.node d p) (by
          rw [h3 k, Std.TreeMap.getD_eq_getD_getElem?, hp, Option.getD_some, Doc.Node.ofEntry, ite_eq_right (h2 k p hp)])
        exact ⟨x, hx', FromJsonSpecBelow.reads_ok hs (by omega : _ < b) hx⟩
  reads_exists {d n c} h hb hpi := by
    rintro ⟨m, ms, hc, h1, hm⟩
    obtain ⟨at_, ha⟩ := h.notes.2 ms hc h1 fun k e => by have := hm k; rw [e] at this; exact this
    obtain ⟨_, _, _, h2, h3⟩ := h.notes.1 ha
    simp only [FromJson.read, ha]
    rw [Std.TreeMap.foldlM_eq_foldlM_toList]
    have hd : (at_.toList.map (·.1)).Nodup := by
      rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
    refine (decode_fold (m := ({} : Std.TreeMap String α)) hd).2 fun ⟨k, p⟩ hp => ?_
    have hp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp
    have hg := h.get? k
    rw [h3 k, Doc.step_name, Std.TreeMap.getD_eq_getD_getElem?, hp, Option.getD_some, Doc.Node.ofEntry,
      ite_eq_right (h2 k p hp)] at hg
    obtain ⟨c', e, hs⟩ := Doc.Answers.some hg
    have := hm k
    rw [e] at this
    obtain ⟨x, _, hx⟩ := this
    have hi := h.get?_inside (m := Internal.node d p) (by
      rw [h3 k, Std.TreeMap.getD_eq_getD_getElem?, hp, Option.getD_some, Doc.Node.ofEntry, ite_eq_right (h2 k p hp)])
    exact FromJsonSpecBelow.reads_exists (n := Internal.node d p) hs (by omega : _ < b) hpi ⟨x, hx⟩

instance {b : Nat} {α : Type} [FromJson α] [FromJsonErrorsBelow b α] : FromJsonErrorsBelow b (Std.TreeMap String α) where
  read_error {d n c} h hb hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · next h' => cases he; exact h.notes_holds hn h'
    · next at_ ha =>
      obtain ⟨_, _, _, h2, h3⟩ := h.notes.1 ha
      rw [Std.TreeMap.foldlM_eq_foldlM_toList] at he
      obtain ⟨⟨k, p⟩, hp, he⟩ := decode_error he
      have hp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp
      have i : FromJsonErrorsBelow (Internal.Doc.Node.rest n) α := FromJsonErrorsBelow.mono ‹_› (Nat.le_of_lt hb)
      refine h.fieldAt_holds (α := α) (name := k) (p := p) (default? := none) hn ?_ ?_
      · rw [h3 k, Std.TreeMap.getD_eq_getD_getElem?, hp, Option.getD_some]
      · rw [Doc.Node.fieldAt, ite_eq_right (h2 k p hp)]; exact he

/-- Two maps that are right for the same content have the same members, if this holds for their values. -/
theorem treeMap_means_unique {α : Type} [JsonMeans α] {o : ReadOptions} {c : Content}
    (hu : ∀ {c'} {x y : α}, Means o c' x → Means o c' y → x = y) {m m' : Std.TreeMap String α}
    (h : Means o c m) (h' : Means o c m') : m.Equiv m' := by
  change ∃ _, _ at h h'
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h'⟩ := h'
  refine Std.TreeMap.Equiv.of_forall_constGet?_eq fun k => ?_
  have h := h k
  have h' := h' k
  generalize o.member c k = r at h h'
  match r with
  | some (some c') =>
    obtain ⟨x, e, hx⟩ := h
    obtain ⟨y, e', hy⟩ := h'
    rw [e, e', hu hx hy]
  | some none => rw [h, h']
  | none => exact h.elim

/-! ## Written and read back -/

/-- The members of the tree of a map. -/
theorem toJson_treeMap {α : Type} [ToJson α] (m : Std.TreeMap String α) : ∃ ms, (toJson m).value = .object ms ∧
    ∀ k : String, Value.lookup ms k.toList = (m[k]?).map fun a => (toJson a).value := by
  refine ⟨mems (m.toArray.map (·.1)).toList (m.toArray.map fun x => toJson x.2).toList, Json.value_obj _ _, fun k => ?_⟩
  have hd : (m.toArray.map (·.1)).toList.Nodup := by
    rw [Std.TreeMap.map_fst_toArray_eq_keysArray, ← Std.TreeMap.toArray_keys]; exact Std.TreeMap.nodup_keys
  cases hk : m[k]? with
  | some a =>
    have := Std.TreeMap.mem_toArray_iff_getElem?_eq_some.2 hk
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem this
    rw [lookup_mems hd (i := i) (by rw [Array.getElem?_toList, Array.getElem?_map, hi]; rfl),
      Array.getElem?_toList, Array.getElem?_map, hi]
    rfl
  | none =>
    cases hl : Value.lookup (mems (m.toArray.map (·.1)).toList (m.toArray.map fun x => toJson x.2).toList) k.toList with
    | none => rfl
    | some v =>
      obtain ⟨i, s, w, e, h1, _⟩ := lookup_mems_some (Option.isSome_iff_exists.2 ⟨v, hl⟩)
      cases toList_inj.1 e
      simp only [Array.toList_map, List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨⟨k', a⟩, h1, rfl⟩ := h1
      have := Std.TreeMap.mem_toArray_iff_getElem?_eq_some.1 (Array.mem_of_getElem? (by simpa using h1))
      rw [hk] at this; cases this

section
variable {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] {m : Std.TreeMap String α}

/-- What `LawfulJson` demands, up to equal members. -/
theorem read_toJson_treeMap {d : Doc} {n : d.Node} {c : Content} {v : Value} (h : n.Says c) (hpi : d.PlainIntegers)
    (hv : c.value? d.options.policy = some v) (he : Value.Equiv v (toJson m).value)
    (ha : ∀ (k : String) (a : α), m[k]? = some a → Ok d.options.zerosAllowed a) :
    ∃ m' : Std.TreeMap String α, FromJson.read n = .ok m' ∧ m'.Equiv m := by
  obtain ⟨ws, hw, hl⟩ := toJson_treeMap m
  rw [hw] at he
  obtain ⟨vs, rfl⟩ : ∃ vs, v = .object vs := by cases he with | object => exact ⟨_, rfl⟩
  obtain ⟨ms, rfl⟩ : ∃ ms, c = .object ms := by
    cases c with
    | object ms => exact ⟨ms, rfl⟩
    | _ => simp [Content.value?] at hv
  have key : ∀ k : String, match d.options.member (.object ms) k with
      | some (some c') => ∃ a v', m[k]? = some a ∧ c'.value? d.options.policy = some v' ∧ Value.Equiv v' (toJson a).value
      | some none => m[k]? = none
      | none => False := by
    intro k
    have h1 := ReadOptions.member_value hv k
    have h2 := hl k
    generalize d.options.member (.object ms) k = r at h1
    cases he with
    | object hd hi =>
      match r with
      | some (some c') =>
        obtain ⟨v', h3, h4⟩ := h1
        have h5 := (hd k.toList).1 (by rw [h4]; rfl)
        rw [h2] at h5
        cases ha : m[k]? with
        | none => rw [ha] at h5; cases h5
        | some a => rw [ha] at h2; exact ⟨a, v', rfl, h3, hi _ _ _ h4 h2⟩
      | some none =>
        cases ha : m[k]? with
        | none => rfl
        | some a =>
          have h5 := (hd k.toList).2 (by rw [h2, ha]; rfl)
          rw [h1] at h5; cases h5
      | none => exact h1
  obtain ⟨at_, hat⟩ := h.notes.2 ms rfl (ReadOptions.text_isSome hv) fun k e => by have := key k; rw [e] at this; exact this
  obtain ⟨_, _, _, h2, h3⟩ := h.notes.1 hat
  have hd : (at_.toList.map (·.1)).Nodup := by
    rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
  have hg : ∀ k : String, (at_[k]? = none ∧ m[k]? = none) ∨
      ∃ p a, at_[k]? = some p ∧ m[k]? = some a ∧ FromJson.read (d := d) (Internal.node d p) = .ok a := by
    intro k
    have hg := h.get? k
    have hk := key k
    rw [h3 k, Doc.step_name, Std.TreeMap.getD_eq_getD_getElem?] at hg
    cases hp : at_[k]? with
    | none => rw [hp] at hg; rw [Doc.Answers.none hg] at hk; exact .inl ⟨rfl, hk⟩
    | some p =>
      rw [hp, Option.getD_some, Doc.Node.ofEntry, ite_eq_right (h2 k p hp)] at hg
      obtain ⟨c', e, hs⟩ := Doc.Answers.some hg
      rw [e] at hk
      obtain ⟨a, v', h4, h5, h6⟩ := hk
      exact .inr ⟨p, a, rfl, h4, LawfulJson.read_toJson hs hpi ⟨v', h5, h6⟩ (ha k a h4)⟩
  simp only [FromJson.read, hat]
  rw [Std.TreeMap.foldlM_eq_foldlM_toList]
  obtain ⟨h4, h5⟩ := decode_fold (m := ({} : Std.TreeMap String α)) hd
  obtain ⟨m', hm'⟩ := h5 fun ⟨k, p⟩ hp => by
    have hp := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp
    rcases hg k with ⟨e, _⟩ | ⟨p', a, e, _, hr⟩
    · rw [hp] at e; cases e
    · rw [hp] at e; cases e; exact ⟨a, hr⟩
  refine ⟨m', hm', Std.TreeMap.Equiv.of_forall_constGet?_eq fun k => ?_⟩
  obtain ⟨h6, h7⟩ := h4 hm'
  rcases hg k with ⟨e, e'⟩ | ⟨p, a, e, e', hr⟩
  · rw [e', h7 k (by
      rw [Std.TreeMap.map_fst_toList_eq_keys, Std.TreeMap.mem_keys]
      intro hk
      rw [Std.TreeMap.mem_iff_isSome_getElem?, e] at hk; cases hk)]
    simp
  · obtain ⟨x, hx, hx'⟩ := h6 (k, p) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 e)
    have hx : FromJson.read (d := d) (Internal.node d p) = .ok x := hx
    rw [hr] at hx; cases hx
    rw [e']; exact hx'

/-- **A map that is written is read back with the same members**, under all options without limits. -/
theorem fromString?_toJsonString_treeMap (hs : (toJsonString m).utf8ByteSize < USize.size) {r : ReadOptions}
    (ha : ∀ (k : String) (a : α), m[k]? = some a → Ok r.zerosAllowed a) (hr : r.limits = {})
    (hw : ∀ d, Doc.parse (toJsonString m) r = .ok d → d.PlainIntegers) :
    ∃ m' : Std.TreeMap String α, fromString? _ (toJsonString m) r = .ok m' ∧ m'.Equiv m := by
  rw [toJsonString_eq] at hs hw ⊢
  obtain ⟨d, hd, ho, h⟩ := (toJson m).parse_written hs hr
  obtain ⟨m', h1, h2⟩ := read_toJson_treeMap h (hw d hd) ((Json.value_namesDistinct _).value?_content _) (.refl _) (ho ▸ ha)
  exact ⟨m', by unfold fromString? fromBytes?; rw [hd]; simp only; rw [h1], h2⟩

theorem fromJson?_toJson_treeMap (hs : (toJson m).write.utf8ByteSize < USize.size) {z : Option Nat}
    (ha : ∀ (k : String) (a : α), m[k]? = some a → Ok none a)
    (hw : ∀ d, Doc.parse (toJson m).write { maxZeros := z } = .ok d → d.PlainIntegers) :
    ∃ m' : Std.TreeMap String α, fromJson? (Std.TreeMap String α) (toJson m) z = .ok m' ∧ m'.Equiv m := by
  obtain ⟨d, hd, ho, h, e⟩ := fromJson?_eq (α := Std.TreeMap String α) (z := z) hs
  obtain ⟨m', h1, h2⟩ := read_toJson_treeMap h (hw d hd) ((Json.value_namesDistinct _).value?_content _) (.refl _) (ho ▸ ha)
  exact ⟨m', by rw [e, h1], h2⟩

end

end JsonLib
