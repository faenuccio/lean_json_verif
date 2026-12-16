/-
# Building and changing a tree

What `mkObj`, `set`, `erase`, `find?` and `modify` do, in terms of the members of an object, their order included, and
of the value (`Json.value`). The theorems hold for every tree, also for objects that have not as many values as names.
All these functions keep `Json.Balanced`.
-/
module

public import JsonLibNewVerif.Access
public import JsonLibNewVerif.Equal
public import JsonLibNewVerif.Canonical
public import JsonLibNew.Edit

public section

namespace JsonLib

open JsonSpec Internal

/-! ## Lists of members -/

/-- The members with `v` as the value of `k`: in the place of the old value, or at the end if there is none. -/
@[expose] def setMember {α β : Type} [DecidableEq α] (ms : List (α × β)) (k : α) (v : β) : List (α × β) :=
  if k ∈ names ms then ms.map fun m => if m.1 = k then (k, v) else m else ms ++ [(k, v)]

namespace Internal

variable {ns : Names} {vs : Array Json} {name : String} {v : Json}

theorem members_obj (ns : Names) (vs : Array Json) :
    (Json.obj ns vs).members.toList = ns.keys.toList.zip vs.toList := by rw [Json.members, Array.toList_zip]

theorem trim_spec (ns : Names) (vs : Array Json) : (trim ns vs).1.keys.size = (trim ns vs).2.size ∧
    (trim ns vs).1.keys.toList.zip (trim ns vs).2.toList = ns.keys.toList.zip vs.toList ∧
    ∀ v ∈ (trim ns vs).2, v ∈ vs := by
  unfold trim
  split
  · next h => exact ⟨h, rfl, fun _ h => h⟩
  · refine ⟨by simp; omega, ?_, fun v hv => ?_⟩
    · simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      rw [@List.zip_eq_zip_take_min _ _ ns.keys.toList vs.toList]
      simp only [Array.length_toList]
      rcases Nat.le_total ns.keys.size vs.size with h | h
      · rw [Nat.min_eq_left h, List.take_of_length_le (i := vs.size) (by simpa using h),
          List.take_of_length_le (i := ns.keys.size) (l := ns.keys.toList) (by simp)]
      · rw [Nat.min_eq_right h, List.take_of_length_le (i := ns.keys.size) (by simpa using h),
          List.take_of_length_le (i := vs.size) (l := vs.toList) (by simp)]
    · rw [← Array.mem_toList_iff] at hv ⊢
      simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero] at hv
      exact List.mem_of_mem_take hv

theorem zip_set : ∀ {ks : List String} {vs : List Json} {i : Nat} {k : String} {v : Json}, ks.Nodup → ks[i]? = some k →
    ks.zip (vs.set i v) = (ks.zip vs).map fun m => if m.1 = k then (k, v) else m
  | [], _, _, _, _, _, h => by simp at h
  | k' :: ks, [], _, _, _, _, _ => by simp
  | k' :: ks, w :: vs, i, k, v, hn, h => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [List.set_cons_zero, List.zip_cons_cons, List.map_cons, ite_true, List.cons.injEq, true_and]
      have : ∀ m ∈ ks.zip vs, (if m.1 = k' then (k', v) else m) = id m := fun m hm' =>
        ite_eq_right fun e : m.1 = k' => hm (e ▸ (List.of_mem_zip (a := m.1) (b := m.2) hm').1)
      rw [List.map_congr_left this, List.map_id]
    | succ i =>
      have h : ks[i]? = some k := by simpa using h
      have : k' ≠ k := by rintro rfl; exact hm (List.mem_of_getElem? h)
      simp [zip_set hn h, this]

theorem zip_eraseIdx : ∀ {ks : List String} {vs : List Json} {i : Nat} {k : String}, ks.Nodup → ks[i]? = some k →
    (ks.eraseIdx i).zip (vs.eraseIdx i) = (ks.zip vs).filter fun m => m.1 ≠ k
  | [], _, _, _, _, h => by simp at h
  | k' :: ks, [], i, _, _, _ => by simp
  | k' :: ks, w :: vs, i, k, hn, h => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [List.eraseIdx_cons_zero, List.zip_cons_cons, List.filter_cons]
      rw [ite_eq_right (by simp)]
      refine (List.filter_eq_self.2 fun m hm' => ?_).symm
      exact decide_eq_true fun e => hm (e ▸ (List.of_mem_zip (a := m.1) (b := m.2) hm').1)
    | succ i =>
      have h : ks[i]? = some k := by simpa using h
      have : k' ≠ k := by rintro rfl; exact hm (List.mem_of_getElem? h)
      simp [zip_eraseIdx hn h, this]

theorem names_setMember {α β : Type} [DecidableEq α] {ms : List (α × β)} {k : α} {v : β} (h : (names ms).Nodup) :
    (names (setMember ms k v)).Nodup := by
  unfold setMember
  split
  · have : names (ms.map fun m => if m.1 = k then (k, v) else m) = names ms := by
      unfold names
      rw [List.map_map]
      refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply]
      split <;> simp [*]
    rw [this]; exact h
  · next hk =>
    simp only [names, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb e
    rw [List.mem_singleton] at hb
    subst hb; subst e
    exact hk ha

theorem mem_setMember {α β : Type} [DecidableEq α] {ms : List (α × β)} {k k' : α} {v v' : β} :
    (k', v') ∈ setMember ms k v ↔ if k' = k then v' = v else (k', v') ∈ ms := by
  unfold setMember
  split
  · next hk =>
    rw [List.mem_map]
    constructor
    · rintro ⟨m, hm, e⟩
      split at e
      · cases e; simp
      · next h => subst e; rw [ite_eq_right h]; exact hm
    · intro h
      by_cases e : k' = k
      · rw [ite_eq_left e] at h; subst e; subst h
        obtain ⟨m, hm, e⟩ := List.mem_map.1 hk
        exact ⟨m, hm, ite_eq_left e⟩
      · rw [ite_eq_right e] at h
        exact ⟨_, h, ite_eq_right e⟩
  · next hk =>
    rw [List.mem_append, List.mem_singleton]
    by_cases e : k' = k
    · subst e
      simp only [ite_true, Prod.mk.injEq, true_and]
      exact ⟨fun h => h.resolve_left fun h => hk (List.mem_map_of_mem h), .inr⟩
    · simp [e]

theorem setMember_member (ms : List (String × Json)) (k : String) (v : Json) :
    (setMember ms k v).map member = setMember (ms.map member) k.toList v.value := by
  unfold setMember
  have : k.toList ∈ names (ms.map member) ↔ k ∈ names ms := by
    rw [names_member, names]
    exact ⟨fun h => by obtain ⟨a, ha, e⟩ := List.mem_map.1 h; exact toList_inj.1 e ▸ ha, List.mem_map_of_mem⟩
  by_cases h : k ∈ names ms
  · rw [ite_eq_left h, ite_eq_left (this.2 h), List.map_map, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    by_cases e : m.1 = k
    · simp [member, e]
    · simp [member, e, toList_inj]
  · rw [ite_eq_right h, ite_eq_right (mt this.1 h)]; simp [member]

theorem set_set {es : Array Json} {i : Nat} {h : i < es.size} {v w : Json} :
    (es.set i v h).setIfInBounds i w = es.setIfInBounds i w := by
  apply Array.toList_inj.1
  simp

/-! ## The names of `selectMembers` -/

theorem mem_names_selectFirst {α β : Type} [DecidableEq α] {ms : List (α × β)} {k : α} :
    k ∈ names (selectFirst ms) ↔ k ∈ names ms := by
  induction ms with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    simp only [names, selectFirst, List.map_cons, List.mem_cons] at ih ⊢
    by_cases e : k = m.1
    · simp [e]
    · simp only [e, false_or]
      rw [← ih]
      simp only [List.mem_map, List.mem_filter]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha.1, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ⟨ha, by subst h; simpa using e⟩, h⟩⟩

theorem names_filter {α β : Type} [DecidableEq α] (ms : List (α × β)) (k : α) :
    names (ms.filter (·.1 ≠ k)) = (names ms).filter (· ≠ k) := by
  unfold names; rw [List.filter_map]; rfl

theorem names_selectFirst_concat {α β : Type} [DecidableEq α] (ms : List (α × β)) (m : α × β) :
    names (selectFirst (ms ++ [m])) = names (selectFirst ms) ++ if m.1 ∈ names ms then [] else [m.1] := by
  induction ms with
  | nil => simp [selectFirst, names]
  | cons p ms ih =>
    have e : ∀ l : List (α × β), names (selectFirst (p :: l)) = p.1 :: (names (selectFirst l)).filter (· ≠ p.1) := by
      intro l; rw [selectFirst, ← names_filter]; rfl
    rw [List.cons_append, e, e, ih, List.filter_append]
    simp only [names, List.map_cons, List.mem_cons, List.cons_append]
    by_cases h1 : m.1 ∈ List.map (·.1) ms
    · simp [h1]
    · simp only [h1, or_false, ite_false]
      by_cases h2 : m.1 = p.1 <;> simp [h2]

theorem selectMembers_names (last : Bool) (ks : Array String) (vs : Array Json) :
    (selectMembers last ks vs).1.toList = names (selectFirst (ks.toList.zip vs.toList)) := by
  rw [selectMembers_eq]
  suffices h : ∀ (l l' : List (String × Json)) s, Selected last l' s → s.1.toList = names (selectFirst l') →
      (l.foldl (selectStep last) s).1.toList = names (selectFirst (l' ++ l)) by
    exact h _ [] _ ⟨rfl, by simp, by simp, fun k _ => by cases last <;> rfl⟩ rfl
  intro l
  induction l with
  | nil => intro l' s _ h; simpa using h
  | cons m l ih =>
    intro l' s hs h
    have := ih (l' ++ [m]) (selectStep last s m) (hs.step m) ?_
    · simpa using this
    rw [names_selectFirst_concat, ← h]
    have hm : m.1 ∈ names l' ↔ m.1 ∈ s.1.toList := by rw [h, mem_names_selectFirst]
    obtain ⟨ks, vs, at_⟩ := s
    unfold selectStep
    cases hk : at_[m.1]? with
    | none =>
      rw [ite_eq_right]
      · simp [hk]
      · rw [hm]
        intro h
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        have := (hs.place m.1 i).2 (by simpa using hi)
        rw [hk] at this; cases this
    | some i =>
      rw [ite_eq_left (hm.2 (List.mem_of_getElem? (i := i) (by simpa using (hs.place m.1 i).1 hk)))]
      simp [hk]

theorem selectMembers_values (last : Bool) (ks : Array String) (vs : Array Json) :
    (selectMembers last ks vs).1.size = (selectMembers last ks vs).2.size ∧ ∀ w ∈ (selectMembers last ks vs).2, w ∈ vs := by
  rw [selectMembers_eq]
  refine ⟨(selected last _).size, ?_⟩
  suffices h : ∀ (l : List (String × Json)) s, (∀ m ∈ l, m.2 ∈ vs) → (∀ w ∈ s.2.1, w ∈ vs) →
      ∀ w ∈ (l.foldl (selectStep last) s).2.1, w ∈ vs by
    exact h _ _ (fun m hm => Array.mem_toList_iff.1 (List.of_mem_zip (a := m.1) (b := m.2) hm).2) (by simp)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons m l ih =>
    intro s h1 h2
    refine ih _ (fun m hm => h1 m (List.mem_cons_of_mem _ hm)) ?_
    have hm := h1 m List.mem_cons_self
    obtain ⟨ks, vs', at_⟩ := s
    intro w hw
    unfold selectStep at hw
    simp only at h2 hw
    split at hw
    · rcases Array.mem_push.1 hw with hw | rfl
      · exact h2 w hw
      · exact hm
    · cases last with
      | false => exact h2 w hw
      | true =>
        simp only [ite_true, Array.set!_eq_setIfInBounds] at hw
        rcases Array.mem_or_eq_of_mem_setIfInBounds hw with hw | rfl
        · exact h2 w hw
        · exact hm

end Internal

namespace Json

variable {j j' : Json} {name k : String} {v w : Json}

/-! ## Looking up -/

/-- No name occurs twice, whatever the tree. -/
theorem members_nodup (j : Json) : (names j.members.toList).Nodup := by
  cases j with
  | obj ns vs => rw [members_obj]; exact zip_nodup ns.distinct
  | _ => exact List.nodup_nil

/-- **`get?` finds exactly the members.** -/
theorem get?_iff : j.get? name = some v ↔ (name, v) ∈ j.members.toList := by
  cases j with
  | obj ns vs =>
    rw [members_obj, get?, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨i, h1, h2⟩
      rw [idxOf?_spec ns.distinct] at h1
      exact List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨by simpa using h1, by simpa using h2⟩)
    · intro h
      obtain ⟨i, hi⟩ := List.getElem?_of_mem h
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
      exact ⟨i, (idxOf?_spec ns.distinct _ _).2 (by simpa using h1), by simpa using h2⟩
  | _ => simp [get?, members]

/-! ## `mkObj` -/

theorem mkObj_spec (ms : List (String × Json)) : ∃ ns vs, mkObj ms = obj ns vs ∧ ns.keys.size = vs.size ∧
    ns.keys.toList = names (selectFirst ms) ∧ (∀ w ∈ vs, ∃ m ∈ ms, m.2 = w) ∧
    ∀ k, Value.lookup (mems ns.keys.toList vs.toList) k = Value.lookup (ms.map member).reverse k := by
  unfold mkObj
  simp only
  rcases Names.ofKeys?_eq (ms.map (·.1)).toArray with ⟨n, e, hk, hd⟩ | ⟨e, _⟩
  · rw [e]
    have hd : (names ms).Nodup := hd
    refine ⟨n, _, rfl, by simp [hk], ?_, fun w hw => by simpa using hw, fun k => ?_⟩
    · rw [hk, Value.selectFirst_eq_self hd]; rfl
    · rw [hk, mems_eq, sorted_zip, ← Value.lookup_selectLast, Value.selectLast_eq_self]
      · rfl
      · rw [names_member]; exact nodup_toList.2 hd
  · rw [e]
    obtain ⟨h1, h2⟩ := selectMembers_spec true (ks := (ms.map (·.1)).toArray) (vs := (ms.map (·.2)).toArray)
    have h3 := selectMembers_names true (ms.map (·.1)).toArray (ms.map (·.2)).toArray
    obtain ⟨h4, h5⟩ := selectMembers_values true (ms.map (·.1)).toArray (ms.map (·.2)).toArray
    simp only [sorted_zip] at h2 h3
    generalize selectMembers true (ms.map (·.1)).toArray (ms.map (·.2)).toArray = r at h1 h2 h3 h4 h5
    obtain ⟨ks, vs⟩ := r
    simp only at h1 h2 h3 h4 h5 ⊢
    rcases Names.ofKeys?_eq ks with ⟨n, e, hk, _⟩ | ⟨_, e⟩
    · rw [e]
      exact ⟨n, vs, rfl, hk ▸ h4, hk ▸ h3, fun w hw => by simpa using h5 w hw, fun k => by rw [hk]; exact h2 k⟩
    · exact absurd h1 e

/-- The names stand in the order in which they occur first. -/
theorem mkObj_names (ms : List (String × Json)) : names (mkObj ms).members.toList = names (selectFirst ms) := by
  obtain ⟨ns, vs, h, h1, h2, _⟩ := mkObj_spec ms
  rw [h, members_obj, ← h2]
  exact List.map_fst_zip (by simp [h1])

/-- **The value of `mkObj`**: the object with these members, of which the last with each name counts. -/
theorem mkObj_value (ms : List (String × Json)) :
    Value.Equiv (.object (selectLast (ms.map fun m => (m.1.toList, m.2.value)))) (mkObj ms).value := by
  obtain ⟨ns, vs, h, _, _, _, h3⟩ := mkObj_spec ms
  rw [h, obj_value]
  refine .object (fun k => by rw [h3, Value.lookup_selectLast]; rfl) fun k v v' hv hv' => ?_
  rw [h3] at hv'
  rw [Value.lookup_selectLast] at hv
  cases hv.symm.trans hv'
  exact .refl _

theorem mkObj_balanced {ms : List (String × Json)} (h : ∀ m ∈ ms, m.2.Balanced) : (mkObj ms).Balanced := by
  obtain ⟨ns, vs, h', h1, _, h2, _⟩ := mkObj_spec ms
  rw [h']
  exact balanced_obj.2 ⟨h1, fun w hw => by obtain ⟨m, hm, rfl⟩ := h2 w hw; exact h m hm⟩

/-! ## `set` -/

theorem set_spec (ns : Names) (vs : Array Json) (name : String) (v : Json) : ∃ ns' vs',
    (obj ns vs).set name v = some (obj ns' vs') ∧ ns'.keys.size = vs'.size ∧ (∀ w ∈ vs', w ∈ vs ∨ w = v) ∧
      ns'.keys.toList.zip vs'.toList = setMember (ns.keys.toList.zip vs.toList) name v := by
  obtain ⟨h1, h2, h3⟩ := trim_spec ns vs
  unfold set
  simp only
  generalize trim ns vs = t at h1 h2 h3
  obtain ⟨⟨ks, hd⟩, vs'⟩ := t
  simp only at h1 h2 h3 ⊢
  have hm : names (ks.toList.zip vs'.toList) = ks.toList := List.map_fst_zip (by simp [h1])
  split
  · next i hi =>
    have hi := (idxOf?_spec hd _ _).1 hi
    refine ⟨_, _, rfl, by simpa using h1, fun w hw => ?_, ?_⟩
    · exact (Array.mem_or_eq_of_mem_setIfInBounds hw).imp (h3 w) id
    · have hk : name ∈ names (ks.toList.zip vs'.toList) := by
        rw [hm]; exact List.mem_of_getElem? (i := i) (by simpa using hi)
      rw [Array.toList_setIfInBounds, zip_set hd (by simpa using hi), ← h2, setMember, ite_eq_left hk]
  · next hi =>
    have hi := Array.idxOf?_eq_none_iff.1 hi
    refine ⟨_, _, rfl, by simpa using h1, fun w hw => ?_, ?_⟩
    · exact (Array.mem_push.1 hw).imp (h3 w) id
    · have hk : name ∉ names (ks.toList.zip vs'.toList) := by
        rw [hm]; exact fun h => hi (Array.mem_toList_iff.1 h)
      rw [← h2, setMember, ite_eq_right hk, Array.toList_push, Array.toList_push, List.zip_append (by simp [h1])]
      rfl

/-- `set` is `none` exactly where there is no object. -/
theorem set_eq_none : j.set name v = none ↔ ∀ ns vs, j ≠ obj ns vs := by
  cases j with
  | obj ns vs =>
    obtain ⟨_, _, h, _⟩ := set_spec ns vs name v
    rw [h]; simp
  | _ => simp [set]

/-- The members after `set`, in their order. -/
theorem set_members (h : j.set name v = some j') : j'.members.toList = setMember j.members.toList name v := by
  cases j with
  | obj ns vs =>
    obtain ⟨_, _, h', _, _, h2⟩ := set_spec ns vs name v
    rw [h'] at h; cases h
    rw [members_obj, members_obj, h2]
  | _ => cases h

/-- **The value after `set`.** -/
theorem set_value (h : j.set name v = some j') : ∃ ms, j.value = .object ms ∧
    j'.value = .object (setMember ms name.toList v.value) := by
  have hm := set_members h
  cases j with
  | obj ns vs =>
    obtain ⟨_, _, h', _⟩ := set_spec ns vs name v
    rw [h'] at h; cases h
    exact ⟨_, value_members, by rw [value_members, hm]; exact congrArg _ (setMember_member _ _ _)⟩
  | _ => cases h

theorem get?_set (h : j.set name v = some j') : j'.get? k = if k = name then some v else j.get? k := by
  refine Option.ext fun w => ?_
  rw [get?_iff, set_members h, mem_setMember]
  split
  · simp [eq_comm]
  · rw [get?_iff]

theorem set_balanced (hj : j.Balanced) (hv : v.Balanced) (h : j.set name v = some j') : j'.Balanced := by
  cases j with
  | obj ns vs =>
    obtain ⟨_, _, h', h1, h2, _⟩ := set_spec ns vs name v
    rw [h'] at h; cases h
    exact balanced_obj.2 ⟨h1, fun w hw => (h2 w hw).elim ((balanced_obj.1 hj).2 w) fun e => e ▸ hv⟩
  | _ => cases h

/-! ## `erase` -/

theorem erase_members (j : Json) (name : String) :
    (j.erase name).members.toList = j.members.toList.filter fun m => m.1 ≠ name := by
  cases j with
  | obj ns vs =>
    obtain ⟨ks, hd⟩ := ns
    unfold erase
    simp only
    split
    · next i hi =>
      rw [members_obj, members_obj, Array.toList_eraseIdxIfInBounds, Array.toList_eraseIdxIfInBounds]
      exact zip_eraseIdx hd (by simpa using (idxOf?_spec hd _ _).1 hi)
    · next hi =>
      have hi := Array.idxOf?_eq_none_iff.1 hi
      rw [members_obj]
      refine (List.filter_eq_self.2 fun m hm => ?_).symm
      exact decide_eq_true fun e => hi (Array.mem_toList_iff.1 (e ▸ (List.of_mem_zip (a := m.1) (b := m.2) hm).1))
  | _ => rfl

/-- **The value after `erase`**: the members with other names, in their order. -/
theorem erase_value (j : Json) (name : String) : (j.erase name).value =
    match j.value with | .object ms => .object (ms.filter fun m => m.1 ≠ name.toList) | v => v := by
  have hm := erase_members j name
  cases j with
  | obj ns vs =>
    have : ∃ ns' vs', (obj ns vs).erase name = obj ns' vs' := by
      unfold erase; simp only; split <;> exact ⟨_, _, rfl⟩
    obtain ⟨ns', vs', e⟩ := this
    rw [e] at hm ⊢
    rw [value_members, hm, value_members]
    simp only [List.filter_map]
    congr 2
    refine List.filter_congr fun m _ => ?_
    simp [toList_inj]
  | arr es => show (arr es).value = _; rw [value_arr]
  | _ => rfl

theorem get?_erase : (j.erase name).get? k = if k = name then none else j.get? k := by
  refine Option.ext fun w => ?_
  rw [get?_iff, erase_members, List.mem_filter]
  split
  · next h => simp [h]
  · next h => rw [get?_iff]; simp [h]

theorem erase_balanced (hj : j.Balanced) : (j.erase name).Balanced := by
  cases j with
  | obj ns vs =>
    obtain ⟨ks, hd⟩ := ns
    obtain ⟨h1, h2⟩ := balanced_obj.1 hj
    unfold erase
    simp only
    split
    · next i hi =>
      refine balanced_obj.2 ⟨?_, fun w hw => h2 w ?_⟩
      · have h1 : ks.size = vs.size := h1
        rw [← Array.length_toList, ← Array.length_toList, Array.toList_eraseIdxIfInBounds, Array.toList_eraseIdxIfInBounds,
          List.length_eraseIdx, List.length_eraseIdx, Array.length_toList, Array.length_toList, h1]
      · rw [← Array.mem_toList_iff, Array.toList_eraseIdxIfInBounds] at hw
        exact Array.mem_toList_iff.1 (List.mem_of_mem_eraseIdx hw)
    · exact hj
  | _ => exact hj

/-! ## Paths -/

/-- What a step of a path leads to in a value. -/
@[expose] def _root_.JsonLib.valueAt (v : Value) : PathSegment → Option Value
  | .name k => match v with | .object ms => Value.lookup ms k.toList | _ => none
  | .index i => match v with | .array vs => vs[i]? | _ => none

theorem child?_value (j : Json) (s : PathSegment) : (j.child? s).map value = valueAt j.value s := by
  cases s with
  | name k => exact get?_value j k
  | index i => exact at?_value j i

@[simp] theorem find?_nil (j : Json) : j.find? #[] = some j := rfl

private theorem foldl_none (l : List PathSegment) :
    l.foldl (fun (j? : Option Json) s => j?.bind (·.child? s)) none = none := by
  induction l with
  | nil => rfl
  | cons s l ih => exact ih

/-- Step by step. -/
theorem find?_cons (j : Json) (s : PathSegment) (path : List PathSegment) :
    j.find? (s :: path).toArray = (j.child? s).bind (·.find? path.toArray) := by
  unfold find?
  rw [← Array.foldl_toList, List.foldl_cons, Option.bind_some]
  cases j.child? s with
  | none => exact foldl_none path
  | some v => rw [Option.bind_some, ← Array.foldl_toList]

/-- **`find?` goes down in the value.** -/
theorem find?_value (j : Json) (path : Array PathSegment) :
    (j.find? path).map value = path.toList.foldlM valueAt j.value := by
  obtain ⟨path⟩ := path
  induction path generalizing j with
  | nil => rfl
  | cons s path ih =>
    rw [find?_cons, List.foldlM_cons, ← child?_value]
    cases j.child? s with
    | none => rfl
    | some v => exact ih v

theorem child?_balanced (hj : j.Balanced) {s : PathSegment} (h : j.child? s = some v) : v.Balanced := by
  cases s with
  | name k => exact get?_balanced hj h
  | index i => exact at?_balanced hj h

theorem find?_balanced (hj : j.Balanced) {path : Array PathSegment} (h : j.find? path = some v) : v.Balanced := by
  obtain ⟨path⟩ := path
  induction path generalizing j with
  | nil => cases h; exact hj
  | cons s path ih =>
    rw [find?_cons] at h
    obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact ih (child?_balanced hj h1) h2

/-! ## `modify` -/

/-- `w` in the place of the member or element `s`, if there is one. -/
@[expose] def putChild (j : Json) (s : PathSegment) (w : Json) : Json :=
  match j, s with
  | .arr es, .index i => .arr (es.setIfInBounds i w)
  | .obj ns vs, .name k => match ns.keys.idxOf? k with
    | some i => .obj ns (vs.setIfInBounds i w)
    | none => .obj ns vs
  | j, _ => j

theorem child?_putChild {s s' : PathSegment} (h : j.child? s = some v) :
    (j.putChild s w).child? s' = if s' = s then some w else j.child? s' := by
  cases j with
  | arr es =>
    cases s with
    | name k => cases h
    | index i =>
      have hi : i < es.size := (Array.getElem?_eq_some_iff.1 h).1
      cases s' with
      | name k => rfl
      | index i' =>
        show (es.setIfInBounds i w)[i']? = _
        rw [Array.getElem?_setIfInBounds]
        by_cases e : i = i'
        · subst e; simp [hi]
        · rw [ite_eq_right e, ite_eq_right (by simpa using Ne.symm e)]; rfl
  | obj ns vs =>
    cases s with
    | index i => cases h
    | name k =>
      obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have hi : i < vs.size := (Array.getElem?_eq_some_iff.1 h2).1
      have hp : (obj ns vs).putChild (.name k) w = obj ns (vs.setIfInBounds i w) := by
        unfold putChild; simp only [h1]
      rw [hp]
      cases s' with
      | index i' => rfl
      | name k' =>
        show (ns.keys.idxOf? k').bind ((vs.setIfInBounds i w)[·]?) = _
        by_cases e : k' = k
        · subst e; rw [h1]; simp [hi]
        · rw [ite_eq_right (by simpa using e)]
          show _ = (ns.keys.idxOf? k').bind (vs[·]?)
          cases h3 : ns.keys.idxOf? k' with
          | none => rfl
          | some i' =>
            have : i ≠ i' := by
              rintro rfl
              have h1 := (idxOf?_spec ns.distinct _ _).1 h1
              rw [(idxOf?_spec ns.distinct _ _).1 h3] at h1
              exact e (Option.some.inj h1)
            simp [this]
  | _ => cases s <;> cases h

/-- The order of the names, and the number of elements, stay. -/
theorem putChild_names (j : Json) (s : PathSegment) (w : Json) :
    names (j.putChild s w).members.toList = names j.members.toList := by
  have key : ∀ (ks : List String) (vs : List Json) (i : Nat), names (ks.zip (vs.set i w)) = names (ks.zip vs) := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      intro vs i
      cases vs with
      | nil => simp
      | cons v vs =>
        cases i with
        | zero => rfl
        | succ i => exact congrArg (k :: ·) (ih vs i)
  unfold putChild
  split
  · rfl
  · split
    · rw [members_obj, members_obj, Array.toList_setIfInBounds]; exact key _ _ _
    · rfl
  · rfl

theorem putChild_balanced (hj : j.Balanced) (hw : w.Balanced) {s : PathSegment} : (j.putChild s w).Balanced := by
  unfold putChild
  split
  · exact balanced_arr.2 fun v hv => (Array.mem_or_eq_of_mem_setIfInBounds hv).elim (balanced_arr.1 hj v) fun e => e ▸ hw
  · obtain ⟨h1, h2⟩ := balanced_obj.1 hj
    split
    · exact balanced_obj.2 ⟨by simpa using h1,
        fun v hv => (Array.mem_or_eq_of_mem_setIfInBounds hv).elim (h2 v) fun e => e ▸ hw⟩
    · exact hj
  · exact hj

theorem modifyFrom_eq (f : Json → Json) : ∀ (path : List PathSegment) (j : Json) (t : Trail),
    modifyFrom f path j t = (modifyFrom f path j .nil).map t.close
  | [], j, t => rfl
  | .index i :: path, j, t => by
    cases j with
    | arr es =>
      rw [modifyFrom, modifyFrom]
      split
      · simp only
        rw [modifyFrom_eq f path _ (.elem _ _ t), modifyFrom_eq f path _ (.elem _ _ .nil), Option.map_map]; rfl
      · rfl
    | _ => rfl
  | .name k :: path, j, t => by
    cases j with
    | obj ns vs =>
      rw [modifyFrom, modifyFrom]
      split
      · split
        · simp only
          rw [modifyFrom_eq f path _ (.member _ _ _ t), modifyFrom_eq f path _ (.member _ _ _ .nil), Option.map_map]; rfl
        · rfl
      · rfl
    | _ => rfl

variable {f : Json → Json}

@[simp] theorem modify_nil (j : Json) (f : Json → Json) : j.modify #[] f = some (f j) := rfl

/-- **`modify` step by step**: the part at the first step is changed and put back in its place. -/
theorem modify_cons (j : Json) (s : PathSegment) (path : List PathSegment) (f : Json → Json) :
    j.modify (s :: path).toArray f = (j.child? s).bind fun v => (v.modify path.toArray f).map (j.putChild s) := by
  unfold modify
  cases s with
  | index i =>
    cases j with
    | arr es =>
      rw [modifyFrom]
      show _ = es[i]?.bind _
      split
      · next h =>
        rw [Array.getElem?_eq_getElem h, Option.bind_some, modifyFrom_eq]
        congr 1
        funext w
        show Json.arr _ = Json.arr _
        rw [set_set]
      · next h => rw [Array.getElem?_eq_none (by omega)]; rfl
    | _ => rfl
  | name k =>
    cases j with
    | obj ns vs =>
      rw [modifyFrom]
      show _ = ((ns.keys.idxOf? k).bind (vs[·]?)).bind _
      split
      · next i hi =>
        rw [hi, Option.bind_some]
        split
        · next h =>
          rw [Array.getElem?_eq_getElem h, Option.bind_some, modifyFrom_eq]
          congr 1
          funext w
          unfold putChild
          simp only [hi]
          show Json.obj _ _ = Json.obj _ _
          rw [set_set]
        · next h => rw [Array.getElem?_eq_none (by omega)]; rfl
      · next hi => rw [hi]; rfl
    | _ => rfl

/-- `modify` is `none` exactly where there is no such path. -/
theorem modify_eq_none {path : Array PathSegment} : j.modify path f = none ↔ j.find? path = none := by
  obtain ⟨path⟩ := path
  induction path generalizing j with
  | nil => simp
  | cons s path ih =>
    rw [modify_cons, find?_cons]
    cases j.child? s with
    | none => simp
    | some v => simp [ih]

/-- **What `modify` changes**: at the end of the path stands the result of `f`, and everything beside the path is as
before. -/
theorem find?_modify {path : Array PathSegment} (h : j.modify path f = some j') :
    (∃ v, j.find? path = some v ∧ j'.find? path = some (f v)) ∧
      ∀ path' : Array PathSegment, ¬ path.toList <+: path'.toList → ¬ path'.toList <+: path.toList →
        j'.find? path' = j.find? path' := by
  obtain ⟨path⟩ := path
  induction path generalizing j j' with
  | nil =>
    cases h
    exact ⟨⟨j, rfl, rfl⟩, fun _ h => absurd List.nil_prefix h⟩
  | cons s path ih =>
    rw [modify_cons] at h
    obtain ⟨v, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨⟨u, h3, h4⟩, h5⟩ := ih h2
    refine ⟨⟨u, by rw [find?_cons, h1]; exact h3, by rw [find?_cons, child?_putChild h1, ite_eq_left rfl]; exact h4⟩, ?_⟩
    rintro ⟨path'⟩ h6 h7
    cases path' with
    | nil => exact absurd List.nil_prefix h7
    | cons s' path' =>
      rw [find?_cons, find?_cons, child?_putChild h1]
      split
      · next e =>
        subst e
        rw [h1]
        exact h5 ⟨path'⟩ (fun h => h6 (List.cons_prefix_cons.2 ⟨rfl, h⟩)) fun h => h7 (List.cons_prefix_cons.2 ⟨rfl, h⟩)
      · rfl

theorem modify_balanced (hj : j.Balanced) (hf : ∀ v, v.Balanced → (f v).Balanced) {path : Array PathSegment}
    (h : j.modify path f = some j') : j'.Balanced := by
  obtain ⟨path⟩ := path
  induction path generalizing j j' with
  | nil => cases h; exact hf _ hj
  | cons s path ih =>
    rw [modify_cons] at h
    obtain ⟨v, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    exact putChild_balanced hj (ih (child?_balanced hj h1) h2)

end Json

end JsonLib
