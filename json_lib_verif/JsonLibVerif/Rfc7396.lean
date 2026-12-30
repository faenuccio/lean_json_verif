/-
# JSON Merge Patch, against the specification of RFC 7396

`Json.mergePatch_rfc7396`: the value of `target.mergePatch patch` is `Rfc7396.mergePatch` (`JsonSpec.Spec.Rfc7396`) of the
values of target and patch, exactly, the order of the members included. There is no hypothesis: the names of a tree are
distinct (`Names`), and so the choices that the specification declares for repeated names never arise; its declared order
(the members of the target in their order, then those that the patch adds, in its order) is the order of the library.

The library applies a patch of at most twelve members one member after the other, as the loop of the RFC does
(`patchStep_value`), and a larger patch through tables of names, with the members that the target keeps followed by those
that the patch adds; this is the form that `Rfc7396.mergeMembers_eq` gives the loop of the specification.
-/
module

public import JsonLibVerif.TreeAccess
public import JsonLibVerif.Access
public import JsonSpec.Proofs.Rfc7396

public section

namespace JsonLib

open JsonSpec Internal

namespace Json

/-! ## Values and members -/

theorem isNull_value (j : Json) : Rfc7396.isNull j.value = j.isNull := by
  cases j with
  | arr es => rw [value_arr]; rfl
  | obj ns vs => rw [value_obj]; rfl
  | num x => rw [value_num]; rfl
  | _ => rfl

theorem value_ne_object {j : Json} (h : ∀ ns vs, j ≠ obj ns vs) : ∀ ms, j.value ≠ .object ms := by
  cases j with
  | obj ns vs => exact absurd rfl (h ns vs)
  | arr es => rw [value_arr]; exact fun _ e => nomatch e
  | num x => rw [value_num]; exact fun _ e => nomatch e
  | _ => exact fun _ e => nomatch e

theorem value_obj_members (ns : Names) (vs : Array Json) :
    (obj ns vs).value = .object ((obj ns vs).members.toList.map member) :=
  value_members

theorem nodup_names_member (j : Json) : (names (j.members.toList.map member)).Nodup := by
  have : names (j.members.toList.map member) = (names j.members.toList).map String.toList := by
    simp only [names, List.map_map]; rfl
  rw [this]
  exact (members_nodup j).map _ fun _ _ h e => h (toList_inj.1 e)

/-- The members of the target, once it is an object. -/
theorem targetMembers_value (j : Json) : Rfc7396.targetMembers (some j.value) = j.members.toList.map member := by
  cases j with
  | obj ns vs => rw [value_obj_members]; rfl
  | arr es => rw [value_arr]; rfl
  | num x => rw [value_num]; rfl
  | _ => rfl

theorem lookup_value {j : Json} {M : List (List Char × Value)} (hM : j.value = .object M) (k : String) :
    Value.lookup M k.toList = (j.get? k).map value := by
  rw [get?_value, hM]

/-! ## One member after the other -/

theorem setMember_eq_assign {ms : List (List Char × Value)} (h : (names ms).Nodup) (k : List Char) (v : Value) :
    setMember ms k v = Rfc7396.assign k v ms := by
  rw [Rfc7396.assign_eq h]
  unfold setMember
  by_cases hk : k ∈ names ms <;> simp [hk]

/-- One member of a patch, on an object: the step of the loop of the specification. -/
theorem patchStep_value {t : Json} {ns : Names} {vs : Array Json} (ht : t = obj ns vs) {M : List (List Char × Value)}
    (hM : t.value = .object M) (k : String) (v : Json)
    (ih : ∀ x : Json, (x.mergePatch v).value = Rfc7396.mergePatch (some x.value) v.value) :
    (patchStep t k v).value = .object (Rfc7396.step M k.toList v.value) := by
  have hnd : (names M).Nodup := by
    subst ht
    rw [value_obj_members] at hM
    cases hM
    exact nodup_names_member _
  unfold patchStep Rfc7396.step
  rw [isNull_value]
  by_cases hv : v.isNull
  · rw [ite_eq_left hv, ite_eq_left hv, erase_value, hM]
    rfl
  · rw [ite_eq_right hv, ite_eq_right hv]
    subst ht
    obtain ⟨j', _, hs, -⟩ := set_spec ns vs k ((((obj ns vs).get? k).getD .null).mergePatch v)
    obtain ⟨ms, hms, hj'⟩ := set_value hs
    rw [hM] at hms
    cases hms
    rw [hs, Option.getD_some, hj', setMember_eq_assign hnd, ih, lookup_value hM]
    cases (obj ns vs).get? k with
    | none =>
      rw [Option.getD_none, Option.map_none, show Json.null.value = .null from rfl, Rfc7396.mergePatch_some_null]
    | some x => rfl

theorem foldl_patchStep_value : ∀ (l : List (String × Json)),
    (∀ p ∈ l, ∀ x : Json, (x.mergePatch p.2).value = Rfc7396.mergePatch (some x.value) p.2.value) →
    ∀ (t : Json) (M : List (List Char × Value)), (∃ ns vs, t = obj ns vs) → t.value = .object M →
      (l.foldl (fun t p => patchStep t p.1 p.2) t).value = .object (Rfc7396.mergeMembers M (l.map member))
  | [], _, t, M, _, hM => by rw [List.foldl_nil, hM, List.map_nil, Rfc7396.mergeMembers_nil]
  | (k, v) :: l, ih, t, M, ⟨ns, vs, ht⟩, hM => by
    rw [List.foldl_cons, List.map_cons, show member (k, v) = (k.toList, v.value) from rfl, Rfc7396.mergeMembers_cons]
    subst ht
    refine foldl_patchStep_value l (fun p hp => ih p (List.mem_cons_of_mem _ hp)) _ _ (patchStep_obj k v).1 ?_
    exact patchStep_value rfl hM k v (ih (k, v) List.mem_cons_self)

/-! ## Many members: kept, then added -/

theorem filterMap_attach_val {α β : Type} (xs : Array α) (g : α → Option β) :
    xs.attach.filterMap (fun x => g x.1) = xs.filterMap g := by
  conv => rhs; rw [← Array.attach_map_subtype_val xs, Array.filterMap_map]
  rfl

theorem filterMap_attach_eq {α β : Type} (xs : Array α) (f : {x // x ∈ xs} → Option β) (g : α → Option β)
    (h : ∀ x, f x = g x.1) : xs.attach.filterMap f = xs.filterMap g := by
  rw [show f = fun x => g x.1 from funext h]
  exact filterMap_attach_val xs g

/-- What the library keeps of a member `(k, v)` of the target is what the specification keeps. -/
theorem kept_eq (ns : Names) (vs : Array Json)
    (ih : ∀ v ∈ vs, ∀ x : Json, (x.mergePatch v).value = Rfc7396.mergePatch (some x.value) v.value)
    (k : String) (v : Json) :
    (match (Internal.NameTable.of ns.keys).find? k with
      | some i => if hi : i < vs.size then (if vs[i].isNull then none else some (k, v.mergePatch vs[i])) else some (k, v)
      | none => some (k, v)).map member =
    Rfc7396.kept ((obj ns vs).members.toList.map member) (k.toList, v.value) := by
  have hl := lookup_value (value_obj_members ns vs) k
  unfold Rfc7396.kept
  dsimp only
  rw [hl, NameTable.find?_of, idxOf?_bind]
  cases hi : ns.keys.idxOf? k with
  | none => rfl
  | some i =>
    dsimp only
    by_cases hlt : i < vs.size
    · rw [dite_eq_left hlt, Option.bind_some, Array.getElem?_eq_getElem hlt, Option.map_some]
      dsimp only
      rw [isNull_value]
      by_cases hn : vs[i].isNull
      · rw [ite_eq_left hn, ite_eq_left hn]; rfl
      · rw [ite_eq_right hn, ite_eq_right hn, Option.map_some, ← ih vs[i] (Array.getElem_mem hlt) v]
        rfl
    · rw [dite_eq_right hlt, Option.bind_some, Array.getElem?_eq_none (by omega), Option.map_none]
      rfl

/-- What the library adds for a member `(k, v)` of the patch is what the specification adds. -/
theorem added_eq (target : Json) (v : Json)
    (hv : ∀ x : Json, (x.mergePatch v).value = Rfc7396.mergePatch (some x.value) v.value) (k : String) :
    (if v.isNull || ((Internal.NameTable.of (target.members.map (·.1))).find? k).isSome then none
      else some (k, Json.null.mergePatch v)).map member =
    Rfc7396.added (target.members.toList.map member) (k.toList, v.value) := by
  unfold Rfc7396.added
  dsimp only
  have hk : k.toList ∈ names (target.members.toList.map member) ↔ k ∈ target.members.map (·.1) := by
    simp only [names, List.map_map, List.mem_map, Array.mem_map, Function.comp_apply, member]
    constructor
    · rintro ⟨m, hm, e⟩; exact ⟨m, Array.mem_toList_iff.1 hm, toList_inj.1 e⟩
    · rintro ⟨m, hm, e⟩; exact ⟨m, Array.mem_toList_iff.2 hm, congrArg _ e⟩
  rw [NameTable.find?_of, isNull_value]
  have hs : ((target.members.map (·.1)).idxOf? k).isSome = true ↔ k ∈ target.members.map (·.1) :=
    Array.isSome_idxOf?
  by_cases hn : v.isNull
  · rw [ite_eq_left (by simp [hn]), ite_eq_left (.inl hn)]; rfl
  by_cases hm : k ∈ target.members.map (·.1)
  · rw [ite_eq_left (by simp [hs.2 hm]), ite_eq_left (.inr (hk.2 hm))]; rfl
  · have hf : ((target.members.map (·.1)).idxOf? k).isSome = false := Bool.eq_false_iff.2 fun h => hm (hs.1 h)
    rw [ite_eq_right (by simp [hn, hf]), ite_eq_right (fun h => h.elim hn fun h => hm (hk.1 h)), Option.map_some]
    show some (k.toList, (Json.null.mergePatch v).value) = _
    rw [hv, show Json.null.value = .null from rfl, Rfc7396.mergePatch_some_null]

/-! ## The library against the specification -/

theorem mergePatch_rfc7396_not_obj {patch : Json} (h : ∀ ns vs, patch ≠ obj ns vs) (target : Json) :
    (target.mergePatch patch).value = Rfc7396.mergePatch (some target.value) patch.value := by
  rw [mergePatch_not_obj h, Rfc7396.mergePatch_not_object (value_ne_object h)]

theorem patchStart_value (target : Json) :
    (∃ ns vs, patchStart target = obj ns vs) ∧
      (patchStart target).value = .object (target.members.toList.map member) := by
  unfold patchStart
  split
  · next ns vs => exact ⟨⟨_, _, rfl⟩, value_obj_members ns vs⟩
  · next h =>
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    rw [members_eq_empty fun ns vs e => h ns vs e]
    rfl

/-- **JSON Merge Patch, against the specification of RFC 7396**: the value of `target.mergePatch patch` is
`Rfc7396.mergePatch` of the values, exactly, the order of the members included. -/
theorem mergePatch_rfc7396 : ∀ (patch target : Json),
    (target.mergePatch patch).value = Rfc7396.mergePatch (some target.value) patch.value
  | .obj ns vs, target => by
    have ih : ∀ v ∈ vs, ∀ x : Json, (x.mergePatch v).value = Rfc7396.mergePatch (some x.value) v.value :=
      fun v hv x => by
        have : sizeOf v < sizeOf vs := Array.sizeOf_lt_of_mem hv
        exact mergePatch_rfc7396 v x
    rw [value_obj_members ns vs, Rfc7396.mergePatch_object, targetMembers_value]
    by_cases h : ns.keys.size ≤ 12
    · have e : target.mergePatch (obj ns vs) =
          ((obj ns vs).members.toList).foldl (fun t p => patchStep t p.1 p.2) (patchStart target) := by
        rw [mergePatch.eq_def]
        simp only [h, ite_true]
        have : ∀ (t : Json) (x : {x // x ∈ ns.keys.zip vs}), (match t, x with
            | t, ⟨(k, v), _⟩ => if v.isNull then t.erase k else (t.set k (((t.get? k).getD .null).mergePatch v)).getD t) =
            patchStep t x.1.1 x.1.2 := by
          intro t x; obtain ⟨⟨k, v⟩, _⟩ := x; rfl
        simp only [this]
        rw [Array.foldl_toList]
        exact Array.foldl_attach (xs := ns.keys.zip vs) (f := fun t (p : String × Json) => patchStep t p.1 p.2)
          (b := patchStart target)
      rw [e]
      refine foldl_patchStep_value _ (fun p hp x => ih p.2 ?_ x) _ _ (patchStart_value target).1
        (patchStart_value target).2
      have hp : p ∈ ns.keys.toList.zip vs.toList := by rw [← Array.toList_zip]; exact hp
      exact Array.mem_toList_iff.1 (List.of_mem_zip (a := p.1) (b := p.2) hp).2
    · let old := target.members
      let K := Internal.keptMembers old (.of ns.keys) vs (fun v pv _ => mergePatch v pv)
      let A := Internal.addedMembers ns.keys vs (.of (old.map (·.1))) (fun pv _ => mergePatch .null pv)
      have e : target.mergePatch (obj ns vs) = match Names.ofKeys? (K ++ A).unzip.1 with
          | some names => .obj names (K ++ A).unzip.2
          | none => .null := by
        rw [mergePatch.eq_def]
        simp only [h, ite_false]
        rfl
      obtain ⟨⟨ns', vs', ho⟩, -⟩ := mergePatch_large target ns vs h
      have hval : (target.mergePatch (obj ns vs)).value = .object ((K ++ A).toList.map member) := by
        rcases Names.ofKeys?_eq (K ++ A).unzip.1 with ⟨n, en, hk, -⟩ | ⟨en, -⟩
        · rw [e, en]
          show (obj n (K ++ A).unzip.2).value = _
          rw [value_obj_members]
          show Value.object ((n.keys.zip (K ++ A).unzip.2).toList.map member) = _
          rw [hk, Array.zip_unzip]
        · rw [e, en] at ho
          exact nomatch ho
      rw [hval, Array.toList_append, List.map_append,
        Rfc7396.mergeMembers_eq _ (nodup_names_member _) (nodup_names_member _)]
      congr 2
      · show (old.filterMap _).toList.map member = (old.toList.map member).filterMap _
        rw [Array.toList_filterMap, List.map_filterMap, List.filterMap_map]
        refine Rfc7396.filterMap_congr fun m _ => ?_
        obtain ⟨k, v⟩ := m
        exact kept_eq ns vs ih k v
      · show (Internal.addedMembers ns.keys vs _ _).toList.map member = _
        unfold Internal.addedMembers
        rw [filterMap_attach_eq _ _ (fun p => if p.2.isNull || ((Internal.NameTable.of (old.map (·.1))).find? p.1).isSome
          then none else some (p.1, Json.null.mergePatch p.2)) (fun ⟨⟨_, _⟩, _⟩ => rfl)]
        rw [Array.toList_filterMap, List.map_filterMap]
        show _ = ((ns.keys.zip vs).toList.map member).filterMap _
        rw [List.filterMap_map]
        refine Rfc7396.filterMap_congr fun m hm => ?_
        obtain ⟨k, v⟩ := m
        have hv : v ∈ vs := by
          have hm : (k, v) ∈ ns.keys.toList.zip vs.toList := by rw [← Array.toList_zip]; exact hm
          exact Array.mem_toList_iff.1 (List.of_mem_zip hm).2
        exact added_eq target v (ih v hv) k
  | .null, target => mergePatch_rfc7396_not_obj (patch := .null) (fun _ _ e => nomatch e) target
  | .bool b, target => mergePatch_rfc7396_not_obj (patch := .bool b) (fun _ _ e => nomatch e) target
  | .number n c x h, target => mergePatch_rfc7396_not_obj (patch := .number n c x h) (fun _ _ e => nomatch e) target
  | .str s, target => mergePatch_rfc7396_not_obj (patch := .str s) (fun _ _ e => nomatch e) target
  | .arr es, target => mergePatch_rfc7396_not_obj (patch := .arr es) (fun _ _ e => nomatch e) target
termination_by patch => sizeOf patch
decreasing_by all_goals ((try simp only [obj.sizeOf_spec]); omega)

end Json

end JsonLib
