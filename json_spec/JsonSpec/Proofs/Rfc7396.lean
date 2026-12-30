/-
# JSON Merge Patch: what the function of §2 does

About the definitions of `JsonSpec.Spec.Rfc7396`:

* a patch that is no object replaces the target (`Rfc7396.mergePatch_not_object`), and a target that is no object is
  ignored (`Rfc7396.mergePatch_target_not_object`), as the notes of §2 say;
* member by member, for a patch whose names are distinct: a member of the patch with the value `null` removes the member of
  that name, any other is merged into the member of the target of that name, and the members that the patch does not name
  stay (`Rfc7396.lookup_mergePatch`), as §1 says; so a patch cannot set a member to `null`
  (`Rfc7396.lookup_mergePatch_ne_null`);
* the order of the members, when the names of target and patch are distinct: those of the target in their order, then those
  that the patch adds, in its order (`Rfc7396.mergePatch_object_eq`);
* names that are distinct stay distinct (`Rfc7396.namesDistinct_mergePatch`), and a patch applied twice gives what it gives
  once (`Rfc7396.mergePatch_idem`).
-/
module

public import JsonSpec.Spec.Rfc7396
public import JsonSpec.Proofs.Properties

@[expose] public section

namespace JsonSpec.Rfc7396

open Value

/-! ## One step of the loop -/

/-- One member `(k, v)` of the patch applied to the members `t` of the target. -/
def step (t : List (List Char × Value)) (k : List Char) (v : Value) : List (List Char × Value) :=
  if isNull v then remove k t else assign k (mergePatch (lookup t k) v) t

theorem mergeMembers_nil (t : List (List Char × Value)) : mergeMembers t [] = t := by
  rw [mergeMembers]

theorem mergeMembers_cons (t : List (List Char × Value)) (k : List Char) (v : Value) (ps : List (List Char × Value)) :
    mergeMembers t ((k, v) :: ps) = mergeMembers (step t k v) ps := by
  rw [mergeMembers, step]

theorem mergePatch_object (target : Option Value) (ps : List (List Char × Value)) :
    mergePatch target (.object ps) = .object (mergeMembers (targetMembers target) ps) := by
  rw [mergePatch]

theorem isNull_iff {v : Value} : isNull v = true ↔ v = .null := by
  cases v <;> simp [isNull]

/-- A patch that is no object replaces the target: "If the patch is anything other than an object, the result will always
be to replace the entire target with the entire patch." (§2) -/
theorem mergePatch_not_object {target : Option Value} {patch : Value} (h : ∀ ps, patch ≠ .object ps) :
    mergePatch target patch = patch := by
  cases patch with
  | object ps => exact absurd rfl (h ps)
  | _ => rfl

/-- A target that is no object is ignored: "Target = {} # Ignore the contents and set it to an empty Object". So "it is not
possible to patch part of a target that is not an object, such as to replace just some of the values in an array" (§2). -/
theorem mergePatch_target_not_object {target patch : Value} (h : ∀ ms, target ≠ .object ms) :
    mergePatch (some target) patch = mergePatch none patch := by
  cases patch with
  | object ps =>
    rw [mergePatch_object, mergePatch_object]
    cases target with
    | object ms => exact absurd rfl (h ms)
    | _ => rfl
  | _ => rfl

/-- A target `null` is no object. -/
theorem mergePatch_some_null (patch : Value) : mergePatch (some .null) patch = mergePatch none patch :=
  mergePatch_target_not_object (fun _ h => nomatch h)

/-! ## `remove` and `assign` -/

theorem lookup_remove (k k' : List Char) (ms : List (List Char × Value)) :
    lookup (remove k ms) k' = if k' = k then none else lookup ms k' := by
  unfold remove
  by_cases h : k' = k
  · subst h
    rw [ite_eq_left rfl, lookup_eq_none_iff]
    simp [names]
  · rw [ite_eq_right h]
    exact lookup_filter_ne (Ne.symm h)

theorem names_remove_sublist (k : List Char) (ms : List (List Char × Value)) :
    (names (remove k ms)).Sublist (names ms) :=
  (List.filter_sublist).map _

theorem not_mem_names_remove (k : List Char) (ms : List (List Char × Value)) : k ∉ names (remove k ms) := by
  simp [remove, names]

theorem mem_remove {k : List Char} {ms : List (List Char × Value)} {m : List Char × Value} (h : m ∈ remove k ms) :
    m ∈ ms :=
  (List.mem_filter.1 h).1

theorem lookup_assign (k : List Char) (v : Value) (k' : List Char) :
    ∀ ms, lookup (assign k v ms) k' = if k' = k then some v else lookup ms k'
  | [] => by
    rw [assign, lookup_cons]
    by_cases h : k' = k
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  | m :: ms => by
    rw [assign]
    by_cases hm : m.1 = k
    · rw [ite_eq_left hm, lookup_cons, lookup_remove, lookup_cons]
      by_cases h : k' = k
      · subst h; simp
      · have : ¬ m.1 = k' := fun e => h (e.symm.trans hm)
        simp [h, Ne.symm h, this]
    · rw [ite_eq_right hm, lookup_cons, lookup_cons, lookup_assign k v k' ms]
      by_cases h : k' = k
      · subst h; rw [ite_eq_right hm, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h]

theorem mem_assign {k : List Char} {v : Value} {m : List Char × Value} :
    ∀ {ms}, m ∈ assign k v ms → m = (k, v) ∨ m ∈ ms
  | [], h => by rw [assign, List.mem_singleton] at h; exact .inl h
  | p :: ms, h => by
    rw [assign] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ (mem_remove h))
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (mem_assign h).imp id (List.mem_cons_of_mem _)

theorem mem_names_assign {k k' : List Char} {v : Value} {ms : List (List Char × Value)} (h : k' ∈ names (assign k v ms)) :
    k' = k ∨ k' ∈ names ms := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  rcases mem_assign hm with rfl | hm
  · exact .inl rfl
  · exact .inr (List.mem_map_of_mem hm)

theorem nodup_assign (k : List Char) (v : Value) :
    ∀ {ms : List (List Char × Value)}, (names ms).Nodup → (names (assign k v ms)).Nodup
  | [], _ => by simp [assign, names]
  | m :: ms, h => by
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [assign]
    split
    · rw [names, List.map_cons, List.nodup_cons]
      exact ⟨not_mem_names_remove k ms, h.2.sublist (names_remove_sublist k ms)⟩
    · next hm =>
      rw [names, List.map_cons, List.nodup_cons]
      refine ⟨fun h' => ?_, nodup_assign k v h.2⟩
      rcases mem_names_assign h' with e | e
      · exact hm e
      · exact h.1 e

/-- Where the names are distinct, `assign` replaces the value of the member named `k` in its place, or adds the member at
the end. -/
theorem assign_eq {k : List Char} {v : Value} :
    ∀ {ms : List (List Char × Value)}, (names ms).Nodup →
      assign k v ms = if k ∈ names ms then ms.map (fun m => if m.1 = k then (k, v) else m) else ms ++ [(k, v)]
  | [], _ => by simp [assign, names]
  | m :: ms, h => by
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [assign]
    by_cases hm : m.1 = k
    · subst hm
      have hr : remove m.1 ms = ms := List.filter_eq_self.2 fun p hp =>
        decide_eq_true fun e => h.1 (e ▸ List.mem_map_of_mem hp)
      have hmap : ms.map (fun p => if p.1 = m.1 then (m.1, v) else p) = ms := by
        refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id ms)
        exact ite_eq_right fun (e : p.1 = m.1) => h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hp)
      rw [ite_eq_left rfl, hr, ite_eq_left (by simp [names]), List.map_cons, ite_eq_left rfl, hmap]
    · rw [ite_eq_right hm, assign_eq h.2]
      have hmem : (k ∈ names (m :: ms)) ↔ k ∈ names ms := by
        simp only [names, List.map_cons, List.mem_cons]
        exact ⟨fun h' => h'.resolve_left (Ne.symm hm), .inr⟩
      by_cases hk : k ∈ names ms
      · rw [ite_eq_left hk, ite_eq_left (hmem.2 hk), List.map_cons, ite_eq_right hm]
      · rw [ite_eq_right hk, ite_eq_right (fun h' => hk (hmem.1 h')), List.cons_append]

theorem names_assign_of_mem {k : List Char} {v : Value} {ms : List (List Char × Value)} (hd : (names ms).Nodup)
    (hk : k ∈ names ms) : names (assign k v ms) = names ms := by
  rw [assign_eq hd, ite_eq_left hk, names, names, List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply]
  split <;> simp [*]

/-! ## Member by member -/

theorem nodup_step {t : List (List Char × Value)} (k : List Char) (v : Value) (h : (names t).Nodup) :
    (names (step t k v)).Nodup := by
  unfold step
  split
  · exact h.sublist (names_remove_sublist k t)
  · exact nodup_assign k _ h

theorem nodup_mergeMembers : ∀ {t : List (List Char × Value)} (ps : List (List Char × Value)), (names t).Nodup →
    (names (mergeMembers t ps)).Nodup
  | _, [], h => by rw [mergeMembers_nil]; exact h
  | _, (k, v) :: ps, h => by rw [mergeMembers_cons]; exact nodup_mergeMembers ps (nodup_step k v h)

theorem lookup_step (t : List (List Char × Value)) (k : List Char) (v : Value) (k' : List Char) :
    lookup (step t k v) k' = if k' = k then (if isNull v then none else some (mergePatch (lookup t k) v))
      else lookup t k' := by
  unfold step
  by_cases hv : isNull v
  · rw [ite_eq_left hv, lookup_remove]
    by_cases h : k' = k <;> simp [h, hv]
  · rw [ite_eq_right hv, lookup_assign]
    by_cases h : k' = k <;> simp [h, hv]

/-- What the loop gives for one name, when the names of the patch are distinct. -/
theorem lookup_mergeMembers (k : List Char) : ∀ (t ps : List (List Char × Value)), (names ps).Nodup →
    lookup (mergeMembers t ps) k = match lookup ps k with
      | none => lookup t k
      | some w => if isNull w then none else some (mergePatch (lookup t k) w)
  | t, [], _ => by rw [mergeMembers_nil]; rfl
  | t, (a, v) :: ps, h => by
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [mergeMembers_cons, lookup_mergeMembers k _ ps h.2, lookup_cons]
    by_cases hk : a = k
    · subst hk
      have : lookup ps a = none := lookup_eq_none_iff.2 h.1
      rw [this, ite_eq_left rfl, lookup_step, ite_eq_left rfl]
    · rw [ite_eq_right hk, lookup_step, ite_eq_right (Ne.symm hk)]

/-- **Member by member**, as §1 says: "If the provided merge patch contains members that do not appear within the target,
those members are added. If the target does contain the member, the value is replaced. Null values in the merge patch are
given special meaning to indicate the removal of existing values in the target." The value that replaces is itself merged,
as §2 says. -/
theorem lookup_mergePatch {target : Option Value} {ps : List (List Char × Value)} (hp : (names ps).Nodup) :
    ∃ ms, mergePatch target (.object ps) = .object ms ∧ ∀ k,
      (lookup ps k = none → lookup ms k = lookup (targetMembers target) k) ∧
      ∀ w, lookup ps k = some w → lookup ms k = if isNull w then none
        else some (mergePatch (lookup (targetMembers target) k) w) :=
  ⟨_, mergePatch_object target ps, fun k =>
    ⟨fun h => by rw [lookup_mergeMembers k _ ps hp, h], fun w h => by rw [lookup_mergeMembers k _ ps hp, h]⟩⟩

theorem mergePatch_ne_null {target : Option Value} {w : Value} (hw : isNull w = false) : mergePatch target w ≠ .null := by
  cases w with
  | null => cases hw
  | object ps => rw [mergePatch_object]; exact fun h => nomatch h
  | bool b => rw [mergePatch_not_object (patch := .bool b) fun _ h => nomatch h]; exact fun h => nomatch h
  | number d => rw [mergePatch_not_object (patch := .number d) fun _ h => nomatch h]; exact fun h => nomatch h
  | string s => rw [mergePatch_not_object (patch := .string s) fun _ h => nomatch h]; exact fun h => nomatch h
  | array vs => rw [mergePatch_not_object (patch := .array vs) fun _ h => nomatch h]; exact fun h => nomatch h

/-- A patch cannot set a member to `null`: "merge patch documents are suitable for describing modifications to JSON
documents that […] do not make use of explicit null values" (§1). -/
theorem lookup_mergePatch_ne_null {target : Option Value} {ps ms : List (List Char × Value)} (hp : (names ps).Nodup)
    (h : mergePatch target (.object ps) = .object ms) {k : List Char} (hk : k ∈ names ps) : lookup ms k ≠ some .null := by
  rw [mergePatch_object] at h
  cases h
  rw [lookup_mergeMembers k _ ps hp]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (Option.ne_none_iff_isSome.1 fun e => lookup_eq_none_iff.1 e hk)
  rw [hw]
  show (if isNull w = true then none else some _) ≠ _
  cases hn : isNull w
  · rw [ite_eq_right (by simp)]
    exact fun e => mergePatch_ne_null hn (Option.some.inj e)
  · rw [ite_eq_left rfl]; exact fun e => nomatch e

/-! ## The order of the members -/

theorem filterMap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- What becomes of a member `m` of the target. -/
def kept (ps : List (List Char × Value)) (m : List Char × Value) : Option (List Char × Value) :=
  match lookup ps m.1 with
  | none => some m
  | some w => if isNull w then none else some (m.1, mergePatch (some m.2) w)

/-- What a member `p` of the patch adds to the target `t`. -/
def added (t : List (List Char × Value)) (p : List Char × Value) : Option (List Char × Value) :=
  if isNull p.2 = true ∨ p.1 ∈ names t then none else some (p.1, mergePatch none p.2)

theorem kept_cons_of_ne {a : List Char} {v : Value} {ps : List (List Char × Value)} {m : List Char × Value}
    (h : m.1 ≠ a) : kept ((a, v) :: ps) m = kept ps m := by
  unfold kept
  rw [lookup_cons, ite_eq_right (Ne.symm h)]

theorem kept_of_none {ps : List (List Char × Value)} {k : List Char} (h : lookup ps k = none) (x : Value) :
    kept ps (k, x) = some (k, x) := by
  simp only [kept, h]

theorem kept_cons_self {a : List Char} {v : Value} {ps : List (List Char × Value)} {m : List Char × Value}
    (h : m.1 = a) (hv : isNull v = false) : kept ((a, v) :: ps) m = some (m.1, mergePatch (some m.2) v) := by
  simp [kept, lookup_cons, h, hv]

theorem sizeOf_lt_members {ps : List (List Char × Value)} {q : List Char × Value} (h : q ∈ ps) :
    sizeOf q.2 < 1 + sizeOf ps := by
  have := sizeOf_lt_of_mem_members h
  rwa [Value.object.sizeOf_spec] at this

theorem lookup_of_mem {t : List (List Char × Value)} (hd : (names t).Nodup) {m : List Char × Value} (hm : m ∈ t) :
    lookup t m.1 = some m.2 :=
  (lookup_eq_some_iff hd).2 hm

theorem mergeMembers_eq : ∀ {t : List (List Char × Value)} (ps : List (List Char × Value)), (names t).Nodup →
    (names ps).Nodup → mergeMembers t ps = t.filterMap (kept ps) ++ ps.filterMap (added t)
  | t, [], _, _ => by
    rw [mergeMembers_nil, List.filterMap_nil, List.append_nil]
    exact (filterMap_congr (g := some) fun m _ => rfl).trans List.filterMap_some |>.symm
  | t, (a, v) :: ps, ht, hp => by
    rw [names, List.map_cons, List.nodup_cons] at hp
    dsimp only at hp
    have hps : ∀ p ∈ ps, p.1 ≠ a := by
      intro p hp' e
      have := List.mem_map_of_mem (f := fun x : List Char × Value => x.1) hp'
      rw [e] at this
      exact hp.1 this
    have hpa : lookup ps a = none := lookup_eq_none_iff.2 hp.1
    rw [mergeMembers_cons, mergeMembers_eq ps (nodup_step a v ht) hp.2, List.filterMap_cons]
    unfold step
    by_cases hv : isNull v
    · rw [ite_eq_left hv]
      rw [show added t (a, v) = none from ite_eq_left (.inl hv)]
      unfold remove
      rw [List.filterMap_filter]
      congr 1
      · refine filterMap_congr fun m _ => ?_
        by_cases hm : m.1 = a
        · rw [ite_eq_right (by simp [hm])]
          unfold kept
          rw [lookup_cons, ite_eq_left hm.symm]
          dsimp only
          rw [ite_eq_left hv]
        · rw [ite_eq_left (by simp [hm]), kept_cons_of_ne hm]
      · refine filterMap_congr fun p hp' => ?_
        unfold added
        have : p.1 ∈ names (t.filter fun m => m.1 ≠ a) ↔ p.1 ∈ names t := by
          simp only [names, List.mem_map, List.mem_filter]
          exact ⟨fun ⟨m, hm, e⟩ => ⟨m, hm.1, e⟩, fun ⟨m, hm, e⟩ => ⟨m, ⟨hm, by simp [e, hps p hp']⟩, e⟩⟩
        simp only [this]
    · rw [ite_eq_right hv]
      by_cases ha : a ∈ names t
      · rw [assign_eq ht, ite_eq_left ha, show added t (a, v) = none from ite_eq_left (.inr ha), List.filterMap_map]
        have hn : added (t.map fun m => if m.1 = a then (a, mergePatch (lookup t a) v) else m) = added t := by
          have e := names_assign_of_mem (v := mergePatch (lookup t a) v) ht ha
          rw [assign_eq ht, ite_eq_left ha] at e
          funext p
          unfold added
          rw [e]
        rw [hn]
        dsimp only
        congr 1
        refine filterMap_congr fun m hm => ?_
        simp only [Function.comp_apply]
        by_cases e : m.1 = a
        · rw [ite_eq_left e, kept_of_none hpa, kept_cons_self e (Bool.eq_false_iff.2 hv), ← e, lookup_of_mem ht hm]
        · rw [ite_eq_right e, kept_cons_of_ne e]
      · rw [assign_eq ht, ite_eq_right ha, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        have hl : lookup t a = none := lookup_eq_none_iff.2 ha
        rw [kept_of_none hpa]
        rw [show added t (a, v) = some (a, mergePatch none v) by
          unfold added; rw [ite_eq_right (by simp [hv, ha])]]
        rw [hl, List.append_assoc, List.singleton_append]
        have hk : ∀ m ∈ t, m.1 ≠ a := fun m hm e => ha (e ▸ List.mem_map_of_mem hm)
        congr 1
        · exact filterMap_congr fun m hm => (kept_cons_of_ne (hk m hm)).symm
        · congr 1
          refine filterMap_congr fun p hp' => ?_
          unfold added
          have : p.1 ∈ names (t ++ [(a, mergePatch none v)]) ↔ p.1 ∈ names t := by
            simp [names, hps p hp']
          simp only [this]

/-- **The order of the members** (the choice declared in `JsonSpec.Spec.Rfc7396`), when the names of target and patch are
distinct: the members of the target, in their order, each kept, removed or merged; then the members that the patch adds, in
its order. -/
theorem mergePatch_object_eq {target : Option Value} {ps : List (List Char × Value)}
    (ht : (names (targetMembers target)).Nodup) (hp : (names ps).Nodup) :
    mergePatch target (.object ps) = .object (
      (targetMembers target).filterMap (fun m => (lookup ps m.1).elim (some m)
        fun w => if isNull w then none else some (m.1, mergePatch (some m.2) w)) ++
      ps.filterMap (fun p => if isNull p.2 || (lookup (targetMembers target) p.1).isSome then none
        else some (p.1, mergePatch none p.2))) := by
  have hk : kept ps = fun m => (lookup ps m.1).elim (some m)
      fun w => if isNull w then none else some (m.1, mergePatch (some m.2) w) := by
    funext m
    unfold kept
    cases lookup ps m.1 <;> rfl
  have ha : added (targetMembers target) = fun p => if isNull p.2 || (lookup (targetMembers target) p.1).isSome then none
      else some (p.1, mergePatch none p.2) := by
    funext p
    unfold added
    have e : (isNull p.2 || (lookup (targetMembers target) p.1).isSome) = true ↔
        (isNull p.2 = true ∨ p.1 ∈ names (targetMembers target)) := by
      rw [Bool.or_eq_true, ← Option.ne_none_iff_isSome, ne_eq, lookup_eq_none_iff, Classical.not_not]
    by_cases h : isNull p.2 = true ∨ p.1 ∈ names (targetMembers target)
    · rw [ite_eq_left h, ite_eq_left (e.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt e.1 h)]
  rw [mergePatch_object, mergeMembers_eq ps ht hp, hk, ha]

/-! ## Distinct names -/

theorem targetMembers_spec {target : Option Value} (h : ∀ v, target = some v → v.NamesDistinct) :
    (names (targetMembers target)).Nodup ∧ ∀ m ∈ targetMembers target, m.2.NamesDistinct := by
  match target, h with
  | some (.object ms), h =>
    obtain ⟨⟩ := h _ rfl
    exact ⟨by assumption, by assumption⟩
  | none, _ => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | some .null, _ | some (.bool _), _ | some (.number _), _ | some (.string _), _ | some (.array _), _ =>
    exact ⟨List.nodup_nil, fun _ h => nomatch h⟩

theorem namesDistinct_mergeMembers (ps : List (List Char × Value))
    (ih : ∀ p ∈ ps, ∀ tg : Option Value, (∀ v, tg = some v → v.NamesDistinct) → (mergePatch tg p.2).NamesDistinct) :
    ∀ t, (names t).Nodup → (∀ m ∈ t, m.2.NamesDistinct) →
      (names (mergeMembers t ps)).Nodup ∧ ∀ m ∈ mergeMembers t ps, m.2.NamesDistinct := by
  induction ps with
  | nil => intro t h1 h2; rw [mergeMembers_nil]; exact ⟨h1, h2⟩
  | cons p ps ihl =>
    intro t h1 h2
    obtain ⟨a, v⟩ := p
    rw [mergeMembers_cons]
    refine ihl (fun p hp => ih p (List.mem_cons_of_mem _ hp)) _ (nodup_step a v h1) fun m hm => ?_
    unfold step at hm
    split at hm
    · exact h2 m (mem_remove hm)
    · rcases mem_assign hm with rfl | hm
      · refine ih _ List.mem_cons_self _ fun x hx => ?_
        exact h2 _ (mem_of_lookup_eq_some hx)
      · exact h2 m hm

theorem namesDistinct_mergePatch' : ∀ (p : Value), p.NamesDistinct →
    ∀ tg : Option Value, (∀ v, tg = some v → v.NamesDistinct) → (mergePatch tg p).NamesDistinct
  | .object ps, hp, tg, ht => by
    cases hp with
    | object hnd h =>
      rw [mergePatch_object]
      obtain ⟨h1, h2⟩ := targetMembers_spec ht
      obtain ⟨n1, n2⟩ := namesDistinct_mergeMembers ps (fun q hq tg' ht' =>
        have := sizeOf_lt_members hq
        namesDistinct_mergePatch' q.2 (h q hq) tg' ht') _ h1 h2
      exact .object n1 n2
  | .null, hp, _, _ => by rw [mergePatch_not_object (patch := .null) fun _ h => nomatch h]; exact hp
  | .bool b, hp, _, _ => by rw [mergePatch_not_object (patch := .bool b) fun _ h => nomatch h]; exact hp
  | .number d, hp, _, _ => by rw [mergePatch_not_object (patch := .number d) fun _ h => nomatch h]; exact hp
  | .string s, hp, _, _ => by rw [mergePatch_not_object (patch := .string s) fun _ h => nomatch h]; exact hp
  | .array vs, hp, _, _ => by rw [mergePatch_not_object (patch := .array vs) fun _ h => nomatch h]; exact hp
termination_by p => sizeOf p

/-- **Distinct names stay distinct**: if the names within every object of target and patch are distinct, so are those of
the result. -/
theorem namesDistinct_mergePatch {target patch : Value} (ht : target.NamesDistinct) (hp : patch.NamesDistinct) :
    (mergePatch (some target) patch).NamesDistinct :=
  namesDistinct_mergePatch' patch hp _ fun _ e => Option.some.inj e ▸ ht

/-! ## A patch applied twice -/

theorem mergePatch_idem' : ∀ (p : Value), p.NamesDistinct →
    ∀ tg : Option Value, (∀ v, tg = some v → v.NamesDistinct) →
      mergePatch (some (mergePatch tg p)) p = mergePatch tg p
  | .object ps, hp, tg, ht => by
    cases hp with
    | object hnd h =>
      obtain ⟨h1, h2⟩ := targetMembers_spec ht
      have ih : ∀ q ∈ ps, ∀ tg' : Option Value, (∀ v, tg' = some v → v.NamesDistinct) →
          mergePatch (some (mergePatch tg' q.2)) q.2 = mergePatch tg' q.2 := fun q hq tg' ht' =>
        have := sizeOf_lt_members hq
        mergePatch_idem' q.2 (h q hq) tg' ht'
      rw [mergePatch_object tg, mergePatch_object]
      generalize hT : targetMembers tg = T at h1 h2 ⊢
      rw [show targetMembers (some (.object (mergeMembers T ps))) = mergeMembers T ps from rfl]
      have hR := nodup_mergeMembers (t := T) ps h1
      congr 1
      rw [mergeMembers_eq ps hR hnd]
      -- Nothing is added: every name of the patch whose value is not `null` is in the result.
      have hadd : ps.filterMap (added (mergeMembers T ps)) = [] := by
        refine List.filterMap_eq_nil_iff.2 fun q hq => ?_
        unfold added
        refine ite_eq_left ?_
        cases hn : isNull q.2
        · refine .inr ?_
          have hl := lookup_mergeMembers q.1 T ps hnd
          rw [lookup_of_mem hnd hq] at hl
          dsimp only at hl
          rw [hn] at hl
          refine Classical.byContradiction fun hq' => ?_
          rw [lookup_eq_none_iff.2 hq'] at hl
          exact nomatch hl
        · exact .inl rfl
      rw [hadd, List.append_nil]
      refine (filterMap_congr (g := some) fun m hm => ?_).trans List.filterMap_some
      unfold kept
      have hl := lookup_mergeMembers m.1 T ps hnd
      rw [lookup_of_mem hR hm] at hl
      cases hq : lookup ps m.1 with
      | none => rfl
      | some w =>
        dsimp only
        rw [hq] at hl
        dsimp only at hl
        have hw : (m.1, w) ∈ ps := mem_of_lookup_eq_some hq
        cases hn : isNull w
        · rw [hn, ite_eq_right (by simp)] at hl
          rw [ite_eq_right (by simp), Option.some.inj hl,
            ih (m.1, w) hw _ fun x hx => h2 _ (mem_of_lookup_eq_some hx)]
          exact congrArg some (Prod.ext rfl (Option.some.inj hl).symm)
        · rw [hn, ite_eq_left rfl] at hl
          exact nomatch hl
  | .null, _, _, _ => rfl
  | .bool b, _, _, _ => rfl
  | .number d, _, _, _ => rfl
  | .string s, _, _, _ => rfl
  | .array vs, _, _, _ => rfl
termination_by p => sizeOf p

/-- **A patch applied twice gives what it gives once**, if the names within every object of target and patch are
distinct. -/
theorem mergePatch_idem {target patch : Value} (ht : target.NamesDistinct) (hp : patch.NamesDistinct) :
    mergePatch (some (mergePatch (some target) patch)) patch = mergePatch (some target) patch :=
  mergePatch_idem' patch hp _ fun _ e => Option.some.inj e ▸ ht

end JsonSpec.Rfc7396
