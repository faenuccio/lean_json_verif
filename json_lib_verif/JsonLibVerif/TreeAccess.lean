/-
# Accessors of a tree, JSON Merge Patch, and `toJsonString` with options

* `kind_*`, `bool?_eq_some`, `str?_eq_some`, `elems?_eq_some`: the accessors of a tree return their part exactly for a value
  of their kind; `int?_eq_some`, `nat?_eq_some`: an integer exactly for a number that is this integer, with the limit
  `maxZeros` on the zeros at its end.
* `mergePatch_obj`: what JSON Merge Patch (RFC 7396, section 2) gives, member by member; a patch that is no object replaces
  the target (`mergePatch_not_obj`). A patch of few members is applied one member after the other (`mergePatch_small`), a
  larger one through tables of names, with the members that the target keeps followed by those that the patch adds
  (`mergePatch_large`).
* `toJsonString_eq`: `toJsonString` writes the tree of `toJson` with the options it is given (`Lawful.lean`).
-/
module

public import JsonLibVerif.Edit
public import JsonLibVerif.Number

public section

namespace JsonLib

open JsonSpec

namespace Json

/-! ## Accessors -/

theorem bool?_eq_some {j : Json} {b : Bool} : j.bool? = some b ↔ j = .bool b := by
  cases j <;> simp [bool?]

theorem str?_eq_some {j : Json} {s : String} : j.str? = some s ↔ j = .str s := by
  cases j <;> simp [str?]

theorem elems?_eq_some {j : Json} {es : Array Json} : j.elems? = some es ↔ j = .arr es := by
  cases j <;> simp [elems?]

theorem kind_eq (j : Json) :
    (j.kind = .null ↔ j = .null) ∧ (j.kind = .bool ↔ ∃ b, j = .bool b) ∧ (j.kind = .number ↔ ∃ x, j = .num x) ∧
    (j.kind = .string ↔ ∃ s, j = .str s) ∧ (j.kind = .array ↔ ∃ es, j = .arr es) ∧
    (j.kind = .object ↔ ∃ ns vs, j = .obj ns vs) := by
  cases j with
  | num x =>
    have : (num x).kind = .number := by obtain ⟨⟩ := x; rfl
    simp [this]
  | _ => simp [kind]

theorem int?_eq_some {j : Json} {z : Option Nat} {i : Int} :
    j.int? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧ ∀ k, z = some k → x.exp.toNat ≤ k := by
  cases j with
  | num x =>
    simp only [int?, num?_num, Option.bind_some]
    have key : (x.toIntUpTo? z).toOption = some i ↔ x.toIntUpTo? z = .ok i := by
      cases x.toIntUpTo? z <;> simp [Except.toOption]
    rw [key, JsonNumber.toIntUpTo?_ok]
    simp only [num_inj, exists_eq_left', JsonNumber.Allows]
  | _ => simp [int?, num?]

theorem nat?_eq_some {j : Json} {z : Option Nat} {i : Nat} :
    j.nat? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧ ∀ k, z = some k → x.exp.toNat ≤ k := by
  cases j with
  | num x =>
    simp only [nat?, num?_num, Option.bind_some]
    have key : (x.toNatUpTo? z).toOption = some i ↔ x.toNatUpTo? z = .ok i := by
      cases x.toNatUpTo? z <;> simp [Except.toOption]
    rw [key, JsonNumber.toNatUpTo?_ok]
    simp only [num_inj, exists_eq_left', JsonNumber.Allows]
  | _ => simp [nat?, num?]

/-! ## JSON Merge Patch -/

/-- One member of a patch. -/
@[expose] def patchStep (t : Json) (k : String) (v : Json) : Json :=
  if v.isNull then t.erase k else (t.set k (((t.get? k).getD .null).mergePatch v)).getD t

theorem erase_obj (ns : Names) (vs : Array Json) (k : String) : ∃ ns' vs', (obj ns vs).erase k = obj ns' vs' := by
  obtain ⟨ks, hd⟩ := ns
  unfold erase
  dsimp only
  split <;> exact ⟨_, _, rfl⟩

theorem patchStep_obj {ns : Names} {vs : Array Json} (k : String) (v : Json) :
    (∃ ns' vs', patchStep (obj ns vs) k v = obj ns' vs') ∧ ∀ k', (patchStep (obj ns vs) k v).get? k' =
      if k' = k then (if v.isNull then none else some ((((obj ns vs).get? k).getD .null).mergePatch v))
      else (obj ns vs).get? k' := by
  unfold patchStep
  by_cases hv : v.isNull
  · simp only [hv, ite_true]
    refine ⟨erase_obj ns vs k, fun k' => ?_⟩
    rw [get?_erase]
  · simp only [hv, ite_false, Bool.false_eq_true]
    obtain ⟨ns', vs', hs, -⟩ := set_spec ns vs k ((((obj ns vs).get? k).getD .null).mergePatch v)
    rw [hs, Option.getD_some]
    exact ⟨⟨ns', vs', rfl⟩, fun k' => get?_set hs⟩

theorem foldl_patchStep : ∀ (l : List (String × Json)) (t : Json) (g : String → Option Json),
    (names l).Nodup → (∀ k v, g k = some v ↔ (k, v) ∈ l) → (∃ ns vs, t = obj ns vs) →
    (∃ ns vs, l.foldl (fun t p => patchStep t p.1 p.2) t = obj ns vs) ∧
    ∀ k, (l.foldl (fun t p => patchStep t p.1 p.2) t).get? k = match g k with
      | none => t.get? k
      | some v => if v.isNull then none else some (((t.get? k).getD .null).mergePatch v)
  | [], t, g, _, hg, ht => by
    refine ⟨ht, fun k => ?_⟩
    have : g k = none := by
      cases h : g k with
      | none => rfl
      | some v => exact absurd ((hg k v).1 h) (by simp)
    simp [this]
  | (a, b) :: l, t, g, hd, hg, ht => by
    obtain ⟨ns, vs, rfl⟩ := ht
    rw [names, List.map_cons, List.nodup_cons] at hd
    obtain ⟨ha, hd⟩ := hd
    obtain ⟨ho, hget⟩ := patchStep_obj (ns := ns) (vs := vs) a b
    let g' : String → Option Json := fun k => if k = a then none else g k
    have hg' : ∀ k v, g' k = some v ↔ (k, v) ∈ l := by
      intro k v
      by_cases hk : k = a
      · subst hk
        simp only [g', ite_true, reduceCtorEq, false_iff]
        intro hm
        exact ha (List.mem_map.2 ⟨_, hm, rfl⟩)
      · simp only [g', hk, ite_false, hg, List.mem_cons, Prod.mk.injEq, false_and, false_or]
    have ih := foldl_patchStep l _ g' hd hg' ho
    rw [List.foldl_cons]
    refine ⟨ih.1, fun k => ?_⟩
    rw [ih.2 k]
    by_cases hk : k = a
    · subst hk
      have hga : g k = some b := (hg k b).2 (by simp)
      simp only [g', ite_true, hget, hga]
    · simp only [g', hk, ite_false]
      cases g k with
      | none => rw [hget]; simp [hk]
      | some v => rw [hget]; simp [hk]

/-- What a patch that is an object starts from. -/
@[expose] def patchStart (target : Json) : Json :=
  match target with
  | .obj .. => target
  | _ => .obj ⟨#[], by simp⟩ #[]

/-- A patch that is no object replaces the target. -/
theorem mergePatch_not_obj {target patch : Json} (h : ∀ ns vs, patch ≠ obj ns vs) : target.mergePatch patch = patch := by
  rw [mergePatch]
  exact fun ns vs e => h ns vs e

/-! ### The tables of names, and the members that a large patch keeps and adds -/

theorem foldl_insertIfNew (k : String) : ∀ (l : List String) (m : Std.HashMap String Nat) (i : Nat),
    (l.foldl (fun (p : Std.HashMap String Nat × Nat) k => (p.1.insertIfNew k p.2, p.2 + 1)) (m, i)).1[k]? =
      m[k]?.or ((l.idxOf? k).map (· + i))
  | [], m, i => by simp
  | b :: l, m, i => by
    rw [List.foldl_cons, foldl_insertIfNew k l, Std.HashMap.getElem?_insertIfNew, List.idxOf?_cons]
    by_cases hb : b = k
    · subst hb
      by_cases hm : b ∈ m <;> simp [hm]
    · have : (b == k) = false := by simpa using hb
      simp only [this, Bool.false_eq_true, false_and, ite_false, Option.map_map]
      congr 2
      funext x
      simp only [Function.comp_apply]
      omega

theorem nameIndex_get (ks : Array String) (k : String) : (Internal.nameIndex ks)[k]? = ks.idxOf? k := by
  obtain ⟨l⟩ := ks
  unfold Internal.nameIndex
  rw [← Array.foldl_toList, foldl_insertIfNew, Std.HashMap.getElem?_emptyWithCapacity, List.idxOf?_toArray]
  simp

theorem NameTable.find?_of (ks : Array String) (k : String) : (Internal.NameTable.of ks).find? k = ks.idxOf? k := by
  unfold Internal.NameTable.of
  split <;> simp [Internal.NameTable.find?, nameIndex_get]

theorem idxOf?_bind {ns : Names} {vs : Array Json} {k : String} :
    (obj ns vs).get? k = (ns.keys.idxOf? k).bind (vs[·]?) := rfl

theorem mem_keptMembers {old : Array (String × Json)} {place : Internal.NameTable} {vs : Array Json}
    {merge : Json → (pv : Json) → sizeOf pv < sizeOf vs → Json} {k : String} {w : Json} :
    (k, w) ∈ Internal.keptMembers old place vs merge ↔ ∃ v, (k, v) ∈ old ∧
      (((place.find? k).bind (vs[·]?) = none ∧ w = v) ∨
        ∃ i, ∃ hi : i < vs.size, place.find? k = some i ∧ vs[i].isNull = false ∧ w = merge v vs[i] (Array.sizeOf_getElem vs i hi)) := by
  unfold Internal.keptMembers
  rw [Array.mem_filterMap]
  constructor
  · rintro ⟨⟨k', v⟩, hm, he⟩
    dsimp only at he
    split at he
    · next i hp =>
      split at he
      · next hi =>
        split at he
        · cases he
        · next hn =>
          cases he
          exact ⟨v, hm, .inr ⟨i, hi, hp, by simpa using hn, rfl⟩⟩
      · next hi =>
        cases he
        exact ⟨_, hm, .inl ⟨by simp [hp, hi], rfl⟩⟩
    · next hp =>
      cases he
      exact ⟨_, hm, .inl ⟨by simp [hp], rfl⟩⟩
  · rintro ⟨v, hm, h⟩
    refine ⟨(k, v), hm, ?_⟩
    dsimp only
    rcases h with ⟨hb, rfl⟩ | ⟨i, hi, hp, hn, rfl⟩
    · split
      · next i hp =>
        rw [hp, Option.bind_some] at hb
        rw [dite_eq_right_iff.2 (fun hi => by simp [hi] at hb)]
      · rfl
    · rw [hp]
      simp only [hi, dite_true, hn, Bool.false_eq_true, ite_false]

theorem mem_addedMembers {ks : Array String} {vs : Array Json} {old : Internal.NameTable}
    {merge : (pv : Json) → sizeOf pv < sizeOf vs → Json} {k : String} {w : Json} :
    (k, w) ∈ Internal.addedMembers ks vs old merge ↔ ∃ v, ∃ hm : (k, v) ∈ ks.zip vs, v.isNull = false ∧
      (old.find? k).isSome = false ∧ w = merge v (Internal.sizeOf_of_mem_zip hm) := by
  unfold Internal.addedMembers
  rw [Array.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨k', v⟩, hm⟩, -, he⟩
    dsimp only at he
    split at he
    · cases he
    · next hc =>
      cases he
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact ⟨v, hm, hc.1, hc.2, rfl⟩
  · rintro ⟨v, hm, hn, ho, rfl⟩
    refine ⟨⟨(k, v), hm⟩, Array.mem_attach _ _, ?_⟩
    dsimp only
    simp [hn, ho]

/-- Filtering and changing values, but no names, gives a part of the names. -/
theorem names_filterMap_sublist {α : Type} (key : α → String) (f : α → Option (String × Json))
    (h : ∀ x y, f x = some y → y.1 = key x) : ∀ l : List α, List.Sublist (names (l.filterMap f)) (l.map key)
  | [] => by simp [names]
  | x :: l => by
    rw [List.filterMap_cons, List.map_cons]
    have ih := names_filterMap_sublist key f h l
    cases e : f x with
    | none => exact ih.cons _
    | some y => rw [names, List.map_cons, ← h x y e]; exact ih.cons_cons _

theorem names_keptMembers {old : Array (String × Json)} {place : Internal.NameTable} {vs : Array Json}
    {merge : Json → (pv : Json) → sizeOf pv < sizeOf vs → Json} :
    List.Sublist (names (Internal.keptMembers old place vs merge).toList) (names old.toList) := by
  unfold Internal.keptMembers
  rw [Array.toList_filterMap]
  refine names_filterMap_sublist (fun x : String × Json => x.1) _ (fun x y e => ?_) _
  obtain ⟨k, v⟩ := x
  dsimp only at e
  split at e
  · split at e
    · split at e
      · cases e
      · cases e; rfl
    · cases e; rfl
  · cases e; rfl

theorem names_addedMembers {ks : Array String} {vs : Array Json} {old : Internal.NameTable}
    {merge : (pv : Json) → sizeOf pv < sizeOf vs → Json} :
    List.Sublist (names (Internal.addedMembers ks vs old merge).toList) (names (ks.zip vs).toList) := by
  unfold Internal.addedMembers
  rw [Array.toList_filterMap, Array.toList_attach]
  refine (names_filterMap_sublist (fun x : {x // x ∈ ks.zip vs} => x.1.1) _ (fun x y e => ?_) _).trans ?_
  · obtain ⟨⟨k, v⟩, hm⟩ := x
    dsimp only at e
    split at e
    · cases e
    · cases e; rfl
  · simp only [names]
    rw [show (fun x : {x // x ∈ ks.zip vs} => x.val.fst) = Prod.fst ∘ Subtype.val from rfl, ← List.map_map,
      List.attachWith_map_subtype_val]
    exact List.Sublist.refl _

/-- The members of an object: its names with their values. -/
theorem get?_iff_mem {j : Json} {k : String} {v : Json} : j.get? k = some v ↔ (k, v) ∈ j.members :=
  get?_iff.trans Array.mem_toList_iff

theorem bind_getElem?_eq_some {o : Option Nat} {vs : Array Json} {pv : Json} :
    o.bind (vs[·]?) = some pv ↔ ∃ i, ∃ hi : i < vs.size, o = some i ∧ vs[i] = pv := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨i, ho, hv⟩
    obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.1 hv
    exact ⟨i, hi, ho, e⟩
  · rintro ⟨i, hi, ho, e⟩
    exact ⟨i, ho, Array.getElem?_eq_some_iff.2 ⟨hi, e⟩⟩

/-- What JSON Merge Patch gives, member by member, as a function of what the patch and the target have under a name. -/
def patched (target patch : Json) (k : String) : Option Json :=
  match patch.get? k with
  | none => target.get? k
  | some v => if v.isNull then none else some (((target.get? k).getD .null).mergePatch v)

/-- A patch with more than a few members: the members of the target that it keeps, followed by those that it adds. -/
theorem mergePatch_large (target : Json) (ns : Names) (vs : Array Json) (h : ¬ ns.keys.size ≤ 12) :
    (∃ ns' vs', target.mergePatch (obj ns vs) = obj ns' vs') ∧
      ∀ k, (target.mergePatch (obj ns vs)).get? k = patched target (obj ns vs) k := by
  let old := target.members
  let K := Internal.keptMembers old (.of ns.keys) vs (fun v pv _ => mergePatch v pv)
  let A := Internal.addedMembers ns.keys vs (.of (old.map (·.1))) (fun pv _ => mergePatch .null pv)
  have e : target.mergePatch (obj ns vs) = match Names.ofKeys? (K ++ A).unzip.1 with
      | some names => .obj names (K ++ A).unzip.2
      | none => .null := by
    rw [mergePatch.eq_def]
    simp only [h, ite_false]
    rfl
  have hold : ∀ k, ((Internal.NameTable.of (old.map (·.1))).find? k).isSome = true ↔ ∃ v, (k, v) ∈ old := by
    intro k
    rw [NameTable.find?_of, Array.isSome_idxOf?, Array.mem_map]
    constructor
    · rintro ⟨⟨k', v⟩, hm, rfl⟩; exact ⟨v, hm⟩
    · rintro ⟨v, hm⟩; exact ⟨(k, v), hm, rfl⟩
  have hnd : (names (K ++ A).toList).Nodup := by
    rw [Array.toList_append, names, List.map_append, List.nodup_append]
    refine ⟨(members_nodup target).sublist names_keptMembers, (members_nodup (obj ns vs)).sublist ?_, ?_⟩
    · have : (obj ns vs).members = ns.keys.zip vs := rfl
      rw [this]
      exact names_addedMembers
    · intro a ha b hb e
      subst e
      obtain ⟨⟨k1, w1⟩, hw1, e1⟩ := List.mem_map.1 ha
      obtain ⟨⟨k2, w2⟩, hw2, e2⟩ := List.mem_map.1 hb
      dsimp only at e1 e2
      subst e1
      subst e2
      obtain ⟨v, hv, -⟩ := mem_keptMembers.1 (Array.mem_toList_iff.1 hw1)
      obtain ⟨-, -, -, hn, -⟩ := mem_addedMembers.1 (Array.mem_toList_iff.1 hw2)
      exact absurd ((hold _).2 ⟨v, hv⟩) (by simp [hn])
  have hsome : ∃ n, Names.ofKeys? (K ++ A).unzip.1 = some n ∧ n.keys = (K ++ A).unzip.1 := by
    rcases Names.ofKeys?_eq (K ++ A).unzip.1 with ⟨n, en, hk, -⟩ | ⟨-, hn⟩
    · exact ⟨n, en, hk⟩
    · exact absurd (by rw [Array.fst_unzip, Array.toList_map]; exact hnd) hn
  obtain ⟨n, en, hk⟩ := hsome
  have hmem : ∀ k w, (target.mergePatch (obj ns vs)).get? k = some w ↔ (k, w) ∈ K ∨ (k, w) ∈ A := by
    intro k w
    rw [e, en, get?_iff_mem]
    have : (obj n (K ++ A).unzip.2).members = K ++ A := by
      show n.keys.zip _ = _
      rw [hk, Array.zip_unzip]
    rw [this, Array.mem_append]
  rw [e, en]
  refine ⟨⟨_, _, rfl⟩, fun k => ?_⟩
  rw [← en, ← e]
  apply Option.ext
  intro w
  rw [hmem, mem_keptMembers, mem_addedMembers, NameTable.find?_of, ← idxOf?_bind]
  unfold patched
  cases hp : (obj ns vs).get? k with
  | none =>
    dsimp only
    rw [get?_iff_mem]
    constructor
    · rintro (⟨v, hv, ⟨-, rfl⟩ | ⟨i, hi, hi', -, -⟩⟩ | ⟨v, hm, -⟩)
      · exact hv
      · exact absurd (bind_getElem?_eq_some.2 ⟨i, hi, hi', rfl⟩) (by rw [← idxOf?_bind, hp]; simp)
      · exact absurd ((get?_iff_mem (j := obj ns vs)).2 hm) (by rw [hp]; simp)
    · intro hw
      exact .inl ⟨w, hw, .inl ⟨rfl, rfl⟩⟩
  | some pv =>
    dsimp only
    have hpv := bind_getElem?_eq_some.1 (show (ns.keys.idxOf? k).bind (vs[·]?) = some pv from hp)
    obtain ⟨i, hi, hi', hvi⟩ := hpv
    have hadd : ∀ v, (k, v) ∈ ns.keys.zip vs → v = pv := fun v hm => by
      have := (get?_iff_mem (j := obj ns vs)).2 hm
      rw [hp] at this
      exact (Option.some_inj.1 this).symm
    by_cases hn : pv.isNull
    · simp only [hn, ite_true, reduceCtorEq, iff_false]
      rintro (⟨v, -, ⟨hb, -⟩ | ⟨j, hj, hj', hjn, -⟩⟩ | ⟨v, hm, hvn, -⟩)
      · simp at hb
      · rw [hi'] at hj'
        cases hj'
        rw [hvi, hn] at hjn
        cases hjn
      · rw [hadd v hm, hn] at hvn
        cases hvn
    · simp only [hn, ite_false, Bool.false_eq_true, Option.some.injEq]
      cases ht : target.get? k with
      | none =>
        have hno : ∀ v, (k, v) ∉ old := fun v hv => by
          have := get?_iff_mem.2 hv
          rw [ht] at this
          cases this
        constructor
        · rintro (⟨v, hv, -⟩ | ⟨v, hm, -, -, rfl⟩)
          · exact absurd hv (hno v)
          · rw [hadd v hm]; rfl
        · rintro rfl
          have hm : (k, pv) ∈ ns.keys.zip vs := (get?_iff_mem (j := obj ns vs)).1 hp
          refine .inr ⟨pv, hm, by simpa using hn, ?_, rfl⟩
          cases hs : ((Internal.NameTable.of (old.map (·.1))).find? k).isSome
          · rfl
          · obtain ⟨v, hv⟩ := (hold k).1 hs
            exact absurd hv (hno v)
      | some v0 =>
        have hv0 : (k, v0) ∈ old := get?_iff_mem.1 ht
        constructor
        · rintro (⟨v, hv, ⟨hb, -⟩ | ⟨j, hj, hj', -, rfl⟩⟩ | ⟨v, -, -, hs, -⟩)
          · simp at hb
          · rw [hi'] at hj'
            cases hj'
            have : target.get? k = some v := get?_iff_mem.2 hv
            rw [ht] at this
            cases this
            rw [hvi]; rfl
          · exact absurd ((hold k).2 ⟨v0, hv0⟩) (by simp [hs])
        · rintro rfl
          exact .inl ⟨v0, hv0, .inr ⟨i, hi, hi', by simpa [hvi] using hn, by rw [hvi]; rfl⟩⟩

/-- A patch with few members: applied one member after the other. -/
theorem mergePatch_small (target : Json) (ns : Names) (vs : Array Json) (h : ns.keys.size ≤ 12) :
    (∃ ns' vs', target.mergePatch (obj ns vs) = obj ns' vs') ∧
      ∀ k, (target.mergePatch (obj ns vs)).get? k = patched target (obj ns vs) k := by
  have e : target.mergePatch (obj ns vs) =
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
  have hstart : ∃ ns vs, patchStart target = obj ns vs := by
    unfold patchStart
    split <;> exact ⟨_, _, rfl⟩
  have hgs : ∀ k, (patchStart target).get? k = target.get? k := by
    intro k
    unfold patchStart
    split
    · rfl
    · simp [get?]
  obtain ⟨ho, hg⟩ := foldl_patchStep _ _ ((obj ns vs).get?) (members_nodup _) (fun _ _ => get?_iff) hstart
  rw [e]
  refine ⟨ho, fun k => ?_⟩
  rw [hg k, hgs]
  rfl

/-- **JSON Merge Patch, member by member** (RFC 7396, section 2): a patch that is an object gives an object. A name that the
patch does not have keeps its member of the target, if the target is an object; a member of the patch with the value `null`
removes the member; any other member of the patch is merged into the member of the target with this name, or into `null` if
there is none (which is the same as into nothing: a patch that is no object replaces either, and one that is an object gives
an object made from nothing). -/
theorem mergePatch_obj (target : Json) (ns : Names) (vs : Array Json) :
    (∃ ns' vs', target.mergePatch (obj ns vs) = obj ns' vs') ∧ ∀ k,
      (target.mergePatch (obj ns vs)).get? k = match (obj ns vs).get? k with
        | none => target.get? k
        | some v => if v.isNull then none else some (((target.get? k).getD .null).mergePatch v) := by
  by_cases h : ns.keys.size ≤ 12
  · exact mergePatch_small target ns vs h
  · exact mergePatch_large target ns vs h

end Json

end JsonLib
