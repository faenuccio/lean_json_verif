/-
# Accessors of a tree, JSON Merge Patch, and `toJsonString` with options

* `kind_*`, `bool?_eq_some`, `str?_eq_some`, `elems?_eq_some`: the accessors of a tree return their part exactly for a value
  of their kind; `int?_eq_some`, `nat?_eq_some`: an integer exactly for a number that is this integer, with the limit
  `maxZeros` on the zeros at its end.
* `mergePatch_obj`: what JSON Merge Patch (RFC 7396, section 2) gives, member by member; a patch that is no object replaces
  the target (`mergePatch_not_obj`).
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
def patchStep (t : Json) (k : String) (v : Json) : Json :=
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
def patchStart (target : Json) : Json :=
  match target with
  | .obj .. => target
  | _ => .obj ⟨#[], by simp⟩ #[]

/-- A patch that is no object replaces the target. -/
theorem mergePatch_not_obj {target patch : Json} (h : ∀ ns vs, patch ≠ obj ns vs) : target.mergePatch patch = patch := by
  rw [mergePatch]
  exact fun ns vs e => h ns vs e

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
  have e : target.mergePatch (obj ns vs) =
      ((obj ns vs).members.toList).foldl (fun t p => patchStep t p.1 p.2) (patchStart target) := by
    rw [mergePatch.eq_def]
    simp only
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

end Json

end JsonLib
