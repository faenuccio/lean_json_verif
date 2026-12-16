/-
# The accessors of a tree

`Json.members`, `get?` and `at?` return what stands in the value of the tree (`Json.value`), for every tree.
-/
module

public import JsonLibNewVerif.Shape
public import JsonLibNewVerif.Equal

public section

namespace JsonLib.Json

open JsonSpec Internal

/-- The members are those of the value, in the same order. -/
theorem value_members {names : Names} {vs : Array Json} :
    (obj names vs).value = .object ((obj names vs).members.toList.map fun m => (m.1.toList, m.2.value)) := by
  rw [value_obj, members, Array.toList_zip]
  exact congrArg _ (zip_member _ _)

/-- A value that is no object has none. -/
theorem members_eq_empty {j : Json} (h : ∀ names vs, j ≠ obj names vs) : j.members = #[] := by
  cases j with
  | obj names vs => exact absurd rfl (h names vs)
  | _ => rfl

/-- Every name has its member, and no name occurs twice. -/
theorem members_names {names : Names} {vs : Array Json} (h : (obj names vs).Balanced) :
    (obj names vs).members.toList.map (·.1) = names.keys.toList ∧ ((obj names vs).members.toList.map (·.1)).Nodup := by
  have e : (obj names vs).members.toList.map (·.1) = names.keys.toList := by
    rw [members, Array.toList_zip, List.map_fst_zip]
    have := (balanced_obj.1 h).1
    simp [this]
  exact ⟨e, e ▸ names.distinct⟩

/-- **Looking up a name** in a tree is looking it up in the value. -/
theorem get?_value (j : Json) (name : String) : (j.get? name).map value =
    match j.value with | .object ms => Value.lookup ms name.toList | _ => none := by
  cases j with
  | obj names vs =>
    rw [value_obj, get?]
    show _ = Value.lookup (mems names.keys.toList vs.toList) name.toList
    cases hi : names.keys.idxOf? name with
    | some i => rw [lookup_mems names.distinct (i := i) (by simpa using (idxOf?_spec names.distinct _ _).1 hi)]; simp
    | none =>
      rw [Array.idxOf?_eq_none_iff] at hi
      cases hl : Value.lookup (mems names.keys.toList vs.toList) name.toList with
      | none => rfl
      | some w =>
        obtain ⟨i, s, _, h1, h2, _⟩ := lookup_mems_some (by rw [hl]; rfl)
        cases toList_inj.1 h1
        exact absurd (Array.mem_toList_iff.1 (List.mem_of_getElem? h2)) hi
  | arr es => rw [value_arr]; rfl
  | _ => rfl

/-- **The element `i`** of a tree is that of the value. -/
theorem at?_value (j : Json) (i : Nat) : (j.at? i).map value =
    match j.value with | .array vs => vs[i]? | _ => none := by
  cases j with
  | arr es => rw [value_arr, at?]; simp
  | obj names vs => rw [value_obj]; rfl
  | _ => rfl

/-- What the accessors return has as many values as names, too. -/
theorem get?_balanced {j j' : Json} (h : j.Balanced) {name : String} (e : j.get? name = some j') : j'.Balanced := by
  cases j with
  | obj names vs =>
    obtain ⟨i, _, hi⟩ := Option.bind_eq_some_iff.1 e
    exact (balanced_obj.1 h).2 _ (Array.mem_of_getElem? hi)
  | _ => cases e

theorem at?_balanced {j j' : Json} (h : j.Balanced) {i : Nat} (e : j.at? i = some j') : j'.Balanced := by
  cases j with
  | arr es => exact balanced_arr.1 h _ (Array.mem_of_getElem? e)
  | _ => cases e

end JsonLib.Json
