/-
# The error of `writeCanonical`

`writeCanonical_error`: the path of the error leads, through `get?` and `at?`, to a number of the tree that is not the
shortest form of a float.
-/
module

public import JsonLibVerif.Canonical
-- Not needed to compile, but otherwise lemmas about `Json.at?` are generated twice (see `WriteText.lean`).
public import JsonLibVerif.Access

public section

namespace JsonLib

open Internal

/-- What stands at the end of a path: `get?` for a name, `at?` for an index. -/
@[expose] def Json.follow (j : Json) : List PathSegment → Option Json
  | [] => some j
  | .name k :: path => (j.get? k).bind (·.follow path)
  | .index i :: path => (j.at? i).bind (·.follow path)

namespace Internal

/-- The array or object whose elements are gone through. -/
abbrev around (isObject : Bool) (names : Names) (values : Array Json) : Json :=
  if isObject then .obj names values else .arr values

/-- The path of element `i` leads from the root `j` to it, and so further on. -/
@[expose] def LeadsIn (j : Json) (isObject : Bool) (names : Names) (values : Array Json) (rest : Rebuilt) : Prop :=
  ∀ (i : Nat) (h : i < values.size), (isObject = false ∨ i < names.keys.size) → ∀ path,
    j.follow (Rebuilt.path isObject names i rest path) = values[i].follow path

theorem follow_element {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} (h : i < vs.size)
    (hn : o = false ∨ i < ns.keys.size) (path : List PathSegment) :
    (around o ns vs).follow ((if o then .name (ns.keys.getD i "") else .index i) :: path) = vs[i].follow path := by
  cases o with
  | false => simp [around, Json.follow, Json.at?, h]
  | true =>
    have hi : i < ns.keys.size := by simpa using hn
    have hk : ns.keys.idxOf? (ns.keys.getD i "") = some i := by
      have hd := ns.distinct
      generalize ns.keys = ks at hi hd
      obtain ⟨l⟩ := ks
      have hi : i < l.length := by simpa using hi
      simp only [List.idxOf?_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem]
      refine ⟨hi, by simp, fun j hj => ?_⟩
      have := mt (List.Nodup.getElem_inj hd (hi := by simp; omega) (hj := hi)).1 (show j ≠ i by omega)
      simpa using this
    show ((ns.keys.idxOf? (ns.keys.getD i "")).bind (vs[·]?)).bind (·.follow path) = _
    rw [hk, Option.bind_some, Array.getElem?_eq_getElem h, Option.bind_some]

theorem LeadsIn.top {o : Bool} {ns : Names} {vs : Array Json} : LeadsIn (around o ns vs) o ns vs .nil :=
  fun _ h hn path => follow_element h hn path

theorem LeadsIn.inner {j : Json} {o o' : Bool} {ns ns' : Names} {vs vs' done : Array Json} {rest : Rebuilt} {i : Nat}
    (h : LeadsIn j o ns vs rest) (hi : i < vs.size) (hn : o = false ∨ i < ns.keys.size)
    (hc : vs[i] = around o' ns' vs') : LeadsIn j o' ns' vs' (.cons o ns vs (i + 1) done rest) := by
  intro k hk hk' path
  show j.follow (Rebuilt.path o ns (i + 1 - 1) rest _) = _
  rw [Nat.add_sub_cancel, h i hi hn, hc]
  exact follow_element hk hk' path

/-- What is open: the paths lead to the elements, and the same holds for what is around. -/
def AllLead (j : Json) (o : Bool) (ns : Names) (vs : Array Json) : Rebuilt → Prop
  | .nil => LeadsIn j o ns vs .nil
  | .cons o' ns' vs' i' done' rest' => LeadsIn j o ns vs (.cons o' ns' vs' i' done' rest') ∧ AllLead j o' ns' vs' rest'

theorem AllLead.leads {j : Json} {o : Bool} {ns : Names} {vs : Array Json} : ∀ {rest : Rebuilt}, AllLead j o ns vs rest →
    LeadsIn j o ns vs rest
  | .nil, h => h
  | .cons .., h => h.1

theorem canonicalFrom_error {j : Json} {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} {done : Array Json}
    {rest : Rebuilt} {e : DecodeError} (hl : AllLead j o ns vs rest) (he : canonicalFrom o ns vs i done rest = .error e) :
    ∃ path n, e = notCanonical path ∧ j.follow path = some (.num n) ∧ n.isShortest = false := by
  fun_induction canonicalFrom o ns vs i done rest with
  | case1 o ns vs i done rest h es hes ih => exact ih ⟨hl.leads.inner h.1 h.2 (o' := false) hes, hl⟩ he
  | case2 o ns vs i done rest h ns' vs' hes ih => exact ih ⟨hl.leads.inner h.1 h.2 (o' := true) hes, hl⟩ he
  | case3 o ns vs i done rest h n c x r hes hs ih => exact ih hl he
  | case4 o ns vs i done rest h n c x r hes hs =>
    cases he
    exact ⟨_, ⟨n, c, x, r⟩, rfl, by rw [hl.leads i h.1 h.2, hes]; rfl, by simpa using hs⟩
  | case5 o ns vs i done rest h _ _ _ ih => exact ih hl he
  | case6 => cases he
  | case7 o ns vs i done h v o' ns' vs' i' done' rest' ih => exact ih hl.2 he

end Internal

/-- **The path of an error** of `writeCanonical` leads to a number of the tree that is not the shortest form of a float. -/
theorem Json.writeCanonical_error {j : Json} {e : DecodeError} (h : j.writeCanonical = .error e) :
    e.kind = .notCanonical ∧ ∃ n, j.follow e.path.toList = some (.num n) ∧ n.isShortest = false := by
  have key : ∃ path n, e = notCanonical path ∧ j.follow path = some (.num n) ∧ n.isShortest = false := by
    unfold Json.writeCanonical at h
    split at h
    · cases h
    · next e' he =>
      cases h
      unfold Internal.Json.canonical? at he
      split at he
      · exact canonicalFrom_error (o := false) (rest := .nil) LeadsIn.top he
      · exact canonicalFrom_error (o := true) (rest := .nil) LeadsIn.top he
      · next n c x r =>
        split at he
        · cases he
        · next hs => cases he; exact ⟨[], ⟨n, c, x, r⟩, rfl, rfl, by simpa using hs⟩
      · cases he
  obtain ⟨path, n, rfl, h1, h2⟩ := key
  exact ⟨rfl, n, by simpa [notCanonical] using h1, h2⟩

end JsonLib
