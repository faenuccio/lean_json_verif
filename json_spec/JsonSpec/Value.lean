/-
# JSON values and their equivalence

A JSON value (RFC 8259 §3) is `null`, `false`, `true`, a number, a string, an array or an
object. Numbers are represented exactly, as decimals `coefficient · 10^exponent` in lowest terms
(`JsonSpec.Decimal`), so that equal numbers are equal values (§6 permits implementations to limit
range and precision, but the grammar itself does not); strings are sequences of scalar values;
arrays are lists of values; objects are lists of name/value pairs.
The grammar (`JsonSpec.Grammar`) only produces objects whose names are pairwise distinct
(`JsonText.namesDistinct`, in `JsonSpec.Properties`), and the order of the members of an object is
immaterial (§1: "An object is an unordered collection of zero or more name/value pairs"), which is
expressed by the equivalence `Value.Equiv`.
-/
module

public import JsonSpec.Basic
public import JsonSpec.Decimal

@[expose] public section

namespace JsonSpec

/-- A JSON value. Object members are listed with their names; the grammar produces lists with
pairwise distinct names, in the textual order of the members. -/
inductive Value where
  | null
  | bool (b : Bool)
  | number (d : Decimal)
  | string (s : List Char)
  | array (elems : List Value)
  | object (members : List (List Char × Value))
  deriving Inhabited

namespace Value

/-- The value assigned to the name `k` by a member list: that of the first member named `k`. -/
def lookup (ms : List (List Char × Value)) (k : List Char) : Option Value :=
  (ms.find? (fun p => p.1 = k)).map (·.2)

theorem mem_of_lookup_eq_some {ms : List (List Char × Value)} {k : List Char} {v : Value}
    (h : lookup ms k = some v) : (k, v) ∈ ms := by
  unfold lookup at h
  rcases hf : ms.find? (fun p => p.1 = k) with _ | p
  · simp [hf] at h
  · simp only [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [decide_eq_true_eq] at hk
    subst h; rw [← hk]; exact hmem

theorem sizeOf_lt_of_mem_elems {vs : List Value} {v : Value} (h : v ∈ vs) :
    sizeOf v < sizeOf (Value.array vs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.array.sizeOf_spec]
  omega

theorem sizeOf_lt_of_mem_members {ms : List (List Char × Value)} {p : List Char × Value}
    (h : p ∈ ms) : sizeOf p.2 < sizeOf (Value.object ms) := by
  have := List.sizeOf_lt_of_mem h
  rcases p with ⟨k, v⟩
  simp only [Value.object.sizeOf_spec, Prod.mk.sizeOf_spec] at *
  omega

/-- Induction on values, with hypotheses for every element of an array and every member of an
object. It is proved by strong induction on `sizeOf`, which avoids the recursor of the nested
inductive type. -/
theorem inductionOn {motive : Value → Prop} (v : Value)
    (null : motive .null)
    (bool : ∀ b, motive (.bool b))
    (number : ∀ d, motive (.number d))
    (string : ∀ s, motive (.string s))
    (array : ∀ vs, (∀ e ∈ vs, motive e) → motive (.array vs))
    (object : ∀ ms, (∀ p ∈ ms, motive p.2) → motive (.object ms)) : motive v := by
  suffices h : ∀ n, ∀ v : Value, sizeOf v ≤ n → motive v from h _ v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v hv
    cases v <;> simp at hv
  | succ n ih =>
    intro v hv
    cases v with
    | null => exact null
    | bool b => exact bool b
    | number d => exact number d
    | string s => exact string s
    | array vs =>
      apply array
      intro e he
      have := sizeOf_lt_of_mem_elems he
      exact ih e (by omega)
    | object ms =>
      apply object
      intro p hp
      have := sizeOf_lt_of_mem_members hp
      exact ih p.2 (by omega)

/-- Equivalence of values: numbers are equivalent when they are equal (which is equality of the
rational numbers they denote, `Decimal.toRat_inj`), arrays are compared element by element, and
objects as finite maps from names to values. It is meant for values in which the names within
every object are distinct (`Value.NamesDistinct`, in `JsonSpec.Properties`), as they are in every
value that a JSON text denotes; for these the order of the members is immaterial
(`Value.equiv_of_perm`). The type `Value` also contains objects with repeated names. Of such an
object `Equiv` sees only the first member with each name, the one that `lookup` finds, and ignores
the others: `{"a": 1, "a": 2}`, as an element of `Value`, is equivalent to `{"a": 1}`. -/
inductive Equiv : Value → Value → Prop
  | null : Equiv .null .null
  | bool (b : Bool) : Equiv (.bool b) (.bool b)
  | number (d : Decimal) : Equiv (.number d) (.number d)
  | string (s : List Char) : Equiv (.string s) (.string s)
  | array {vs vs' : List Value} (hlen : vs.length = vs'.length)
      (h : ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Equiv vs[i] vs'[i]) :
      Equiv (.array vs) (.array vs')
  | object {ms ms' : List (List Char × Value)}
      (hdom : ∀ k, (lookup ms k).isSome ↔ (lookup ms' k).isSome)
      (h : ∀ k v v', lookup ms k = some v → lookup ms' k = some v' → Equiv v v') :
      Equiv (.object ms) (.object ms')

theorem Equiv.refl (v : Value) : Equiv v v := by
  induction v using inductionOn with
  | null => exact .null
  | bool b => exact .bool b
  | number d => exact .number d
  | string s => exact .string s
  | array vs ih =>
    exact .array rfl (fun i hi _ => ih vs[i] (List.getElem_mem hi))
  | object ms ih =>
    refine .object (fun _ => Iff.rfl) (fun k v v' h₁ h₂ => ?_)
    rw [h₁] at h₂
    cases h₂
    exact ih (k, v) (mem_of_lookup_eq_some h₁)

theorem Equiv.symm {v v' : Value} (h : Equiv v v') : Equiv v' v := by
  induction h with
  | null => exact .null
  | bool b => exact .bool b
  | number d => exact .number d
  | string s => exact .string s
  | array hlen _ ih => exact .array hlen.symm (fun i hi hi' => ih i hi' hi)
  | object hdom _ ih =>
    exact .object (fun k => (hdom k).symm) (fun k v v' h₁ h₂ => ih k v' v h₂ h₁)

theorem Equiv.trans {v₁ v₂ v₃ : Value} (h₁ : Equiv v₁ v₂) (h₂ : Equiv v₂ v₃) : Equiv v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | null => exact h₂
  | bool b => exact h₂
  | number d => exact h₂
  | string s => exact h₂
  | array hlen _ ih =>
    cases h₂ with
    | array hlen' h' =>
      exact .array (hlen.trans hlen') (fun i hi hi' => ih i hi (hlen ▸ hi) (h' i (hlen ▸ hi) hi'))
  | object hdom _ ih =>
    cases h₂ with
    | object hdom' h' =>
      refine .object (fun k => (hdom k).trans (hdom' k)) (fun k v v'' hv hv'' => ?_)
      have hsome : (lookup _ k).isSome := (hdom k).mp (by simp [hv])
      rcases Option.isSome_iff_exists.mp hsome with ⟨v', hv'⟩
      exact ih k v v' hv hv' (h' k v' v'' hv' hv'')

end Value

end JsonSpec
