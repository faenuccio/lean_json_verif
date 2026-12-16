/-
# Induction on contents and values, and the equivalence of values

Principles of induction for the types `Content` and `Value`, with hypotheses for every element of an array
and every member of an object, and the proof that `Value.Equiv` is an equivalence relation.
-/
module

public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Value

@[expose] public section

namespace JsonSpec

namespace Content

/-- Induction on contents, with hypotheses for every element of an array and every member of an
object. -/
theorem inductionOn {motive : Content → Prop} (c : Content)
    (null : motive .null)
    (bool : ∀ b, motive (.bool b))
    (number : ∀ d, motive (.number d))
    (string : ∀ us, motive (.string us))
    (array : ∀ cs, (∀ e ∈ cs, motive e) → motive (.array cs))
    (object : ∀ ms, (∀ p ∈ ms, motive p.2) → motive (.object ms)) : motive c :=
  Content.rec (motive_1 := motive) (motive_2 := fun cs => ∀ e ∈ cs, motive e)
    (motive_3 := fun ms => ∀ p ∈ ms, motive p.2) (motive_4 := fun p => motive p.2)
    null bool number string array object
    (fun _ h => nomatch h) (fun _ _ h ih => List.forall_mem_cons.mpr ⟨h, ih⟩)
    (fun _ h => nomatch h) (fun _ _ h ih => List.forall_mem_cons.mpr ⟨h, ih⟩)
    (fun _ _ h => h) c

end Content

namespace Value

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
