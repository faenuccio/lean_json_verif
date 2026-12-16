/-
# A parser that the theorems exclude

A statement about a parser is worth as much as the parsers it excludes. The function `escalate` below
reads one particular text, in which a name contains a lone surrogate, as if the surrogate were the
letter `r`:

  `{"role":"user","\uDC00ole":"admin"}` is read as `{"role":"admin"}`,

and every other text as it should. An earlier version of the specification, in which a lone surrogate
could stand for any character, allowed this. The property that theorem T1 states of the parser of
`JsonLib` does not.

Conversely, two parsers that have the properties of T1 and T2 for the same policy and limits accept the same
texts and return equivalent values (`agree`).
-/
module

public import JsonLibVerif.Theorems

@[expose] public section

namespace Verif.Tests

open JsonSpec

/-- The property of theorem T1, for any function that reads texts as values, any policy and any
limits. -/
def Sound (p : Policy) (L : Limits) (read : String → Except String Value) : Prop :=
  ∀ s v, read s = .ok v → ∃ v', HasValue p L s.toList v' ∧ Value.Equiv v v'

/-- The parser of `JsonLib` has the property: this is theorem T1. -/
example : Sound implPolicy implLimits fun s => (parse s).map JsonLib.Json.toValue := by
  intro s v h
  cases hp : parse s with
  | error e => simp only [hp, Except.map] at h; cases h
  | ok j =>
    simp only [hp, Except.map] at h
    cases h
    exact (parse_sound s j hp).1

/-- The reference checker has the property for every policy and all limits. -/
example (p : Policy) (L : Limits) :
    Sound p L fun s => (evaluate p L s.toList).elim (.error "refused") .ok := by
  intro s v h
  cases hv : evaluate p L s.toList with
  | none => simp only [hv, Option.elim] at h; cases h
  | some w =>
    simp only [hv, Option.elim] at h
    cases h
    exact ⟨v, evaluate_sound hv, .refl v⟩

/-- The property of theorem T2, for any policy: every text that has a value under it is accepted. For
`implPolicy`, which rejects nothing, these are all the JSON texts within the limits. -/
def Complete (p : Policy) (L : Limits) (read : String → Except String Value) : Prop :=
  ∀ s, (∃ v, HasValue p L s.toList v) → ∃ v, read s = .ok v

/-- Two parsers that are sound and complete for the same policy and limits agree: what one returns for a
text the other does too, up to the order of members. -/
theorem agree {p : Policy} {L : Limits} {read read' : String → Except String Value}
    (hs : Sound p L read) (hs' : Sound p L read') (hc' : Complete p L read') {s : String} {v : Value}
    (h : read s = .ok v) : ∃ v', read' s = .ok v' ∧ Value.Equiv v v' := by
  obtain ⟨w, hw, he⟩ := hs s v h
  obtain ⟨v', h'⟩ := hc' s ⟨w, hw⟩
  obtain ⟨w', hw', he'⟩ := hs' s v' h'
  obtain rfl := hw.unique hw'
  exact ⟨v', h', he.trans he'.symm⟩

/-- The text that `escalate` misreads. -/
def text : String := r#"{"role":"user","\uDC00ole":"admin"}"#

/-- A parser that reads `text` as `{"role":"admin"}`, and every other text rightly. -/
def escalate (p : Policy) (L : Limits) (s : String) : Except String Value :=
  if s = text then .ok (.object [("role".toList, .string "admin".toList)])
  else match evaluate p L s.toList with
    | some v => .ok v
    | none => .error "not a JSON text, or refused"

/-- `escalate` does not have the property of theorem T1, whatever the policy and the limits. -/
theorem not_sound_escalate (p : Policy) (L : Limits) : ¬ Sound p L (escalate p L) := by
  intro h
  obtain ⟨v, hv, he⟩ := h text _ (ite_eq_left rfl)
  have hv := evaluate_iff.mpr hv.of_limits
  have user (ms : List (List Char × Value))
      (hms : Value.lookup ms "role".toList = some (.string "user".toList)) :
      ¬ Value.Equiv (.object [("role".toList, .string "admin".toList)]) (.object ms) := by
    intro he
    cases he with
    | object _ h => exact nomatch h "role".toList _ _ rfl hms
  obtain ⟨s, n⟩ := p
  cases s with
  | reject => cases n <;> cases hv
  | replace => cases n <;> cases hv <;> exact user _ rfl he

end Verif.Tests
