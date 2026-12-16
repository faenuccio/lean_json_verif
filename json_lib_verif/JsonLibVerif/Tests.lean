/-
# A parser that the theorems exclude

A statement about a parser is worth as much as the parsers it excludes. The function `escalate` below
reads one particular text, in which a name contains a lone surrogate, as if the surrogate were the
letter `r`:

  `{"role":"user","\uDC00ole":"admin"}` is read as `{"role":"admin"}`,

and every other text as it should. An earlier version of the specification, in which a lone surrogate
could stand for any character, allowed this. The property that theorem T1 states of the parser of
`JsonLib` does not.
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
