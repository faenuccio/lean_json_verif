/-
# What the theorems exclude

**Another declaration.** How much of the declaration of the library could be different? If the parser conforms with
any declaration for strings, then the treatment is the declared one (`treatment_forced`), and the limits do not
admit `1e4301` or `0e4301` (`limits_forced`). The limits are not determined by conformance alone, since a parser may
always declare narrower ones (`JsonSpec.Parser.Conforms.narrow`). If it also enforces them, they are: they then
admit the same JSON texts as the declared ones (`forced`).

**Another parser.** The rest of this file is about the property that theorem T1 states.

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

/-! ## Which other declarations are possible -/

section Declaration

variable {P : ParserDeclaration String}

theorem says (he : P.encoding = .string) {s : String} {c : Content}
    (h : check NumberLimits.none s.toList = some c) : P.Says s s.toList c :=
  ⟨.inl (by rw [he]; exact encode_toList s), check_iff.mp h⟩

/-- A text without exponent and fraction is accepted, and what is returned has to be right for both declarations. -/
theorem both (he : P.encoding = .string) (h : Parser.Conforms P view fun s => outcome (parse s)) {s : String}
    {c : Content} (hs : check ⟨some 0, some 0⟩ s.toList = some c) :
    ∃ v, P.Right c v ∧ (implDeclaration Encoding.string).Right c v := by
  have hc := check_within_iff.mp hs
  have hi : check NumberLimits.none s.toList = some c := check_iff.mpr hc.jsonText
  obtain ⟨j, hj⟩ := parse_ok_of_isJsonText s.toList ⟨c, jsonTextWithin_implNumberLimits_iff.mp <| hc.weaken
    ⟨fun n hn => Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega),
      fun n hn => Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)⟩⟩
  rw [String.ofList_toList] at hj
  have hj := outcome_eq_accepted.mpr hj
  exact ⟨view j, h.returns (says he hi) hj, parse_conforms.returns (says rfl hi) hj⟩

/-- **The treatment is forced**: no other describes what the parser does, whatever else is declared. -/
theorem treatment_forced (he : P.encoding = .string)
    (h : Parser.Conforms P view fun s => outcome (parse s)) : P.treatment = ⟨some .replace, some .keepLast⟩ := by
  obtain ⟨v, ⟨c₁, w, ht₁, hv, hm₁⟩, c₂, w₂, ht₂, hv₂, hm₂⟩ := both he h (s := "\"\\uD800\"") rfl
  cases hv.symm.trans hv₂
  obtain ⟨v', ⟨c₁', w', ht₁', hv', hm₁'⟩, c₂', w₂', ht₂', hv₂', hm₂'⟩ :=
    both he h (s := "{\"a\":\"x\",\"a\":\"y\"}") rfl
  cases hv'.symm.trans hv₂'
  have e := (hm₁.trans hm₂.symm)
  have e' := (hm₁'.trans hm₂'.symm)
  clear hm₁ hm₂ hm₁' hm₂' hv hv₂ hv' hv₂' h
  cases ht₂; cases ht₂'
  revert ht₁ ht₁'
  obtain ⟨l, n⟩ := P.treatment
  have lone : l = some .replace ∨ ((Content.string [0xD800]).treat? ⟨l, n⟩ = some c₁ → False) := by
    rcases l with _ | _ | _
    · refine .inr fun h => ?_
      cases h; cases e
    · exact .inr nofun
    · exact .inl rfl
  intro ht₁ ht₁'
  obtain rfl := lone.resolve_right fun f => f ht₁
  rcases n with _ | _ | _ | _
  · cases ht₁'
    cases e' with
    | object hlen _ => exact absurd (hlen [97]) (by decide)
  · cases ht₁'
  · cases ht₁'
    cases e' with
    | object _ h =>
      have := h [97] 0 (by decide) (by decide)
      cases this
  · rfl

/-- **The limits are needed**: none under which the parser conforms admits `1e4301`, or `0e4301`, which denotes 0. So
a limit that admits `0` but not `0e4301` has to see how a number is written. -/
theorem limits_forced (he : P.encoding = .string) (h : Parser.Conforms P view fun s => outcome (parse s))
    {s : String} (hs : s = "1e4301" ∨ s = "0e4301") {c : Content}
    (hc : check NumberLimits.none s.toList = some c) : ¬ P.limits.Admits s.toList c := by
  intro hL
  have ht : ∃ c', c.treat? P.treatment = some c' := by
    rcases hs with rfl | rfl <;> cases hc <;> exact ⟨_, rfl⟩
  obtain ⟨c', ht⟩ := ht
  obtain ⟨j, hj⟩ := h.accepts (says he hc) hL ht
  obtain ⟨⟨c'', -, hc'', hL'', -⟩, -⟩ := parse_sound s j (outcome_eq_accepted.mp hj)
  have hc'' := jsonTextWithin_implNumberLimits_iff.mpr ⟨hc'', hL''⟩
  have := check_within_iff.mpr (hc''.weaken (L' := ⟨some 4300, none⟩)
    (show NumberLimits.Weaker implNumberLimits _ from ⟨fun _ h => h, fun _ _ => Limits.within_none _⟩))
  rcases hs with rfl | rfl <;>
    exact nomatch this.symm.trans (show _ = none from by decide)

/-- **Conformance and enforcement together determine the limits**: they admit the same JSON texts as those of
`implDeclaration`. -/
theorem forced (he : P.encoding = .string) (h : Parser.Conforms P view fun s => outcome (parse s))
    (h' : Parser.Enforces P fun s => outcome (parse s)) {s : String} {c : Content}
    (hc : JsonText s.toList c) :
    P.limits.Admits s.toList c ↔ (implDeclaration Encoding.string).limits.Admits s.toList c := by
  have hi : P.Says s s.toList c := says he (check_iff.mpr hc)
  have hi' : (implDeclaration Encoding.string).Says s s.toList c := implDeclaration_says.mpr ⟨rfl, hc⟩
  have ht : ∃ c', c.treat? (implDeclaration Encoding.string).treatment = some c' := by
    have := c.treat?_ofPolicy implPolicy
    obtain ⟨v, hv⟩ := Content.exists_value? (p := implPolicy) nofun nofun c
    exact ⟨_, by rw [hv] at this; exact this⟩
  obtain ⟨c', ht⟩ := ht
  constructor
  · intro hL
    obtain ⟨d, hd⟩ := h.accepts hi hL (by rw [treatment_forced he h]; exact ht)
    exact parse_enforces (.inl hi') hd
  · intro hL
    obtain ⟨d, hd⟩ := parse_conforms.accepts hi' hL ht
    exact h' (.inl hi) hd

end Declaration

/-! ## The property of T1 -/

/-- The property of theorem T1, for any function that reads texts as values, any policy and any
limits. -/
def Sound (p : Policy) (L : Limits) (read : String → Except String Value) : Prop :=
  ∀ s v, read s = .ok v →
    ∃ c v', JsonText s.toList c ∧ L.Admits s.toList c ∧ c.value? p = some v' ∧ Value.Equiv v v'

/-- The parser of `JsonLib` has the property: this is theorem T1. -/
example : Sound implPolicy implLimits fun s => (parse s).map JsonLib.Json.toValue := by
  intro s v h
  cases hp : parse s with
  | error e => simp only [hp, Except.map] at h; cases h
  | ok j =>
    simp only [hp, Except.map] at h
    cases h
    exact (parse_sound s j hp).1

/-- The reference checker has the property for every policy and all limits that it can be given. -/
example (p : Policy) (L : NumberLimits) :
    Sound p L.toLimits fun s => (evaluate p L s.toList).elim (.error "refused") .ok := by
  intro s v h
  cases hv : evaluate p L s.toList with
  | none => simp only [hv, Option.elim] at h; cases h
  | some w =>
    simp only [hv, Option.elim] at h
    cases h
    obtain ⟨c, hc, hL, hv⟩ := hasValueWithin_iff.mp (evaluate_within_iff.mp hv)
    exact ⟨c, v, hc, hL, hv, .refl v⟩

/-- The property of theorem T2, for any policy: every text that has a value under it is accepted. For
`implPolicy`, which rejects nothing, these are all the JSON texts within the limits. -/
def Complete (p : Policy) (L : Limits) (read : String → Except String Value) : Prop :=
  ∀ s, (∃ c v, JsonText s.toList c ∧ L.Admits s.toList c ∧ c.value? p = some v) → ∃ v, read s = .ok v

/-- Two parsers that are sound and complete for the same policy and limits agree: what one returns for a
text the other does too, up to the order of members. -/
theorem agree {p : Policy} {L : Limits} {read read' : String → Except String Value}
    (hs : Sound p L read) (hs' : Sound p L read') (hc' : Complete p L read') {s : String} {v : Value}
    (h : read s = .ok v) : ∃ v', read' s = .ok v' ∧ Value.Equiv v v' := by
  obtain ⟨c, w, hc, hL, hw, he⟩ := hs s v h
  obtain ⟨v', h'⟩ := hc' s ⟨c, w, hc, hL, hw⟩
  obtain ⟨c', w', hc', -, hw', he'⟩ := hs' s v' h'
  cases hc.unique hc'
  cases hw.symm.trans hw'
  exact ⟨v', h', he.trans he'.symm⟩

/-- The text that `escalate` misreads. -/
def text : String := r#"{"role":"user","\uDC00ole":"admin"}"#

/-- A parser that reads `text` as `{"role":"admin"}`, and every other text rightly. -/
def escalate (p : Policy) (L : NumberLimits) (s : String) : Except String Value :=
  if s = text then .ok (.object [("role".toList, .string "admin".toList)])
  else match evaluate p L s.toList with
    | some v => .ok v
    | none => .error "not a JSON text, or refused"

/-- `escalate` does not have the property of theorem T1, whatever the policy and the limits, those of the statement
included. -/
theorem not_sound_escalate (p : Policy) (L : NumberLimits) (L' : Limits) : ¬ Sound p L' (escalate p L) := by
  intro h
  obtain ⟨c, v, hc, -, hv, he⟩ := h text _ (ite_eq_left rfl)
  have hv := evaluate_iff.mpr ⟨c, hc, hv⟩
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
