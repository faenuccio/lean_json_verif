/-
# Weakening of the mode and of the limits

Every strict derivation is a liberal derivation (`JsonText.liberal_of_strict`), and every derivation
within the limits `L` is a derivation within any weaker limits, in particular within no limits at
all (`JsonText.of_limits`).
Both are instances of `ValueText.weaken`.
-/
module

public import JsonSpec.Grammar

@[expose] public section

namespace JsonSpec

mutual

theorem ValueText.weaken {m m' : Mode} {L L' : Limits} (hm : Mode.Le m m')
    (hL : Limits.Weaker L L') : ∀ {cs : List Char} {v : Value},
    ValueText m L cs v → ValueText m' L' cs v
  | _, _, .false_ => .false_
  | _, _, .null_ => .null_
  | _, _, .true_ => .true_
  | _, _, .number h => .number (h.weaken hL)
  | _, _, .string h => .string (h.weaken hm)
  | _, _, .arrayEmpty h₁ h₂ h₃ h₄ => .arrayEmpty h₁ h₂ h₃ h₄
  | _, _, .array h₁ h₂ h₃ h₄ h => .array h₁ h₂ h₃ h₄ (ElementsText.weaken hm hL h)
  | _, _, .objectEmpty h₁ h₂ h₃ h₄ => .objectEmpty h₁ h₂ h₃ h₄
  | _, _, .object h₁ h₂ h₃ h₄ h hsel =>
    .object h₁ h₂ h₃ h₄ (MembersText.weaken hm hL h) (hsel.weaken hm)

theorem ElementsText.weaken {m m' : Mode} {L L' : Limits} (hm : Mode.Le m m')
    (hL : Limits.Weaker L L') : ∀ {cs : List Char} {vs : List Value},
    ElementsText m L cs vs → ElementsText m' L' cs vs
  | _, _, .single h => .single (ValueText.weaken hm hL h)
  | _, _, .cons h h₁ h₂ ih => .cons (ValueText.weaken hm hL h) h₁ h₂ (ElementsText.weaken hm hL ih)

theorem MembersText.weaken {m m' : Mode} {L L' : Limits} (hm : Mode.Le m m')
    (hL : Limits.Weaker L L') : ∀ {cs : List Char} {ms : List (List Char × Value)},
    MembersText m L cs ms → MembersText m' L' cs ms
  | _, _, .single hk h₁ h₂ h => .single (hk.weaken hm) h₁ h₂ (ValueText.weaken hm hL h)
  | _, _, .cons hk h₁ h₂ h h₃ h₄ ih =>
    .cons (hk.weaken hm) h₁ h₂ (ValueText.weaken hm hL h) h₃ h₄ (MembersText.weaken hm hL ih)

end

theorem JsonText.weaken {m m' : Mode} {L L' : Limits} (hm : Mode.Le m m')
    (hL : Limits.Weaker L L') {cs : List Char} {v : Value} (h : JsonText m L cs v) :
    JsonText m' L' cs v := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb⟩ := h
  exact ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb.weaken hm hL⟩

/-- Every strict derivation is a liberal derivation. -/
theorem JsonText.liberal_of_strict {L : Limits} {cs : List Char} {v : Value}
    (h : JsonText .strict L cs v) : JsonText .liberal L cs v :=
  h.weaken (by simp [Mode.Le]) (Limits.Weaker.refl L)

/-- A JSON text within the limits `L` is a JSON text of RFC 8259 (without limits). -/
theorem JsonText.of_limits {m : Mode} {L : Limits} {cs : List Char} {v : Value}
    (h : JsonText m L cs v) : JsonText m Limits.none cs v :=
  h.weaken (Mode.Le.refl m) (Limits.weaker_none L)

theorem IsJsonText.of_limits {L : Limits} {cs : List Char} (h : IsJsonText L cs) :
    IsJsonText Limits.none cs :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.of_limits⟩

end JsonSpec
