/-
# Weakening of the limits

Every derivation within the limits `L` is a derivation of the same content within any weaker limits, in
particular within no limits at all (`JsonTextWithin.of_limits`). All are instances of `ValueText.weaken`.
`NumberLimits.Weaker` compares limits with one another.
-/
module

public import JsonSpec.Checker.Instances
public import JsonSpec.Relations.Grammar

@[expose] public section

namespace JsonSpec

namespace NumberLimits

/-- `Weaker L L'` holds when every number respecting `L` respects `L'`. -/
def Weaker (L L' : NumberLimits) : Prop :=
  (∀ n, Limits.within L.maxExp n → Limits.within L'.maxExp n) ∧
    (∀ n, Limits.within L.maxFrac n → Limits.within L'.maxFrac n)

theorem Weaker.refl (L : NumberLimits) : Weaker L L := ⟨fun _ h => h, fun _ h => h⟩

theorem weaker_none (L : NumberLimits) : Weaker L none :=
  ⟨fun n _ => Limits.within_none n, fun n _ => Limits.within_none n⟩

end NumberLimits

/-- A number text within the limits `L` is one, with the same value, within any weaker limits. -/
theorem NumberText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') {cs : List Char}
    {d : Decimal} (h : NumberText L cs d) : NumberText L' cs d := by
  cases h with
  | mk neg int fracPart frac expPart exp d hint hfrac hexp hfracLimit hexpLimit hvalue =>
    exact .mk neg int fracPart frac expPart exp d hint hfrac hexp (hL.2 _ hfracLimit)
      (fun hpos => hL.1 _ (hexpLimit hpos)) hvalue

mutual

theorem ValueText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {c : Content}, ValueText L cs c → ValueText L' cs c
  | _, _, .false_ => .false_
  | _, _, .null_ => .null_
  | _, _, .true_ => .true_
  | _, _, .object h => .object (ObjectText.weaken hL h)
  | _, _, .array h => .array (ArrayText.weaken hL h)
  | _, _, .number h => .number (h.weaken hL)
  | _, _, .string h => .string h

theorem ObjectText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, ObjectText L cs ms → ObjectText L' cs ms
  | _, _, .empty hb he => .empty hb he
  | _, _, .members hb h he => .members hb (MembersText.weaken hL h) he

theorem MembersText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, MembersText L cs ms → MembersText L' cs ms
  | _, _, .single h => .single (MemberText.weaken hL h)
  | _, _, .cons h hs ih => .cons (MemberText.weaken hL h) hs (MembersText.weaken hL ih)

theorem MemberText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {m : List UInt16 × Content}, MemberText L cs m → MemberText L' cs m
  | _, _, .mk hk hs h => .mk hk hs (ValueText.weaken hL h)

theorem ArrayText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {es : List Content}, ArrayText L cs es → ArrayText L' cs es
  | _, _, .empty hb he => .empty hb he
  | _, _, .elements hb h he => .elements hb (ElementsText.weaken hL h) he

theorem ElementsText.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') : ∀ {cs : List Char}
    {es : List Content}, ElementsText L cs es → ElementsText L' cs es
  | _, _, .single h => .single (ValueText.weaken hL h)
  | _, _, .cons h hs ih => .cons (ValueText.weaken hL h) hs (ElementsText.weaken hL ih)

end

theorem JsonTextWithin.weaken {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') {cs : List Char} {c : Content}
    (h : JsonTextWithin L cs c) : JsonTextWithin L' cs c := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb⟩ := h
  exact ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb.weaken hL⟩

/-- A JSON text within the limits `L` is one without limits, and says the same. -/
theorem JsonTextWithin.of_limits {L : NumberLimits} {cs : List Char} {c : Content} (h : JsonTextWithin L cs c) :
    JsonTextWithin NumberLimits.none cs c :=
  h.weaken (NumberLimits.weaker_none L)

theorem IsJsonTextWithin.of_limits {L : NumberLimits} {cs : List Char} (h : IsJsonTextWithin L cs) :
    IsJsonTextWithin NumberLimits.none cs :=
  h.imp fun _ => JsonTextWithin.of_limits

theorem HasValueWithin.weaken {p : Policy} {L L' : NumberLimits} (hL : NumberLimits.Weaker L L') {cs : List Char}
    {v : Value} (h : HasValueWithin p L cs v) : HasValueWithin p L' cs v :=
  h.imp fun _ => .imp_left (JsonTextWithin.weaken hL)

theorem HasValueWithin.of_limits {p : Policy} {L : NumberLimits} {cs : List Char} {v : Value}
    (h : HasValueWithin p L cs v) : HasValueWithin p NumberLimits.none cs v :=
  h.weaken (NumberLimits.weaker_none L)

/-- A text that has a value under some policy is a JSON text. -/
theorem HasValueWithin.isJsonText {p : Policy} {L : NumberLimits} {cs : List Char} {v : Value}
    (h : HasValueWithin p L cs v) : IsJsonTextWithin L cs :=
  h.imp fun _ => And.left

end JsonSpec
