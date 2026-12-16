/-
# Weakening of the limits

Every derivation within the limits `L` is a derivation of the same content within any weaker limits, in
particular within no limits at all (`JsonText.of_limits`). All are instances of `ValueText.weaken`.
-/
module

public import JsonSpec.Spec.Policy

@[expose] public section

namespace JsonSpec

mutual

theorem ValueText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {c : Content}, ValueText L cs c → ValueText L' cs c
  | _, _, .false_ => .false_
  | _, _, .null_ => .null_
  | _, _, .true_ => .true_
  | _, _, .object h => .object (ObjectText.weaken hL h)
  | _, _, .array h => .array (ArrayText.weaken hL h)
  | _, _, .number h => .number (h.weaken hL)
  | _, _, .string h => .string h

theorem ObjectText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, ObjectText L cs ms → ObjectText L' cs ms
  | _, _, .empty hb he => .empty hb he
  | _, _, .members hb h he => .members hb (MembersText.weaken hL h) he

theorem MembersText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, MembersText L cs ms → MembersText L' cs ms
  | _, _, .single h => .single (MemberText.weaken hL h)
  | _, _, .cons h hs ih => .cons (MemberText.weaken hL h) hs (MembersText.weaken hL ih)

theorem MemberText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {m : List UInt16 × Content}, MemberText L cs m → MemberText L' cs m
  | _, _, .mk hk hs h => .mk hk hs (ValueText.weaken hL h)

theorem ArrayText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {es : List Content}, ArrayText L cs es → ArrayText L' cs es
  | _, _, .empty hb he => .empty hb he
  | _, _, .elements hb h he => .elements hb (ElementsText.weaken hL h) he

theorem ElementsText.weaken {L L' : Limits} (hL : Limits.Weaker L L') : ∀ {cs : List Char}
    {es : List Content}, ElementsText L cs es → ElementsText L' cs es
  | _, _, .single h => .single (ValueText.weaken hL h)
  | _, _, .cons h hs ih => .cons (ValueText.weaken hL h) hs (ElementsText.weaken hL ih)

end

theorem JsonText.weaken {L L' : Limits} (hL : Limits.Weaker L L') {cs : List Char} {c : Content}
    (h : JsonText L cs c) : JsonText L' cs c := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb⟩ := h
  exact ⟨w₁, body, w₂, hw₁, hw₂, hcs, hb.weaken hL⟩

/-- A JSON text within the limits `L` is a JSON text of RFC 8259 (without limits), and says the
same. -/
theorem JsonText.of_limits {L : Limits} {cs : List Char} {c : Content} (h : JsonText L cs c) :
    JsonText Limits.none cs c :=
  h.weaken (Limits.weaker_none L)

theorem IsJsonText.of_limits {L : Limits} {cs : List Char} (h : IsJsonText L cs) :
    IsJsonText Limits.none cs :=
  h.imp fun _ => JsonText.of_limits

theorem HasValue.weaken {p : Policy} {L L' : Limits} (hL : Limits.Weaker L L') {cs : List Char}
    {v : Value} (h : HasValue p L cs v) : HasValue p L' cs v :=
  h.imp fun _ => .imp_left (JsonText.weaken hL)

theorem HasValue.of_limits {p : Policy} {L : Limits} {cs : List Char} {v : Value}
    (h : HasValue p L cs v) : HasValue p Limits.none cs v :=
  h.weaken (Limits.weaker_none L)

/-- A text that has a value under some policy is a JSON text. -/
theorem HasValue.isJsonText {p : Policy} {L : Limits} {cs : List Char} {v : Value}
    (h : HasValue p L cs v) : IsJsonText L cs :=
  h.imp fun _ => And.left

end JsonSpec
