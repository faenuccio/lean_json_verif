/-
# Further lemmas about the grammar

Facts about whitespace and the first character of a production that follow from the completeness of
the checker, and that the proofs about a parser need: skipping the whitespace of a production followed
by anything skips only its own.
-/
module

public import JsonSpec.Proofs.Complete

@[expose] public section

namespace JsonSpec

/-! ## Whitespace and the first character of a production -/

theorem length_skipWs_le (cs : List Char) : (skipWs cs).length ≤ cs.length :=
  (List.dropWhile_suffix _).length_le

/-- A `value` production begins, after whitespace, with a character that is not whitespace, so
skipping the whitespace of a `value` production followed by anything skips only its own. -/
theorem ValueText.skipWs_append {L : NumberLimits} {body : List Char} {v : Content}
    (h : ValueText L body v) (X : List Char) : skipWs (body ++ X) = skipWs body ++ X := by
  obtain ⟨w, c, body', hw, rfl, hc, -, -⟩ := h.head
  rw [List.append_assoc, List.cons_append, skipWs_append_cons_of_not_ws hw hc,
    skipWs_append_cons_of_not_ws hw hc]
  rfl

/-- The first character of a `value` production, after whitespace, is not whitespace and is
neither `]` nor `}`. -/
theorem ValueText.skipWs_head {L : NumberLimits} {body : List Char} {v : Content}
    (h : ValueText L body v) :
    ∃ c body', skipWs body = c :: body' ∧ ¬ IsWs c ∧ c ≠ ']' ∧ c ≠ '}' := by
  obtain ⟨w, c, body', hw, rfl, hc, h1, h2⟩ := h.head
  exact ⟨c, body', skipWs_append_cons_of_not_ws hw hc _, hc, h1, h2⟩

theorem ElementsText.skipWs_append {L : NumberLimits} {inner : List Char} {vs : List Content}
    (h : ElementsText L inner vs) (X : List Char) : skipWs (inner ++ X) = skipWs inner ++ X := by
  cases h with
  | single hv => exact hv.skipWs_append X
  | cons hv _ _ => simp only [List.append_assoc, hv.skipWs_append]

theorem MembersText.skipWs_eq {L : NumberLimits} {inner : List Char}
    {ms : List (List UInt16 × Content)} (h : MembersText L inner ms) (X : List Char) :
    skipWs (inner ++ X) = inner ++ X :=
  (h.skipWs_append X).1

end JsonSpec
