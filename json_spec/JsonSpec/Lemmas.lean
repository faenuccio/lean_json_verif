/-
# Further lemmas about the grammar

Facts about whitespace, the first character of a production and the number productions that
follow from the grammar and from the completeness of the checker, and that the proofs about a
parser need: skipping the whitespace after a production skips only its own, and a number followed
by a delimited text is determined by the text (`NumberText.unique_of_delimited`).
-/
module

public import JsonSpec.Complete

@[expose] public section

namespace JsonSpec

/-! ## Whitespace and the first character of a production -/

theorem length_skipWs_le (cs : List Char) : (skipWs cs).length ≤ cs.length :=
  (List.dropWhile_suffix _).length_le

theorem Delimited.of_skipWs {cs : List Char} (h : Delimited (skipWs cs)) : Delimited cs := by
  obtain ⟨w, cs', hw, rfl, hcs'⟩ := skipWs_split cs
  rw [hcs'] at h
  exact h.ws_append hw

/-- A `value` production begins, after whitespace, with a character that is not whitespace, so
skipping the whitespace of a `value` production followed by anything skips only its own. -/
theorem ValueText.skipWs_append {m : Mode} {L : Limits} {body : List Char} {v : Value}
    (h : ValueText m L body v) (X : List Char) : skipWs (body ++ X) = skipWs body ++ X := by
  obtain ⟨w, c, body', hw, rfl, hc, -, -⟩ := h.head
  rw [List.append_assoc, List.cons_append, skipWs_append_cons_of_not_ws hw hc,
    skipWs_append_cons_of_not_ws hw hc]
  rfl

/-- The first character of a `value` production, after whitespace, is not whitespace and is
neither `]` nor `}`. -/
theorem ValueText.skipWs_head {m : Mode} {L : Limits} {body : List Char} {v : Value}
    (h : ValueText m L body v) :
    ∃ c body', skipWs body = c :: body' ∧ ¬ IsWs c ∧ c ≠ ']' ∧ c ≠ '}' := by
  obtain ⟨w, c, body', hw, rfl, hc, h1, h2⟩ := h.head
  exact ⟨c, body', skipWs_append_cons_of_not_ws hw hc _, hc, h1, h2⟩

theorem ElementsText.skipWs_append {m : Mode} {L : Limits} {inner : List Char} {vs : List Value}
    (h : ElementsText m L inner vs) (X : List Char) : skipWs (inner ++ X) = skipWs inner ++ X := by
  cases h with
  | single hv => exact hv.skipWs_append X
  | cons hv _ _ _ =>
    simp only [List.append_assoc, List.cons_append]
    rw [hv.skipWs_append, hv.skipWs_append]
    simp

theorem MembersText.skipWs_eq {m : Mode} {L : Limits} {inner : List Char}
    {ms : List (List Char × Value)} (h : MembersText m L inner ms) (X : List Char) :
    skipWs (inner ++ X) = inner ++ X :=
  (h.skipWs_append X).1

/-! ## Numbers

The number parser is greedy, so the number it reads is determined by the text when what follows
is delimited; this is expressed through the reference checker of `JsonSpec.Decide`, whose result
does not depend on the limits beyond accepting or rejecting. -/

/-- `checkNumber` computes the same result under any two limits, when it accepts under both. -/
theorem checkNumber_eq_of_some {L L' : Limits} {cs : List Char} {x y : Decimal × List Char}
    (h : checkNumber L cs = some x) (h' : checkNumber L' cs = some y) : x = y := by
  unfold checkNumber at h h'
  rcases hm : checkMinus cs with ⟨neg, cs₁⟩
  simp only [hm] at h h'
  rcases hi : checkInt cs₁ with _ | ⟨int, cs₂⟩
  · simp [hi] at h
  simp only [hi] at h h'
  rcases hf : checkFrac cs₂ with _ | ⟨frac, cs₃⟩
  · simp [hf] at h
  simp only [hf] at h h'
  rcases he : checkExp cs₃ with _ | ⟨exp, cs₄⟩
  · simp [he] at h
  simp only [he] at h h'
  split at h
  · split at h'
    · rw [← Option.some.inj h, ← Option.some.inj h']
    · exact absurd h' (by simp)
  · exact absurd h (by simp)

/-- Two `number` productions at the head of the same text, each followed by a delimited text,
are the same production and denote the same decimal. -/
theorem NumberText.unique_of_delimited {L L' : Limits} {ns ns' r r' : List Char} {d d' : Decimal}
    (h : NumberText L ns d) (h' : NumberText L' ns' d') (heq : ns ++ r = ns' ++ r')
    (hr : Delimited r) (hr' : Delimited r') : ns = ns' ∧ d = d' := by
  have c := checkNumber_complete h hr
  have c' := checkNumber_complete h' hr'
  rw [heq] at c
  have hxy := checkNumber_eq_of_some c c'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨List.append_cancel_right heq, rfl⟩

end JsonSpec
