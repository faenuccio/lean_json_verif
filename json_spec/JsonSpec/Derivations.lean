/-
# Example derivations

A few derivations, checked at compile time, showing that the grammar admits the texts it should.
-/
module

public import JsonSpec.Grammar
public import JsonSpec.Weakening
import all Init.Data.Nat.ToString

@[expose] public section

namespace JsonSpec.Derivations

open Value

example : ValueText .strict Limits.none ['n', 'u', 'l', 'l'] .null := .null_

/-- The text `12` denotes the decimal `12`. -/
example : ValueText .strict Limits.none ['1', '2'] (.number ⟨12, 0⟩) :=
  .number (NumberText.mk false ['1', '2'] [] [] [] 0
    (.nonzero (by decide) (by decide)) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
    (Limits.within_none _) (fun _ => Limits.within_none _))

/-- The text `-1.50e-3` denotes the decimal `⟨-150, 5⟩`, that is, `-0.00150`. -/
example : ValueText .strict Limits.none ['-', '1', '.', '5', '0', 'e', '-', '3']
    (.number ⟨-150, 5⟩) :=
  .number (NumberText.mk true ['1'] ['.', '5', '0'] ['5', '0'] ['e', '-', '3'] (-3)
    (.nonzero (by decide) (by decide)) (.inr ⟨rfl, by decide, by decide⟩)
    (.inr (.minus (.inl rfl) (by decide) (by decide)))
    (Limits.within_none _) (fun _ => Limits.within_none _))

/-- The text `"a\"b"` denotes the string `a"b`. -/
example : ValueText .strict Limits.none ['"', 'a', '\\', '"', 'b', '"'] (.string ['a', '"', 'b']) :=
  .string ⟨['a', '\\', '"', 'b'], rfl,
    .unescaped (by decide) (.escape (.inl ⟨rfl, rfl⟩) (.unescaped (by decide) .nil))⟩

/-- The text `[ 1 , 2 ]` denotes the array `[1, 2]`. -/
example : ValueText .strict Limits.none ['[', ' ', '1', ' ', ',', ' ', '2', ' ', ']']
    (.array [.number ⟨1, 0⟩, .number ⟨2, 0⟩]) :=
  have h1 : ValueText .strict Limits.none ['1'] (.number ⟨1, 0⟩) :=
    .number (NumberText.mk false ['1'] [] [] [] 0 (.nonzero (by decide) (by decide))
      (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))
  have h2 : ValueText .strict Limits.none ['2'] (.number ⟨2, 0⟩) :=
    .number (NumberText.mk false ['2'] [] [] [] 0 (.nonzero (by decide) (by decide))
      (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))
  .array (w₁ := []) (w₂ := [' ']) (w₃ := [' ']) (w₄ := []) Ws.nil (by decide) (by decide) Ws.nil
    (.cons (w₁ := [' ']) (w₂ := [' ']) h1 (by decide) (by decide) (.single h2))

/-- The text `{"a":1}` denotes the object with the single member `a ↦ 1`. -/
example : ValueText .strict Limits.none ['{', '"', 'a', '"', ':', '1', '}']
    (.object [(['a'], .number ⟨1, 0⟩)]) :=
  .object (w₁ := []) (w₂ := []) (w₃ := []) (w₄ := []) Ws.nil Ws.nil Ws.nil Ws.nil
    (.single (w₁ := []) (w₂ := []) ⟨['a'], rfl, .unescaped (by decide) .nil⟩ Ws.nil Ws.nil
      (.number (NumberText.mk false ['1'] [] [] [] 0 (.nonzero (by decide) (by decide))
        (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))))
    ⟨rfl, by decide⟩

/-- In liberal mode the text `{"a":1,"a":2}` denotes, among others, the object `a ↦ 2`; the
strict grammar rejects it, since the names are not pairwise distinct. -/
example : ValueText .liberal Limits.none
    ['{', '"', 'a', '"', ':', '1', ',', '"', 'a', '"', ':', '2', '}'] (.object [(['a'], .number ⟨2, 0⟩)]) :=
  have hk : StringText .liberal ['"', 'a', '"'] ['a'] := ⟨['a'], rfl, .unescaped (by decide) .nil⟩
  have h1 : ValueText .liberal Limits.none ['1'] (.number ⟨1, 0⟩) :=
    .number (NumberText.mk false ['1'] [] [] [] 0 (.nonzero (by decide) (by decide))
      (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))
  have h2 : ValueText .liberal Limits.none ['2'] (.number ⟨2, 0⟩) :=
    .number (NumberText.mk false ['2'] [] [] [] 0 (.nonzero (by decide) (by decide))
      (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))
  .object (w₁ := []) (w₂ := []) (w₃ := []) (w₄ := []) Ws.nil Ws.nil Ws.nil Ws.nil
    (.cons (w₁ := []) (w₂ := []) (w₃ := []) (w₄ := []) hk Ws.nil Ws.nil h1 Ws.nil Ws.nil
      (.single (w₁ := []) (w₂ := []) hk Ws.nil Ws.nil h2))
    ⟨by decide, by simp, by simp⟩

end JsonSpec.Derivations
