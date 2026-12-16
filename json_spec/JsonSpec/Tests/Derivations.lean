/-
# Example derivations

A few derivations, checked at compile time, showing that the grammar admits the texts it should.
-/
module

public import JsonSpec.Proofs.Sound

@[expose] public section

namespace JsonSpec.Derivations

example : ValueText NumberLimits.none ['n', 'u', 'l', 'l'] .null := .null_

/-- The text `12` denotes the decimal `12`. -/
example : ValueText NumberLimits.none ['1', '2'] (.number (.mk 12 0)) :=
  .number (NumberText.ofParts false ['1', '2'] [] [] [] 0
    (.nonzero (by decide) (by decide)) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
    (Limits.within_none _) (fun _ => Limits.within_none _))

/-- The text `-1.50e-3` denotes the decimal `-15 · 10^(−4)`, that is, `-0.0015`. -/
example : ValueText NumberLimits.none ['-', '1', '.', '5', '0', 'e', '-', '3']
    (.number (.mk (-15) (-4))) :=
  .number (NumberText.ofParts true ['1'] ['.', '5', '0'] ['5', '0'] ['e', '-', '3'] (-3)
    (.nonzero (by decide) (by decide)) (.inr ⟨rfl, by decide, by decide⟩)
    (.inr (.minus (.inl rfl) (by decide) (by decide)))
    (Limits.within_none _) (fun _ => Limits.within_none _))

/-- The text `"a\"b"` denotes the string `a"b`, by its code units. -/
example : ValueText NumberLimits.none ['"', 'a', '\\', '"', 'b', '"'] (.string [0x61, 0x22, 0x62]) :=
  .string ⟨['a', '\\', '"', 'b'], rfl, .unescaped (c := 'a') (by decide)
    (.escape (c := '"') (.inl ⟨rfl, rfl⟩) (.unescaped (c := 'b') (by decide) .nil))⟩

/-- The text of a one-digit number other than 0. -/
theorem digit (c : Char) (h : IsDigit19 c) (d : Decimal)
    (hd : d = .normalize (digitsVal [c]) 0 := by rfl) : ValueText NumberLimits.none [c] (.number d) :=
  .number (hd ▸ NumberText.ofParts false [c] [] [] [] 0 (.nonzero h fun _ h => nomatch h)
    (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (Limits.within_none _) (fun _ => Limits.within_none _))

/-- The text `[ 1 , 2 ]` denotes the array `[1, 2]`. -/
example : ValueText NumberLimits.none ['[', ' ', '1', ' ', ',', ' ', '2', ' ', ']']
    (.array [.number (.mk 1 0), .number (.mk 2 0)]) :=
  .array (.elements (b := ['[', ' ']) (e := [' ', ']'])
    ⟨[], [' '], rfl, Ws.nil, by decide⟩
    (.cons (s := [' ', ',', ' ']) (digit '1' (by decide) _) ⟨[' '], [' '], rfl, by decide, by decide⟩
      (.single (digit '2' (by decide) _)))
    ⟨[' '], [], rfl, by decide, Ws.nil⟩)

/-- The text `{"a":1,"a":2}` denotes the object with the two members `a ↦ 1` and `a ↦ 2`, in this
order. What a reader makes of the repeated name is decided by a policy (`JsonSpec.Spec.Policy`). -/
example : ValueText NumberLimits.none
    ['{', '"', 'a', '"', ':', '1', ',', '"', 'a', '"', ':', '2', '}']
    (.object [([0x61], .number (.mk 1 0)), ([0x61], .number (.mk 2 0))]) :=
  have hk : StringText ['"', 'a', '"'] [0x61] := ⟨['a'], rfl, .unescaped (c := 'a') (by decide) .nil⟩
  .object (.members (.of_char '{')
    (.cons (.mk hk (.of_char ':') (digit '1' (by decide) _)) (.of_char ',')
      (.single (.mk hk (.of_char ':') (digit '2' (by decide) _))))
    (.of_char '}'))

end JsonSpec.Derivations
