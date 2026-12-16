/-
# The numbers that a text contains

**No definition of the specification uses this file.** A limit on numbers (`JsonSpec.Spec.Limits`)
speaks of the numbers of a text as they are written, and these are found by the function `numerals`, which
reads the text from left to right and does not follow the grammar. The definitions below serve to state that
it finds what it should: for a JSON text that says `c`, exactly the numbers that `c` contains, each as it is
written, and in the same order (`numerals_denote`, in `JsonSpec.Proofs.Numerals`).
-/
module

public import JsonSpec.Spec.Rfc8259

@[expose] public section

namespace JsonSpec

mutual

/-- The numbers that a content contains, from left to right. -/
def Content.numbers : Content → List Decimal
  | .number d => [d]
  | .array es => Content.numbersElements es
  | .object ms => Content.numbersMembers ms
  | _ => []

/-- The numbers that the elements of an array contain. -/
def Content.numbersElements : List Content → List Decimal
  | [] => []
  | c :: es => c.numbers ++ Content.numbersElements es

/-- The numbers that the members of an object contain. -/
def Content.numbersMembers : List (List UInt16 × Content) → List Decimal
  | [] => []
  | (_, c) :: ms => c.numbers ++ Content.numbersMembers ms

end

/-- `Denote ns ds`: the pieces of text `ns` are numbers, one for each of `ds`, and denote these in order. -/
inductive Denote : List (List Char) → List Decimal → Prop
  | nil : Denote [] []
  | cons {n : List Char} {d : Decimal} {ns : List (List Char)} {ds : List Decimal} (h : Rfc8259.Matches .number n d)
      (ih : Denote ns ds) : Denote (n :: ns) (d :: ds)

end JsonSpec
