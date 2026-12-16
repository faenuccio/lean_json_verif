/-
# Parsers and generators (RFC 8259 §9, §10)

"A JSON parser transforms a JSON text into another representation. A JSON parser MUST accept all texts that
conform to the JSON grammar. A JSON parser MAY accept non-JSON forms or extensions." (RFC 8259, Request for
Comments 8259, §9; the limits that §9 goes on to permit are in `JsonSpec.Spec.DeclaredLimits`)

"A JSON generator produces JSON text. The resulting text MUST strictly conform to the JSON grammar." (§10)

This file says what it is for a program to be such a parser or such a generator: `Parser.Conforms` and
`Generator.Conforms`.

**The declaration.** The RFC leaves choices to a parser, and a parser conforms with respect to a
`ParserDeclaration` that states them. Whatever is left out of a declaration has the strict meaning: no limits,
lone surrogates and repeated names refused, numbers exact, no byte order mark, no extensions. That a parser
has to declare its choices is a rule of this project, not of the RFC. The declaration comes before the
texts, and so it cannot be chosen to suit a text. A reader who is told that a parser conforms has to read its
declaration. Conversely, whoever needs a parser can write down the declaration that it has to satisfy.

**What users can read.** A program returns data of a type of its own, `D`. What they mean is stated by a
function `view : D → Option Content`, and `none` is for data that mean nothing in JSON, such as a
floating-point number that is an infinity. A theorem about conformance is only as good as this function.
*It has to say what the operations available to users show*: if the function `getNat` returns 42 for a datum,
then the view of this datum has to be the number 42. Lean cannot check this, and a reader has to. A type
that keeps all that a text says, and a tree with a map for each object, both have such a view.

**What is not said.** How long a program takes, how much memory it needs, and whether compiled code does what
the definition in Lean says. Nor is a parser obliged to give a reason when it refuses an input, apart from
the one case in which the reason would be a statement about the RFC (`Outcome.notJson`).
-/
module

public import JsonSpec.Spec.Treatment
public import JsonSpec.Spec.DeclaredLimits

@[expose] public section

namespace JsonSpec

/-! ## The form of the input and of the output -/

/-- How characters are represented in the input of a parser, or in the output of a generator: `e i cs` means
that `i` represents `cs`. Those meant are `asCharacters`, inside a closed ecosystem, and `asUtf8`. -/
abbrev Encoding (I : Type) := I → List Char → Prop

/-- The text is given by its characters. -/
def asCharacters : Encoding (List Char) := fun i cs => i = cs

/-- The text is given by its bytes in UTF-8, as §8.1 requires outside a closed ecosystem. -/
def asUtf8 : Encoding (List UInt8) := fun bs cs => utf8String cs = bs

/-! ## Parsers -/

/-- What a parser may answer. A parser in use has its own type of errors; it is brought to this form by saying
for each error which of the two last answers it is. -/
inductive Outcome (D : Type) where
  /-- The input is accepted, and `d` is what is returned for it. -/
  | accepted (d : D)
  /-- The input is refused because it is not a JSON text. -/
  | notJson
  /-- The input is refused, and nothing is said on whether it is a JSON text: it is beyond a limit, or is
  refused by the treatment, or the parser gives no reason. A parser may thus stop reading where a limit
  is exceeded. -/
  | refused

/-- The choices of a parser. `encoding` is the form of its input; each of the other fields may be left out, and
then has the strict meaning. -/
structure ParserDeclaration (I : Type) where
  encoding : Encoding I
  /-- Whether a byte order mark at the beginning is ignored: "implementations that parse JSON texts MAY ignore
  the presence of a byte order mark rather than treating it as an error" (§8.1). -/
  ignoresMark : Bool := false
  /-- The limits (§9). -/
  limits : DeclaredLimits := {}
  /-- What is done with lone surrogates (§8.2) and repeated names (§4). -/
  treatment : Treatment := .strict
  /-- How numbers are rounded (§6): `rounding d d'` means that `d'` may be returned for the number `d`. -/
  rounding : Decimal → Decimal → Prop := fun d d' => d = d'
  /-- The "non-JSON forms or extensions" (§9): `extension i v` means that for the input `i`, which is *not* a
  JSON text, data with the view `v` may be returned. -/
  extension : I → Option Content → Prop := fun _ _ => False

/-- The input `i` is the JSON text `cs`, which says `c`; or it is that text after one byte order mark, if the
parser ignores the mark. No limits are applied. -/
def ParserDeclaration.Says {I : Type} (P : ParserDeclaration I) (i : I) (cs : List Char)
    (c : Content) : Prop :=
  (P.encoding i cs ∨ P.ignoresMark = true ∧ P.encoding i ('﻿' :: cs)) ∧ JsonText Limits.none cs c

/-- The input `i` is a JSON text, or one after a mark that is ignored. -/
def ParserDeclaration.IsJson {I : Type} (P : ParserDeclaration I) (i : I) : Prop := ∃ cs c, P.Says i cs c

/-- The function `parse` is a JSON parser (§9) that makes the choices `P`; its data mean what `view` says. -/
structure Parser.Conforms {I D : Type} (P : ParserDeclaration I) (view : D → Option Content)
    (parse : I → Outcome D) : Prop where
  /-- "A JSON parser MUST accept all texts that conform to the JSON grammar": those within the limits that the
  treatment does not refuse. -/
  accepts : ∀ {i cs c c'}, P.Says i cs c → P.limits.Admits cs c → c.treat? P.treatment = some c' →
    ∃ d, parse i = .accepted d
  /-- It "transforms a JSON text into another representation": what is returned for a JSON text, within the
  limits or beyond them, is what the text says, after the treatment and up to rounding. -/
  returns : ∀ {i cs c d}, P.Says i cs c → parse i = .accepted d →
    ∃ c' v, c.treat? P.treatment = some c' ∧ view d = some v ∧ c'.Matches P.rounding v
  /-- It "MAY accept non-JSON forms or extensions": those that it declares, with the result declared. -/
  extends_ : ∀ {i d}, ¬ P.IsJson i → parse i = .accepted d → P.extension i (view d)
  /-- It does not say of a JSON text that it is none. -/
  truthful : ∀ {i}, parse i = .notJson → ¬ P.IsJson i

/-! ## Generators -/

/-- The function `write` is a JSON generator (§10) for data that mean what `view` says. It returns `none` when
it refuses to write a datum. There are no extensions, no limits and no byte order mark to be declared.

The argument `rounding` concerns data with rounded numbers only. A generator for floating-point numbers usually
writes `0.1` for the number nearest to 0.1, which is a different number. This is right if a reader who
rounds obtains the datum again, and so `rounding d d'` has the same sense as in a `ParserDeclaration`: the
number `d` of the text may be read as the number `d'` of the datum. Unless it is declared, numbers are
written exactly. -/
structure Generator.Conforms {D O : Type} (encoding : Encoding O) (view : D → Option Content)
    (write : D → Option O) (rounding : Decimal → Decimal → Prop := fun d d' => d = d') : Prop where
  /-- "The resulting text MUST strictly conform to the JSON grammar", and it says what the datum means. In
  particular nothing is written for a datum that means nothing in JSON. -/
  writes : ∀ {d o}, write d = some o →
    ∃ cs c v, encoding o cs ∧ JsonText Limits.none cs c ∧ view d = some v ∧ c.Matches rounding v
  /-- A datum is refused only if it means nothing in JSON, or has a lone surrogate or a repeated name, on which
  software differs (§4, §8.2). -/
  total : ∀ {d v}, view d = some v → v.treat? .strict ≠ none → ∃ o, write d = some o

end JsonSpec
