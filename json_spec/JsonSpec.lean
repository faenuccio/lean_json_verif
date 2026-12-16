/-
`JsonSpec`: JSON according to RFC 8259 (Request for Comments 8259), independent of any
implementation.

What has to be read in order to know what the specification says:

* what a JSON text says: the type `Content` (`JsonSpec.Content`), and the grammar of the RFC as
  relations between texts and contents (`JsonSpec.Utf16`, `JsonSpec.Chars`, `JsonSpec.Number`,
  `JsonSpec.Grammar`, with `JsonSpec.Decimal` for the numbers and `JsonSpec.Basic` for the limits);
* what software makes of it: the type `Value` (`JsonSpec.Value`), and the policies that turn a content
  into a value (`JsonSpec.Policy`);
* what a sequence of bytes says: its encoding in UTF-8, the 8-bit Unicode Transformation Format, and the
  byte order mark (`JsonSpec.Bytes`).

The other modules contain proofs: that the grammar admits exactly the texts of the grammar of the RFC
as transcribed in `JsonSpec.Abnf` (`JsonSpec.AbnfEquiv`); that every text says one thing, and that a
checker computes it, so that validity is decidable (`JsonSpec.Decide`, `JsonSpec.Sound`,
`JsonSpec.Complete`); the same for sequences of bytes (`JsonSpec.Utf8Properties`,
`JsonSpec.BytesDecide`, `JsonSpec.BytesProperties`); and theorems that test the definitions against
expectation (`JsonSpec.Properties`). There are further lemmas (`JsonSpec.Weakening`, `JsonSpec.Lemmas`), a few
example derivations (`JsonSpec.Derivations`), and the advice of the RFC on the numbers that
implementations agree on (`JsonSpec.Interoperability`), which no other module uses. In the package
directory `json_spec`, see `JsonSpec/README.md` for the correspondence between the definitions and the
productions of the RFC, and `RFC8259-COVERAGE.md` for what is formalised of each statement of the RFC
and what is not.

The Lean namespace is `JsonSpec`. The theorems about the JSONTestSuite corpus
(`JsonSpec.Tests`) are not imported here: they are built with the package, but a project that
imports `JsonSpec` does not build them.
-/
module

public import JsonSpec.Basic
public import JsonSpec.Decimal
public import JsonSpec.Utf16
public import JsonSpec.Content
public import JsonSpec.Value
public import JsonSpec.Chars
public import JsonSpec.Number
public import JsonSpec.Grammar
public import JsonSpec.Policy
public import JsonSpec.Bytes
public import JsonSpec.Weakening
public import JsonSpec.Decide
public import JsonSpec.Sound
public import JsonSpec.Complete
public import JsonSpec.BytesDecide
public import JsonSpec.Lemmas
public import JsonSpec.Derivations
public import JsonSpec.Abnf
public import JsonSpec.AbnfEquiv
public import JsonSpec.Properties
public import JsonSpec.Utf8Properties
public import JsonSpec.BytesProperties
public import JsonSpec.Interoperability

@[expose] public section
