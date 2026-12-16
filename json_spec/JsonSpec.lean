/-
`JsonSpec`: JSON according to RFC 8259 (Request for Comments 8259), independent of any
implementation.

What has to be read in order to know what the specification says:

* what a JSON text says: the type `Content` (`JsonSpec.Content`), and the grammar of the RFC as
  relations between texts and contents (`JsonSpec.Spec.Utf16`, `JsonSpec.Spec.Chars`, `JsonSpec.Spec.Number`,
  `JsonSpec.Spec.Grammar`, with `JsonSpec.Decimal` for the numbers and `JsonSpec.Spec.Limits` for the limits);
* what software makes of it: the type `Value` (`JsonSpec.Value`), and the policies that turn a content
  into a value (`JsonSpec.Policy`).

The other modules contain proofs: that the grammar admits exactly the texts of the grammar of the RFC
as transcribed in `JsonSpec.Abnf` (`JsonSpec.Proofs.AbnfEquiv`); that every text says one thing, and that a
checker computes it, so that validity is decidable (`JsonSpec.Checker.Decide`, `JsonSpec.Proofs.Sound`,
`JsonSpec.Proofs.Complete`); and theorems that test the definitions against expectation
(`JsonSpec.Proofs.Properties`). There are further lemmas (`JsonSpec.Proofs.Weakening`, `JsonSpec.Proofs.Lemmas`), a few
example derivations (`JsonSpec.Tests.Derivations`), and the advice of the RFC on the numbers that
implementations agree on (`JsonSpec.Related.Interoperability`), which no other module uses. In the package
directory `json_spec`, see `JsonSpec/README.md` for the correspondence between the definitions and the
productions of the RFC, and `RFC8259-COVERAGE.md` for what is formalised of each statement of the RFC
and what is not.

The Lean namespace is `JsonSpec`. The theorems about the JSONTestSuite corpus
(`JsonSpec.Tests`) are not imported here: they are built with the package, but a project that
imports `JsonSpec` does not build them.
-/
module

public import JsonSpec.Spec.Limits
public import JsonSpec.Spec.Decimal
public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Value
public import JsonSpec.Spec.Chars
public import JsonSpec.Spec.Number
public import JsonSpec.Spec.Grammar
public import JsonSpec.Spec.Policy
public import JsonSpec.Proofs.Weakening
public import JsonSpec.Checker.Decide
public import JsonSpec.Proofs.Sound
public import JsonSpec.Proofs.Complete
public import JsonSpec.Proofs.Lemmas
public import JsonSpec.Tests.Derivations
public import JsonSpec.Related.Abnf
public import JsonSpec.Proofs.AbnfEquiv
public import JsonSpec.Proofs.Properties
public import JsonSpec.Related.Interoperability

@[expose] public section
