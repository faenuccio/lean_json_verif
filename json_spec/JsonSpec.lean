/-
`JsonSpec`: the inherent notion of JSON according to RFC 8259 (Request for Comments 8259),
independent of any implementation: values, the grammar as derivation relations with denotations,
the equivalence of values, and the reference checker `JsonSpec.check`, together with the proofs
that the checker is sound and complete (`JsonSpec.Sound`, `JsonSpec.Complete`), whence validity
is decidable, further lemmas about the grammar (`JsonSpec.Lemmas`), and a few example derivations
(`JsonSpec.Derivations`). It also contains the grammar of the RFC transcribed as it stands
(`JsonSpec.Abnf`) with the proof that the derivation relations admit the same texts
(`JsonSpec.AbnfEquiv`), and theorems that test the definitions against expectation
(`JsonSpec.Properties`, `JsonSpec.Determinacy`), and the advice of the RFC on the numbers that
implementations agree on (`JsonSpec.Interoperability`), which no other module uses. In the package directory `json_spec`, see
`JsonSpec/README.md` for the correspondence between the definitions and the productions of the RFC,
and `RFC8259-COVERAGE.md` for what is formalised of each statement of the RFC and what is not.

The Lean namespace is `JsonSpec`. The theorems about the JSONTestSuite corpus
(`JsonSpec.Tests`) are not imported here: they are built with the package, but a project that
imports `JsonSpec` does not build them.
-/
module

public import JsonSpec.Basic
public import JsonSpec.Decimal
public import JsonSpec.Value
public import JsonSpec.Chars
public import JsonSpec.Number
public import JsonSpec.Grammar
public import JsonSpec.Weakening
public import JsonSpec.Decide
public import JsonSpec.Sound
public import JsonSpec.Complete
public import JsonSpec.Lemmas
public import JsonSpec.Derivations
public import JsonSpec.Abnf
public import JsonSpec.AbnfEquiv
public import JsonSpec.Properties
public import JsonSpec.Determinacy
public import JsonSpec.Interoperability

@[expose] public section
