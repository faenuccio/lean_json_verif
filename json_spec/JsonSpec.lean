/-
`JsonSpec`: the inherent notion of JSON according to RFC 8259 (Request for Comments 8259),
independent of any implementation: values, the grammar as derivation relations with denotations,
the equivalence of values, and the reference checker `JsonSpec.check`, together with the proofs
that the checker is sound and complete (`JsonSpec.Sound`, `JsonSpec.Complete`), whence validity
is decidable, further lemmas about the grammar (`JsonSpec.Lemmas`), and a few example derivations
(`JsonSpec.Derivations`). See `JsonSpec/README.md` (in the package directory `json_spec`) for
the correspondence between the definitions and the productions of the RFC.

The Lean namespace is `JsonSpec`. The theorems about the JSONTestSuite corpus
(`JsonSpec.Tests`) are not imported here: they are built with the package, but a project that
imports `JsonSpec` does not build them.
-/
module

public import JsonSpec.Basic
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

@[expose] public section
