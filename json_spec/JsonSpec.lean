/-
`JsonSpec`: JSON according to RFC 8259 (Request for Comments 8259), independent of any
implementation.

* `JsonSpec.Spec`: **the definitions of the specification, all that has to be believed.** The module lists
  the files of the directory `JsonSpec/Spec/` in the order in which they are to be read. The one to compare with the
  RFC is `JsonSpec.Spec.Rfc8259`: the grammar, and beside each rule what it means.
* `JsonSpec.Related`: definitions on which the specification does not depend: second views of it, among
  them a transcription of the grammar without meanings, and the advice of the RFC on numbers.
* `JsonSpec.Theorems`: the main theorems about the specification, stated and explained.
* `JsonSpec.Checker.*`: functions that compute what a text, or a sequence of bytes, says, and so decide
  whether it is a JSON text. They are proved right and need not be read.
* `JsonSpec.Relations.*`: the grammar as inductive relations, with limits on numbers. They are a tool for proofs
  about parsers and printers, and are proved to say the same as the specification.
* `JsonSpec.Proofs.*`: the proofs.
* `JsonSpec.Tests`: the theorems about the JSONTestSuite corpus, and examples.

A project that needs the definitions alone imports `JsonSpec.Spec`, which brings neither the checker nor
the proofs. This module imports everything except the tests, which are built with the package, but not
by a project that imports it.

In the package directory `json_spec`, see `JsonSpec/README.md` for the correspondence between the
definitions and the productions of the RFC, and `RFC8259-COVERAGE.md` for what is formalised of each
statement of the RFC and what is not. The Lean namespace is `JsonSpec`.
-/
module

public import JsonSpec.Spec
public import JsonSpec.Related
public import JsonSpec.Theorems
public import JsonSpec.Checker.Decide
public import JsonSpec.Checker.Bytes
public import JsonSpec.Proofs.Rfc8259
public import JsonSpec.Proofs.Texts
public import JsonSpec.Proofs.Lemmas
public import JsonSpec.Checker.Conformance
public import JsonSpec.Proofs.Conformance
public import JsonSpec.Proofs.Numerals
public import JsonSpec.Proofs.Binary64
public import JsonSpec.Proofs.Rfc5234
public import JsonSpec.Checker.Rfc6901
public import JsonSpec.Proofs.Rfc6901
public import JsonSpec.Checker.Rfc8785
public import JsonSpec.Proofs.Rfc8785
public import JsonSpec.Proofs.Rfc7396

@[expose] public section
