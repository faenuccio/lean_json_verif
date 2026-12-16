# The rationale for the packages and their libraries

*Question (17 September 2026).* Explain the rationale for having four folders: `JsonImpl`,
`Grammar`, `SpecTests` and `LeanJsonVerif`. *(The question was asked of an earlier layout, in
which the implementation was a copy of Lean core's parser and printers. The answer below is
restated for the present layout, in which the repository holds the Lake packages `JsonLib`,
`JsonSpec` and `JsonLibVerif`, together with the fuzzer `JsonFuzz`.)*

The rationale is that a verification involves three objects of different standing, that a fourth
arises from the question of how the standard itself is to be trusted, and that the users of a
library and the readers of its verification have different needs. The division of the repository
records these distinctions exactly.

## The three objects of a verification

A verification has a subject, a standard, and a proof that the subject meets the standard. The
library `JsonLib` is the subject: the types, the parser, the printers, the classes and the
notation, written so that every recursive function has defining equations (`partial_fixpoint` and
well-founded recursion in place of `partial`). The package `JsonSpec` is the standard: the
grammar of RFC 8259 with the meaning of each rule beside it, the values and the policies
that make them of it, the equivalences, and the reference checker with the proofs that it is
sound and complete. The package `JsonLibVerif` is the proof: the theorems relating the two. The
packages make the separation enforceable rather than merely conventional. `JsonSpec` requires
nothing: its root module imports only Lean core's `Init`, and so nothing of the library or of
`Lean.Data.Json`; only the command that generates the corpus theorems (`JsonSpec.Tests.Command`)
imports `Lean`, the compiler's own library, for its metaprogramming. `JsonLib` requires nothing
either; `JsonLibVerif` requires both. Consequently the specification cannot borrow a notion from
the implementation, and the implementation cannot be shaped by the specification. A user who
wishes to state a property of a JSON text in the terms of the RFC may require `JsonSpec` alone,
without the library or the proofs about it.

The separation matters because the three objects are trusted in different ways. A reader who
wishes to believe the final theorems must read and accept the specification, since no proof can
show that a formalisation matches the prose of an RFC, and need not read the proofs at all, since
the kernel checks them. Putting the specification in a package that mentions no parser is what
gives the theorem "the parser accepts exactly the JSON texts of RFC 8259" its content: had the
grammar been stated in terms of the library's `JsonNumber` or of the parser's combinators, the
theorem would hold by construction and say nothing. The library is the only one of the three
objects that is executed, whereas the specification and the proofs are never run. Finally, the
specification is independent of the implementation in the other direction as well: it could serve
to verify a different JSON library without change.

## Why the tests of the specification are kept apart

Since the specification is the part that must be believed rather than proved, the only means of
gaining confidence in it is to confront it with an external authority. The modules
`JsonSpec.Tests.*` do this. Their corpus is the `test_parsing` directory of the
JSONTestSuite, three hundred and eighteen files whose names begin with `y_` for texts that every
conforming parser must accept, `n_` for texts it must reject, and `i_` for texts whose treatment
the RFC leaves to the implementation. A command in `Command.lean` reads the directory at
elaboration time and generates one theorem per file, stating that the bytes of the file are, or are
not, a JSON text encoded in UTF-8 (the 8-bit Unicode Transformation Format); each theorem is proved by
`decide`, which runs the decision procedure `checkBytes` in the kernel, a procedure that the package
proves sound and complete against the definitions. For the `i_` files the table `Expected.lean` records the
outcome that the specification gives: whether the file is a JSON text and, where meaningful, whether it
has a value in the strict reading, so that both are exercised against real texts.

These modules live in the package `JsonSpec`, since their subject is the specification alone and
they import nothing else, but the root module `JsonSpec` does not import them, for three reasons.

- They test the specification and do not belong to it. Their subject is the grammar, their
  authority is the test suite's expectations, and they import the grammar and its proofs alone; a
  reader auditing the specification should not have to read them, and a failure in them indicates
  a defect in the specification or in the corpus, not in the implementation.
- Their cost is of a different order. Deciding validity of three hundred texts inside the kernel
  needs the heartbeat limit removed and the recursion depth raised a hundredfold, and the proofs
  are divided over sixteen modules so that each fits in memory; a project that imports the
  specification would be slowed unacceptably were the tests built with it. They are default
  targets of the package, so that `lake build` in `json_spec` checks them, but a project requiring
  `JsonSpec` builds only what it imports.
- They contain a metaprogram and vendored data. The generating command is elaborator code, and
  the corpus is third-party material under its own licence, fetched by
  `scripts/fetch_json_test_suite.sh` of the specification package and accompanied by `LICENSE`
  and a record of the commit; neither belongs in a library of definitions.

## Why separate packages

A Lake package's dependencies are transitive and cannot be made optional: whoever requires a
package requires, through it, everything that the package requires. The proofs need Batteries
today and may need Mathlib tomorrow, whereas the library and the specification need nothing
beyond the toolchain. Were they in one package, every user of the parser, and every project
reusing the specification, would have Batteries, and later Mathlib, added to their workspace,
whether or not they imported a single theorem. The library is therefore a package of its own,
`JsonLib`, requiring nothing; the specification another, `JsonSpec`, requiring nothing; and the
verification a third, `JsonLibVerif`, requiring both by relative paths and Batteries. All live in
this repository, in the directories `json_lib`, `json_spec` and `json_lib_verif`, and each may be
required from the repository by naming its directory (`subDir`). The usage examples live in the
verification package, because they are checks (`#guard`) rather than library code, and because
the library package should contain nothing that is evaluated at compile time.

The module names follow the packages: `JsonLib.*` in the library, `JsonSpec.*` in the
specification, `JsonLibVerif.*` in the verification. The Lean namespaces are `JsonLib` for the
library, `JsonSpec` for the specification and its proofs, `JsonSpec.Tests` for the corpus
theorems, `Verif` for the theorems about the library and `Examples` for the examples. The
specification has the namespace of its package, rather than a generic one such as `Grammar`, so
that a project reusing it meets no clash of names.

## The import relation

In sum, the import relation is a small directed graph. `JsonLib` points to nothing in the
repository. Within `JsonSpec`, the definitions (`JsonSpec.Spec`) point to nothing else; the checker
(`JsonSpec.Checker.*`), the definitions beside the specification (`JsonSpec.Related.*`) and the relations used in
proofs (`JsonSpec.Relations.*`) point to them, and the checker and one file of `JsonSpec.Related` also to the
relations; the proofs (`JsonSpec.Proofs.*`) point to all four, `JsonSpec.Theorems` to the proofs, and
`JsonSpec.Tests` to the definitions and the proofs; nothing in the package
points to `JsonSpec.Tests`. Within `JsonLibVerif`, `JsonLibVerif.Definitions` points to the library, to the
definitions of the specification and to one function of its checker; `JsonLibVerif.Theorems` and the proofs
beneath it (`JsonLibVerif.Proofs.*`) point to these and to the proofs of the specification; and
`JsonLibVerif.Examples` points to the library alone. The trusted part is the directory
`JsonSpec/Spec/`, that is, the definitions of the specification; `JsonSpec.Tests` is the evidence for
it; and the theorems, those of `JsonSpec` about its checker included, are the part that needs no trust at
all.
