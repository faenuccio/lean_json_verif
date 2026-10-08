# The rationale for the two packages and their libraries

*Question (17 September 2026).* Explain the rationale for having four folders: `JsonImpl`,
`Grammar`, `SpecTests` and `LeanJsonVerif`. *(The question was asked of an earlier layout, in
which the implementation was a copy of Lean core's parser and printers. The answer below is
restated for the present layout, adopted on 8 October 2026, in which the repository holds two
Lake packages, `JsonLib` and `JsonLibVerif`.)*

The rationale is that a verification involves three objects of different standing, that a fourth
arises from the question of how the standard itself is to be trusted, and that the users of a
library and the readers of its verification have different needs. The division of the repository
records these distinctions exactly.

## The three objects of a verification

A verification has a subject, a standard, and a proof that the subject meets the standard. The
library `JsonLib` is the subject: the types, the parser, the printers, the classes and the
notation, written so that every recursive function has defining equations (`partial_fixpoint`
and well-founded recursion in place of `partial`). The modules `JsonLib.Grammar.*` are the
standard: the grammar of RFC 8259 as derivation relations, the values, the equivalences, and the
reference checker. The package `JsonLibVerif` is the proof: the theorems relating the two. The
imports make the separation enforceable rather than merely conventional. The grammar modules
import nothing of the library and nothing of `Lean.Data.Json`; the library imports nothing of the
grammar; the verification imports both. Consequently the specification cannot borrow a notion
from the implementation, and the implementation cannot be shaped by the specification. The
grammar lives in the same package as the library, as an opt-in module not imported by the root,
so that a user who wishes to state a property of a JSON text in the terms of the RFC may do so
without requiring the proofs; it is compiled with the library but costs an importer nothing
unless imported.

The separation matters because the three objects are trusted in different ways. A reader who
wishes to believe the final theorems must read and accept the specification, since no proof can
show that a formalisation matches the prose of an RFC, and need not read the proofs at all, since
the kernel checks them. Putting the specification in modules that mention no parser is what gives
the theorem "the parser accepts exactly the JSON texts of RFC 8259" its content: had the grammar
been stated in terms of the library's `JsonNumber` or of the parser's combinators, the theorem
would hold by construction and say nothing. The library is the only one of the three objects that
is executed, whereas the specification and the proofs are never run. Finally, the specification
is independent of the implementation in the other direction as well: it could serve to verify a
different JSON library without change.

## Why the tests of the specification are kept apart

Since the specification is the part that must be believed rather than proved, the only means of
gaining confidence in it is to confront it with an external authority. The modules
`JsonLibVerif.SpecTests.*` do this. Their corpus is the `test_parsing` directory of the
JSONTestSuite, three hundred and twenty files whose names begin with `y_` for texts that every
conforming parser must accept, `n_` for texts it must reject, and `i_` for texts whose treatment
the RFC leaves to the implementation. A command in `Command.lean` reads the directory at
elaboration time and generates one theorem per file, stating that the text is, or is not, a JSON
text according to the grammar; each theorem is proved by `decide`, which runs the decision
procedure `check` in the kernel, a procedure that `JsonLibVerif.Grammar.Sound` and
`JsonLibVerif.Grammar.Complete` prove sound and complete against the grammar. For the `i_` files
the table `Expected.lean` records the outcome that the formalised grammar gives in liberal and,
where meaningful, in strict mode, so that the two modes of the specification are exercised
against real texts.

Three considerations keep these modules apart from the grammar, in the verification package
rather than beside the specification.

- They test the specification and do not belong to it. Their subject is the grammar, their
  authority is the test suite's expectations, and they import the grammar and its proofs alone; a
  reader auditing the specification should not have to read them, and a failure in them indicates
  a defect in the specification or in the corpus, not in the implementation.
- Their cost is of a different order. Deciding validity of three hundred texts inside the kernel
  needs the heartbeat limit removed and the recursion depth raised a hundredfold, and the proofs
  are divided over sixteen modules so that each fits in memory; a build of the library would be
  slowed unacceptably were the tests included in it.
- They contain a metaprogram and vendored data. The generating command is elaborator code, and
  the corpus is third-party material under its own licence, fetched by
  `scripts/fetch_json_test_suite.sh` of the verification package and accompanied by `LICENSE`
  and a record of the commit; neither belongs in a library of definitions.

## Why two packages

A Lake package's dependencies are transitive and cannot be made optional: whoever requires a
package requires, through it, everything that the package requires. The proofs need Batteries
today and may need Mathlib tomorrow, whereas the library needs nothing beyond the toolchain. Were
the two in one package, every user of the parser would have Batteries, and later Mathlib, added
to their workspace, whether or not they imported a single theorem. The library is therefore a
package of its own, `JsonLib`, requiring nothing, and the verification a second package,
`JsonLibVerif`, requiring `JsonLib` by a relative path and Batteries. Both live in this
repository, in the directories `json_lib` and `json_lib_verif`, and either may be required from
the repository by naming its directory (`subDir`). The usage examples live in the verification
package too, because they are checks (`#guard`) rather than library code, and because the
library package should contain nothing that is evaluated at compile time.

The module names follow the packages: `JsonLib.*` in the base, `JsonLibVerif.*` in the
verification. The Lean namespaces are older than the division and were kept: `JsonLib` for the
library, `Grammar` for the specification and its proofs, `Verif` for the theorems about the
library, `SpecTests` for the corpus theorems, `Examples` for the examples.

## The import relation

In sum, the import relation is a small directed graph. Within `JsonLib`, the grammar modules and
the library modules point to nothing in the repository and not to each other. Within
`JsonLibVerif`, `JsonLibVerif.Grammar` points to the grammar modules; `JsonLibVerif.Theorems` and
the modules beneath it point to the library, to the grammar and to its proofs;
`JsonLibVerif.SpecTests` points to the grammar's completeness proofs alone; and
`JsonLibVerif.Examples` points to the library alone. The trusted part is the grammar;
`JsonLibVerif.SpecTests` is the evidence for it; and the theorems are the part that needs no
trust at all.
