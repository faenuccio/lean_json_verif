# The rationale for the four libraries of the repository

*Question (17 September 2026).* Explain the rationale for having four folders: `JsonImpl`,
`JsonGrammar`, `JsonSpecTests` and `LeanJsonVerif`.

The rationale is that a verification involves three objects of different standing, and a fourth
arises from the question of how the standard itself is to be trusted. Each library corresponds to
one of these, and the import relation between them records their standing exactly.

## The three objects of a verification

A verification has a subject, a standard, and a proof that the subject meets the standard.
`JsonImpl` is the subject: the parser and the printers, textually identical to the toolchain
apart from the termination annotations and the one recorded change to `render`, together with
the order-theoretic instances that the re-declarations need. `JsonGrammar` is the standard: the
grammar of RFC 8259 as derivation relations, the values, and the equivalences. `LeanJsonVerif`
is the proof: the theorems relating the two. The imports make the separation enforceable rather
than merely conventional. `JsonGrammar` imports nothing of `Lean.Data.Json` and nothing of
`JsonImpl`; `JsonImpl` imports nothing of `JsonGrammar`; `LeanJsonVerif` imports both.
Consequently the specification cannot borrow a notion from the implementation, and the
implementation cannot be shaped by the specification.

The separation matters because the three objects are trusted in different ways. A reader who
wishes to believe the final theorems must read and accept the specification, since no proof can
show that a formalisation matches the prose of an RFC; must be satisfied that the copy is the
toolchain's code, which is a matter of textual comparison and not of proof; and need not read
the proofs at all, since the kernel checks them. Putting the specification in a library that
mentions no parser is what gives the theorem "the parser accepts exactly the JSON texts of
RFC 8259" its content: had the grammar been stated in terms of `Lean.JsonNumber` or of the
parser's combinators, the theorem would hold by construction and say nothing. Putting the copy in
a small library of its own is what makes its fidelity auditable: `scripts/check_copy.py` and the
recorded `toolchain.diff` compare that directory alone against the toolchain, and the
differential executable links the copy without any proof. The copy is also the only one of the
four that is executed, whereas the specification and the proofs are never run. Finally, the
specification is independent of the implementation in the other direction as well: it could
serve to verify a different JSON library without change.

## Why the tests of the specification form a fourth library

Since the specification is the part that must be believed rather than proved, the only means of
gaining confidence in it is to confront it with an external authority. `JsonSpecTests` does
this. Its corpus is the `test_parsing` directory of the JSONTestSuite, three hundred and twenty
files whose names begin with `y_` for texts that every conforming parser must accept, `n_` for
texts it must reject, and `i_` for texts whose treatment the RFC leaves to the implementation. A
command in `Command.lean` reads the directory at elaboration time and generates one theorem per
file, stating that the text is, or is not, a JSON text according to `JsonGrammar`; each theorem is
proved by `decide`, which runs the decision procedure `check` in the kernel, a procedure that
`JsonGrammar.Decide.Sound` and `JsonGrammar.Decide.Complete` prove sound and complete against the
grammar. For the `i_` files the table `Expected.lean` records the outcome that the formalised
grammar gives in liberal and, where meaningful, in strict mode, so that the two modes of the
specification are exercised against real texts.

Four considerations make this a separate library rather than a part of `JsonGrammar`.

- It tests the specification and does not belong to it. Its subject is `JsonGrammar`, its
  authority is the test suite's expectations, and it imports `JsonGrammar` alone; a reader auditing
  the specification should not have to read it, and a failure in it indicates a defect in the
  specification or in the corpus, not in the implementation.
- Its cost is of a different order. Deciding validity of three hundred texts inside the kernel
  needs the heartbeat limit removed and the recursion depth raised a hundredfold, so a build of
  the specification alone would be slowed unacceptably were the tests included in it.
- It contains a metaprogram and vendored data. The generating command is elaborator code, and
  the corpus is third-party material under its own licence, fetched by
  `scripts/fetch_json_test_suite.sh` and accompanied by `LICENSE` and a record of the commit;
  neither belongs in a library of definitions and theorems.
- The same corpus serves the implementation through a different channel. The executable
  `lean_json_verif` runs the toolchain's parser and the copy on the same files and reports
  disagreements; there the authority is the toolchain and the subject is the copy. Keeping the
  two uses apart keeps the two questions apart: whether the specification agrees with the
  community's understanding of the RFC, and whether the copy agrees with the toolchain.

In sum, the import relation is a small directed graph: `LeanJsonVerif` points to `JsonGrammar` and
`JsonImpl`; `JsonSpecTests` points to `JsonGrammar`; the executable points to `JsonImpl` and to the
toolchain; and `JsonGrammar` and `JsonImpl` point to nothing in the repository. The trusted part is
`JsonGrammar` and the fidelity of `JsonImpl`; `JsonSpecTests` is the evidence for the first, the
diff and the executable are the evidence for the second, and `LeanJsonVerif` is the part that
needs no trust at all.
