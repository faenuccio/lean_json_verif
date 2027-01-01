# Documentation of `lean_json_verif`

This directory holds the documents that explain the project, as distinct from the Lean sources
and from the READMEs of the individual libraries. It is divided into five parts, each with its own
index.

* [`documentation/`](documentation/index.md) contains explanations of the notions, the structure
  and the design of this project: what a definition means, why the libraries are divided as they
  are, why a representation was chosen. Its files are listed in
  [`documentation/index.md`](documentation/index.md).
* [`findings/`](findings/index.md) contains facts established, in the course of the verification of the earlier library,
  about the implementation of JSON in the Lean core library (`Lean.Data.Json`): defects and other
  behaviour of Lean's own code, reproduced against the toolchain. Its files are listed in
  [`findings/index.md`](findings/index.md).
* [`proposals/`](proposals/index.md) contains designs, with their alternatives and open decisions: for
  work not yet done, and that of the present library, which has been carried out. Its files are listed in [`proposals/index.md`](proposals/index.md).
* [`trials/`](trials/README.md) records the ideas for speed that were built, measured and not adopted: one file for each, with
  its evidence and what would make it worth trying again. Its files are listed in [`trials/README.md`](trials/README.md).
* [`reports/`](reports/index.md) contains write-ups of the project for readers outside it, each fixed at the date it gives.
  Its files are listed in [`reports/index.md`](reports/index.md).

Beside them, [`blog-draft.md`](blog-draft.md) collects notes for a post about the project.

The Lake packages of the repository are described in their READMEs:
[`json_lib/README.md`](../json_lib/README.md) (the library `JsonLib`),
[`json_spec/README.md`](../json_spec/README.md) (the specification `JsonSpec`), with
[`json_spec/JsonSpec/README.md`](../json_spec/JsonSpec/README.md) for the correspondence with
the RFC, [`json_spec/RFC8259-COVERAGE.md`](../json_spec/RFC8259-COVERAGE.md) for what is and is not
formalised of each statement of the RFC, and
[`json_spec/JsonSpec/Tests/README.md`](../json_spec/JsonSpec/Tests/README.md) for the tests. The theorems about the library are explained in the README of the library, and stated in
[`json_lib_verif/ChallengeLib.lean`](../json_lib_verif/ChallengeLib.lean). The root [`README.md`](../README.md) explains how to require each
package.

[`site/`](site/build.sh) is not a document but the Lake package that builds the documentation site: the guarantees, rendered by
Verso, and the API reference, made by doc-gen4. `bash docs/site/build.sh` builds it.

## Rules for adding a document

1. A file of `documentation/` is named by its subject, a file of `findings/` by the behaviour it
   records; no file name contains a date, dates being given, where relevant, in the text. The exception is `reports/`:
   a report is not updated after publication, so its file is named by its month, as `report-YYYY-MM.md`.
2. A new explanation is added as a section of the existing file on its subject when there is one;
   a new file is created only for a subject that no existing file treats.
3. Every new file is entered in the `index.md` of its directory in the same commit.
4. When a document explains a Lean source file, the module docstring of that file points to it.
