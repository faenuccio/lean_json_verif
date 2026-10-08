# Documentation of `lean_json_verif`

This directory holds the documents that explain the project, as distinct from the Lean sources
and from the READMEs of the individual libraries. It is divided into two parts, each with its own
index.

* [`documentation/`](documentation/index.md) contains explanations of the notions, the structure
  and the design of this project: what a definition means, why the libraries are divided as they
  are, why a representation was chosen. Its files are listed in
  [`documentation/index.md`](documentation/index.md).
* [`findings/`](findings/index.md) contains facts established, in the course of the verification,
  about the implementation of JSON in the Lean core library (`Lean.Data.Json`): defects and other
  behaviour of Lean's own code, reproduced against the toolchain. Its files are listed in
  [`findings/index.md`](findings/index.md).

The repository holds two Lake packages, described in their READMEs:
[`json_lib/README.md`](../json_lib/README.md) (the library `JsonLib`), with
[`json_lib/JsonLib/Grammar/README.md`](../json_lib/JsonLib/Grammar/README.md) for the
specification, and [`json_lib_verif/README.md`](../json_lib_verif/README.md) (the verification,
with its main theorems), with
[`json_lib_verif/JsonLibVerif/SpecTests/README.md`](../json_lib_verif/JsonLibVerif/SpecTests/README.md)
for the test corpus. The root [`README.md`](../README.md) explains how to require either package.

## Rules for adding a document

1. A file of `documentation/` is named by its subject, a file of `findings/` by the behaviour it
   records; no file name contains a date, dates being given, where relevant, in the text.
2. A new explanation is added as a section of the existing file on its subject when there is one;
   a new file is created only for a subject that no existing file treats.
3. Every new file is entered in the `index.md` of its directory in the same commit.
4. When a document explains a Lean source file, the module docstring of that file points to it.
