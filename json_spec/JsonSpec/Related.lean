/-
# Definitions beside the specification

The specification is in `JsonSpec.Spec`, and no definition of it uses the files of the directory
`JsonSpec/Related/`. These contain definitions, without proofs, that occur in theorems about the
specification. To understand such a theorem one has to read the definitions that its statement names; to
know what the specification says, none of them.

Second views of what the specification says, each proved to agree with it:

* `JsonSpec.Related.Abnf`: the grammar of RFC 8259 (Request for Comments 8259) transcribed line by line in
  its own notation, without meanings. It is a check on the grammar of `JsonSpec.Spec.Rfc8259`: both admit the same
  texts, so the meanings do not change which texts are valid (`isJsonText_iff_abnf`). It need not be read.
* `JsonSpec.Related.StrictReading`: the strict reading without reference to a policy (`strictText_iff`).
* `JsonSpec.Related.Strings`: what the prose of the RFC says about escaping (§7) and about the comparison of
  strings (§8.3).
* `JsonSpec.Related.Utf8`: the grammar of RFC 3629 for the bytes that are valid in UTF-8, the 8-bit Unicode
  Transformation Format (`Rfc3629.utf8Octets_iff`).
* `JsonSpec.Related.Numerals`: the numbers that a content contains, by which the function that finds the numbers
  of a text is checked (`numerals_denote`).

Advice of the RFC, which is not part of the grammar:

* `JsonSpec.Related.Interoperability`: the numbers on which implementations agree (§6). Rounding to the format
  binary64, which a parser or a generator may name in its declaration (`RoundsToBinary64`), is in
  `JsonSpec.Spec.Binary64`, since RFC 8785 requires it; this file imports it.
-/
module

public import JsonSpec.Related.Abnf
public import JsonSpec.Related.StrictReading
public import JsonSpec.Related.Strings
public import JsonSpec.Related.Utf8
public import JsonSpec.Related.Numerals
public import JsonSpec.Related.Interoperability

@[expose] public section
