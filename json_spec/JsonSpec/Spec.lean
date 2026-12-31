/-
# The specification: everything that has to be believed, and nothing else

The directory `JsonSpec/Spec/` contains the definitions of the specification of JSON according to RFC 8259 (Request
for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"), of JSON Pointer according to
RFC 6901, of the JSON Canonicalization Scheme according to RFC 8785, and of JSON Merge Patch according to RFC 7396,
with their explanations and without proofs. Whoever has read these files, in the order below, knows what the
specification says, and has read everything in this package that has to be believed. No theorem can show that
definitions say what the RFCs say; a reader has to compare them.

What a JSON text says:

1. `JsonSpec.Spec.Decimal`: the numbers that occur in JSON texts;
2. `JsonSpec.Spec.Utf16`: UTF-16 code units, of which the strings consist;
3. `JsonSpec.Spec.Content`: the type of what a text says;
4. `JsonSpec.Spec.Rfc5234`: the notation of ABNF (RFC 5234) in which the grammars are written, and which texts
   match it;
5. `JsonSpec.Spec.Rfc8259`: **the grammar of the RFC, and beside each rule what it means** (§2 to §7);
   `JsonText`. This is the file to compare with the RFC.

What software makes of it:

6. `JsonSpec.Spec.Value`: the type of ordinary values, and when two are equivalent;
7. `JsonSpec.Spec.Policy`: what is done with lone surrogates and repeated names; `HasValue`.

What a sequence of bytes says:

8. `JsonSpec.Spec.Bytes`: the encoding in UTF-8, the 8-bit Unicode Transformation Format, and the byte order
   mark (§8.1); `JsonBytes`, `HasValueBytes`.

What parsers and generators are:

9. `JsonSpec.Spec.Treatment`: what software returns for a text, as a content;
10. `JsonSpec.Spec.Limits`: the limits that an implementation may set (§9);
11. `JsonSpec.Spec.Conformance`: conforming parsers (§9) and generators (§10); `Parser.Conforms`,
    `Generator.Conforms`.

Standards built on JSON:

12. `JsonSpec.Spec.Rfc6901`: JSON Pointer (RFC 6901), its grammar with the meaning of each rule, and the evaluation
    of a pointer in what a text says; `JsonPointer`, `Rfc6901.Evaluates`. This is the file to compare with that RFC.
13. `JsonSpec.Spec.Binary64`: the finite numbers of the format IEEE 754 binary64, and rounding to them;
    `IsBinary64`, `RoundsToBinary64`.
14. `JsonSpec.Spec.Rfc8785`: the JSON Canonicalization Scheme (RFC 8785): the canonical text of a value, with its
    numbers as ECMAScript writes them; `Rfc8785.Canonical`, `Rfc8785.NumberText`. This is the file to compare with that
    RFC.
15. `JsonSpec.Spec.Rfc7396`: JSON Merge Patch (RFC 7396): the function `MergePatch` of §2, line by line, on values, with
    the declared choices for what the RFC leaves open (the order of the members, repeated names); `Rfc7396.mergePatch`.
    This is the file to compare with that RFC.

Every file uses only files that precede it. A few of the docstrings name theorems, which are proved in
`JsonSpec/Proofs/`; the main ones are collected in `JsonSpec.Theorems`. Those named `Warnings.…` are in
`JsonSpec/Tests/Warnings.lean`: they show what the definitions do not exclude.

To understand a theorem about a particular program, a reader also has to read what it supplies: its declaration and its
`view`, and what they name (`RoundsToBinary64`, for instance, is in `JsonSpec.Spec.Binary64`).

`JsonSpec.Related` contains definitions on which nothing here depends: a second transcription of the grammar,
without meanings, as a check on the first, and advice of the RFC. `JsonSpec.Relations` contains the grammar once
more, as relations that are convenient in proofs; they are proved to say the same (`jsonText_iff`). Importing this
module brings neither of them, nor the checker, nor any proof.
-/
module

public import JsonSpec.Spec.Decimal
public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Rfc5234
public import JsonSpec.Spec.Rfc8259
public import JsonSpec.Spec.Value
public import JsonSpec.Spec.Policy
public import JsonSpec.Spec.Bytes
public import JsonSpec.Spec.Treatment
public import JsonSpec.Spec.Limits
public import JsonSpec.Spec.Conformance
public import JsonSpec.Spec.Rfc6901
public import JsonSpec.Spec.Binary64
public import JsonSpec.Spec.Rfc8785
public import JsonSpec.Spec.Rfc7396

/-!
# Specification definitions

Start with the [JSON grammar and its semantics](JsonSpec/Spec/Rfc8259.html), then see
[parser and writer conformance](JsonSpec/Spec/Conformance.html) for how implementations are compared with the specification.
This module contains definitions. The proofs and executable checker are available through `JsonSpec`.
-/

@[expose] public section
