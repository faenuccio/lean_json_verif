/-
# The specification: everything that has to be believed, and nothing else

The directory `JsonSpec/Spec/` contains the definitions of the specification of JSON according to RFC 8259
(Request for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"), with their
explanations and without proofs. Whoever has read these files, in the order below, knows what the
specification says, and has read everything in this package that has to be believed. No theorem can show
that definitions say what the RFC says; a reader has to compare the two.

What a JSON text says:

1. `JsonSpec.Spec.Limits`: what a text is, and the limits that software may place on numbers;
2. `JsonSpec.Spec.Decimal`: the numbers that occur in JSON texts;
3. `JsonSpec.Spec.Utf16`: UTF-16 code units, of which the strings consist;
4. `JsonSpec.Spec.Content`: the type of what a text says;
5. `JsonSpec.Spec.Chars`: the grammar of characters, escapes and strings (§7);
6. `JsonSpec.Spec.Number`: the grammar of numbers (§6);
7. `JsonSpec.Spec.Grammar`: the grammar of values, arrays, objects and texts (§2 to §5); `JsonText`.

What software makes of it:

8. `JsonSpec.Spec.Value`: the type of ordinary values, and when two are equivalent;
9. `JsonSpec.Spec.Policy`: what is done with lone surrogates and repeated names; `HasValue`.

What a sequence of bytes says:

10. `JsonSpec.Spec.Bytes`: the encoding in UTF-8, the 8-bit Unicode Transformation Format, and the byte order
    mark (§8.1); `JsonBytes`, `HasValueBytes`.

What parsers and generators are:

11. `JsonSpec.Spec.Treatment`: what software returns for a text, as a content;
12. `JsonSpec.Spec.DeclaredLimits`: the limits that an implementation may set (§9);
13. `JsonSpec.Spec.Conformance`: conforming parsers (§9) and generators (§10); `Parser.Conforms`,
    `Generator.Conforms`.

Every file uses only files that precede it. A few of the docstrings name theorems, which are proved in
`JsonSpec/Proofs/`; the main ones are collected in `JsonSpec.Theorems`.

`JsonSpec.Related` contains definitions on which nothing here depends: the grammar of the RFC transcribed
as it stands, by which the files above can be checked, and advice of the RFC. Importing this module
brings neither the checker nor any proof.
-/
module

public import JsonSpec.Spec.Limits
public import JsonSpec.Spec.Decimal
public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Chars
public import JsonSpec.Spec.Number
public import JsonSpec.Spec.Grammar
public import JsonSpec.Spec.Value
public import JsonSpec.Spec.Policy
public import JsonSpec.Spec.Bytes
public import JsonSpec.Spec.Treatment
public import JsonSpec.Spec.DeclaredLimits
public import JsonSpec.Spec.Conformance

@[expose] public section
