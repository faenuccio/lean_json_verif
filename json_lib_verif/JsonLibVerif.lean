/-
`JsonLibVerif`: the verification of the JSON parser and compact printer of `JsonLib` against the
specification `JsonSpec`. The proofs were first developed for Lean core's `Lean.Data.Json`
(on a patched toolchain, branch `core`); `JsonLib` declares the same functions with the same
bodies, using `partial_fixpoint` and well-founded recursion so that they have defining equations.

Everything in this package is imported here. The specification itself, with the proofs about its
checker and the corpus theorems, is the separate package `JsonSpec` (directory `json_spec`).
The Lean namespaces are `Verif` (the theorems about the library) and `Examples`; a few lemmas
about the grammar that the parser proofs need are added to the namespace `JsonSpec`.
-/
module

public import JsonLibVerif.Basic
public import JsonLib.TreeMapWf
public import JsonLibVerif.Json.Value
public import JsonLibVerif.Parsec.WP
public import JsonLibVerif.Parsec.Rest
public import JsonLibVerif.Parser.Number
public import JsonLibVerif.Parser.String
public import JsonLibVerif.Parser.Value
public import JsonLibVerif.Printer.Escape
public import JsonLibVerif.Printer.Compress
public import JsonLibVerif.Printer.Number
public import JsonLibVerif.Printer.Text
public import JsonLibVerif.Theorems
public import JsonLibVerif.Bytes
public import JsonLibVerif.Tests
public import JsonLibVerif.Examples

@[expose] public section
