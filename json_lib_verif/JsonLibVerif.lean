/-
`JsonLibVerif`: the verification of the JSON parser and compact printer of `JsonLib` against the
specification `JsonSpec`. The proofs were first developed for Lean core's `Lean.Data.Json`
(on a patched toolchain, branch `core`); `JsonLib` declares the same functions with the same
bodies, using `partial_fixpoint` and well-founded recursion so that they have defining equations.

The theorems are in `JsonLibVerif.Theorems`, and for texts in bytes in `JsonLibVerif.Theorems.Bytes`; the
definitions in which they are stated in `JsonLibVerif.Definitions`, and the proofs in
`JsonLibVerif.Proofs.*`. Everything in this package is imported here. The specification itself, with the
proofs about its checker and the corpus theorems, is the separate package `JsonSpec` (directory
`json_spec`).
The Lean namespaces are `Verif` (the theorems about the library) and `Examples`. Definitions and facts about the types
of the library are added to its namespace `JsonLib`, and the calculus for parsers to `Std.Internal.Parsec`. Nothing is
added to the namespace `JsonSpec`: what is true of every library is proved in that package.
-/
module

public import JsonLib.TreeMapWf
public import JsonLibVerif.Definitions
public import JsonLibVerif.Proofs.Definitions
public import JsonLibVerif.Proofs.Limits
public import JsonLibVerif.Proofs.Parsec.WP
public import JsonLibVerif.Proofs.Parsec.Rest
public import JsonLibVerif.Proofs.Parser.Number
public import JsonLibVerif.Proofs.Parser.String
public import JsonLibVerif.Proofs.Parser.Value
public import JsonLibVerif.Proofs.Printer.Escape
public import JsonLibVerif.Proofs.Printer.Compress
public import JsonLibVerif.Proofs.Printer.Number
public import JsonLibVerif.Proofs.Printer.Text
public import JsonLibVerif.Proofs.Conformance
public import JsonLibVerif.Theorems
public import JsonLibVerif.Theorems.Bytes
public import JsonLibVerif.Tests
public import JsonLibVerif.Examples

@[expose] public section
