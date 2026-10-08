/-
`JsonLibVerif`: the verification of the JSON parser and compact printer of `JsonLib` against the
specification `JsonLib.Grammar`. The proofs were first developed for Lean core's `Lean.Data.Json`
(on a patched toolchain, branch `core`); `JsonLib` declares the same functions with the same
bodies, using `partial_fixpoint` and well-founded recursion so that they have defining equations.

Everything in this package is imported here, except `JsonLibVerif.SpecTests.Deep`, whose two
theorems need 16.5 GB of memory; it is built on demand with `lake build JsonLibVerif.SpecTests.Deep`.
The Lean namespaces are `Grammar` (the proofs about the grammar), `Verif` (the theorems about
the library), `SpecTests` (the corpus theorems) and `Examples`.
-/
module

public import JsonLibVerif.Grammar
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
public import JsonLibVerif.SpecTests
public import JsonLibVerif.Examples

@[expose] public section
