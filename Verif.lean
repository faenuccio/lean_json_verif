/-
`JsonVerif`: the verification of the JSON parser and compact printer of `JsonLib` against the
specification `JsonGrammar`. The proofs were first developed for Lean core's `Lean.Data.Json` (on a
patched toolchain, branch `core`); `JsonLib` declares the same functions with the same bodies,
using `partial_fixpoint` and well-founded recursion so that they have defining equations.
-/
module

public import JsonVerif.Basic
public import JsonLib.TreeMapWf
public import JsonVerif.Json.Value
public import JsonVerif.Parsec.WP
public import JsonVerif.Parsec.Rest
public import JsonVerif.Parser.Number
public import JsonVerif.Parser.String
public import JsonVerif.Parser.Value
public import JsonVerif.Printer.Escape
public import JsonVerif.Printer.Compress
public import JsonVerif.Printer.Number
public import JsonVerif.Printer.Text
public import JsonVerif.Theorems

@[expose] public section

