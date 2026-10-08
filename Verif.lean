/-
`Verif`: the verification of the JSON parser and compact printer of `JsonLib` against the
specification `Grammar`. The proofs were first developed for Lean core's `Lean.Data.Json` (on a
patched toolchain, branch `core`); `JsonLib` declares the same functions with the same bodies,
using `partial_fixpoint` and well-founded recursion so that they have defining equations.
-/
module

public import Verif.Basic
public import JsonLib.TreeMapWf
public import Verif.Json.Value
public import Verif.Parsec.WP
public import Verif.Parsec.Rest
public import Verif.Parser.Number
public import Verif.Parser.String
public import Verif.Parser.Value
public import Verif.Printer.Escape
public import Verif.Printer.Compress
public import Verif.Printer.Number
public import Verif.Printer.Text
public import Verif.Theorems

@[expose] public section

