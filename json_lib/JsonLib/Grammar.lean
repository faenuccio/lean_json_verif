/-
`JsonLib.Grammar`: the inherent notion of JSON according to RFC 8259, independent of any
implementation: values, the grammar as derivation relations with denotations, the equivalence of
values, and the reference checker `Grammar.check`. See `JsonLib/Grammar/README.md` (in the package
directory `json_lib`) for the correspondence between the definitions and the productions of the
RFC. The checker is proved sound and complete, whence validity is decidable, in the package
`JsonLibVerif` (modules `JsonLibVerif.Grammar.Sound` and `JsonLibVerif.Grammar.Complete`).

The Lean namespace is `Grammar`. This module is not imported by the root module `JsonLib`;
import it with `import JsonLib.Grammar`.
-/
module

public import JsonLib.Grammar.Basic
public import JsonLib.Grammar.Value
public import JsonLib.Grammar.Chars
public import JsonLib.Grammar.Number
public import JsonLib.Grammar.Grammar
public import JsonLib.Grammar.Weakening
public import JsonLib.Grammar.Decide

@[expose] public section
