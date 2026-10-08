/-
`Grammar`: the inherent notion of JSON according to RFC 8259, independent of any
implementation. See `Grammar/README.md` for the correspondence between the definitions and the
productions of the RFC.
-/
module

public import Grammar.Basic
public import Grammar.Value
public import Grammar.Chars
public import Grammar.Number
public import Grammar.Grammar
public import Grammar.Weakening
public import Grammar.Examples
public import Grammar.Decide
public import Grammar.Decide.Sound
public import Grammar.Decide.Complete

@[expose] public section

