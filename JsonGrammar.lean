/-
`JsonGrammar`: the inherent notion of JSON according to RFC 8259, independent of any
implementation. See `JsonGrammar/README.md` for the correspondence between the definitions and the
productions of the RFC.
-/
module

public import JsonGrammar.Basic
public import JsonGrammar.Value
public import JsonGrammar.Chars
public import JsonGrammar.Number
public import JsonGrammar.Grammar
public import JsonGrammar.Weakening
public import JsonGrammar.Examples
public import JsonGrammar.Decide
public import JsonGrammar.Decide.Sound
public import JsonGrammar.Decide.Complete

@[expose] public section

