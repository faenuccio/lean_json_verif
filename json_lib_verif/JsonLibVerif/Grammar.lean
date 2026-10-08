/-
`JsonLibVerif.Grammar`: the proofs about the grammar `JsonLib.Grammar`: the soundness and the
completeness of its checker `Grammar.check` (results S1 and S5 of `JsonLib/Grammar/README.md` in
the package `json_lib`: the decidability of validity and the unambiguity of the strict grammar),
and a few example derivations checked at compile time. The Lean namespace is `Grammar`, as in the
base package.
-/
module

public import JsonLibVerif.Grammar.Sound
public import JsonLibVerif.Grammar.Complete
public import JsonLibVerif.Grammar.Examples

@[expose] public section
