/-
The theorems of the files set apart as heavy (`SpecTests.heavyFiles`): at present
`i_structure_500_nested_arrays.json` alone, whose two theorems (liberal and strict mode) make
`decide` evaluate the checker to depth five hundred in the kernel — 16.5 GB of memory and four
and a half minutes on sixteen cores, whereas the other 311 theorems of the corpus together need
under 2 GB per part.

This module is not imported by `SpecTests.lean` and is therefore not built by `lake build`;
it is checked on demand, on a machine with enough memory, with

  lake build JsonLibVerif.SpecTests.Deep

Its summary declarations are `corpus_heavy`, `strictCorpus_heavy`, `all_cases_heavy` and
`all_cases_strict_heavy`.
-/
module

public import JsonLibVerif.SpecTests.Expected
public import JsonLibVerif.SpecTests.Command
import all Init.Data.Nat.ToString

@[expose] public section

-- Each theorem is proved by `decide`, which evaluates the decision procedure `Grammar.check`
-- in the kernel; the limits are raised because the evaluation recurses once per character.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
json_spec_tests heavy "corpus" by decide
