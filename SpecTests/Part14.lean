/-
Part 14 of 16 of the generated theorems of `SpecTests`: the tested files of the corpus whose
index in the sorted list of tested files is congruent to 13 modulo 16. The parts together
cover the corpus exactly once; `SpecTests.lean` assembles the lists and the summary theorems
of the whole corpus from theirs, and explains why the corpus is divided.
-/
module

public import SpecTests.Expected
public import SpecTests.Command
import all Init.Data.Nat.ToString

@[expose] public section

-- Each theorem is proved by `decide`, which evaluates the decision procedure `Grammar.check`
-- in the kernel; it is a decision procedure for validity because `Grammar.Decide.Sound` and
-- `Grammar.Decide.Complete` prove it sound and complete. The limits below are raised because
-- the evaluation recurses once per character of the text.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
json_spec_tests part 14 of 16 "SpecTests/corpus" by decide
