/-
Part 15 of 16 of the generated theorems of `JsonSpecTests`: the tested files of the corpus whose
index in the sorted list of tested files is congruent to 14 modulo 16. The parts together
cover the corpus exactly once; `JsonSpecTests.lean` assembles the lists and the summary theorems
of the whole corpus from theirs, and explains why the corpus is divided.
-/
module

public import JsonSpecTests.Expected
public import JsonSpecTests.Command
import all Init.Data.Nat.ToString

@[expose] public section

-- Each theorem is proved by `decide`, which evaluates the decision procedure `JsonGrammar.check`
-- in the kernel; it is a decision procedure for validity because `JsonGrammar.Decide.Sound` and
-- `JsonGrammar.Decide.Complete` prove it sound and complete. The limits below are raised because
-- the evaluation recurses once per character of the text.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
json_spec_tests part 15 of 16 "JsonSpecTests/corpus" by decide
