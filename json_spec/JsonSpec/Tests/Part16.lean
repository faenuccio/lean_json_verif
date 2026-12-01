/-
Part 16 of 16 of the generated theorems of `JsonSpec.Tests`: the tested files of the corpus whose
index in the sorted list of tested files is congruent to 15 modulo 16. The parts together
cover the corpus exactly once; `Tests.lean` assembles the lists and the summary theorems
of the whole corpus from theirs, and explains why the corpus is divided.
-/
module

public import JsonSpec.Tests.Expected
public import JsonSpec.Tests.Command
import all Init.Data.Nat.ToString

@[expose] public section

-- Each theorem is proved by `decide`, which evaluates the decision procedure `JsonSpec.check`
-- in the kernel; it is a decision procedure for validity because `JsonSpec.Sound` and
-- `JsonSpec.Complete` prove it sound and complete. The limits below are raised because
-- the evaluation recurses once per character of the text.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
json_spec_tests part 16 of 16 "corpus" by decide
