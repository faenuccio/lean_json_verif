/-
`JsonSpecTests`: standard JSON test corpora together with generated theorems stating that each
text is, or is not, a JSON text according to `JsonSpec`, the formalisation of RFC 8259 (Request
for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"). See
`JsonSpecTests/README.md`.

The command below reads `JsonSpecTests/corpus/` at elaboration time and generates one theorem per
file (`JsonSpecTests/Command.lean`), with the expected outcomes of `JsonSpecTests/Expected.lean`.
-/
import JsonSpecTests.Expected
import JsonSpecTests.Command

-- Each theorem is proved by `decide`, which evaluates the decision procedure `JsonSpec.check`
-- in the kernel; it is a decision procedure for validity because `JsonSpec.Decide.Sound` and
-- `JsonSpec.Decide.Complete` prove it sound and complete. The limits below are raised because
-- the evaluation recurses once per character of the text.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
json_spec_tests "JsonSpecTests/corpus" by decide
