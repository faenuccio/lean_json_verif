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

-- The proof term becomes `by decide` once `JsonSpec.Decide` provides the instances
-- `Decidable (JsonSpec.IsJsonText L cs)` and `Decidable (∃ v, JsonSpec.JsonText m L cs v)`
-- (phase E-d of the plan). Until then the theorems are admitted with `sorry`.
json_spec_tests "JsonSpecTests/corpus" sorry
