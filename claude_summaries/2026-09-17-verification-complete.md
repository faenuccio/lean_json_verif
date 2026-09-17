# Summary — 2026-09-17: verification plan complete

Branch: `scratch`.

The verification plan is complete. Here's a summary of what was delivered.

**Documentation (Part A).** `JsonImpl/README.md` explains every difference between the copy and
the toolchain, `scripts/diff_copy.sh` regenerates the diff, and `JsonImpl/toolchain.diff` is
checked into the repo and verified in CI. The acronym ABNF is now expanded at first use
throughout.

**The five main theorems, all proved with no `sorry`:**
- **T1/T1'** — the parser accepts exactly the JSON texts within its limits and rejects
  everything else.
- **T2** — the parser succeeds on every valid JSON text within those limits.
- **T3** — on the strict grammar, the parsed value matches the text's denotation.
- **T4** — the printer always writes valid JSON denoting the original datum.
- **T5** — printing then parsing recovers an equivalent value.

Each depends only on the three standard axioms of Lean's logic, confirmed by `#print axioms`.

**Spec-only results.** S1 (the strict grammar is unambiguous) and S5 (JSON validity is
decidable) were proved via a new verified checker in `JsonSpec/Decide`, closing two of the four
open items noted at the very start of the conversation that produced this work.

**JsonSpecTests**, a new library requested partway through the work: 313 theorems generated from
the JSONTestSuite corpus, each proved by `decide` through the verified checker.

**A genuine bug found in Lean core**, documented in `FINDINGS.md`: printing certain small
numbers (e.g. `0.00000000000`) produces `0.e-1`, which is not valid JSON and which Lean's own
parser rejects. The printer theorems here carry a hypothesis that rules this out, and that
hypothesis is proved necessary, not just convenient.

Every verification check passes: `lake build`, the copy-fidelity script, the toolchain-diff
check, and the differential tests against both corpora. Ninety-plus commits of subagent work
were consolidated into eleven clean commits on `scratch`, ready for review before merging to
`master`.
