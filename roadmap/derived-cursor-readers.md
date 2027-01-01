# Derived cursor readers

**Planned investigation.** Can users get the speed of a hand-written cursor reader for predictable records with
`deriving FromJson` alone?

The [existing derivation](../json_lib/JsonLib/Deriving.lean) already generates a proved reader that can decode a record
directly from bytes. It tries the next expected field first. The [experimental cursor](../json_lib/JsonLib/Internal/Cursor.lean)
lets a caller write a more specialised sequence of field checks and reads. The [con-leche results](../bench/results/followup-con-leche-swap/report.md)
motivate the experiment. They do not measure the gain over the existing derived reader on the same records.

## Experiment

1. Start with flat, non-recursive structures with required fields and distinct, unescaped names. Generate the cursor
   from the same field information as the ordinary reader. Have the generator handle separators and check that the
   options permit the fast path. Keep the existing reader for unsupported types and options. On any mismatch, retry
   with the existing reader so that it reports errors as usual.
2. Compare the current derived reader, a hand-written cursor and the generated cursor on identical inputs. Measure
   complete decoding, including fallback. Try records in the expected order, shuffled and escaped names, missing,
   extra and repeated fields, and malformed input near the end. Count how often the cursor succeeds. Check the cost
   of trying the cursor before a reader that may itself fall back to the index.
3. Generate a proof alongside each reader. Show that every successful cursor read yields the same whole record as
   the ordinary decoder. Prove that the combined path preserves the result of `fromBytes?`, including errors, for
   every input and option. Use the [cursor laws](../json_lib_verif/JsonLibVerif/Cursor.lean) and the existing derived
   reader proofs. Start with whole inputs. Reading a line in place also needs the [proof for a line inside a larger
   buffer](missing-proofs.md).
4. If the results justify extending the generator, consider optional fields, defaults, renamed fields and nested
   records. Use the [application evaluation](application-evaluation.md) to check the effect on a real workload.

## Done when

Record the decision and the evidence. Before enabling the optimisation, review the generated proofs and request
[controlled measurements](../.github/ISSUE_TEMPLATE/precise-benchmark.md) of elapsed time and peak memory in both
the all-Lean and `cRoutines` builds. Include build time and binary size. Set thresholds for worthwhile gains and
acceptable regressions before the runs. If the gain over the existing reader does not justify the costs, record
the findings in the [trials](../docs/trials/README.md).
