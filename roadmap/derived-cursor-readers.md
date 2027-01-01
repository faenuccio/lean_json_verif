# Derived cursor readers

**Planned investigation.** Can users get the speed of a hand-written cursor reader for predictable records with
`deriving FromJson` alone?

The [existing derivation](../json_lib/JsonLib/Deriving.lean) already generates a proved reader that can decode a record
directly from bytes. It tries the next expected field first. The [experimental cursor](../json_lib/JsonLib/Internal/Cursor.lean)
lets a caller write a more specialised sequence of field checks and reads. The [con-leche benchmark](../bench/results/followup-con-leche-swap/report.md)
compared a hand-written cursor with con-leche’s own parser. The open question is how much a generated cursor gains
over JsonLib’s [current compiled path](../json_lib/JsonLib/FromJson.lean) for the same type.

## Experiment

1. Start with flat, non-recursive structures with required fields and distinct, unescaped names. Generate the cursor
   from the same field information as the ordinary reader. Have the generator handle separators and check that the
   options permit the fast path. Keep the existing reader for unsupported types and options. On any mismatch, retry
   with the existing reader so that it reports errors as usual.
2. Compare the current compiled `fromBytes?` with two variants, one using a hand-written cursor and one using
   the generated cursor. Give both the same fallback. Check exact values and errors before timing. Measure
   complete decoding, including fallback. Try records in the expected order, shuffled and escaped names, missing,
   extra and repeated fields, missing commas, trailing data and late syntax errors. Count how often the cursor succeeds. Check the cost
   of trying the cursor before a reader that may itself fall back to the index.
3. Generate a proof alongside each reader. Show that every successful cursor read yields the same whole record as
   the ordinary decoder. Prove that the combined path preserves the result of `fromBytes?`, including errors, for
   every input and option. Use the [cursor laws](../json_lib_verif/JsonLibVerif/Cursor.lean) and the existing derived
   reader proofs. Start with whole inputs. Reading a line in place is proved for every instance (`slice_text`), and typed lines and
   `fromSlice?` use it; what remains is listed in [the missing proofs](missing-proofs.md).
4. If the results justify extending the generator, consider optional fields, defaults, renamed fields and nested
   records. Use the [application evaluation](application-evaluation.md) to check the effect on a real workload.

## Done when

Record the decision and the evidence. Enable the optimisation only after independent proof review and
[controlled measurements](../.github/ISSUE_TEMPLATE/precise-benchmark.md) show a worthwhile gain on a real
workload within agreed regression limits. Set these thresholds before the runs. Measure elapsed time and peak
memory in both the all-Lean and `cRoutines` builds, and report build time and binary size. If the costs outweigh
the gains, record the findings in the [trials](../docs/trials/README.md).
