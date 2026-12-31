# Application evaluation

**Planned.** Find out how easily existing Lean tools can adopt JsonLib and whether they can keep or improve their end-to-end
performance. For each tool, record the integration effort, behaviour on real inputs, elapsed time and peak memory.

## Integration and correctness

Pin the upstream revision and start with the smallest idiomatic change at its JSON boundary. Keep the existing wire format,
application types, validation and error behaviour. Use typed decoding where it fits, `Doc` where the caller only needs part of a
document, or a `Lean.Json` bridge where existing decoders make that the simplest migration. Keep conversion costs in the
measurement. If a second implementation avoids a costly bridge, report its performance and extra integration work separately.

Run upstream tests and compare application outputs on the same fixtures, including rejected inputs. Check the policies each
caller depends on, such as repeated names, numeric bounds, missing fields and error recovery. Record any differences and explain
what the downstream project would need to change. For proof checkers, record which guarantees and trusted components change with
the reader. Agreement on fixtures is evidence about behaviour. Any claim that the swap preserves a proof needs its own
justification.

## Candidates

| Tool | Integration point and workload |
|---|---|
| [con-leche](https://github.com/leanprover/con-leche) | Start with the existing controlled trials. With JsonLib's routines in C the reader is at parity with upstream; all in Lean it is +1.51 % slower on `init-prelude` and +0.57 % on `grind-ring-5` ([#239](../bench/results/followup-con-leche-fits/report.md)). With the [reader swapped alone](../bench/results/followup-con-leche-swap/report.md), the gap on `init-prelude` is half reader and half the program around it. Compare the whole checker's verdict, time and peak RSS on the same exports, with con-leche's benchmark scripts or the existing diagnostic builds. Reuse the results where they answer the question and rerun for a changed integration or a new workload. |
| [LeanExport](https://github.com/leanprover/lean4/pull/16946) | Since this pull request, Lean core's export reader uses a verified scanner and no longer `Lean.Json`. Compare with that scanner on the same pinned export schema and inputs. Check decoded declarations and the whole checker verdict. Use the older generic reader as an additional baseline only if both readers can be compared on the same format, policies and workload. |
| [Pantograph](https://github.com/leanprover/Pantograph/blob/6479c9bb8ce67e94b24ffba57f59633b3da9b344/Main.lean#L17-L54) | Replay a warm interactive session with both request forms, inexpensive commands and representative proof requests. Compare responses and recovery after a malformed request. |
| [Lean community REPL](https://github.com/leanprover-community/repl/blob/2fcea87375902135ed734335dfbe21f2025ce548/REPL/Main.lean#L369-L437) | Replay sessions with blank-line-framed requests. Preserve decoder precedence and defaults. Compare response agreement and latency by request class. |
| [doc-gen4](https://github.com/leanprover/doc-gen4/blob/d419356b254f443bf2d82e33da6b5b9f09325965/DocGen4/Output.lean#L195-L247) | Read the same corpus of cached per-module JSON files and rebuild the declaration index. Compare the completed index, elapsed time and peak RSS. |
| [Verso](https://github.com/leanprover/verso) | Start with [cached code highlights](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso/Verso/Code/External/Files.lean#L74-L90) or [cross-reference data](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/multi-verso/MultiVerso.lean#L398-L413). Check the affected output and measure a full documentation build on pinned inputs. |
| [Lake](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/lake/Lake/Config/Cache.lean#L48-L118) | Load JSON Lines cache metadata from fixed package snapshots. Compare resulting mappings and diagnostics against current upstream. Measure the complete load at several realistic sizes. |
| [Mathlib cache](https://github.com/leanprover-community/mathlib4/blob/b5d6a12f76ab981adb878bb0dd9067d254ee5ece/Cache/Requests.lean#L697-L730) | Replay recorded curl transfer reports offline. Compare classifications, counts and decompression batches. Report offline replay and any live transfer timings separately. |
| [Import Graph](https://github.com/leanprover-community/import-graph/blob/f056aa77bfb9d33973444dc50bde42e58afbdc39/ImportGraph/WorkspaceModel/Summary/Get.lean#L13-L62) | Read representative workspace summaries through the existing helper or cache path. Compare the resulting graph and the time and memory of the operation that uses it. |

Start with the existing con-leche evidence, an interactive pilot in Pantograph and a bulk pilot in doc-gen4. Once the pilots
establish the fixtures and measurement procedure, the other integrations can proceed independently.

## Measurement and review

Pin the project, JsonLib and adapter revisions, toolchain, build flags and fixture versions. Record which runs use pure Lean or
`cRoutines`. Measure total elapsed time and peak RSS for the named operation. For interactive tools, also measure median and
95th-percentile request latency in warm sessions. Use phase timings when they help explain a result. Compare on the same machine
with interleaved repetitions and report the spread. Agree on a practically meaningful slowdown for each workload before running
it and use the measurement uncertainty to decide whether the result supports a conclusion.

Use approximate local comparisons to guide integration choices. Request controlled runs through the
[precise benchmark issue template](../.github/ISSUE_TEMPLATE/precise-benchmark.md) for conclusions that need them. Each request
specifies the pinned builds and fixtures, exact commands, metrics, stopping rule and results destination. By default the results
come back as a separate pull request with the raw data and a short report under `bench/results/`. Follow the
[benchmark procedure](../bench/README.md) and have the integration and results independently reviewed. Record progress and
decisions in [issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). Use public fixtures and omit private setup
details from issues and artifacts.

## Done when

Every candidate has a short, reproducible assessment covering the patch size and any adapters, the behaviour checks and the
performance result with its uncertainty. Record the specific blocker for any candidate that could not be tested or adopted. Use
the findings to decide which integrations are worth proposing upstream and which library changes would make adoption easier.
