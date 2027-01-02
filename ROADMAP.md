# Roadmap

Work on JsonLib that is not done yet. Each item has a file of its own in [`roadmap/`](roadmap/). The file says what the item is,
why it matters, its state, and what would finish it. This page is the index. What is done is recorded in git, in the pull requests
and in [issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). What is not proved is listed in
[`json_lib/README.md`](json_lib/README.md#not-proved). Ideas that were measured and not adopted are in the
[record of trials](docs/trials/README.md).

An item is **planned** if we mean to do it, and **parked** if it waits for something outside our plans: a workload or user that
needs it, or a feature of Lean or its tools that makes it possible. A parked item may never be done. It keeps its evidence so
that whoever takes it up does not start again.

## Planned

| Item | In short |
|---|---|
| [Presentability](roadmap/presentability.md) | Tidy the repository: internal text out of the documents, the layout of the Lean packages, the benchmark results, small script fixes |
| [Contributing guide](roadmap/contributing-guide.md) | `CONTRIBUTING.md`: how to build, test, prove, review, merge and measure |
| [Proofs still missing](roadmap/missing-proofs.md) | Streams in full, reading in place under `repeatedNames := .reject`, derived readers on the stack, round trips with maps |
| [Measurement system](roadmap/measurement-system.md) | A successor to `bench/`: experiments as files, statistics built in, results stored once, requests approved before they run |
| [Derived cursor readers](roadmap/derived-cursor-readers.md) | Measure and prove a specialised path for records read with `deriving FromJson` |
| [Application evaluation](roadmap/application-evaluation.md) | JsonLib in nine existing Lean tools: integration effort, correctness and end-to-end performance |
| [Policy for the benchmark machine](roadmap/bench-machine-policy.md) | Who may ask for a run, what the machine builds and how much, and how to check that results came from it (a draft, questions open) |
| [First release](roadmap/first-release.md) | Version 0.1.0, a tag, and a listing on Reservoir |
| [Site and API presentation](roadmap/site-and-api.md) | A rework of the documentation site and the README |
| [Toolchain upgrades](roadmap/toolchain.md) | Follow new versions of Lean early and regularly |
| [Upstream reports](roadmap/upstream.md) | Small reports to Lean core |
| [A repository for planning](roadmap/separate-repository.md) | Move this roadmap and the planning out of the code repository |

## Parked

| Item | Waits for |
|---|---|
| [Writer batching](roadmap/writer-batching.md) | A workload that writes many short arrays of `UInt64` |
| [Other representations of numbers](roadmap/number-representations.md) | A caller that accepts rounded values, or a real schema of fixed-point decimals |
| [Verified assembly that writes memory](roadmap/assembly-writes-memory.md) | A version of `asm_extern` that can write memory |
| [Features of the earlier library](roadmap/earlier-library.md) | Somebody who needs them |
| [Writing 64-bit integers as strings](roadmap/digit-strings.md) | A real need; a conversion to a string by the user may be more convenient |

## Open questions

* Which of the parked features are wanted? Tell us in an issue.
