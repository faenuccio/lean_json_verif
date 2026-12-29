---
name: Precise benchmark request
about: Request a controlled run on the benchmark machine
title: "[benchmark] "
---

## Question and acceptance criteria

What should this run decide? Give the primary metric, the gain worth pursuing, and the regressions or other outcomes that would change the decision.

Related progress item or PR:

## Revisions and builds

- Benchmark harness repository and commit:
- Baseline repository and commit:
- Candidate repository and commit (or the second baseline configuration):
- Toolchain and build configurations, including C or pure Lean where relevant:

## Workloads and commands

- Fixtures and versions, hashes, or pinned sources:
- Task and worker counts, warm-up, repeats, and run order:
- Public build and benchmark commands:
- Correctness checks for comparable outputs:
- Time or memory limits, and conditions for retrying or stopping:

## Results and publication

- Required metrics and comparisons:
- Expected report and raw result files:
- Historical run to bridge, if applicable:
- Destination repository, base branch, and paths (usually `master` and `bench/results/<run-name>/` in JsonLib):
- Reports or charts to regenerate, if any:

Default: open a separate results PR with the reviewed raw data and report, and link it from this issue. If this run needs a different destination or a summary only, specify that here before running it.

<!-- Publish only reproducible project details. Keep private machine setup, local paths, private repository links, credentials, and unsanitized output out of the issue and attachments. -->
