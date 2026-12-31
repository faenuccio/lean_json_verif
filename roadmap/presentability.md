# Presentability

**Planned.** A review of the whole repository on 2026-12-31 found the code and the proofs sound:
- no `sorry` outside the challenge files, no axioms and no `native_decide`;
- safe, pinned scripts and CI;
- no machine details in the data.

What makes the repository harder to read is set out below, roughly in order. Each part is its own pull request.

## Documents

* `docs/proposals/performance-followup.md` still contains the working plan of the work it describes. Keep its analysis and the
  con-leche protocol, drop the execution plan, and update its status (O9 merged in #188; the con-leche runs are done).
* `docs/blog-draft.md` is an unfinished draft.
* `docs/proposals/streaming.md` (line 3) and `docs/proposals/performance.md` (around line 1831, branches of a local clone)
  have sentences about how the work was organised rather than about the design.
* The licence file `LICENSES/IETF-Revised-BSD.txt` covers RFC 8259 and RFC 6901. The RFC 7396 examples in
  `json_spec/JsonSpec/Tests/Rfc7396.lean` point to it too, so it and `CREDITS.md` need a paragraph for RFC 7396.
* The optional C routines are called "the fast mode" in `json_lib/README.md` and `docs/documentation/`, but `cRoutines` in the
  README. `docs/proposals/performance.md` gives `-K fast=true`, which is now ignored (#249).
* Some text still describes the standalone guarantees page that the usage guide replaced: `README.md` (line 7), the header of
  `.github/workflows/docs.yml`, `docs/site/scripts/pages.lean` and `CREDITS.md`. `docs/proposals/api-stage.md` ("As TODO.md §7
  notes") refers to the old `TODO.md` as if it were current.
* `docs/proposals/index.md` does not list `yyjson-study.md`. `docs/proposals/` mostly holds finished designs; `design/` may be a
  better name.
* `README.md`:
  - "If you used the earlier library" could move to a page of its own;
  - "Four packages" heads a table of five and leaves out `examples/` and `docs/site/`;
  - "What is proved" could name RFC 8785 and RFC 7396.

## Lean packages

* The test programs `Growth.lean`, `Parity.lean`, `Routines.lean`, `Arithmetic.lean` and `Arithmetic.c` sit at the root of
  `json_lib/`, beside the library. Move them to `json_lib/tests/`.
* `json_lib_verif/JsonLibVerif/` has 111 files in one folder, 22 of them `Stream*`. Each of about 15 of these opens a namespace named
  after the file inside `JsonLib`.
  - Sort them into subfolders (`Stream/`, `Examples/`, `Write/`, `Index/`) with namespaces to match.
  - Rename the near twins `Number`/`Numbers`, `Order`/`Ordered`, and `First`/`Found`/`Forced`.
  - Delete the stub `Packed.lean`.
* `json_spec/JsonSpec/Related/` (the RFC's text) and `Relations/` (the grammar as relations, for proofs) have names that are too
  close.
* `import JsonLib` brings in `JsonLib.Internal.Cursor`, which is experimental. Make it an explicit import.
* Smaller items:
  - about a dozen helper lemmas that nothing uses;
  - module headers in two styles;
  - file-wide `maxRecDepth 100000` in three test files;
  - a few theorem names in camelCase (`closeLaw`, …);
  - issue numbers in two code comments;
  - CI timings in the header of `Growth.lean`.

## Benchmark results

* `bench/results/final-1` to `final-4` are earlier states of `final-5`: each merged file contains the one before. With their
  charts that is about 17 MB.
* The charts in `bench/` are byte for byte those of `final-5`, and three passes hold the same PNG files. That is about 6 MB.
* 13 result folders are named nowhere but in themselves, and the generated reports do not say why they were made.
* Fix:
  - keep `final-5` as the result, and move the superseded passes to `bench/results/archive/` with only their reports;
  - keep the charts in one place;
  - add an index of all results to `bench/README.md` (folder, date, issue, purpose, superseded by);
  - add a `.gitattributes`;
  - make the animations smaller.

## Scripts

* The suite needs Python 3.11 (for `tomllib`, in `bench/suite/`). `bench/README.md` says so, but `bench/bench.py` has neither a
  PEP 723 header nor a version check, so an older Python fails with an unclear error.
* `bench/floors/run.sh` fixes CPU 2 of the reference machine and leaves an argument unquoted.
* `examples/run.sh` misuses `$@` and leaves its temporary folder behind when a check fails.
* `bench/scripts/reject_inputs.py` was written for one investigation and fails without an argument.
* One stale comment in CI (it speaks of a private repository), and three unused imports.
* Nice to have:
  - one shebang and `set -euo pipefail` in every shell script, all of them executable;
  - CI pinned to `ubuntu-24.04`;
  - `fetch_json_test_suite.sh` defaulting to the recorded commit of the corpus.

## Done when

Each part above is merged, and a fresh review of the repository finds nothing in "should fix".
