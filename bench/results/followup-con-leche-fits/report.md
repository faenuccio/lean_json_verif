# con-leche's cursor after #237, all Lean and fast, against upstream (#239)

#230 (results #231) found no parity for con-leche's cursor reader after it landed in JsonLib. #237 (merged as `b236d93`) has three parts:
- it makes the cursor's `fits` test inline and field by field;
- it adds `lineUnchecked` for callers that test `fits` once per buffer;
- it computes the ends of names in `USize` again.

This run is #230 again with the fixed library. It measures the adapter at JsonLib `b236d93` in JsonLib's default build (fits-lean, all Lean) and in its fast mode (fits-fast, routines in C), against upstream-ms. Whole-process numbers apply to these diagnostic builds only.

**Outcome:**
- **The all-Lean build, the primary decision:** no parity on either target. fits-lean is +4.7 ms (+1.51 %) behind upstream-ms on `init-prelude` and +10.9 ms (+0.57 %) on `grind-ring-5`, against a bound of +0.5 %. Against #231 the gap shrank from +9.7 and +34.1 ms.
- **On `grind-ring-5`, fits-lean is just over the bound:** by 1.3 ms. There most of the gap is in the check phase, and the front end is +1.5 ms.
- **The fast mode is back at the parity of #194:** fits-fast is +1.1 ms (+0.37 %) on `init-prelude`, with a front-end median delta of 0. On `grind-ring-5` it is −4.3 ms (−0.22 %), with the front end faster in every block.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` (`bench/upstream-phase-ms`) | `lake build con-leche` |
| fits-lean | `oliver-butterley/con-leche` at `c6b3c8cdf60e60b18aedf4ec298811b48ddbcd0d` (`bench/cursor-fits-lean`) | `lake build json-lib-bench json-lib-smoke` |
| fits-fast | `oliver-butterley/con-leche` at `cb6c835dcd83682999c61de6482fca6dfe088f2d` (`bench/cursor-fits-fast`) | `lake build json-lib-bench json-lib-smoke` |

- upstream-ms is the same clean checkout and build as in #157, #190 and #230. fits-lean and fits-fast are new clean checkouts.
- All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings, with no `-K` or `-R` options.
- **fits-fast against #230's cursor-fast (`c3992f8`):** `git diff` touches `lake-manifest.json` and `lakefile.toml`, which carry the JsonLib pin, and `JsonLibSmoke.lean`, where `decodeLineCursorAt` now calls `lineUnchecked`.
- **fits-lean against fits-fast:** `git diff` touches only `lakefile.toml`, removing `options = { fast = "true" }`.
- In both built checkouts `.lake/packages/JsonLib` is at `b236d93798db5457236f138861f82feb70003e59`.
- **Mode check:** `nm` finds 0 `json_lib_` symbols in fits-lean's `json-lib-bench` and `json-lib-smoke`, and 12 in each of fits-fast's.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the harness of #157, #190 and #230.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes and line counts match #146, #148, #151, #190 and #230.

| fixture | role | lines | declarations | SHA-256 |
|---|---|--:|--:|---|
| `good/init-prelude.ndjson` | target | 63,723 | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 199,196 | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 10,398 | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, `json-lib-smoke` of both cursor builds exited 0 on the three files:
- exact line-record parity: 63,723, 199,196 and 10,398 lines agree;
- on each file, `1 deferred by the first reader` and `1 left by the cursor reader`, the header;
- its guard cases passed. They run before any file and stop the program at the first failure.

## Commands and procedure

```sh
upstream-ms/.lake/build/bin/con-leche --verified --jobs=1 FILE
fits-lean/.lake/build/bin/json-lib-bench FILE
fits-fast/.lake/build/bin/json-lib-bench FILE
```

- **Progress and limits:** progress disabled, and a 120 s limit per invocation.
- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 8 per fixture, each running the three builds once. The orders rotate through the six permutations in this sequence, with blocks 6 and 7 repeating the first two (blocks are numbered from 0):
  1. upstream-ms, fits-lean, fits-fast
  2. fits-lean, fits-fast, upstream-ms
  3. fits-fast, upstream-ms, fits-lean
  4. upstream-ms, fits-fast, fits-lean
  5. fits-fast, fits-lean, upstream-ms
  6. fits-lean, upstream-ms, fits-fast
- **What is recorded:** as in #190 and #230. Monotonic wall time around the whole child, peak RSS from `wait4`, user and system time, the three phase durations from the single `phases-ms` line, the signed residual, and the checker-pool record count.
- **Requirements:** those of #157 and #190. Per invocation: exactly one phase line, exit 0, within the limit, and the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the three builds.
- **Counted blocks:** 8 more per fixture, in the same orders, counting user-space instructions and cycles through `perf_event_open` (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 144 rows (72 timed, 72 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl). It has the fields of #190 and the four fields #230 added on every row:
- `pins`: con-leche revision, toolchain, and the resolved JsonLib commit;
- `jsonlib_rev`;
- `jsonlib_mode`: `lean`, `fast`, or null for upstream-ms;
- `build_settings`.

## Primary decision: fits-lean against upstream-ms

Milliseconds unless marked, median (range) over the 8 timed blocks. The delta is fits-lean minus upstream-ms within each block.

| fixture | measure | upstream-ms | fits-lean | paired delta |
|---|---|--:|--:|--:|
| `init-prelude` | elapsed | 312.2 (311.8 to 313.1) | 317.0 (316.7 to 317.7) | +4.7 (+4.2 to +5.5) |
| | frontend-and-prepare | 26.0 (25.0 to 26.0) | 28.0 (27.0 to 28.0) | +2.0 (+1.0 to +3.0) |
| | jobs-index | 3.0 (3.0 to 3.0) | 3.0 (2.0 to 3.0) | 0.0 (−1.0 to 0.0) |
| | check | 271.0 (270.0 to 272.0) | 273.0 (273.0 to 274.0) | +2.0 (+1.0 to +3.0) |
| | residual | 12.6 (12.2 to 13.3) | 13.3 (12.7 to 13.8) | +0.4 (−0.1 to +1.5) |
| | peak RSS, MiB | 35.9 (35.7 to 35.9) | 35.3 (35.2 to 35.4) | −0.6 (−0.7 to −0.3) |
| `grind-ring-5` | elapsed | 1921.4 (1918.1 to 2035.4) | 1931.2 (1929.2 to 1932.7) | +10.9 (−105.3 to +12.5) |
| | frontend-and-prepare | 63.0 (63.0 to 64.0) | 64.5 (64.0 to 65.0) | +1.5 (0.0 to +2.0) |
| | jobs-index | 6.0 (6.0 to 6.0) | 6.0 (6.0 to 7.0) | 0.0 (0.0 to +1.0) |
| | check | 1838.5 (1835.0 to 1952.0) | 1845.5 (1843.0 to 1847.0) | +8.0 (−108.0 to +10.0) |
| | residual | 13.9 (13.4 to 14.4) | 15.0 (14.5 to 16.2) | +1.2 (+0.1 to +2.7) |
| | peak RSS, MiB | 137.9 (137.7 to 138.0) | 137.3 (137.2 to 137.4) | −0.7 (−0.8 to −0.3) |
| `let-ladder` (control) | elapsed | 414.3 (414.1 to 414.8) | 409.9 (409.2 to 410.4) | −4.5 (−5.0 to −4.0) |
| | frontend-and-prepare | 3.0 (3.0 to 4.0) | 4.0 (3.0 to 4.0) | 0.0 (−1.0 to +1.0) |
| | jobs-index | 0.0 (0.0 to 1.0) | 0.0 (0.0 to 1.0) | 0.0 (−1.0 to +1.0) |
| | check | 397.0 (397.0 to 398.0) | 392.0 (391.0 to 393.0) | −5.0 (−7.0 to −4.0) |
| | residual | 13.4 (12.2 to 14.2) | 14.1 (13.7 to 14.5) | +0.8 (−0.3 to +2.0) |
| | peak RSS, MiB | 229.8 (229.6 to 229.9) | 227.1 (227.0 to 227.3) | −2.6 (−2.8 to −2.4) |

Two timed runs took more than 3 % longer than the median of their build and fixture. Both are kept. They set the far ends of the `grind-ring-5` elapsed and check ranges:

| fixture | build | block, position | elapsed | phases (front end, index, check, residual) | note |
|---|---|---|--:|---|---|
| `grind-ring-5` | fits-fast | 1, 1 | 2032.0 | 61, 6, 1950, 15.0 | front end normal; check slow |
| `grind-ring-5` | upstream-ms | 5, 1 | 2035.4 | 64, 6, 1952, 13.4 | front end normal; check slow |

Two counted runs on `grind-ring-5` were also more than 3 % slower than their medians, both in the check phase:
- fits-fast, block 0, position 2: 2028.2 ms (61, 6, 1947, 14.2);
- upstream-ms, block 4, position 2: 2032.6 ms (64, 6, 1950, 12.6).

Counted rows enter only the instruction figures.

### Outcome per target

| fixture | median elapsed delta | bound (+0.5 % of upstream-ms median) | median front-end delta | front-end delta < 0 / = 0 / > 0 | outcome |
|---|--:|--:|--:|--:|---|
| `init-prelude` | +4.7 ms (+1.51 %) | +1.56 ms | +2.0 ms | 0 / 0 / 8 | **no parity** |
| `grind-ring-5` | +10.9 ms (+0.57 %) | +9.61 ms | +1.5 ms | 0 / 1 / 7 | **no parity** |

- **On both targets the elapsed condition fails.**
  - On `init-prelude` fits-lean is slower in elapsed time in all 8 blocks.
  - On `grind-ring-5` it is slower in 7 of 8; the eighth is the block with the slow upstream-ms run. There the median misses the bound by 1.3 ms.
- **The front end is close to upstream's:** +2.0 ms (1.08 times) on `init-prelude` and +1.5 ms (1.02 times) on `grind-ring-5`. In #231, cursor-lean was 1.23 and 1.25 times.
- **Where the rest of the gap lies:**
  - On `grind-ring-5`, most of the elapsed gap is in the check phase: +8.0 ms median. Without the slow upstream-ms run, all 8 of fits-lean's check times (1843 to 1847 ms) lie above upstream-ms's (1835 to 1840 ms).
  - On `init-prelude` the gap is split between the front end (+2.0 ms), the check phase (+2.0 ms) and the residual (+0.4 ms).
- **Peak RSS** stays 0.6 to 2.6 MiB below upstream-ms on all three fixtures.
- **The control shows no regression:** the median elapsed delta is −4.5 ms (−1.09 %), all from the check phase. fits-lean meets both conditions there.

**The check phase moves by build, in both directions.** Against upstream-ms, fits-lean's check phase is +2.0 ms on `init-prelude`, +8.0 ms on `grind-ring-5` and −5.0 ms on the control. Against fits-fast it is +1.0, +10.5 and −6.0 ms. The front end, where JsonLib reads the lines, has finished before the check phase starts. This run does not show what part of the check phase depends on the build.

## Secondary: fits-lean against fits-fast

This is the cost of JsonLib being all Lean, with the same adapter and JsonLib commit. Paired fits-lean minus fits-fast, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB | fits-lean slower in elapsed |
|---|--:|--:|--:|--:|--:|--:|--:|
| `init-prelude` | +3.5 (+3.0 to +4.7) | +2.0 (+2.0 to +3.0) | 0.0 (−1.0 to +1.0) | +1.0 (+1.0 to +3.0) | 0.0 (−0.8 to +0.2) | 0.0 (0.0 to +0.2) | 8 of 8 |
| `grind-ring-5` | +15.3 (−100.2 to +16.6) | +4.0 (+3.0 to +5.0) | 0.0 (−1.0 to +1.0) | +10.5 (−103.0 to +13.0) | +0.1 (−0.4 to +1.3) | −0.1 (−0.2 to +0.1) | 7 of 8 |
| `let-ladder` | −6.0 (−14.1 to −5.6) | 0.0 (−1.0 to +1.0) | 0.0 (0.0 to +1.0) | −6.0 (−14.0 to −6.0) | −0.1 (−0.6 to +1.0) | −0.1 (−0.2 to +0.1) | 0 of 8 |

- **The front end of fits-lean is slower than fits-fast's in every block on both targets:** +2.0 ms (+8 %) and +4.0 ms (+7 %) median.
- **Instructions,** median of the counted blocks: fits-lean runs 1.66 % more than fits-fast on `init-prelude`, 0.50 % more on `grind-ring-5`, and 0.08 % more on the control.

## fits-fast against upstream-ms

Paired fits-fast minus upstream-ms, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB |
|---|--:|--:|--:|--:|--:|--:|
| `init-prelude` | +1.1 (+0.4 to +1.7) | 0.0 (−1.0 to +1.0) | 0.0 (−1.0 to 0.0) | +1.0 (0.0 to +2.0) | +0.5 (−0.2 to +1.8) | −0.6 (−0.8 to −0.4) |
| `grind-ring-5` | −4.3 (−119.6 to +109.5) | −2.0 (−4.0 to −2.0) | 0.0 (0.0 to +1.0) | −3.0 (−118.0 to +110.0) | +1.3 (+0.3 to +1.5) | −0.6 (−0.7 to −0.3) |
| `let-ladder` | +1.6 (+1.1 to +9.1) | 0.0 (−1.0 to +1.0) | 0.0 (−1.0 to +1.0) | +1.0 (+1.0 to +7.0) | +0.6 (−0.1 to +2.1) | −2.5 (−2.6 to −2.5) |

**The fast mode is back at the parity of #194.** Under the primary criterion, fits-fast reaches parity on both targets:
- **`init-prelude`:** the elapsed delta is +1.1 ms (+0.37 %, bound +1.56 ms), and the front-end median delta is 0. The front end is below upstream's in 3 blocks, equal in 4 and above in 1.
- **`grind-ring-5`:** the elapsed delta is −4.3 ms (−0.22 %), and the front end is faster in all 8 blocks (−2.0 ms median).
- **The control:** +1.6 ms (+0.40 %), within +0.5 %.

## Reference: earlier runs

These medians come from other runs on the same machine, harness and fixtures. They are context, not paired comparisons. Times are in ms.

| fixture | build | run | elapsed | frontend-and-prepare |
|---|---|---|--:|--:|
| `init-prelude` | upstream-ms | this run | 312.2 | 26.0 |
| | upstream-ms | #231 | 312.5 | 26.0 |
| | upstream-ms | #194 | 311.9 | 26.0 |
| | fits-lean (merged cursor after #237, all Lean) | this run | 317.0 | 28.0 |
| | cursor-lean (merged cursor before #237, all Lean) | #231 | 322.1 | 32.0 |
| | fits-fast (merged cursor after #237, C) | this run | 313.5 | 25.0 |
| | cursor-fast (merged cursor before #237, C) | #231 | 318.6 | 30.0 |
| | cursor-ms (trial cursor, C) | #194 | 312.6 | 24.5 |
| `grind-ring-5` | upstream-ms | this run | 1921.4 | 63.0 |
| | upstream-ms | #231 | 1922.4 | 63.0 |
| | upstream-ms | #194 | 1919.9 | 63.0 |
| | fits-lean | this run | 1931.2 | 64.5 |
| | cursor-lean | #231 | 1955.8 | 78.5 |
| | fits-fast | this run | 1916.0 | 61.0 |
| | cursor-fast | #231 | 1930.4 | 72.0 |
| | cursor-ms | #194 | 1920.8 | 59.0 |

- upstream-ms stays within 2.5 ms of its earlier medians, with identical front-end medians.
- **#237 cut the front end** by 4.0 and 14.0 ms in the all-Lean build, and by 5.0 and 11.0 ms in the fast mode.
- **Against the trial cursor:** the fast mode is within 0.5 and 2.0 ms of its front end.

**Instructions,** median of the counted blocks, ×10⁹ (upstream-ms / fits-lean / fits-fast):
- `init-prelude`: 1.2724 / 1.3021 / 1.2808. fits-lean is +2.33 % above upstream-ms (cursor-lean in #231: +4.43 %); fits-fast is +0.66 % (cursor-fast: +2.76 %; cursor-ms in #194: +0.46 %).
- `grind-ring-5`: 8.7132 / 8.7744 / 8.7304. fits-lean is +0.70 % (#231: +1.62 %); fits-fast is +0.20 % (#231: +1.13 %; #194: +0.10 %).
- `let-ladder`: 2.5854 / 2.5931 / 2.5911. fits-lean is +0.30 % and fits-fast +0.22 %.
