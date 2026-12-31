# con-leche's cursor reader with JsonLib all Lean (#230)

#190 (results #194) measured con-leche's trial cursor reader, cursor-ms, at whole-process parity with upstream: +0.7 ms on `init-prelude` and +1.2 ms on `grind-ring-5`. That build had JsonLib's routines in C. Since then the cursor has landed in JsonLib (#196), and the routines in C are opt-in only (#193).

This run measures the same adapter, at JsonLib `156e912`, in JsonLib's default build (cursor-lean, all Lean) and in its fast mode (cursor-fast, routines in C), against upstream-ms. Whole-process numbers apply to these diagnostic builds only.

**Outcome: no parity on either target.** cursor-lean is +9.7 ms (+3.1 %) behind upstream-ms on `init-prelude` and +34.1 ms (+1.8 %) on `grind-ring-5`, against a bound of +0.5 %. Its front end is slower in every block. cursor-fast is also behind upstream-ms on both targets, by more than cursor-ms was in #194. upstream-ms reproduces #194 to within 2.5 ms, so the change is in the adapter's builds, not in the machine.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` (`bench/upstream-phase-ms`) | `lake build con-leche` |
| cursor-lean | `oliver-butterley/con-leche` at `f64b98ac91f967d956e897441ab3928247b9f985` (`bench/cursor-lean`) | `lake build json-lib-bench json-lib-smoke` |
| cursor-fast | `oliver-butterley/con-leche` at `c3992f8598c968fcaf75379f30e0f089ac657874` (`bench/cursor-fast`) | `lake build json-lib-bench json-lib-smoke` |

- upstream-ms is the same clean checkout and build as in #157 and #190. cursor-lean and cursor-fast are new clean checkouts.
- All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings, with no `-K` or `-R` options.
- `git diff` from cursor-fast to cursor-lean touches only `lakefile.toml`: it removes `options = { fast = "true" }` from the JsonLib requirement and rewords the comment above it.
- In both built checkouts `.lake/packages/JsonLib` is at `156e9125834defc3e7ae636f8e9c75077f343311`.
- **Mode check:** `nm` finds 0 `json_lib_` symbols in cursor-lean's `json-lib-bench` and `json-lib-smoke`, and 12 in each of cursor-fast's.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the harness of #157 and #190.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes and line counts match #146, #148, #151 and #190.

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
cursor-lean/.lake/build/bin/json-lib-bench FILE
cursor-fast/.lake/build/bin/json-lib-bench FILE
```

- **Progress and limits:** progress disabled, and a 120 s limit per invocation.
- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 8 per fixture, each running the three builds once. The orders rotate through the six permutations in this sequence, with blocks 6 and 7 repeating the first two (blocks are numbered from 0):
  1. upstream-ms, cursor-lean, cursor-fast
  2. cursor-lean, cursor-fast, upstream-ms
  3. cursor-fast, upstream-ms, cursor-lean
  4. upstream-ms, cursor-fast, cursor-lean
  5. cursor-fast, cursor-lean, upstream-ms
  6. cursor-lean, upstream-ms, cursor-fast
- **What is recorded:** as in #190. Monotonic wall time around the whole child, peak RSS from `wait4`, user and system time, the three phase durations from the single `phases-ms` line, the signed residual, and the checker-pool record count.
- **Requirements:** those of #157 and #190. Per invocation: exactly one phase line, exit 0, within the limit, and the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the three builds.
- **Counted blocks:** 8 more per fixture, in the same orders, counting user-space instructions and cycles through `perf_event_open` (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 144 rows (72 timed, 72 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl). It has the fields of #190, plus four new ones on every row:
- `pins`: con-leche revision, toolchain, and the resolved JsonLib commit;
- `jsonlib_rev`;
- `jsonlib_mode`: `lean`, `fast`, or null for upstream-ms;
- `build_settings`.

## Primary decision: cursor-lean against upstream-ms

Milliseconds unless marked, median (range) over the 8 timed blocks. The delta is cursor-lean minus upstream-ms within each block.

| fixture | measure | upstream-ms | cursor-lean | paired delta |
|---|---|--:|--:|--:|
| `init-prelude` | elapsed | 312.5 (312.2 to 313.2) | 322.1 (321.6 to 326.2) | +9.7 (+8.7 to +13.0) |
| | frontend-and-prepare | 26.0 (25.0 to 26.0) | 32.0 (32.0 to 35.0) | +6.5 (+6.0 to +9.0) |
| | jobs-index | 3.0 (3.0 to 3.0) | 3.0 (3.0 to 3.0) | 0.0 (0.0 to 0.0) |
| | check | 271.0 (271.0 to 272.0) | 273.0 (272.0 to 274.0) | +2.0 (+1.0 to +3.0) |
| | residual | 12.5 (12.2 to 14.1) | 13.9 (13.0 to 14.2) | +1.0 (−0.3 to +2.0) |
| | peak RSS, MiB | 35.7 (35.7 to 35.9) | 35.3 (35.1 to 35.3) | −0.6 (−0.7 to −0.3) |
| `grind-ring-5` | elapsed | 1922.4 (1921.1 to 2035.9) | 1955.8 (1952.4 to 2065.4) | +34.1 (−79.8 to +142.1) |
| | frontend-and-prepare | 63.0 (63.0 to 64.0) | 78.5 (78.0 to 79.0) | +15.5 (+14.0 to +16.0) |
| | jobs-index | 6.0 (6.0 to 6.0) | 6.0 (6.0 to 7.0) | 0.0 (0.0 to +1.0) |
| | check | 1839.5 (1838.0 to 1952.0) | 1856.5 (1852.0 to 1965.0) | +17.5 (−95.0 to +125.0) |
| | residual | 13.9 (13.6 to 14.3) | 15.2 (14.6 to 15.9) | +1.2 (+0.5 to +2.3) |
| | peak RSS, MiB | 137.9 (137.7 to 138.0) | 137.5 (136.8 to 137.6) | −0.5 (−1.0 to −0.1) |
| `let-ladder` (control) | elapsed | 414.7 (413.5 to 415.5) | 413.3 (412.4 to 421.7) | −1.2 (−2.2 to +6.7) |
| | frontend-and-prepare | 4.0 (3.0 to 4.0) | 4.5 (4.0 to 5.0) | +1.0 (0.0 to +2.0) |
| | jobs-index | 0.0 (0.0 to 1.0) | 0.0 (0.0 to 1.0) | 0.0 (−1.0 to 0.0) |
| | check | 397.0 (396.0 to 398.0) | 395.0 (394.0 to 403.0) | −2.0 (−3.0 to +5.0) |
| | residual | 13.4 (13.0 to 14.1) | 13.8 (13.4 to 14.4) | +0.5 (−0.3 to +1.0) |
| | peak RSS, MiB | 229.7 (229.7 to 229.9) | 227.2 (227.0 to 227.4) | −2.5 (−2.7 to −2.4) |

Two timed runs took more than 3 % longer than the median of their build and fixture. Both are kept. They set the far ends of the `grind-ring-5` elapsed and check delta ranges, here and below:

| fixture | build | block, position | elapsed | phases (front end, index, check, residual) | note |
|---|---|---|--:|---|---|
| `grind-ring-5` | upstream-ms | 2, 1 | 2035.9 | 64, 6, 1952, 13.9 | front end normal; check slow |
| `grind-ring-5` | cursor-lean | 6, 1 | 2065.4 | 79, 6, 1965, 15.4 | front end normal; check slow |

One counted run was also more than 3 % slower than its median: upstream-ms on `grind-ring-5`, block 1, position 2, at 2037.1 ms (64, 6, 1954, 13.1). Counted rows enter only the instruction figures.

### Outcome per target

| fixture | median elapsed delta | bound (+0.5 % of upstream-ms median) | median front-end delta | front-end delta < 0 / = 0 / > 0 | outcome |
|---|--:|--:|--:|--:|---|
| `init-prelude` | +9.7 ms (+3.10 %) | +1.56 ms | +6.5 ms | 0 / 0 / 8 | **no parity** |
| `grind-ring-5` | +34.1 ms (+1.77 %) | +9.61 ms | +15.5 ms | 0 / 0 / 8 | **no parity** |

- **On both targets the elapsed condition fails**, so neither reaches whole-process parity. cursor-lean is slower in elapsed time in 8 of 8 blocks on `init-prelude` and 7 of 8 on `grind-ring-5`.
- **The front end is slower in every block:** 1.23 and 1.25 times upstream-ms's median, against 0.94 for cursor-ms in #194.
- **On `grind-ring-5` the check phase is also slower**, by +17.5 ms median. It is about half the elapsed gap. Without the two slow runs, cursor-lean's check times (1852 to 1859 ms) all lie above upstream-ms's (1838 to 1840 ms).
- **Peak RSS** stays 0.5 to 2.5 MiB below upstream-ms on all three fixtures.
- **The control shows no regression:** the median elapsed delta is −1.2 ms (−0.28 %). Its median front-end delta is +1.0 ms, at the 1 ms resolution of the phase line.

## Secondary: cursor-lean against cursor-fast

This is the cost of JsonLib being all Lean, with the same adapter and JsonLib commit. Paired cursor-lean minus cursor-fast, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB | cursor-lean slower in elapsed |
|---|--:|--:|--:|--:|--:|--:|--:|
| `init-prelude` | +3.7 (−5.8 to +7.4) | +2.5 (+2.0 to +6.0) | 0.0 (0.0 to 0.0) | +1.0 (−8.0 to +2.0) | +0.5 (−0.8 to +0.9) | −0.1 (−0.3 to +0.2) | 7 of 8 |
| `grind-ring-5` | +26.4 (+21.0 to +134.2) | +6.0 (+5.0 to +7.0) | 0.0 (−1.0 to +1.0) | +19.5 (+15.0 to +128.0) | +0.2 (−0.9 to +1.3) | +0.1 (−0.6 to +0.3) | 8 of 8 |
| `let-ladder` | −3.7 (−4.2 to +4.2) | 0.0 (0.0 to +1.0) | 0.0 (−1.0 to 0.0) | −3.5 (−5.0 to +4.0) | −0.1 (−0.5 to +1.3) | −0.1 (−0.2 to +0.2) | 1 of 8 |

- The front end of cursor-lean is slower than cursor-fast's in every block on both targets: +2.5 ms (+8 %) and +6.0 ms (+8 %) median.
- On `grind-ring-5` most of the gap is in the check phase: +19.5 ms median, at least +15 ms in every block.
- **Instructions,** median of the counted blocks: cursor-lean runs 1.63 % more than cursor-fast on `init-prelude`, 0.49 % more on `grind-ring-5`, and 0.07 % more on the control.

## cursor-fast against upstream-ms

Paired cursor-fast minus upstream-ms, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB |
|---|--:|--:|--:|--:|--:|--:|
| `init-prelude` | +6.2 (+5.0 to +14.5) | +4.0 (+3.0 to +5.0) | 0.0 (0.0 to 0.0) | +1.0 (+1.0 to +10.0) | +0.7 (0.0 to +1.6) | −0.5 (−0.7 to −0.3) |
| `grind-ring-5` | +8.1 (−108.9 to +10.2) | +9.0 (+8.0 to +10.0) | 0.0 (0.0 to +1.0) | −2.5 (−119.0 to −1.0) | +1.0 (+0.1 to +2.1) | −0.5 (−0.7 to −0.2) |
| `let-ladder` | +2.1 (+1.6 to +3.7) | +0.5 (0.0 to +2.0) | 0.0 (−1.0 to +1.0) | +1.0 (0.0 to +3.0) | +0.3 (−0.3 to +1.0) | −2.5 (−2.7 to −2.3) |

**The parity of #194 does not carry over to the merged cursor at the current master.**
- **`init-prelude`:** cursor-fast is +6.2 ms (+1.98 %) behind upstream-ms, against +0.7 ms for cursor-ms in #194.
- **`grind-ring-5`:** it is +8.1 ms (+0.42 %), against +1.2 ms.
- **The front end is now slower than upstream's** in every block on both targets: 30.0 and 72.0 ms, against 26.0 and 63.0 ms. In #194 cursor-ms took 24.5 and 59.0 ms.
- **The control:** +2.1 ms (+0.50 %).

## Comparison with #194

The same machine, harness and fixtures were used. Medians of the timed blocks, in ms:

| fixture | build | elapsed | frontend-and-prepare | check |
|---|---|--:|--:|--:|
| `init-prelude` | upstream-ms, #194 | 311.9 | 26.0 | 271.0 |
| | upstream-ms, this run | 312.5 | 26.0 | 271.0 |
| | cursor-ms (trial cursor, C), #194 | 312.6 | 24.5 | 272.0 |
| | cursor-fast (merged cursor, C), this run | 318.6 | 30.0 | 272.5 |
| | cursor-lean (merged cursor, all Lean), this run | 322.1 | 32.0 | 273.0 |
| `grind-ring-5` | upstream-ms, #194 | 1919.9 | 63.0 | 1837.0 |
| | upstream-ms, this run | 1922.4 | 63.0 | 1839.5 |
| | cursor-ms, #194 | 1920.8 | 59.0 | 1841.5 |
| | cursor-fast, this run | 1930.4 | 72.0 | 1837.0 |
| | cursor-lean, this run | 1955.8 | 78.5 | 1856.5 |

upstream-ms moves by +0.6 and +2.5 ms, with identical front-end medians. The front end of the fast-mode build is +5.5 ms and +13.0 ms slower than in #194. This run cannot say whether that comes from the merged cursor (#196), from the adapter's update to it, or from other JsonLib changes between `2ec26c9` and `156e912`. A paired run of cursor-ms against cursor-fast would separate them; the cursor-ms build of #194 is still available.

**Instructions,** median of the counted blocks, ×10⁹ (upstream-ms / cursor-lean / cursor-fast):
- `init-prelude`: 1.2725 / 1.3289 / 1.3077, with cursor-lean +4.43 % and cursor-fast +2.76 % above upstream-ms. In #194, cursor-ms was 1.28 (+0.46 %).
- `grind-ring-5`: 8.7140 / 8.8554 / 8.8121, with cursor-lean +1.62 % and cursor-fast +1.13 %. In #194, cursor-ms was 8.72 (+0.10 %).
- `let-ladder`: 2.5854 / 2.5974 / 2.5955, with cursor-lean +0.47 % and cursor-fast +0.39 %.
