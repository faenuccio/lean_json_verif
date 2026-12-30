# An in-place cursor for con-leche lines after #157 (#190)

#157 (results #158) adopted fast-ms as the serial baseline. Against upstream it left a gap of +28.3 ms on `init-prelude` (front end +26.5) and +81.4 ms on `grind-ring-5` (front end +77.0).

This run measures cursor-ms against fast-ms and upstream-ms. cursor-ms reads each line record in place, in the line buffer, with JsonLib's cursor (`JsonLib.Cursor`), in lean4export's key order. It builds no document index and no tree, and makes no copy of the line. Any line the cursor is unsure of goes to the unchanged fast-ms path; the `meta` header always does. Whole-process numbers apply to these diagnostic builds only.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` | `lake build con-leche` |
| fast-ms | `oliver-butterley/con-leche` at `dfb2dccdfaff66918efa686e5d9aa6a1006e3930` | `lake build json-lib-bench json-lib-smoke` |
| cursor-ms | `oliver-butterley/con-leche` at `143e1585599d03a158ed372590dfe3b07e49199f` | `lake build json-lib-bench json-lib-smoke` |

cursor-ms is two commits on fast-ms (branch `trial/frontend-cursor`):
- "JsonLib adapter: read lines in one pass with JsonLib's cursor";
- "JsonLib adapter: pin JsonLib to fused/cursor 2ec26c9".

They change `JsonLibBench.lean`, `JsonLibFrontendMain.lean`, `JsonLibSmoke.lean`, `JsonLibSmokeMain.lean` and the JsonLib pin in `lakefile.toml` and `lake-manifest.json`. `lakefile.toml` also gains an exploratory executable, `json-lib-frontend`, which was neither built nor run here. Both adapters use JsonLib's default build settings:
- cursor-ms resolves JsonLib to `2ec26c9106fa00dd6308ac3c8ac18ae76886aa6a` (checked in the built checkout);
- fast-ms resolves it to `3a523ee43cced67caed770b4a14da189986fb833`.

upstream-ms and fast-ms are the same clean checkouts and builds as in #157. cursor-ms is a new clean checkout. All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the harness of #157.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes match #146, #148, #151 and #157.

| fixture | role | declarations | SHA-256 |
|---|---|--:|---|
| `good/init-prelude.ndjson` | target | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, cursor-ms's `json-lib-smoke` exited 0 on the three files:
- exact line-record parity: 63,723, 199,196 and 10,398 lines agree;
- on each file, `1 deferred by the first reader` and `1 left by the cursor reader`, the header;
- its guard cases passed: the direct decoder, first reader, cursor, cursor slice and decoder guards. They run before any file and stop the program at the first failure.

## Commands and procedure

```sh
upstream-ms/.lake/build/bin/con-leche --verified --jobs=1 FILE
fast-ms/.lake/build/bin/json-lib-bench FILE
cursor-ms/.lake/build/bin/json-lib-bench FILE
```

- **Progress and limits:** progress disabled, and a 120 s limit per invocation.
- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 8 per fixture, each running the three builds once. The orders rotate through the six permutations in this sequence, with blocks 6 and 7 repeating the first two (blocks are numbered from 0):
  1. upstream-ms, fast-ms, cursor-ms
  2. fast-ms, cursor-ms, upstream-ms
  3. cursor-ms, upstream-ms, fast-ms
  4. upstream-ms, cursor-ms, fast-ms
  5. cursor-ms, fast-ms, upstream-ms
  6. fast-ms, upstream-ms, cursor-ms

  Every row records its `block`, `order` and `position`.
- **What is recorded:** as in #157.
  - wall time from a monotonic clock in nanoseconds around the whole child, and peak RSS from `wait4` (`ru_maxrss`);
  - the three phase durations, from the single `phases-ms` line;
  - the checker-pool record count, from the `check (one worker)` line;
  - the signed residual: wall time minus the sum of the phases.
- **Requirements:** those of #157. Per invocation: exactly one phase line, exit 0, within the limit, the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the three builds.
- **Counted blocks:** 8 more per fixture, in the same orders. User-space instructions and cycles were counted through `perf_event_open`, using the JsonLib benchmark counters (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 144 rows (72 timed, 72 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl), with the fields of #157: `fixture`, `build`, `mode`, `block`, `order`, `position`, `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `phase_lines`, `frontend_and_prepare_ms`, `jobs_index_ms`, `check_ms`, `residual_ms`, `pool_records`, `pool_parity`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles`.

## Primary comparison: cursor-ms against fast-ms

Milliseconds unless marked, median (range) over the 8 timed blocks. The delta is cursor-ms minus fast-ms within each block.

| fixture | measure | fast-ms | cursor-ms | paired delta |
|---|---|--:|--:|--:|
| `init-prelude` | elapsed | 340.3 (339.9–341.3) | 312.6 (312.1–313.6) | −27.5 (−29.1 to −26.9) |
| | frontend-and-prepare | 52.0 (52.0–53.0) | 24.5 (24.0–25.0) | −28.0 (−29.0 to −27.0) |
| | jobs-index | 3.0 (3.0–3.0) | 3.0 (3.0–3.0) | 0.0 (0.0–0.0) |
| | check | 272.0 (271.0–273.0) | 272.0 (271.0–273.0) | 0.0 (−1.0–1.0) |
| | residual | 13.0 (12.1–13.6) | 13.2 (12.4–13.6) | 0.2 (−1.2–1.1) |
| | peak RSS, MiB | 35.5 (35.4–35.6) | 35.2 (35.0–35.3) | −0.3 (−0.4 to −0.2) |
| `grind-ring-5` | elapsed | 2004.6 (2000.8–2007.3) | 1920.8 (1919.1–1930.4) | −82.4 (−84.4 to −76.9) |
| | frontend-and-prepare | 140.5 (140.0–142.0) | 59.0 (58.0–60.0) | −81.5 (−83.0 to −80.0) |
| | jobs-index | 6.0 (6.0–6.0) | 6.0 (6.0–7.0) | 0.0 (0.0–1.0) |
| | check | 1843.5 (1840.0–1847.0) | 1841.5 (1839.0–1851.0) | −1.5 (−3.0–4.0) |
| | residual | 14.1 (13.8–14.8) | 14.5 (13.6–15.1) | 0.1 (−1.1–1.3) |
| | peak RSS, MiB | 137.3 (137.2–137.4) | 137.4 (137.2–137.5) | 0.1 (−0.2–0.2) |
| `let-ladder` (control) | elapsed | 416.3 (415.6–417.0) | 413.7 (412.5–414.3) | −2.4 (−4.5 to −1.8) |
| | frontend-and-prepare | 7.0 (7.0–8.0) | 3.0 (3.0–4.0) | −4.0 (−5.0 to −3.0) |
| | jobs-index | 0.0 (0.0–1.0) | 0.0 (0.0–1.0) | 0.0 (−1.0–1.0) |
| | check | 395.0 (394.0–396.0) | 396.0 (395.0–397.0) | 1.0 (−1.0–3.0) |
| | residual | 13.6 (13.0–14.1) | 13.9 (12.8–14.6) | 0.5 (−0.8–0.7) |
| | peak RSS, MiB | 229.3 (229.3–229.4) | 227.2 (227.1–227.2) | −2.2 (−2.3 to −2.1) |

One timed run took more than 3 % longer than the median of its build and fixture. It is kept, and it sets the far ends of the `grind-ring-5` ranges in the upstream table below:

| fixture | build | block, position | elapsed | phases (front end, index, check, residual) | note |
|---|---|---|--:|---|---|
| `grind-ring-5` | upstream-ms | 6, 0 | 2027.2 | 63, 10, 1941, 13.2 | front end normal; check slow |

Five counted runs were also more than 3 % slower than the median of their build and fixture. In each, the extra time is mostly in the check phase:

| fixture | build | block, position | elapsed | phases (front end, index, check, residual) |
|---|---|---|--:|---|
| `init-prelude` | fast-ms | 1, 0 | 366.4 | 52, 3, 298, 13.4 |
| `init-prelude` | cursor-ms | 1, 1 | 397.2 | 41, 4, 330, 22.2 |
| `grind-ring-5` | fast-ms | 5, 0 | 2114.8 | 140, 6, 1955, 13.8 |
| `let-ladder` | fast-ms | 4, 1 | 497.9 | 11, 1, 459, 26.9 |
| `let-ladder` | cursor-ms | 4, 0 | 450.7 | 4, 0, 433, 13.7 |

Counted rows enter only the instruction medians below.

User-space instructions, median of the counted blocks, ×10⁹ (upstream-ms / fast-ms / cursor-ms): `init-prelude` 1.27 / 1.50 / 1.28, `grind-ring-5` 8.71 / 9.39 / 8.72, `let-ladder` 2.59 / 2.63 / 2.59.

## Decision checks

- **On both targets the adoption criterion is met.** All requirements were met, and both conditions hold:
  - the front-end delta against fast-ms is negative in every block: −27 to −29 ms on `init-prelude`, −80 to −83 ms on `grind-ring-5`;
  - the median elapsed delta is negative: −27.5 ms and −82.4 ms.
- **The control shows no regression.** Against fast-ms, cursor-ms is faster in every block: front end −3 to −5 ms, elapsed −2.4 ms median.
- **Peak RSS** changes by −0.3, +0.1 and −2.2 MiB against fast-ms. It stays 0.5 to 2.5 MiB below upstream-ms on all three fixtures.

## The remaining gap: cursor-ms against upstream-ms

Paired cursor-ms minus upstream-ms, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB |
|---|--:|--:|--:|--:|--:|--:|
| `init-prelude` | 0.7 (−0.5–2.0) | −1.5 (−2.0–0.0) | 0.0 (0.0–1.0) | 1.0 (0.0–2.0) | 0.7 (0.3–1.4) | −0.5 (−0.9 to −0.4) |
| `grind-ring-5` | 1.2 (−106.2–9.8) | −4.0 (−5.0 to −3.0) | 0.0 (−4.0–1.0) | 4.5 (−100.0–13.0) | 1.0 (0.1–1.8) | −0.6 (−0.9 to −0.2) |
| `let-ladder` | −0.9 (−2.4–0.4) | 0.0 (−1.0–1.0) | 0.0 (0.0–1.0) | −2.0 (−3.0–0.0) | 1.0 (−0.6–2.0) | −2.5 (−2.7 to −2.4) |

The negative lower ends of the `grind-ring-5` elapsed and check ranges come from the slow upstream-ms run in the table above.

- **The whole-process gap to upstream is about 1 ms.** The median elapsed delta is +0.7 ms on `init-prelude` and +1.2 ms on `grind-ring-5`, both within the spread between blocks.
- **The front end is now faster than upstream's.** cursor-ms spends 24.5 and 59.0 ms in front end and preparation, against 26.0 and 63.0 ms for upstream-ms: 0.94 times as long on both targets, down from 2.0 and 2.2 times for fast-ms in #157. On `init-prelude` the front-end delta is negative in 7 of 8 blocks and zero in one; on `grind-ring-5` it is negative in every block.
- **What is left** is spread over the check phase (+1.0 and +4.5 ms median) and the residual (+0.7 and +1.0 ms). Because the median gap is about 1 ms, shares of it by phase are not meaningful, and none are given.
- **Instructions** are 0.46 % and 0.10 % above upstream-ms on the two targets (1.28 against 1.27, and 8.72 against 8.71 ×10⁹), and 0.22 % above on the control.
- **The control:** the whole-process gap is −0.9 ms.
