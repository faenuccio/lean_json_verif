# A first reader for con-leche lines in lean4export's key order after #151 (#157)

#151 (results #152) adopted direct-ms as the serial baseline. It left a front-end gap to upstream of +78 ms on `init-prelude` and +182 ms on `grind-ring-5`.

This run measures fast-ms against direct-ms and upstream-ms. fast-ms adds a first reader in front of direct-ms: it walks the JsonLib document in lean4export's key order, and defers any line it is unsure of, and the `meta` header, to the direct-ms path, which sends the header to the tree decoder. Whole-process numbers apply to these diagnostic builds only.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` | `lake build con-leche` |
| direct-ms | `oliver-butterley/con-leche` at `682902e65137c552aa975e7c27f8d8211503f268` | `lake build json-lib-bench json-lib-smoke` |
| fast-ms | `oliver-butterley/con-leche` at `dfb2dccdfaff66918efa686e5d9aa6a1006e3930` | `lake build json-lib-bench json-lib-smoke` |

fast-ms is two commits on direct-ms, and changes only `JsonLibSmoke.lean` and `JsonLibSmokeMain.lean`:
- "JsonLib adapter: read lines in lean4export's key order, declarations included";
- "JsonLib adapter: defer the meta header from the first reader".

upstream-ms and direct-ms are the same clean checkouts and builds as in #151; fast-ms is a new clean checkout. All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings. Both adapters resolve JsonLib to `3a523ee43cced67caed770b4a14da189986fb833`.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the harness of #151.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes match #146, #148 and #151.

| fixture | role | declarations | SHA-256 |
|---|---|--:|---|
| `good/init-prelude.ndjson` | target | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, fast-ms's `json-lib-smoke` exited 0 on the three files:
- exact line-record parity: 63,723, 199,196 and 10,398 lines agree;
- `1 deferred by the first reader` on each file, the header;
- its guard cases passed: `directCases`, `fastCases` and the tree-decoder list. They run before any file and stop the program at the first failure.

## Commands and procedure

```sh
upstream-ms/.lake/build/bin/con-leche --verified --jobs=1 FILE
direct-ms/.lake/build/bin/json-lib-bench FILE
fast-ms/.lake/build/bin/json-lib-bench FILE
```

- **Progress and limits:** progress disabled, and a 120 s limit per invocation.
- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 8 per fixture, each running the three builds once. The orders rotate through the six permutations in this sequence, with blocks 6 and 7 repeating the first two (blocks are numbered from 0):
  1. upstream-ms, fast-ms, direct-ms
  2. fast-ms, direct-ms, upstream-ms
  3. direct-ms, upstream-ms, fast-ms
  4. upstream-ms, direct-ms, fast-ms
  5. direct-ms, fast-ms, upstream-ms
  6. fast-ms, upstream-ms, direct-ms

  Every row records its `block`, `order` and `position`.
- **What is recorded:** as in #151.
  - wall time from a monotonic clock in nanoseconds around the whole child, and peak RSS from `wait4` (`ru_maxrss`);
  - the three phase durations, from the single `phases-ms` line;
  - the checker-pool record count, from the `check (one worker)` line;
  - the signed residual: wall time minus the sum of the phases.
- **Requirements:** those of #148 and #151. Per invocation: exactly one phase line, exit 0, within the limit, the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the three builds.
- **Counted blocks:** 8 more per fixture, in the same orders. User-space instructions and cycles were counted through `perf_event_open`, using the JsonLib benchmark counters (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 144 rows (72 timed, 72 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl), with the fields of #151: `fixture`, `build`, `mode`, `block`, `order`, `position`, `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `phase_lines`, `frontend_and_prepare_ms`, `jobs_index_ms`, `check_ms`, `residual_ms`, `pool_records`, `pool_parity`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles`.

## Primary comparison: fast-ms against direct-ms

Milliseconds unless marked, median (range) over the 8 timed blocks. The delta is fast-ms minus direct-ms within each block.

| fixture | measure | direct-ms | fast-ms | paired delta |
|---|---|--:|--:|--:|
| `init-prelude` | elapsed | 391.9 (391.5–392.7) | 340.1 (339.8–358.5) | −51.7 (−52.9 to −33.5) |
| | frontend-and-prepare | 104.0 (103.0–104.0) | 52.0 (52.0–53.0) | −51.5 (−52.0 to −51.0) |
| | jobs-index | 3.0 (3.0–3.0) | 3.0 (3.0–3.0) | 0.0 (0.0–0.0) |
| | check | 272.0 (272.0–273.0) | 272.0 (271.0–290.0) | 0.0 (−1.0–17.0) |
| | residual | 12.9 (12.5–13.6) | 13.1 (12.8–13.5) | 0.2 (−0.6–0.6) |
| | peak RSS, MiB | 34.9 (34.8–35.0) | 35.5 (35.4–35.6) | 0.6 (0.5–0.6) |
| `grind-ring-5` | elapsed | 2109.6 (2107.7–2115.9) | 2003.2 (2001.7–2005.4) | −106.6 (−112.5 to −104.5) |
| | frontend-and-prepare | 245.0 (244.0–250.0) | 140.0 (140.0–141.0) | −104.5 (−110.0 to −103.0) |
| | jobs-index | 6.0 (6.0–6.0) | 6.0 (6.0–6.0) | 0.0 (0.0–0.0) |
| | check | 1844.0 (1843.0–1850.0) | 1842.5 (1841.0–1845.0) | −2.0 (−5.0–1.0) |
| | residual | 14.8 (14.3–15.3) | 14.2 (13.7–14.8) | −0.7 (−1.5–0.5) |
| | peak RSS, MiB | 136.6 (136.3–136.7) | 137.3 (137.1–137.5) | 0.7 (0.5–1.0) |
| `let-ladder` (control) | elapsed | 418.9 (417.6–434.4) | 416.1 (415.0–418.1) | −3.2 (−17.9 to −0.2) |
| | frontend-and-prepare | 11.0 (11.0–12.0) | 7.0 (7.0–8.0) | −4.0 (−5.0 to −3.0) |
| | jobs-index | 0.0 (0.0–1.0) | 1.0 (0.0–1.0) | 0.0 (0.0–1.0) |
| | check | 393.0 (392.0–408.0) | 394.5 (394.0–395.0) | 1.0 (−13.0–3.0) |
| | residual | 14.3 (13.1–14.6) | 13.5 (13.0–15.1) | −0.6 (−1.4–1.8) |
| | peak RSS, MiB | 228.8 (228.7–229.1) | 229.4 (229.3–229.5) | 0.6 (0.2–0.7) |

Four timed runs took more than 3 % longer than the median of their build and fixture. They are kept, and they set the far ends of the ranges here and in the upstream table below:

| fixture | build | block, position | elapsed | phases (front end, index, check, residual) | note |
|---|---|---|--:|---|---|
| `init-prelude` | upstream-ms | 5, 1 | 394.6 | 43, 9, 319, 23.6 | every phase slow |
| `init-prelude` | fast-ms | 5, 0 | 358.5 | 52, 3, 290, 13.5 | front end normal |
| `grind-ring-5` | upstream-ms | 3, 0 | 2030.8 | 64, 6, 1948, 12.8 | front end normal |
| `let-ladder` | direct-ms | 6, 2 | 434.4 | 11, 1, 408, 14.4 | front end normal |

Two counted runs of direct-ms were also slow in their check phase: `grind-ring-5` block 2, position 0 (check 1967 ms, elapsed 2231.6 ms), against 1843–1848 ms in the other counted blocks; and `let-ladder` block 1, position 1 (check 506 ms, elapsed 531.6 ms), against 392–394 ms. Counted rows enter only the instruction medians below.

User-space instructions, median of the counted blocks, ×10⁹ (upstream-ms / direct-ms / fast-ms): `init-prelude` 1.27 / 1.88 / 1.50, `grind-ring-5` 8.71 / 10.21 / 9.39, `let-ladder` 2.59 / 2.66 / 2.63.

## Decision checks

- **On both targets the adoption criterion is met.** All requirements were met, and both conditions hold:
  - the front-end delta against direct-ms is negative in every block: −51 to −52 ms on `init-prelude`, −103 to −110 ms on `grind-ring-5`;
  - the median elapsed delta is negative: −51.7 ms and −106.6 ms.
- **The control shows no regression.** Against direct-ms, fast-ms is faster in every block: front end −3 to −5 ms, elapsed −3.2 ms median.
- **Peak RSS** rises by 0.6 to 0.7 MiB against direct-ms on all three fixtures, and stays 0.3 to 0.7 MiB below upstream-ms.

## The remaining gap: fast-ms against upstream-ms

Paired fast-ms minus upstream-ms, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB |
|---|--:|--:|--:|--:|--:|--:|
| `init-prelude` | 28.3 (−36.1–28.8) | 26.5 (9.0–27.0) | 0.0 (−6.0–1.0) | 1.0 (−29.0–2.0) | 0.6 (−10.1–1.2) | −0.3 (−0.5 to −0.1) |
| `grind-ring-5` | 81.4 (−27.7–87.2) | 77.0 (76.0–78.0) | 0.0 (0.0–0.0) | 3.0 (−106.0–9.0) | 0.7 (0.0–1.6) | −0.7 (−0.8 to −0.5) |
| `let-ladder` | 2.1 (0.4–3.5) | 4.0 (3.0–5.0) | 0.0 (−1.0–1.0) | −3.0 (−4.0 to −2.0) | 0.6 (−0.2–2.5) | −0.3 (−0.7 to −0.2) |

The negative lower ends of the elapsed ranges on the targets come from the two slow upstream-ms runs in the table above.

- **The front end still holds most of the remaining gap:** 0.94 of the median elapsed delta on `init-prelude` and 0.95 on `grind-ring-5`.
- **Front-end time:** fast-ms spends 52 and 140 ms in front end and preparation, against 26 and 63 ms for upstream-ms. That is 2.0 and 2.2 times as long, down from 4.0 and 3.9 times for direct-ms in #151.
- **The control:** the whole-process gap is 2.1 ms.
