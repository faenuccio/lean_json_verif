# Direct decoding of con-leche records after #148 (#151)

#148 (results #149) placed almost all of the remaining serial gap to upstream in `frontend-and-prepare`. This run measures a trial that reads name, level and expression lines straight from the JsonLib document, sending every other line, and every line it is unsure of, through the unchanged tree decoder. It compares the trial against the two #148 diagnostic builds. Whole-process numbers apply to these diagnostic builds only.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` | `lake build con-leche` |
| runtime-ms | `oliver-butterley/con-leche` at `b523eea5efe9211519f60700aa63e0d1d06e1a2c` | `lake build json-lib-bench json-lib-smoke` |
| direct-ms | `oliver-butterley/con-leche` at `682902e65137c552aa975e7c27f8d8211503f268` | `lake build json-lib-bench json-lib-smoke` |

direct-ms is two commits on runtime-ms: "JsonLib adapter: read table lines straight from the document" and "JsonLib adapter: find line ends with JsonLib's lineEnd". Upstream-ms and runtime-ms are the same clean checkouts and builds as in #148; direct-ms is a new clean checkout.

All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings. Both adapters resolve JsonLib to `3a523ee43cced67caed770b4a14da189986fb833`.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the parent harness of #146 and #148.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes match #146 and #148.

| fixture | role | declarations | SHA-256 |
|---|---|--:|---|
| `good/init-prelude.ndjson` | target | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, direct-ms's `json-lib-smoke` exited 0 on the three files, with exact line-record parity (63,723, 199,196 and 10,398 lines agree). The smoke program first runs its guard cases, `directCases` for the direct decoder and the earlier list for the tree decoder, and stops at the first that fails. All of them passed.

## Commands and procedure

```sh
upstream-ms/.lake/build/bin/con-leche --verified --jobs=1 FILE
runtime-ms/.lake/build/bin/json-lib-bench FILE
direct-ms/.lake/build/bin/json-lib-bench FILE
```

- **Progress and limits:** progress disabled (no `--progress`; the bench program passes `.off`), and a 120 s limit per invocation.
- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 8 per fixture, each running the three builds once. The orders rotate through the six permutations in this sequence, with blocks 6 and 7 repeating the first two (blocks are numbered from 0):
  1. upstream-ms, runtime-ms, direct-ms
  2. runtime-ms, direct-ms, upstream-ms
  3. direct-ms, upstream-ms, runtime-ms
  4. upstream-ms, direct-ms, runtime-ms
  5. direct-ms, runtime-ms, upstream-ms
  6. runtime-ms, upstream-ms, direct-ms

  Every row records its `block`, `order` and `position`.
- **What is recorded:** wall time from a monotonic clock in nanoseconds around the whole child, and peak RSS from `wait4` (`ru_maxrss`), both per invocation. The three phase durations are parsed from the single `phases-ms` line, and the checker-pool record count from the `check (one worker)` line. The residual is wall time minus the sum of the phases, signed.
- **Requirements:** those of #148. Per invocation: exactly one phase line, exit 0, within the limit, the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the three builds.
- **Counted blocks:** 8 more per fixture, in the same orders. User-space instructions and cycles were counted through `perf_event_open`, using the JsonLib benchmark counters (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 144 rows (72 timed, 72 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl), one line per invocation, with the fields `fixture`, `build`, `mode` (`time` or `count`), `block`, `order`, `position`, `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `phase_lines`, `frontend_and_prepare_ms`, `jobs_index_ms`, `check_ms`, `residual_ms`, `pool_records`, `pool_parity`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles` (user space).

## Primary comparison: direct-ms against runtime-ms

Milliseconds unless marked, median (range) over the 8 timed blocks. The delta is direct-ms minus runtime-ms within each block.

| fixture | measure | runtime-ms | direct-ms | paired delta |
|---|---|--:|--:|--:|
| `init-prelude` | elapsed | 631.6 (631.1–633.9) | 392.0 (391.5–394.0) | −239.4 (−241.9 to −237.1) |
| | frontend-and-prepare | 343.5 (343.0–345.0) | 104.0 (103.0–105.0) | −240.0 (−241.0 to −238.0) |
| | jobs-index | 3.0 (3.0–3.0) | 3.0 (3.0–3.0) | 0.0 (0.0–0.0) |
| | check | 272.0 (271.0–273.0) | 272.0 (272.0–273.0) | 0.0 (−1.0–1.0) |
| | residual | 13.0 (12.7–13.5) | 13.3 (12.9–14.0) | 0.2 (−0.4–1.3) |
| | peak RSS, MiB | 32.7 (32.7–32.9) | 34.9 (34.8–35.0) | 2.2 (2.0–2.3) |
| `grind-ring-5` | elapsed | 2572.1 (2569.3–2577.3) | 2110.2 (2108.1–2232.2) | −460.5 (−469.0 to −340.3) |
| | frontend-and-prepare | 699.5 (699.0–706.0) | 245.0 (244.0–253.0) | −454.5 (−462.0 to −446.0) |
| | jobs-index | 6.0 (6.0–7.0) | 6.0 (5.0–6.0) | 0.0 (−2.0–0.0) |
| | check | 1850.5 (1849.0–1853.0) | 1844.5 (1843.0–1967.0) | −6.0 (−9.0–116.0) |
| | residual | 14.7 (14.3–15.5) | 14.4 (14.1–15.2) | −0.2 (−1.3–0.7) |
| | peak RSS, MiB | 137.0 (136.8–137.0) | 136.6 (135.4–136.8) | −0.4 (−1.4 to −0.2) |
| `let-ladder` (control) | elapsed | 458.1 (457.4–567.9) | 419.3 (417.9–420.5) | −38.8 (−149.0 to −37.1) |
| | frontend-and-prepare | 45.0 (45.0–46.0) | 12.0 (11.0–12.0) | −33.0 (−35.0 to −33.0) |
| | jobs-index | 0.0 (0.0–1.0) | 0.0 (0.0–1.0) | 0.0 (−1.0–1.0) |
| | check | 399.0 (399.0–509.0) | 394.0 (393.0–395.0) | −5.0 (−116.0 to −4.0) |
| | residual | 13.5 (12.9–14.3) | 13.6 (12.9–14.5) | 0.0 (−0.9–1.0) |
| | peak RSS, MiB | 228.7 (228.6–228.8) | 228.8 (228.8–229.1) | 0.2 (0.0–0.3) |

Two timed runs were slow in their check phase, and both are kept:
- direct-ms on `grind-ring-5`, block 5, position 2: check 1967 ms, elapsed 2232 ms;
- runtime-ms on `let-ladder`, block 7, position 0: check 509 ms, elapsed 568 ms.

They account for the far ends of the check and elapsed ranges above. In each case the front end and the other phases of the same run are normal. In the remaining-gap table, the low ends of the `grind-ring-5` elapsed (174.5) and check (−9.0) ranges come from upstream-ms block 0, whose check took 1854 ms against 1837–1841 ms in the other blocks.

Two counted runs of runtime-ms on `grind-ring-5` were also slow in their check phase: block 3 (check 1964 ms, elapsed 2683.5 ms) and block 7 (check 1962 ms, elapsed 2680.8 ms), against 1849–1859 ms in the other counted blocks. Counted rows enter only the instruction medians below.

User-space instructions, median of the counted blocks, ×10⁹ (upstream-ms / runtime-ms / direct-ms): `init-prelude` 1.27 / 3.47 / 1.88, `grind-ring-5` 8.71 / 13.19 / 10.21, `let-ladder` 2.59 / 2.88 / 2.66.

## Decision checks

- **On both targets the adoption criterion is met.** The front-end delta of direct-ms against runtime-ms is negative in every block: −238 to −241 ms on `init-prelude`, −446 to −462 ms on `grind-ring-5`. The median elapsed delta is negative: −239.4 ms and −460.5 ms. All requirements were met. Direct-ms removes 75 % and 71 % of the elapsed gap to upstream that runtime-ms had in this run.
- **The control shows no regression.** Against runtime-ms, direct-ms is faster in every block: front end −33 to −35 ms, elapsed −38.8 ms median. Peak RSS is equal within 0.3 MiB.
- **Peak RSS on `init-prelude`** rises by 2.2 MiB against runtime-ms, but stays 0.8 MiB below upstream.

## The remaining gap: direct-ms against upstream-ms

Paired direct-ms minus upstream-ms, median (range), in ms:

| fixture | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB |
|---|--:|--:|--:|--:|--:|--:|
| `init-prelude` | 79.9 (79.0–81.6) | 78.0 (77.0–80.0) | 0.0 (0.0–0.0) | 1.0 (0.0–2.0) | 0.8 (0.0–1.8) | −0.8 (−1.2 to −0.7) |
| `grind-ring-5` | 188.3 (174.5–311.6) | 182.0 (180.0–190.0) | 0.0 (−1.0–0.0) | 5.5 (−9.0–129.0) | 1.5 (0.5–2.2) | −1.5 (−2.7 to −1.2) |
| `let-ladder` | 5.1 (4.1–6.3) | 8.0 (8.0–9.0) | 0.0 (−1.0–1.0) | −4.0 (−5.0 to −3.0) | 0.6 (−0.1–1.3) | −0.9 (−1.1 to −0.7) |

The front end still holds almost all of the remaining gap: 0.98 of the median elapsed delta on `init-prelude` and 0.97 on `grind-ring-5`. Direct-ms spends 104 and 245 ms in front end and preparation, against 26 and 63 ms for upstream-ms: 4.0 and 3.9 times as long, down from 13.2 and 11.1 times for runtime-ms. On the control the whole-process gap is 5 ms, with the front end at +8 ms and checking at −4 ms.
