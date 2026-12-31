# con-leche: the reader swapped alone, to find where the all-Lean gap is (#256)

#239 (results #252) found con-leche's cursor reader at parity with upstream when JsonLib has its routines in C. In the all-Lean build it was +1.51 % (`init-prelude`) and +0.57 % (`grind-ring-5`) slower in median elapsed time. On `grind-ring-5` most of that gap was in the check phase.

This run separates the reader from the program around it. A new flag, `json-lib-bench --upstream-reader FILE`, reads the file with con-leche's own serial stream parse (`parseStreamG` at one job, the reader of `con-leche --jobs=1`) instead of JsonLib's cursor. The binary, driver, preparation and check stay the same.

The run is diagnostic, with no pass or fail decision. Whole-process numbers apply to these diagnostic builds only.

## Findings

- **On `init-prelude` the all-Lean gap is half reader, half program.** B − A is +5.2 ms (+1.66 %).
  - **The reader (B − C):** +2.4 ms, slower in all 10 blocks. That is +2.0 ms in the front end, also in all 10 blocks, with 1.87 % more instructions.
  - **The binary and driver around the same reader (C − A):** +2.6 ms, mostly in the check phase (+2.0 ms) and the residual (+0.4 ms). The front end is equal (median 0).
- **JsonLib's reader with the routines in C, in the front end (D − E):** −3.0 ms on `grind-ring-5`, below 0 in all 10 blocks; −1.0 ms on
  `init-prelude`, one tick of the 1 ms phase timer (7 blocks below 0, 3 equal). Elapsed time is not faster: +0.2 and +1.8 ms.
- **On `grind-ring-5`, the check phase moves with changes that do not touch its code.** The check phase is the same code in every
  configuration:
  - **linking JsonLib's routines in C without calling them (E − C):** check +9.0 ms, above 0 in all 10 blocks, with no change in
    instructions (+0.00 %); on the control (`let-ladder`) the same change is −4.0 ms. This is a layout effect.
  - **swapping only the reader, same binary (B − C):** check +6.0 ms in all 10 blocks. Here the whole process also runs about 53
    million more instructions (+0.62 %, +49 to +57 million in every counted block), about 11 ms of work at this run's rate. The
    front end, at +1.0 ms, cannot hold most of them. So part of this check delta may be extra work in the check caused by JsonLib's
    reader (for example through the shape of the records it produces), and part may be layout. Instructions are counted for the
    whole process only, so the run cannot separate the two.

  These moves have the size of the check-phase gap #252 reported (+8.0 ms).
- **The all-Lean reader on `grind-ring-5` (B − C):** the front end is +1.0 ms (above 0 in 9 of 10 blocks); the whole process is
  +7.1 ms (above 0 in all 10).
- **The headline varies from run to run.** In this run, B − A on `grind-ring-5` is +4.6 ms (+0.24 %), against +10.9 ms (+0.57 %) for fits-lean in #252. B is #252's fits-lean binary plus the code of the new flag. Its check phase is 1840.5 ms here, against 1845.5 ms in #252.
- **The control shows no regression:** no comparison has a median elapsed delta above +0.5 % on `let-ladder`. The largest is C − A, at +0.35 %.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` (`bench/upstream-phase-ms`) | `lake build con-leche` |
| swap-lean | `oliver-butterley/con-leche` at `e51b7ef9e8c66ad86975868697aa0fc8518888d9` (`bench/reader-swap-lean`) | `lake build json-lib-bench json-lib-smoke` |
| swap-fast | `oliver-butterley/con-leche` at `c1308b414461141e48dcdbb5dc761da494886b10` (`bench/reader-swap-fast`) | `lake build json-lib-bench json-lib-smoke` |

- upstream-ms is the same clean checkout and build as in #157, #190, #230 and #239. swap-lean and swap-fast are new clean checkouts.
- `git diff` from #239's `c6b3c8c` to swap-lean, and from `cb6c835` to swap-fast, touches only `JsonLibBench.lean`.
- All three use Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings, with no `-K` or `-R` options.
- In both built checkouts `.lake/packages/JsonLib` is at `b236d93798db5457236f138861f82feb70003e59`.
- **Mode check:** `nm` finds 0 `json_lib_` symbols in swap-lean's `json-lib-bench` and `json-lib-smoke`, and 12 in each of swap-fast's.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the harness of #157, #190 and #239.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes and line counts match #190 and #239.

| fixture | role | lines | declarations | SHA-256 |
|---|---|--:|--:|---|
| `good/init-prelude.ndjson` | target | 63,723 | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 199,196 | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 10,398 | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, `json-lib-smoke` of both swap builds exited 0 on the three files:
- exact line-record parity: 63,723, 199,196 and 10,398 lines agree;
- on each file, `1 deferred by the first reader` and `1 left by the cursor reader`, the header;
- its guard cases passed.

## Configurations and procedure

| config | build | reader | command |
|---|---|---|---|
| A | upstream-ms | upstream | `con-leche --verified --jobs=1 FILE` |
| B | swap-lean | JsonLib | `json-lib-bench FILE` |
| C | swap-lean | upstream | `json-lib-bench --upstream-reader FILE` |
| D | swap-fast | JsonLib | `json-lib-bench FILE` |
| E | swap-fast | upstream | `json-lib-bench --upstream-reader FILE` |

- **Progress and limits:** progress disabled, and a 120 s limit per invocation.
- **Warm-up:** one run of each configuration per fixture, not recorded.
- **Timed blocks:** 10 per fixture, each running the five configurations once. Blocks 0 to 4 are the rotations of A B C D E, and blocks 5 to 9 those of E D C B A, so each configuration takes each position twice.
- **What is recorded:** as in #239. Monotonic wall time around the whole child, peak RSS from `wait4`, user and system time, the three phase durations from the single `phases-ms` line, the signed residual, and the checker-pool record count.
- **Requirements:** those of #239. Per invocation: exactly one phase line, exit 0, within the limit, and the `accepted N declarations (--verified)` verdict with the expected N. Per block: the same checker-pool count across the five configurations.
- **Counted blocks:** 10 more per fixture, in the same orders, counting user-space instructions and cycles through `perf_event_open` (`bench/suite/counters.py`). They were kept out of the timed blocks.
- **Outcome:** all 300 rows (150 timed, 150 counted) met every requirement. No input was stopped. Checker-pool counts agree in every block: 1,777, 2,186 and 17 records.

Raw data: [`results.jsonl`](results.jsonl). It has the fields of #239's `results.jsonl`, plus `config` (`A` to `E`) and `reader` (`upstream` or `jsonlib`). `build` names the executable's checkout (`upstream-ms`, `swap-lean`, `swap-fast`).

## Results

Times are in ms unless marked: medians over the 10 timed blocks, with ranges in brackets. Instructions are the median of the 10 counted blocks.

The comparisons are paired deltas within each block, first configuration minus second. Square brackets give the number of blocks below, at and above 0. "% of A" is the median elapsed delta as a percentage of A's median elapsed time. The instruction column gives the ratio of the two medians from the counted blocks, as a percentage change.

The comparisons, numbered as in the issue:
1. **B − C:** the reader alone, all Lean.
2. **C − A:** the binary and driver, all Lean.
3. **D − E and E − A:** the same two, with the routines in C.
4. **E − C:** the routines in C linked but not used.
5. **B − A and D − A:** the headline of #252.

### `init-prelude`

Medians (range) per configuration, timed blocks:

| config | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB | instructions ×10⁹ |
|---|--:|--:|--:|--:|--:|--:|--:|
| A | 312.6 (311.9 to 321.1) | 26.0 (25.0 to 26.0) | 3.0 (2.0 to 3.0) | 271.5 (270.0 to 279.0) | 12.8 (12.2 to 13.7) | 35.8 (35.7 to 35.9) | 1.2725 |
| B | 317.8 (317.3 to 319.0) | 27.0 (27.0 to 28.0) | 3.0 (3.0 to 3.0) | 274.0 (274.0 to 276.0) | 13.3 (12.6 to 14.0) | 35.2 (35.1 to 35.3) | 1.3020 |
| C | 315.6 (314.9 to 316.6) | 26.0 (25.0 to 26.0) | 3.0 (3.0 to 3.0) | 273.5 (273.0 to 275.0) | 13.4 (12.6 to 13.8) | 34.8 (34.8 to 34.9) | 1.2781 |
| D | 314.4 (313.6 to 315.1) | 25.0 (25.0 to 25.0) | 3.0 (2.0 to 3.0) | 273.0 (273.0 to 274.0) | 13.4 (12.6 to 14.1) | 35.2 (35.2 to 35.4) | 1.2808 |
| E | 314.3 (313.7 to 319.5) | 26.0 (25.0 to 28.0) | 3.0 (3.0 to 3.0) | 272.0 (272.0 to 274.0) | 13.4 (12.8 to 14.5) | 34.8 (34.8 to 34.8) | 1.2781 |

Paired deltas, median (range), ms; blocks below / at / above 0 in brackets. A's median elapsed: 312.6 ms.

| comparison | elapsed | % of A | frontend-and-prepare | jobs-index | check | residual | instructions |
|---|--:|--:|--:|--:|--:|--:|--:|
| 1. reader, all Lean (B − C) | +2.4 (+0.9 to +3.5) [0/0/10] | +0.78 % | +2.0 (+1.0 to +3.0) [0/0/10] | 0.0 (0.0 to 0.0) [0/10/0] | +1.0 (−1.0 to +3.0) [2/2/6] | −0.1 (−1.2 to +1.0) [6/0/4] | +1.87 % |
| 2. binary and driver, all Lean (C − A) | +2.6 (−5.7 to +4.7) [1/0/9] | +0.84 % | 0.0 (−1.0 to +1.0) [2/6/2] | 0.0 (0.0 to +1.0) [0/9/1] | +2.0 (−6.0 to +5.0) [1/0/9] | +0.4 (−0.3 to +1.5) [2/0/8] | +0.44 % |
| 3a. reader, C routines (D − E) | +0.2 (−5.0 to +0.6) [3/0/7] | +0.05 % | −1.0 (−3.0 to 0.0) [7/3/0] | 0.0 (−1.0 to 0.0) [1/9/0] | +1.0 (−1.0 to +1.0) [1/2/7] | +0.1 (−1.0 to +1.0) [4/0/6] | +0.21 % |
| 3b. binary and driver, C routines (E − A) | +1.8 (−1.6 to +3.2) [1/0/9] | +0.57 % | 0.0 (−1.0 to +2.0) [1/6/3] | 0.0 (0.0 to +1.0) [0/9/1] | +1.0 (−5.0 to +3.0) [1/3/6] | +0.7 (−0.4 to +1.4) [1/0/9] | +0.44 % |
| 4. C routines linked, not used (E − C) | −1.2 (−2.5 to +4.2) [9/0/1] | −0.38 % | 0.0 (−1.0 to +2.0) [1/6/3] | 0.0 (0.0 to 0.0) [0/10/0] | −1.0 (−3.0 to +1.0) [8/1/1] | −0.1 (−0.5 to +1.2) [6/0/4] | −0.00 % |
| 5a. headline, all Lean (B − A) | +5.2 (−3.0 to +6.1) [1/0/9] | +1.66 % | +1.5 (+1.0 to +3.0) [0/0/10] | 0.0 (0.0 to +1.0) [0/9/1] | +3.0 (−5.0 to +5.0) [1/0/9] | +0.4 (−0.7 to +1.5) [3/0/7] | +2.32 % |
| 5b. headline, C routines (D − A) | +1.7 (−6.5 to +3.2) [1/0/9] | +0.54 % | −1.0 (−1.0 to 0.0) [6/4/0] | 0.0 (−1.0 to +1.0) [1/8/1] | +2.0 (−6.0 to +3.0) [1/0/9] | +0.5 (−0.2 to +1.2) [2/0/8] | +0.65 % |

### `grind-ring-5`

Medians (range) per configuration, timed blocks:

| config | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB | instructions ×10⁹ |
|---|--:|--:|--:|--:|--:|--:|--:|
| A | 1921.7 (1916.9 to 2035.5) | 63.5 (63.0 to 64.0) | 6.0 (5.0 to 6.0) | 1838.5 (1833.0 to 1953.0) | 13.9 (13.1 to 15.0) | 137.9 (137.7 to 138.1) | 8.7135 |
| B | 1925.7 (1923.8 to 2043.2) | 64.0 (64.0 to 65.0) | 6.0 (6.0 to 7.0) | 1840.5 (1838.0 to 1958.0) | 14.9 (14.0 to 15.5) | 137.3 (137.2 to 137.4) | 8.7744 |
| C | 1918.1 (1915.6 to 1922.8) | 63.0 (63.0 to 64.0) | 6.0 (6.0 to 6.0) | 1834.0 (1832.0 to 1839.0) | 15.0 (13.8 to 15.7) | 136.9 (136.7 to 137.0) | 8.7208 |
| D | 1928.0 (1926.1 to 1931.6) | 60.0 (60.0 to 60.0) | 6.0 (6.0 to 6.0) | 1846.5 (1846.0 to 1851.0) | 14.6 (14.1 to 15.8) | 137.4 (137.2 to 137.5) | 8.7298 |
| E | 1926.9 (1923.5 to 2036.9) | 63.0 (62.0 to 64.0) | 6.0 (6.0 to 6.0) | 1843.0 (1840.0 to 1954.0) | 14.7 (13.9 to 15.7) | 137.0 (136.8 to 137.1) | 8.7209 |

Paired deltas, median (range), ms; blocks below / at / above 0 in brackets. A's median elapsed: 1921.7 ms.

| comparison | elapsed | % of A | frontend-and-prepare | jobs-index | check | residual | instructions |
|---|--:|--:|--:|--:|--:|--:|--:|
| 1. reader, all Lean (B − C) | +7.1 (+4.2 to +124.7) [0/0/10] | +0.37 % | +1.0 (0.0 to +2.0) [0/1/9] | 0.0 (0.0 to +1.0) [0/8/2] | +6.0 (+3.0 to +124.0) [0/0/10] | −0.3 (−1.0 to +1.6) [7/0/3] | +0.62 % |
| 2. binary and driver, all Lean (C − A) | −3.7 (−119.9 to +3.6) [7/0/3] | −0.20 % | −0.5 (−1.0 to +1.0) [5/4/1] | 0.0 (0.0 to +1.0) [0/9/1] | −5.0 (−121.0 to +3.0) [7/1/2] | +1.1 (−0.3 to +1.9) [1/0/9] | +0.08 % |
| 3a. reader, C routines (D − E) | +1.8 (−110.3 to +7.8) [2/0/8] | +0.09 % | −3.0 (−4.0 to −2.0) [10/0/0] | 0.0 (0.0 to 0.0) [0/10/0] | +4.5 (−108.0 to +11.0) [1/0/9] | +0.3 (−0.7 to +0.9) [4/0/6] | +0.10 % |
| 3b. binary and driver, C routines (E − A) | +6.4 (−110.8 to +113.8) [1/0/9] | +0.33 % | −1.0 (−1.0 to +1.0) [6/3/1] | 0.0 (0.0 to +1.0) [0/9/1] | +5.5 (−112.0 to +114.0) [1/0/9] | +0.9 (−0.3 to +1.4) [2/0/8] | +0.09 % |
| 4. C routines linked, not used (E − C) | +8.3 (+2.9 to +119.2) [0/0/10] | +0.43 % | 0.0 (−2.0 to +1.0) [1/8/1] | 0.0 (0.0 to 0.0) [0/10/0] | +9.0 (+3.0 to +119.0) [0/0/10] | −0.3 (−1.3 to +0.5) [6/0/4] | +0.00 % |
| 5a. headline, all Lean (B − A) | +4.6 (−111.1 to +123.9) [1/0/9] | +0.24 % | +1.0 (0.0 to +1.0) [0/4/6] | 0.0 (0.0 to +1.0) [0/7/3] | +2.5 (−113.0 to +122.0) [1/1/8] | +0.9 (−0.7 to +2.3) [1/0/9] | +0.70 % |
| 5b. headline, C routines (D − A) | +6.2 (−105.1 to +12.1) [1/0/9] | +0.32 % | −3.5 (−4.0 to −3.0) [10/0/0] | 0.0 (0.0 to +1.0) [0/9/1] | +8.0 (−103.0 to +15.0) [1/0/9] | +1.1 (−0.9 to +1.9) [1/0/9] | +0.19 % |

### `let-ladder` (control)

Medians (range) per configuration, timed blocks:

| config | elapsed | frontend-and-prepare | jobs-index | check | residual | peak RSS, MiB | instructions ×10⁹ |
|---|--:|--:|--:|--:|--:|--:|--:|
| A | 414.3 (413.6 to 415.4) | 4.0 (3.0 to 4.0) | 0.0 (0.0 to 1.0) | 397.0 (396.0 to 398.0) | 13.4 (12.9 to 14.1) | 229.7 (229.7 to 229.9) | 2.5853 |
| B | 415.4 (415.2 to 417.0) | 4.0 (3.0 to 4.0) | 0.0 (0.0 to 1.0) | 397.0 (397.0 to 399.0) | 14.2 (13.8 to 14.8) | 227.1 (227.0 to 227.3) | 2.5930 |
| C | 416.0 (415.5 to 416.6) | 4.0 (3.0 to 4.0) | 0.0 (0.0 to 1.0) | 398.0 (398.0 to 399.0) | 13.8 (13.2 to 14.5) | 228.8 (228.7 to 228.9) | 2.5909 |
| D | 411.1 (409.2 to 412.9) | 3.0 (3.0 to 4.0) | 0.0 (0.0 to 1.0) | 393.5 (391.0 to 395.0) | 14.1 (13.2 to 14.9) | 227.2 (227.0 to 227.4) | 2.5911 |
| E | 411.9 (411.0 to 525.5) | 4.0 (3.0 to 4.0) | 0.0 (0.0 to 1.0) | 394.0 (393.0 to 508.0) | 14.2 (13.1 to 15.0) | 228.8 (228.6 to 228.9) | 2.5909 |

Paired deltas, median (range), ms; blocks below / at / above 0 in brackets. A's median elapsed: 414.3 ms.

| comparison | elapsed | % of A | frontend-and-prepare | jobs-index | check | residual | instructions |
|---|--:|--:|--:|--:|--:|--:|--:|
| 1. reader, all Lean (B − C) | −0.3 (−1.4 to +0.8) [7/0/3] | −0.08 % | 0.0 (−1.0 to +1.0) [2/7/1] | 0.0 (−1.0 to +1.0) [1/6/3] | −1.0 (−2.0 to 0.0) [6/4/0] | +0.3 (−0.3 to +1.0) [4/0/6] | +0.08 % |
| 2. binary and driver, all Lean (C − A) | +1.4 (+0.3 to +2.8) [0/0/10] | +0.35 % | 0.0 (−1.0 to +1.0) [2/6/2] | 0.0 (−1.0 to +1.0) [1/8/1] | +1.0 (0.0 to +2.0) [0/2/8] | +0.4 (−0.3 to +1.4) [1/0/9] | +0.21 % |
| 3a. reader, C routines (D − E) | −0.8 (−115.3 to +1.3) [6/0/4] | −0.18 % | −1.0 (−1.0 to +1.0) [6/3/1] | 0.0 (−1.0 to +1.0) [1/6/3] | −0.5 (−115.0 to +2.0) [5/2/3] | +0.2 (−1.2 to +1.0) [4/0/6] | +0.01 % |
| 3b. binary and driver, C routines (E − A) | −2.6 (−4.3 to +111.4) [8/0/2] | −0.63 % | 0.0 (−1.0 to +1.0) [2/5/3] | 0.0 (−1.0 to +1.0) [1/8/1] | −3.5 (−4.0 to +111.0) [8/0/2] | +0.9 (−0.6 to +2.1) [3/0/7] | +0.22 % |
| 4. C routines linked, not used (E − C) | −4.1 (−5.6 to +109.7) [8/0/2] | −0.99 % | 0.0 (−1.0 to +1.0) [2/5/3] | 0.0 (−1.0 to +1.0) [1/8/1] | −4.0 (−6.0 to +110.0) [8/0/2] | −0.1 (−0.9 to +1.4) [6/0/4] | +0.00 % |
| 5a. headline, all Lean (B − A) | +1.3 (+0.4 to +2.1) [0/0/10] | +0.31 % | 0.0 (−1.0 to +1.0) [2/7/1] | 0.0 (−1.0 to +1.0) [1/6/3] | 0.0 (0.0 to +2.0) [0/8/2] | +0.9 (+0.3 to +1.3) [0/0/10] | +0.30 % |
| 5b. headline, C routines (D − A) | −3.1 (−5.7 to −1.5) [10/0/0] | −0.75 % | 0.0 (−1.0 to 0.0) [4/6/0] | 0.0 (0.0 to +1.0) [0/8/2] | −3.0 (−7.0 to −2.0) [10/0/0] | +0.5 (−0.3 to +1.5) [1/0/9] | +0.22 % |


## Slow runs

Four timed runs took more than 3 % longer than the median of their configuration and fixture. All are kept. In each, the extra time is in the check phase; the front end is normal.

| fixture | config | block, position | elapsed | phases (front end, index, check, residual) |
|---|---|---|--:|---|
| `grind-ring-5` | A | 1, 4 | 2035.5 | 63, 6, 1953, 13.5 |
| `grind-ring-5` | E | 4, 0 | 2036.9 | 63, 6, 1954, 13.9 |
| `grind-ring-5` | B | 8, 0 | 2043.2 | 64, 6, 1958, 15.2 |
| `let-ladder` | E | 2, 2 | 525.5 | 4, 0, 508, 13.5 |

They set the far ends of the ranges they fall in. With 10 blocks, the medians are not affected by a single slow run.

Four counted runs on `grind-ring-5` were also more than 3 % slower than their medians. They enter only the instruction medians.
- Three were slow in the check phase: C in block 0, and A in blocks 6 and 9.
- **B in block 2, position 4** (2000.3 ms: 109, 10, 1856, 25.3) was slow in every phase, which looks like an interruption.

## Peak RSS

On the two targets the five configurations stay within 1.0 MiB of each other, and on the control within 2.6 MiB (tables above). The swap builds use less than upstream-ms on every fixture. With con-leche's reader (C and E) they use 0.9 to 1.0 MiB less than A on all three fixtures.
