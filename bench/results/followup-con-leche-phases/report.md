# Where the serial con-leche gap lies after runtime-only imports (#148)

#146 (results #147) left a whole-process gap to upstream of 322 ms on `init-prelude` and 658 ms on `grind-ring-5`. This run compares the phases that both con-leche entry points already time, to find where that gap lies. The builds are diagnostic: their whole-process numbers apply to these builds only, and #147 has the production-build results.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream-ms | `oliver-butterley/con-leche` at `bee03acbd5198801ece7c2c68e852fd7f4b3ffb9` | `lake build con-leche` |
| runtime-ms | `oliver-butterley/con-leche` at `b523eea5efe9211519f60700aa63e0d1d06e1a2c` | `lake build json-lib-bench json-lib-smoke` |

Each build is one commit, "Report serial checker phases in milliseconds", on top of the #146 base: upstream `2605918` and runtime `857f65d`. The commit changes the stats line to `phases-ms: frontend-and-prepare=… jobs-index=… check=…`.

Both are separate clean checkouts with Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the default Lake build settings. runtime-ms resolves JsonLib to `3a523ee43cced67caed770b4a14da189986fb833`.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet. These are the conditions and the parent harness of #146.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e`. The hashes match #146.

| fixture | role | declarations | SHA-256 |
|---|---|--:|---|
| `good/init-prelude.ndjson` | target | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | target | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/let-ladder.ndjson` | control | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |

Before timing, runtime-ms's `json-lib-smoke` exited 0 on the three files, with exact line-record parity (63,723, 199,196 and 10,398 lines agree). Its 34 decoder boundary checks ran first and passed.

## Commands and procedure

```sh
upstream-ms/.lake/build/bin/con-leche --verified --jobs=1 FILE
runtime-ms/.lake/build/bin/json-lib-bench FILE
```

- **Progress:** off. Neither command passes `--progress`; con-leche has no heartbeat without it, and `json-lib-bench` passes `.off`.
- **Limits and warm-up:** a 120 s limit per invocation, and one warm-up run per build and fixture, not recorded.
- **Timed pairs:** 8 per fixture, alternating the order. Upstream-ms ran first in pair 0 on `init-prelude` and `let-ladder`, runtime-ms first on `grind-ring-5`. Every row records `pair`, `order` and `position`.
- **What is recorded:** wall time from a monotonic clock in nanoseconds around the whole child, and peak RSS from `wait4` (`ru_maxrss`), both per invocation. The three phase durations are parsed from the single `phases-ms` line. The checker-pool record count is parsed from the `check (one worker)` line.
- **Residual:** wall time minus the sum of the three phases, signed and unassigned. It combines work before the first and after the last internal mark (including the diagnostic reporting), the parent's observation and clock rounding.
- **Requirements, per invocation:** exactly one phase line, exit 0, within the limit, the `accepted N declarations (--verified)` verdict with the expected N, and a checker-pool count. Per pair, both builds must report the same checker-pool count.
- **Counted pairs:** 8 more per fixture, in the same orders. User-space instructions and cycles were counted through `perf_event_open`, opened before `exec` and inherited by every thread, using the JsonLib benchmark counters (`bench/suite/counters.py`). They were kept out of the timed pairs.
- **Outcome:** all 96 rows (48 timed, 48 counted) met every requirement. No input was stopped. Checker-pool counts agree in every pair: 1,777, 2,186 and 17 records. The checker-pool count is a different quantity from the verdict's declaration count (`grind-ring-5` 2,186 against 2,185, `let-ladder` 17 against 13); both builds agree on each.

Raw data: [`results.jsonl`](results.jsonl), one line per invocation, with the fields `fixture`, `build`, `mode` (`time` or `count`), `pair`, `order`, `position`, `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `phase_lines`, `frontend_and_prepare_ms`, `jobs_index_ms`, `check_ms`, `residual_ms`, `pool_records`, `pool_parity`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles` (user space).

## Results

Milliseconds unless marked, median (range) over the 8 timed pairs. The last column is runtime-ms minus upstream-ms within each pair.

### `init-prelude` (target)

| measure | upstream-ms | runtime-ms | paired delta |
|---|--:|--:|--:|
| elapsed | 311.4 (311.2–312.2) | 631.5 (629.9–632.3) | 319.9 (318.7–320.4) |
| frontend-and-prepare | 25.0 (25.0–26.0) | 343.5 (343.0–344.0) | 318.0 (318.0–319.0) |
| jobs-index | 3.0 (2.0–3.0) | 3.0 (3.0–3.0) | 0.0 (0.0–1.0) |
| check | 271.0 (271.0–271.0) | 271.5 (271.0–273.0) | 0.5 (0.0–2.0) |
| residual | 12.3 (11.4–12.9) | 12.9 (12.4–13.8) | 0.7 (0.1–1.4) |
| peak RSS, MiB | 35.7 (35.6–35.9) | 32.8 (32.5–32.8) | −3.0 (−3.2 to −2.8) |

### `grind-ring-5` (target)

| measure | upstream-ms | runtime-ms | paired delta |
|---|--:|--:|--:|
| elapsed | 1924.5 (1918.1–1928.8) | 2571.9 (2569.3–2583.3) | 651.1 (644.4–657.0) |
| frontend-and-prepare | 63.0 (63.0–67.0) | 700.0 (699.0–707.0) | 637.0 (635.0–640.0) |
| jobs-index | 6.0 (6.0–6.0) | 6.5 (6.0–7.0) | 0.5 (0.0–1.0) |
| check | 1841.0 (1836.0–1843.0) | 1852.0 (1847.0–1861.0) | 13.5 (6.0–18.0) |
| residual | 13.4 (12.5–14.9) | 14.6 (14.3–15.4) | 1.1 (−0.6–2.3) |
| peak RSS, MiB | 137.9 (137.8–138.2) | 137.0 (136.8–137.0) | −1.1 (−1.3 to −0.8) |

### `let-ladder` (control)

| measure | upstream-ms | runtime-ms | paired delta |
|---|--:|--:|--:|
| elapsed | 414.2 (413.8–477.1) | 457.7 (457.1–459.2) | 43.3 (−19.5–44.1) |
| frontend-and-prepare | 4.0 (3.0–4.0) | 45.0 (44.0–46.0) | 41.0 (40.0–42.0) |
| jobs-index | 0.0 (0.0–1.0) | 0.0 (0.0–1.0) | 0.0 (−1.0–1.0) |
| check | 398.0 (397.0–452.0) | 399.0 (398.0–400.0) | 1.0 (−54.0–3.0) |
| residual | 13.0 (12.2–21.1) | 13.7 (13.0–14.6) | 0.8 (−6.5–1.3) |
| peak RSS, MiB | 229.8 (229.6–229.9) | 228.7 (228.7–228.8) | −1.0 (−1.1 to −0.9) |

Two upstream-ms control runs were slow: pair 3 (run second, 466 ms, check 449 ms) and pair 4 (run first, 477 ms, check 452 ms, residual 21 ms), against a usual check of 397–398 ms. Both are kept; no cause was identified. They make the control's paired wall delta negative in those two pairs, and pair 4 sets the negative ends of the elapsed, check and residual ranges. The control's front-end delta stayed at 40–42 ms in all eight pairs. None of the counted control runs was slow. One counted target run was: `grind-ring-5` upstream-ms in counted pair 2 (run second) took 2035.8 ms with check 1954 ms, against 1836–1840 ms in the other counted upstream runs; counted rows enter only the instruction medians.

User-space instructions, median of the counted pairs, ×10⁹ (upstream-ms / runtime-ms): `init-prelude` 1.27 / 3.47, `grind-ring-5` 8.71 / 13.19, `let-ladder` 2.59 / 2.88.

## Attribution

| fixture | front-end delta positive in every pair | median front-end delta / median wall delta | check | jobs-index | residual |
|---|---|--:|--:|--:|--:|
| `init-prelude` | yes (318–319 ms) | 0.994 | 0.002 | 0.000 | 0.002 |
| `grind-ring-5` | yes (635–640 ms) | 0.978 | 0.021 | 0.001 | 0.002 |
| `let-ladder` | yes (40–42 ms) | 0.947 | 0.023 | 0.000 | 0.019 |

- **On both targets, the request's criterion for narrowing the investigation to the front end is met.** The front-end-and-preparation delta is positive in every pair, and its median is 0.99 and 0.98 of the median wall-time delta, far above the half required. The smallest pair delta exceeds half the median wall delta by 158 ms on `init-prelude` (318 against 159.9 ms) and 309 ms on `grind-ring-5` (635 against 325.6 ms), well beyond the 1 ms resolution of the phase counters.
- **What the phase contains.** Frontend-and-prepare covers file I/O, framing, decoding, state updates and preparation together; this run does not separate them. Meeting the criterion supports a narrower attribution trial across those operations. It does not locate the gap in decoding.
- **The other phases account for little.** Outside the front end, the median deltas add up to 0.4 % (`init-prelude`) and 2.3 % (`grind-ring-5`) of the median wall delta; per pair they are at most 0.8 % and 2.9 %. Checking adds 0.5 ms on `init-prelude` and 13.5 ms on `grind-ring-5`. The latter is small (about 0.7 % of its check time) but positive in all eight pairs (6 to 18 ms), more than counter rounding explains; equal checker-pool counts show compatible inputs to checking, not equal work inside it. Median jobs-index and residual deltas on the targets are at most 1.1 ms; per pair they range from 0 to 1 ms and from −0.6 to 2.3 ms. The control shows the same front-end pattern at small scale, a 40–42 ms front-end delta in every pair (median 41), while its wall and check deltas are unstable because of the two slow upstream runs.
- **The front end itself:** runtime-ms spends 343.5 ms on 3.71 MB (`init-prelude`) and 700 ms on 10.18 MB (`grind-ring-5`) in front end and preparation, against 25 and 63 ms for upstream-ms. As phase time per input byte (not decoder throughput), that is about 11 and 15 MB/s against about 150 and 160 MB/s, roughly 11 to 14 times as long. In these diagnostic builds peak RSS is 1 to 3 MiB lower than upstream's.
