# con-leche whole-checker wall time: upstream frontend against the JsonLib adapter (#142)

The first serial pilot: the same con-leche checker on the same NDJSON export records, decoded once by the upstream frontend (baseline) and once by a JsonLib document per line converted to the upstream schema (candidate). The primary metric is the wall time of the whole process. This measures the cost of this particular adapter inside the full checker. It does not isolate parser throughput.

## Revisions

| | repository and revision | build |
|---|---|---|
| baseline | `leanprover/con-leche` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e` | `lake build con-leche` |
| candidate | `oliver-butterley/con-leche`, branch `bench/jsonlib-serial-checker`, at `043c14c744198062c0e6272b2974a9e53c889cf3`; Lake pins JsonLib at `3a523ee43cced67caed770b4a14da189986fb833` | `lake build json-lib-bench json-lib-smoke` |

Both use Lean v4.37.0 and were built from clean checkouts with the same settings.

## Machine

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet as for the final benchmark passes. Both builds ran under identical settings, with a 120 s timeout per invocation.

## Inputs

Extracted from the baseline's tracked `tests/arena/lean-arena-tests.tar.gz`. Both builds read the same files.

| fixture | bytes | lines | declarations | SHA-256 |
|---|--:|--:|--:|---|
| `good/perf/let-ladder.ndjson` | 468,276 | 10,398 | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |
| `good/perf/beta-ladder.ndjson` | 461,026 | 10,377 | 11 | `0b17ce0ad997f3443a7549d5c2fe062bc6d592ad89ecc00ecedd5a91834f15a1` |
| `good/init-prelude.ndjson` | 3,714,854 | 63,723 | 1777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | 10,184,724 | 199,196 | 2185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/app-lam.ndjson` | 1,276,513 | 28,573 | 21 | `3f7b7a595dc29b0e289c9031c4edaef42d0e12b8aee3cbb48cf15cb715adc09a` |

**Smoke check.** Before any timing, `json-lib-smoke` ran once on all five files. Every line was accepted by both decoders, and the records were equal: 10,398, 10,377, 63,723, 199,196 and 28,573 lines agree.

## Commands and procedure

```sh
baseline/.lake/build/bin/con-leche --verified --jobs=1 FILE
candidate/.lake/build/bin/json-lib-bench FILE
```

- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed pairs:** 7 per fixture, alternating which build ran first (the baseline first in pairs 0, 2, 4 and 6). Wall time was read from a monotonic clock (nanoseconds) around the whole child process, from just before `exec` to `wait4`. Peak RSS, user time and system time also come from `wait4` (`ru_maxrss`), the equivalent of `/usr/bin/time -v`.
- **Counted pairs:** 7 more per fixture, in the same order. User-space instructions and cycles were counted by the processor through `perf_event_open`, opened before `exec` and inherited by every thread, using the benchmark suite's own counters (`bench/suite/counters.py`). They were kept out of the timed pairs. The `perf` tool itself is not installed on the machine.
- **Checks:** every result had to exit 0, finish within the timeout and print `accepted N declarations` with the expected N. All 140 recorded invocations (70 timed, 70 counted) passed. No fixture was stopped and no row failed.

Raw data: [`results.jsonl`](results.jsonl), one line per invocation, with the fields `fixture`, `build`, `mode` (`time` or `count`), `pair`, `position` (0 = ran first), `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles` (user space).

## Results

Times in milliseconds. The ratio is candidate / baseline within each pair. "Slower" means that the candidate's range lies entirely above the baseline's, so the difference is beyond the repeat variation.

| fixture | baseline: median (range) | candidate: median (range) | ratio: median (range) | verdict | peak RSS MiB, baseline / candidate | user instructions ×10⁹, baseline / candidate (ratio) |
|---|--:|--:|--:|---|--:|--:|
| `let-ladder` | 414.0 (413.1–415.0) | 531.6 (531.0–532.3) | 1.283 (1.282–1.287) | candidate slower | 230 / 287 | 2.59 / 3.29 (1.27) |
| `beta-ladder` | 767.8 (763.2–773.8) | 876.9 (870.9–878.2) | 1.143 (1.133–1.149) | candidate slower | 216 / 274 | 4.96 / 5.65 (1.14) |
| `init-prelude` | 312.5 (312.2–313.3) | 843.1 (842.4–844.6) | 2.698 (2.693–2.702) | candidate slower | 36 / 92 | 1.27 / 4.79 (3.76) |
| `grind-ring-5` | 1922.2 (1920.5–2035.8) | 3421.0 (3409.9–3541.9) | 1.778 (1.678–1.843) | candidate slower | 138 / 195 | 8.71 / 18.93 (2.17) |
| `app-lam` | 4199.0 (4194.4–4303.3) | 4400.8 (4396.9–4407.4) | 1.048 (1.023–1.050) | candidate slower | 1257 / 1317 | 22.14 / 23.59 (1.07) |

No fixture is inconclusive. The candidate is slower in every pair on every fixture, and its peak memory is 56 to 60 MiB higher on each.

## Where the difference is (explanatory only)

These numbers come from single runs outside the measurements above. They do not replace the whole-process metric.

- **The checker phase takes the same time.** The `check (one worker)` wall time printed by each build agrees within 2.5 % on every fixture (0.400 / 0.394 s, 0.763 / 0.745 s, 0.271 / 0.275 s, 1.866 / 1.875 s, 4.179 / 4.191 s). The candidate's extra time is spent before checking.
- **A fixed start-up cost.** On an empty input file both exit 0, in 19 ms (baseline) and 66 ms (candidate). The candidate's executable is 162 MB against 37 MB.
- **Decoding cost that grows with input size.** The candidate's own `parse` phase reads 0.5 s on `init-prelude` (3.7 MB) and 1.5 s on `grind-ring-5` (10.2 MB). The baseline's whole process takes only 41 ms and 56 ms more than its check phase on those two files. Taking out the start-up time of each build, the adapter decodes about 7 MB/s on these two files (about 500 ms and 1480 ms). The upstream frontend takes about 22 ms and 37 ms for the same work, so it is roughly 20 to 40 times faster.

So on small inputs whose time is mostly checking (`app-lam`, `beta-ladder`), the gap is the start-up cost plus a little decoding. On inputs with many records (`init-prelude`, `grind-ring-5`), decoding in the adapter dominates.
