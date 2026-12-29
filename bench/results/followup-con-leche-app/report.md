# con-leche whole-checker wall time: the JsonLib app dispatch optimization (#144)

A serial comparison of three builds on the five fixtures from #142:
- upstream con-leche (baseline);
- the original JsonLib adapter (adapter);
- the adapter with a direct path for `app` records (app).

The primary metric is the wall time of the whole process, app relative to adapter. App relative to upstream gives the remaining gap.

## Revisions

| build | repository and revision | build command |
|---|---|---|
| baseline | `leanprover/con-leche` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e` | `lake build con-leche` |
| adapter | `oliver-butterley/con-leche` at `043c14c744198062c0e6272b2974a9e53c889cf3` | `lake build json-lib-bench json-lib-smoke` |
| app | `oliver-butterley/con-leche` at `e9eb1b10e52186300d606867967d030a89147ba3` (one commit on top of the adapter) | `lake build json-lib-bench json-lib-smoke` |

All three are clean checkouts with Lean v4.37.0 (`leanprover/lean4:v4.37.0`) and the same build settings. Both adapters resolve JsonLib to `3a523ee43cced67caed770b4a14da189986fb833`.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet as for the final benchmark passes. All three builds ran under identical settings: same core, warm page cache and no extra resource limits. Each invocation had a 120 s timeout.

## Inputs and parity

Extracted from the baseline's tracked `tests/arena/lean-arena-tests.tar.gz`. The hashes match the request, and all three builds read the same files.

| fixture | lines | declarations | SHA-256 |
|---|--:|--:|---|
| `good/perf/let-ladder.ndjson` | 10,398 | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |
| `good/perf/beta-ladder.ndjson` | 10,377 | 11 | `0b17ce0ad997f3443a7549d5c2fe062bc6d592ad89ecc00ecedd5a91834f15a1` |
| `good/init-prelude.ndjson` | 63,723 | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | 199,196 | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/app-lam.ndjson` | 28,573 | 21 | `3f7b7a595dc29b0e289c9031c4edaef42d0e12b8aee3cbb48cf15cb715adc09a` |

Both `json-lib-smoke` commands (adapter and app) exited 0 and reported every line agreeing on all five fixtures, with the expected line counts. The app build's targeted guards (reordered, escaped and duplicate keys, numeric spellings, fallback records) are compile-time `#guard` checks in `JsonLibSmoke.lean`, so they passed when the build succeeded.

## Commands and procedure

```sh
baseline/.lake/build/bin/con-leche --verified --jobs=1 FILE
adapter/.lake/build/bin/json-lib-bench FILE
app/.lake/build/bin/json-lib-bench FILE
```

- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 7 per fixture, each running every build once. Blocks 0 to 5 use the six orders of the request in its sequence. Block 6 repeats `baseline adapter app` on let-ladder and grind-ring-5, `adapter app baseline` on beta-ladder and app-lam, and `app baseline adapter` on init-prelude. Every row records its `block`, `order` and `position`.
- **Wall time:** a monotonic clock in nanoseconds around the whole child process, from just before `exec` to `wait4`.
- **Peak RSS:** `ru_maxrss` from `wait4`, per invocation. The tables give the median over the 7 timed invocations of each build and fixture; the spread of any build on any fixture was at most 1.6 MiB.
- **Counted blocks:** 7 more per fixture, in the same rotating orders. User-space instructions and cycles were counted through `perf_event_open`, opened before `exec` and inherited by every thread, using the JsonLib benchmark suite's counters (`bench/suite/counters.py`). They were kept out of the timed blocks. The `perf` tool is not installed on the machine.
- **Checks:** every invocation had to exit 0 within 120 s and print `accepted N declarations` with the expected N. All 105 primary and 105 counted rows passed. No fixture was stopped and no data is missing.

Raw data: [`results.jsonl`](results.jsonl), one line per invocation, with the fields `fixture`, `build`, `mode` (`time` or `count`), `block`, `order`, `position`, `elapsed_ns`, `exit`, `timeout`, `declarations`, `expected_declarations`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles` (user space).

## Results

Elapsed time in milliseconds, median (range) over the 7 timed blocks:

| fixture | baseline | adapter | app |
|---|--:|--:|--:|
| `let-ladder` | 414.4 (413.8–415.7) | 530.9 (530.1–532.4) | 498.1 (497.2–498.7) |
| `beta-ladder` | 765.8 (763.7–767.7) | 875.2 (872.4–992.3) | 842.2 (838.6–847.8) |
| `init-prelude` | 312.7 (311.9–312.9) | 843.5 (841.5–849.0) | 678.6 (676.9–680.5) |
| `grind-ring-5` | 1921.6 (1918.9–2039.9) | 3415.7 (3409.7–3427.4) | 2607.3 (2606.3–2716.9) |
| `app-lam` | 4198.4 (4196.2–4309.6) | 4405.7 (4397.8–4626.6) | 4317.4 (4313.7–4424.6) |

Ratios within each block, median (range). A comparison is inconclusive when the two elapsed ranges overlap.

| fixture | app / adapter | verdict | app / upstream | verdict |
|---|--:|---|--:|---|
| `let-ladder` | 0.937 (0.935–0.939) | app faster | 1.201 (1.198–1.203) | app slower |
| `beta-ladder` | 0.961 (0.854–0.967) | app faster | 1.100 (1.093–1.109) | app slower |
| `init-prelude` | 0.803 (0.801–0.808) | app faster | 2.170 (2.165–2.180) | app slower |
| `grind-ring-5` | 0.764 (0.761–0.795) | app faster | 1.358 (1.278–1.416) | app slower |
| `app-lam` | 0.980 (0.933–1.006) | inconclusive | 1.028 (1.002–1.054) | app slower |

Peak RSS and instructions, medians:

| fixture | peak RSS MiB: baseline / adapter / app | user instructions ×10⁹: baseline / adapter / app | instructions, app / adapter |
|---|--:|--:|--:|
| `let-ladder` | 230 / 288 / 288 | 2.59 / 3.29 / 3.06 | 0.929 |
| `beta-ladder` | 216 / 274 / 274 | 4.97 / 5.66 / 5.42 | 0.959 |
| `init-prelude` | 36 / 91 / 92 | 1.27 / 4.79 / 3.64 | 0.759 |
| `grind-ring-5` | 138 / 195 / 195 | 8.71 / 18.93 / 13.33 | 0.704 |
| `app-lam` | 1257 / 1317 / 1319 | 22.14 / 23.59 / 22.98 | 0.974 |

## Checks against the request's criteria

- **The advance criterion is met.** App improves both `init-prelude` (0.803) and `grind-ring-5` (0.764) beyond the observed variation: the elapsed ranges do not overlap. No other fixture regresses: let-ladder and beta-ladder improve, and app-lam is inconclusive (ranges overlap, median 0.980).
- **The remaining gap to upstream** is 1.03 to 2.17 times the upstream time: largest on `init-prelude` (2.17) and `grind-ring-5` (1.36), the record-heavy inputs.
- **Memory is unchanged by the optimization.** Peak RSS of app equals that of the adapter within 2 MiB, and both stay 55 to 62 MiB above upstream on every fixture.
