# con-leche peak RSS after runtime-only imports in the JsonLib adapter (#146)

A serial comparison of three builds on the five fixtures from #142 and #144:
- upstream con-leche;
- the JsonLib adapter with the app dispatch (app);
- the same adapter with runtime-only module imports (runtime).

The two adapters share the decoder, the checker, the fixture lifetime and the JsonLib revision. The primary metric is the per-fixture median of per-invocation peak RSS.

## Pins

| build | repository and revision | build command |
|---|---|---|
| upstream | `leanprover/con-leche` at `2605918cd2ebcb897eb357b29d3a3b7f8298a31e` | `lake build con-leche` |
| app | `oliver-butterley/con-leche` at `e9eb1b10e52186300d606867967d030a89147ba3` | `lake build json-lib-bench json-lib-smoke` |
| runtime | `oliver-butterley/con-leche` at `857f65dd698401f4cb8b3d0321d2e14880ebedb7` (one commit on top of app) | `lake build json-lib-bench json-lib-smoke` |

All three are clean checkouts (no local changes) with Lean v4.37.0 and the same build settings. Upstream and app are the same checkouts and builds as in #144. Both adapters resolve JsonLib to `3a523ee43cced67caed770b4a14da189986fb833`.

Executable sizes: upstream `con-leche` 37,074,760 bytes, app `json-lib-bench` 162,112,416 bytes, runtime `json-lib-bench` 34,011,008 bytes.

## Environment

Intel Core i7-12700, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet, as in #144. All builds ran under identical settings: same core, warm page cache and no extra resource limits. Each invocation had a 120 s timeout.

## Inputs and parity

Extracted from `tests/arena/lean-arena-tests.tar.gz` at the upstream revision. The hashes match the request, and all three builds read the same files.

| fixture | lines | declarations | SHA-256 |
|---|--:|--:|---|
| `good/perf/let-ladder.ndjson` | 10,398 | 13 | `b7f15b7399cd86b2a7c8b5c0c72d395a7cfc37a949d7e49520fd354dc4842305` |
| `good/perf/beta-ladder.ndjson` | 10,377 | 11 | `0b17ce0ad997f3443a7549d5c2fe062bc6d592ad89ecc00ecedd5a91834f15a1` |
| `good/init-prelude.ndjson` | 63,723 | 1,777 | `fc440bd35aa4ecb244836eef0c2e31c578ac4460f42665f4e8305cbc2cd2104d` |
| `good/perf/grind-ring-5.ndjson` | 199,196 | 2,185 | `f0fd36e8ad0f6e224c4be968a991d4f0643280230abe0275578e018aff0ac0f8` |
| `good/perf/app-lam.ndjson` | 28,573 | 21 | `3f7b7a595dc29b0e289c9031c4edaef42d0e12b8aee3cbb48cf15cb715adc09a` |

Both `json-lib-smoke` commands (app and runtime) exited 0, with every line agreeing on all five fixtures and the expected line counts. The runtime build's smoke program first runs its 34 decoder boundary checks (`checkCases` in `JsonLibSmokeMain.lean`), and fails on the first that does not hold. It passed them all in this smoke run.

## Commands and procedure

```sh
upstream/.lake/build/bin/con-leche --verified --jobs=1 FILE
app/.lake/build/bin/json-lib-bench FILE
runtime/.lake/build/bin/json-lib-bench FILE
```

- **Warm-up:** one run of each build per fixture, not recorded.
- **Timed blocks:** 7 per fixture, each running every build once. Blocks 0 to 5 use the six orders of the request in its sequence. Block 6 repeats `upstream app runtime` on let-ladder and grind-ring-5, `app runtime upstream` on beta-ladder and app-lam, and `runtime upstream app` on init-prelude. Every row records its `block`, `order` and `position`.
- **Wall time:** a monotonic clock in nanoseconds around the whole child process, from just before `exec` to `wait4`.
- **Peak RSS:** `ru_maxrss` from `wait4`, per invocation. The tables give the median and range over the 7 invocations of each build and fixture.
- **Counted blocks:** 7 more per fixture, in the same orders. User-space instructions and cycles were counted through `perf_event_open`, opened before `exec` and inherited by every thread, using the JsonLib benchmark counters (`bench/suite/counters.py`). They were kept out of the timed blocks. The `perf` tool is not installed on the machine.
- **No-file blocks:** 6 blocks, one per order, after the fixture runs: `con-leche --help` (exit 0) and `json-lib-bench` without arguments for both adapters (exit 3, with usage). These 18 rows are kept apart from the 105 timed and 105 counted rows.
- **Checks:** every fixture invocation had to exit 0 within 120 s and print `accepted N declarations` with the expected N. Every no-file invocation had to exit with the stated code. All 228 rows passed. No input was stopped, and nothing deviated from the request.

Raw data: [`results.jsonl`](results.jsonl), one line per invocation, with the fields `fixture` (`null` for no-file rows), `build`, `mode` (`time`, `count` or `nofile`), `block`, `order`, `position`, `elapsed_ns`, `exit`, `expected_exit` (no-file rows), `timeout`, `declarations`, `expected_declarations`, `ok`, `max_rss_kb`, `user_s`, `sys_s`, and in counted rows `instructions` and `cycles` (user space).

## Results

Peak RSS in MiB, median (range):

| fixture | upstream | app | runtime | runtime − app |
|---|--:|--:|--:|--:|
| `let-ladder` | 229.7 (229.6–229.9) | 287.8 (287.1–288.1) | 228.7 (228.6–228.8) | −59.0 |
| `beta-ladder` | 216.0 (215.9–216.1) | 273.9 (272.9–274.3) | 215.1 (214.9–215.1) | −58.8 |
| `init-prelude` | 35.8 (35.7–35.9) | 91.7 (90.5–91.9) | 32.8 (32.7–32.9) | −58.9 |
| `grind-ring-5` | 137.9 (137.8–138.0) | 195.1 (194.1–196.1) | 137.0 (136.8–137.1) | −58.1 |
| `app-lam` | 1257.1 (1256.9–1257.3) | 1318.8 (1318.4–1319.0) | 1260.0 (1259.8–1260.1) | −58.8 |
| no file | 20.6 (20.5–20.8) | 80.7 (79.5–81.2) | 19.7 (19.5–19.8) | −61.0 |

Elapsed time in milliseconds, median (range):

| fixture | upstream | app | runtime |
|---|--:|--:|--:|
| `let-ladder` | 414.3 (413.9–415.0) | 497.6 (497.2–498.3) | 459.3 (458.9–460.3) |
| `beta-ladder` | 766.8 (764.8–768.6) | 844.8 (840.9–963.3) | 802.7 (798.7–804.4) |
| `init-prelude` | 312.3 (311.6–313.3) | 679.3 (678.1–680.2) | 634.4 (633.4–635.3) |
| `grind-ring-5` | 1919.6 (1918.6–1921.7) | 2608.7 (2602.4–2723.5) | 2577.9 (2569.8–2687.7) |
| `app-lam` | 4200.5 (4197.3–4205.1) | 4317.2 (4314.2–4429.3) | 4283.9 (4280.4–4479.2) |
| no file | 11.8 (11.7–13.1) | 59.7 (59.5–62.1) | 12.5 (12.3–13.6) |

Elapsed ratios within each block, median (range). A comparison is inconclusive when the two elapsed ranges overlap.

| fixture | runtime / app | verdict | runtime / upstream | verdict |
|---|--:|---|--:|---|
| `let-ladder` | 0.923 (0.921–0.924) | runtime faster | 1.109 (1.107–1.112) | runtime slower |
| `beta-ladder` | 0.948 (0.833–0.955) | runtime faster | 1.047 (1.039–1.050) | runtime slower |
| `init-prelude` | 0.935 (0.932–0.936) | runtime faster | 2.031 (2.024–2.036) | runtime slower |
| `grind-ring-5` | 0.987 (0.945–1.031) | inconclusive | 1.342 (1.338–1.400) | runtime slower |
| `app-lam` | 0.992 (0.967–1.035) | inconclusive | 1.020 (1.018–1.066) | runtime slower |

User-space instructions, median of the counted blocks:

| fixture | ×10⁹: upstream / app / runtime | runtime / app |
|---|--:|--:|
| `let-ladder` | 2.59 / 3.06 / 2.88 | 0.943 |
| `beta-ladder` | 4.97 / 5.42 / 5.25 | 0.968 |
| `init-prelude` | 1.27 / 3.64 / 3.47 | 0.955 |
| `grind-ring-5` | 8.71 / 13.33 / 13.19 | 0.989 |
| `app-lam` | 22.14 / 22.98 / 22.80 | 0.993 |

## Checks against the request's criteria

- **The advance criterion is met.** Runtime lowers the median peak RSS by 58.9 MiB on `init-prelude` and 58.1 MiB on `grind-ring-5`, against the 20 MiB asked. No fixture has a disjoint elapsed regression against app: three are faster beyond the variation, and two are inconclusive.
- **Runtime reduces median peak RSS by about 59 MiB on the five fixtures and 61 MiB without a file.** The similar reductions support a startup contribution. Runtime's median peak RSS is within 3 MiB of upstream on every fixture: 0.9 to 3.0 MiB lower on four, and 2.9 MiB higher on `app-lam`.
- **The elapsed savings are consistent with a startup improvement.** The median no-file elapsed time is 12.5 ms for runtime and 59.7 ms for app, a difference of about 47 ms. On the fixtures, the respective median differences are 38, 42, 45, 31 and 33 ms. The two longest fixtures have overlapping elapsed ranges. The no-file invocations exercise the usage path, so their times are a separate measurement.
- **The largest remaining whole-process gaps to upstream are on the two target fixtures.** The median no-file difference is 0.6 ms (12.5 vs. 11.8 ms), while the median fixture differences are 322 ms on `init-prelude` (paired ratio 2.03) and 658 ms on `grind-ring-5` (paired ratio 1.34). These measurements establish the residual gap. Attributing it to decoding or other work requires stage-level measurement.
