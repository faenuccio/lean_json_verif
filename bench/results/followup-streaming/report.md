# Streaming one array: memory and time of `foldArrayOfFile` after #153 (#154)

The controlled Linux numbers for `JsonLib.Stream` from #153: one large FeatureCollection read element by element with `foldArrayOfFile`. It is compared with the same features as JSON Lines, and with the whole text read at once.

## Revisions and build

- JsonLib: `faenuccio/lean_json_verif` at `39c6ecbd145d21f287187dcc08408b9f2251b911`, the merge of #153.
- Lean v4.37.0 (`leanprover/lean4:v4.37.0` from `lean-toolchain`, the same in `bench/stream`).
- Default build (routines in C): `cd bench/stream && lake build`, which gives `.lake/build/bin/streambench`.

## Environment

Intel Core i7-12700, 32 GB, Debian 13, Linux 6.12.122. Every process was pinned to processor 2, with the governor at performance, turbo off (2100 MHz), and the machine quiet.

**Page cache warm.** All inputs stayed in the page cache between runs, so the times leave out reading from disk. The 32 GB machine held the three files (3.0 GB) and the 7 GB of the whole-text run together.

## Inputs

**Download.** `NewYork.geojson.zip` from Microsoft's US Building Footprints (release 2). The project's former address on `usbuildingdata.blob.core.windows.net` now refuses requests, so the zip was fetched from the address its README gives today, `https://minedbuildings.z5.web.core.windows.net/legacy/usbuildings-v2/NewYork.geojson.zip`. Both files match the pins.

**Derived inputs.** Made once before timing:
- `NewYork.jsonl` with `streambench lines features NewYork.geojson NewYork.jsonl`, which printed `wrote 4972497 lines`.
- `quarter.geojson` as `{"type":"FeatureCollection","features":[`, then the first 1,243,124 lines of `NewYork.jsonl` joined by `,` with no newline, then `]}`.

| file | bytes | SHA-256 |
|---|--:|---|
| `NewYork.geojson.zip` | 176,249,276 | `c329a9118b29cedb0ac3cce161f81cd0010b15c9aac3fb9f1d6099e12ec23e8a` (matches the pin) |
| `NewYork.geojson` | 1,346,408,641 | `be98dc26355e97796b7701ab0799e89a139c4c81b0986cba6c3bb37ee8049c55` (matches the pin) |
| `NewYork.jsonl` (derived) | 1,316,573,398 | `0a865ba3c5f2a58a0c5790ad7527a675b31e9e73f20914092ee42756be3dfdd0` |
| `quarter.geojson` (derived) | 328,574,260 | `c07b77b4bec07598c02ee4f75a44fc0cc752da3e845ba79ba06e67df328e486b` |

## Commands and procedure

```sh
streambench typed features NewYork.geojson     # typed-whole: the fold, typed
streambench typed features quarter.geojson     # typed-quarter
streambench check features NewYork.geojson     # check: the fold, elements checked and dropped
streambench jsonl NewYork.jsonl                # jsonl: JSON Lines, typed
streambench whole NewYork.geojson              # whole: the whole text, typed
```

- **Warm-up and blocks:** one untimed warm-up of each command, then 7 timed blocks. Block k runs the five commands in the order above rotated left by k mod 5, so blocks 5 and 6 repeat the orders of blocks 0 and 1. Every row records its `block`, `order` and `position`.
- **One process per run,** with a limit of 120 s.
- **Metrics:**
  - wall time as the program prints it (`program_ms`);
  - the parent's monotonic elapsed time around the whole child (`elapsed_ns`, from just before `exec` to `wait4`);
  - peak RSS (`ru_maxrss`), user and system time, all from `wait4`.
- **Correctness:** checked on every run.
  - The three whole-file typed runs (`typed-whole`, `jsonl`, `whole`) must print 4,972,497 features and 30,527,490 points.
  - `check` must print `complete 4972497 elements`.
  - `typed-quarter` must print 1,243,124 features and the same point count in every run (7,616,588).
  - `jsonl` must refuse no line, and every run must exit 0.

  All 35 timed runs passed. No command was dropped.
- **`whole` fitted** in memory, at a peak of about 6.9 GiB, so it was not skipped. As `bench/stream/README.md` says, the whole-text run exits without freeing its values, so its time leaves out the deallocation that the fold pays for each element.

Raw data: [`results.jsonl`](results.jsonl), one line per timed run, with the fields `command`, `block`, `order`, `position`, `elapsed_ns`, `program_ms`, `exit`, `timeout`, `kind`, `elements`, `points`, `others` (members other than `features` seen by the fold), `refused` (`jsonl` only), `ok`, `max_rss_kb`, `user_s` and `sys_s`.

## Results

Median (range) over the 7 timed blocks:

| command | program ms | parent elapsed ms | peak RSS MiB | user s | system s |
|---|--:|--:|--:|--:|--:|
| `typed-whole` | 14784.9 (14684.2–14839.2) | 14836.8 (14736.2–14891.5) | 70.4 (69.8–71.5) | 14.59 (14.55–14.65) | 0.19 (0.14–0.20) |
| `typed-quarter` | 4664.3 (4657.9–4860.1) | 4716.2 (4709.7–4911.8) | 70.9 (70.5–71.5) | 4.66 (4.65–4.69) | 0.06 (0.05–0.10) |
| `check` | 10544.8 (10421.3–10621.5) | 10596.6 (10472.8–10673.3) | 70.7 (70.2–71.1) | 10.34 (10.25–10.55) | 0.18 (0.11–0.24) |
| `jsonl` | 12762.0 (12585.2–13065.0) | 12813.4 (12636.7–13116.3) | 70.4 (70.0–70.7) | 12.51 (12.44–12.65) | 0.26 (0.15–0.42) |
| `whole` | 8065.5 (7734.9–8653.3) | 8124.0 (7793.0–8712.3) | 7084.0 (7083.2–7084.6) | 6.61 (6.50–6.63) | 1.45 (1.17–2.08) |

## The criterion

| | value | limit | holds |
|---|--:|--:|---|
| peak RSS, typed fold: whole file − quarter (medians) | −0.57 MiB (70.38 − 70.95); within blocks −0.43 (−1.53 to 0.79) | < 16 MiB | yes |
| median time, typed fold / JSON Lines typed (program time) | 1.159; within blocks 1.154 (1.126–1.177) | ≤ 1.5 | yes |

Both conditions hold, so the interface is accepted as measured. With the parent's elapsed time instead of the program's, the time ratio is 1.158.

## The three questions

- **Is the fold's peak RSS the same at both sizes?** Yes. Reading four times as much input (1.35 GB against 0.33 GB) leaves peak RSS at 70 MiB, equal within 1.6 MiB in every block. It is also the same as `check` and `jsonl` (70 to 71 MiB).
- **Cost against JSON Lines:** the typed fold takes 1.16 times as long as reading the same features as JSON Lines with a typed decode per line: 14.8 s against 12.8 s.
- **Cost against the whole text read at once:** the typed fold takes 1.83 times as long as `whole` (14.8 s against 8.1 s), in 1/100 of its memory (70 MiB against 6.9 GiB). Part of the time difference is the deallocation that `whole` skips.
