# Benchmark results: rough-2026-12-16-exponents (rough run, for orientation only)

Started 2026-12-16T15:41:59+01:00, finished 2026-12-16T15:43:46+01:00. Suite at commit `6bfe5e65a6bfd56a`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 1 processes for each result, 5 samples in each, of at least 5 ms; limits 6 GB and 30 s.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* g++ (Debian 14.2.0-19) 14.2.0; gcc (Debian 14.2.0-19) 14.2.0; rustc 1.100.1 (20ddd0171 2026-11-25).
* Results compared with Python's reading of the input: 18 equal, 4 with rounded numbers, 0 wrong.
  * rapidjson, numbers rounded: exponents (write), exponents (write-indented)
  * serde, numbers rounded: exponents (write), exponents (write-indented)
* Processes measured: 22; during 0 of them the processor was throttled, during 0 the sibling thread was busy.
* Other programs kept 0.1 processors busy (median; at most 3.2).
* Frequency while measuring: 4744 to 4800 MHz, median 4795. Temperature: 49 to 77 °C.

## Libraries

| library | version | commit | built with |
| --- | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | lake build (release: -O3, no -march) |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | g++ -O3 -DNDEBUG -march=native |
| yyjson-raw | 0.13.0 | `6447536015` | g++ -O3 -DNDEBUG -march=native |
| rapidjson | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ -O3 -DNDEBUG -march=native |
| serde | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| serde-exact | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| python | 3.14.8 |  | prebuilt |
| lean-core | leanprover/lean4:v4.37.0 |  | lake build (release: -O3, no -march) |

## Speed

In MB (10^6 bytes) of *input text* per second, for writing tasks too, so that all libraries are compared on the same work. More is better. `ours : core` above 1 means that our library (the last step) is faster than Lean's; `best : ours` is how many times faster the fastest reference is. An empty place: the library has no such function. `~`: the rounds differ by more than 10 %. Disturbed rounds are left out where there are others.

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | yyjson | yyjson-raw | rapidjson | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| exponents | 0.589 | 0.596 | 481 | 524 | 5463 | 198 | 191 | 579 | 3214 | 34.2 | 0.605 | 0.985 | 9168 |

### `write-indented`: write a tree with indentation

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | yyjson | yyjson-raw | rapidjson | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| exponents | 0.572 | 0.586 | 395 | 502 | 4449 | 193 | 178 | 507 | 1860 | 33.8 | 0.594 | 0.987 | 7593 |
