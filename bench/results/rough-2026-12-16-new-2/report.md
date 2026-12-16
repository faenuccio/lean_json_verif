# Benchmark results: rough-2026-12-16-new-2 (rough run, for orientation only)

Started 2026-12-16T21:01:40+01:00, finished 2026-12-16T21:17:21+01:00. Suite at commit `d8456420f4319784`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 247 MB.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 1035 texts equal; 26 texts and trees equal after rounding to the nearest; 2 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.6% typically; more than 5 % for 5 of 139 results.
* Processes measured: 1953; 270 disturbed, also when repeated (others busy: 268, sibling busy: 162, slow clock: 59, throttled (package): 15, waited: 10, throttled (core): 1).
* Other programs kept 1.0 processors busy (median; at most 17.6).
* Frequency while measuring: 3193 to 4800 MHz, median 4778. Temperature: 48 to 100 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `8d61af6861` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `8d61af6861` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native |
| python-exact | 3.14.8 |  |  | prebuilt |
| lean-core | leanprover/lean4:v4.37.0 |  | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

## Speed

In MB (10^6 bytes) of *input text* per second, for writing too. More is better. The libraries do not
all do the same work, so the marks and the second table of each task keep them apart by what they do with numbers:

* no mark: the numbers of this input are held exactly;
* `r`: some are rounded, each to the nearest 64-bit floating-point number; `R`: rounded, and in this run not always to the nearest;
* `t`: some are kept as text and not converted, work which is left to the user. In `read-use` they are converted, to 64 bits.

`read` does not touch the result, so a library that leaves work for later looks fast in it; **compare designs
by `read-use`**. Writing to a longer text is more work: see the lengths of the outputs below.

In the second table, the first columns say how many times faster each later step (or mode) of our library is than the first.
The others are about the last one that has the task: `... : core` above 1 means that it is faster than Lean's library;
`exact : ...`, `rounding : ...` and `text : ...` say how many times faster than it the fastest reference of that
group is, and which it is. Where no number matters (`validate`, `lookup`) or the type decides (`read-typed`, `write-typed`)
there is one column, `fastest : ...`.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for this: `twitter` contains a single decimal.

`~`: the standard deviation between the rounds is over 5 %. `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `write`: write a tree compactly

| MB/s | ours:baseline | ours:new-tree | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 965 | 863 | 2047 ~ | 29765 | 969 |
| strings_escapes | 192 | 244 | 445 | 547 | 187 |
| strings_unicode_escapes | 2092 | 2030 | 5203 | 1287 | 2113 |
| strings_non_ascii | 876 | 818 | 1702 ~ | 26110 | 883 |
| whitespace | 926 | 2225 | 4373 | 8777 | 884 |
| small_containers | 53.6 | 101 | 311 | 597 | 54.0 |
| array_flat | 123 | 298 | 507 | 1736 | 108 |
| object_flat | 155 | 560 | 1197 | 4697 | 141 ~ |
| records | 133 | 267 | 767 r | 1567 r | 133 |
| nested_100 | 73.5 | 118 | 680 | 1451 | 71.6 |
| integers | 56.2 | 143 | 746 | 2710 | 56.4 |
| decimals_17 | 73.0 | 108 | 730 r | 1143 r | 72.4 ~ |
| exponents | 0.601 | 74.4 | 483 r | 528 r | 0.595 |
| integers_20_to_40 | 7.63 | 89.7 | rejected | 1667 r | 7.54 |
| decimals_1000 | 2.05 | 80.7 | 65109 r | 80702 r | 2.03 |
| documents_100k | 115 | 249 | 642 r | 1271 r | 116 |
| size_1KB | 130 | 277 | 1415 r | 2638 r | 129 |
| size_100KB | 133 | 275 | 1225 r | 2054 r | 134 |
| size_10MB | 126 | 264 | 699 r | 1533 r | 128 |
| twitter | 451 | 756 | 1884 | 7675 | 457 |
| citm_catalog | 611 | 1150 | 3919 | 12196 | 592 |
| canada | 74.7 | 114 | 800 r ~ | 1314 r | 73.9 |

| `write` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.894 | 0.890 | 34.5 yyjson |  |  |
| strings_escapes | 1.27 | 1.31 | 2.24 yyjson |  |  |
| strings_unicode_escapes | 0.970 | 0.961 | 2.56 simdjson |  |  |
| strings_non_ascii | 0.934 | 0.926 | 31.9 yyjson |  |  |
| whitespace | 2.40 | 2.52 | 3.95 yyjson |  |  |
| small_containers | 1.88 | 1.87 | 5.92 yyjson |  |  |
| array_flat | 2.42 | 2.75 | 5.83 yyjson |  |  |
| object_flat | 3.62 | 3.97 | 8.39 yyjson |  |  |
| records | 2.00 | 2.01 | 0.498 lean-core | 5.87 yyjson |  |
| nested_100 | 1.60 | 1.65 | 12.3 yyjson |  |  |
| integers | 2.55 | 2.54 | 18.9 yyjson |  |  |
| decimals_17 | 1.47 | 1.49 | 0.673 lean-core | 10.6 yyjson |  |
| exponents | 124 | 125 | 0.00800 lean-core | 7.09 yyjson |  |
| integers_20_to_40 | 11.8 | 11.9 | 0.0841 lean-core | 18.6 yyjson |  |
| decimals_1000 | 39.3 | 39.8 | 0.0251 lean-core | 1000 yyjson |  |
| documents_100k | 2.16 | 2.15 | 0.466 lean-core | 5.11 yyjson |  |
| size_1KB | 2.13 | 2.15 | 0.466 lean-core | 9.51 yyjson |  |
| size_100KB | 2.06 | 2.05 | 0.489 lean-core | 7.47 yyjson |  |
| size_10MB | 2.09 | 2.06 | 0.486 lean-core | 5.82 yyjson |  |
| twitter | 1.68 | 1.65 | 10.2 yyjson |  |  |
| citm_catalog | 1.88 | 1.94 | 10.6 yyjson |  |  |
| canada | 1.52 | 1.54 | 0.650 lean-core | 11.6 yyjson |  |

### `write-typed`: write a value of a given type

| MB/s | ours:baseline | ours:new-document | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: | --: |
| records | 68.2 | 43.0 | 1063 | 582 | 68.5 |
| documents_100k | 63.5 | 42.3 | 1429 | 782 | 63.6 |
| size_1KB | 65.8 | 42.8 | 2699 | 1324 | 66.8 |
| size_100KB | 68.7 | 43.1 | 1597 | 704 | 70.2 |
| size_10MB | 62.9 | 42.6 | 876 | 585 | 63.7 |
| canada | 42.9 | 7.11 | 1285 | 1033 | 42.5 |

| `write-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 0.631 | 0.628 | 24.7 simdjson |
| documents_100k | 0.665 | 0.664 | 33.8 simdjson |
| size_1KB | 0.650 | 0.640 | 63.1 simdjson |
| size_100KB | 0.627 | 0.614 | 37.1 simdjson |
| size_10MB | 0.677 | 0.668 | 20.6 simdjson |
| canada | 0.166 | 0.167 | 181 simdjson |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| whitespace | 14,979 | 0 | 0 |
| small_containers | 279,307 | 0 | 0 |
| records | 20,230 | 0 | 18,680 |
| nested_100 | 5,077 | 0 | 0 |
| integers | 371,112 | 0 | 0 |
| decimals_17 | 0 | 0 | 103,134 |
| exponents | 6,249 | 0 | 191,121 |
| integers_20_to_40 | 281 | 64,382 | 0 |
| decimals_1000 | 0 | 0 | 1,995 |
| documents_100k | 103,973 | 0 | 96,027 |
| size_1KB | 11 | 0 | 11 |
| size_100KB | 1,027 | 0 | 951 |
| size_10MB | 101,870 | 0 | 93,590 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.27 | 0.98 |  | 0.98 | 0.98 |  | 1.27 |
| strings_unicode_escapes | 0.40 | 0.40 |  | 0.40 | 0.40 |  | 0.40 |
| strings_non_ascii | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| whitespace | 0.09 | 0.09 |  | 0.09 | 0.09 |  | 0.09 |
| small_containers | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| array_flat | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| object_flat | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| records | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| nested_100 | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| integers | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| decimals_17 | 1.00 | 1.00 |  | 0.96 | 0.96 |  | 1.00 |
| exponents | 8.49 | 1.06 |  | 1.04 | 1.01 |  | 8.49 |
| integers_20_to_40 | 1.00 | 1.00 |  |  | 0.69 |  | 1.00 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 |  | 1.00 |
| documents_100k | 0.99 | 0.99 |  | 0.99 | 0.99 |  | 0.99 |
| size_1KB | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| size_100KB | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| size_10MB | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| twitter | 0.74 | 0.74 |  | 0.74 | 0.74 |  | 0.74 |
| citm_catalog | 0.29 | 0.29 |  | 0.29 | 0.29 |  | 0.29 |
| canada | 1.00 | 1.00 |  | 0.93 | 0.93 |  | 1.00 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic. From 1.2 on it is in bold. `!`: the process was disturbed, also when repeated.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 189 µs | 5.73 ms | 363 ms | timeout | **≥ 1.44** | stopped after 10 s |
| ours:new-tree | 11.1 µs | 152 µs | 2.55 ms | 36.4 ms | 1.16 |  |
| ours:new-document | 289 ns | 2.26 µs | 22.6 µs | 211 µs |  |  |
| simdjson | 2.13 µs (rejected) | 10.5 µs (rejected) | 94.7 µs (rejected) | 925 µs (rejected) |  | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| yyjson | 1.44 µs (rejected) | 3.90 µs (rejected) | 28.9 µs (rejected) | 285 µs (rejected) |  | number is infinity when parsed as double |
| python-exact | 5.83 µs | 13.6 µs (rejected) | 114 µs (rejected) | 1.37 ms (rejected) | 1.08 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 186 µs | 5.57 ms | 361 ms | timeout | **≥ 1.44** | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 348 µs | 19.8 ms | 1.84 s | timeout | ≥ 0.74 | stopped after 10 s |
| ours:new-tree | 11.5 µs | 202 µs | 4.79 ms | 98.1 ms | **1.31** |  |
| simdjson | input rejected | input rejected | input rejected | input rejected |  | input: BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 359 µs | 19.7 ms | 1.85 s | timeout | ≥ 0.73 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 189 µs | 5.39 ms | 357 ms | timeout | **≥ 1.45** | stopped after 10 s |
| ours:new-tree | 11.6 µs | 156 µs | 2.67 ms | 40.4 ms | 1.18 |  |
| ours:new-document | 286 ns | 2.18 µs | 21.2 µs | 213 µs |  |  |
| simdjson | 730 ns | 6.20 µs | 62.0 µs | 666 µs |  |  |
| yyjson | 296 ns | 2.66 µs | 27.6 µs | 285 µs |  |  |
| python-exact | 5.02 µs | 32.1 µs | 332 µs | 3.77 ms | 1.06 |  |
| lean-core | 188 µs | 5.35 ms | 356 ms | timeout | **≥ 1.45** | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 482 µs | 28.6 ms | timeout |  | **≥ 2.54** | stopped after 10 s |
| ours:new-tree | 12.3 µs | 214 µs | 5.21 ms | 105 ms | **1.30** |  |
| simdjson | 23.4 ns | 23.5 ns | 23.1 ns | 22.8 ns |  |  |
| yyjson | 21.8 ns | 21.7 ns | 21.7 ns | 21.9 ns |  |  |
| lean-core | 491 µs | 28.2 ms | timeout |  | **≥ 2.55** | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 332 ns | 2.59 µs | 267 ns (rejected) | 275 ns (rejected) ! | 332 ns (rejected) ! |  | offset 8: exp too large; offset 10: exp too large |
| ours:new-tree | 88.6 ns | 92.5 ns | 92.8 ns | 126 ns ! | 251 ns ! |  |  |
| ours:new-document | 62.9 ns | 66.4 ns | 60.3 ns | 68.3 ns ! | 68.1 ns ! |  |  |
| simdjson | 25.0 ns | 1.25 µs (rejected) | 1.21 µs (rejected) | 1.29 µs (rejected) | 1.32 µs (rejected) ! |  | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 29.8 ns | 1.16 µs (rejected) | 1.15 µs (rejected) | 2.10 µs (rejected) ! | 1.26 µs (rejected) ! |  | number is infinity when parsed as double |
| python-exact | 1.61 µs | 1.61 µs | 1.66 µs | 2.88 µs ! | 3.16 µs (rejected) ! |  | InvalidOperation: [<class 'decimal.InvalidOperation'>] |
| lean-core | 330 ns | 2.57 µs | 229 µs | 268 ns (rejected) ! | 479 ns (rejected) ! |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 71.6 µs | 3.79 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:new-tree | 76.6 ns | 74.8 ns | 76.0 ns | 83.0 ns ! | 246 ns ! |  |  |
| simdjson | 17.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| yyjson | 17.7 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 70.4 µs | 3.80 ms | 1.83 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 152 ns ! | 134 ns ! | 146 ns ! | 152 ns | 198 ns |  |  |
| ours:new-tree | 94.1 ns ! | 94.3 ns ! | 93.4 ns ! | 95.1 ns | 271 ns |  |  |
| ours:new-document | 62.9 ns ! | 63.0 ns ! | 61.0 ns ! | 66.5 ns | 66.8 ns |  |  |
| simdjson | 27.2 ns ! | 25.7 ns ! | 28.1 ns ! | 28.7 ns | 36.3 ns |  |  |
| yyjson | 31.1 ns ! | 30.0 ns ! | 29.2 ns ! | 28.6 ns | 31.8 ns |  |  |
| python-exact | 3.14 µs ! | 1.64 µs ! | 1.64 µs ! | 1.69 µs | 1.68 µs |  |  |
| lean-core | 119 ns ! | 126 ns ! | 127 ns ! | 141 ns | 194 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 290 ns ! | 289 ns ! | 285 ns | 288 ns | 499 ns |  |  |
| ours:new-tree | 120 ns ! | 79.7 ns ! | 82.4 ns ! | 82.8 ns | 307 ns |  |  |
| simdjson | 17.9 ns ! | 10.3 ns ! | 10.4 ns | 10.1 ns | 9.90 ns |  |  |
| yyjson | 18.4 ns ! | 11.2 ns ! | 10.9 ns | 11.0 ns | 11.0 ns |  |  |
| lean-core | 285 ns ! | 281 ns ! | 277 ns | 275 ns | 496 ns |  |  |

### `flat_array`, `read`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 40.0 µs | 424 µs | 4.18 ms | 45.9 ms | 1.04 |  |
| ours:new-tree | 27.5 µs | 295 µs | 2.97 ms | 33.7 ms | 1.05 |  |
| ours:new-document | 11.6 µs | 112 µs | 1.14 ms | 11.9 ms | 1.02 |  |
| simdjson | 3.72 µs | 37.4 µs | 367 µs | 3.81 ms | 1.02 |  |
| yyjson | 2.82 µs | 41.3 µs | 275 µs | 2.89 ms | 1.02 |  |
| python-exact | 23.8 µs | 220 µs | 2.14 ms | 23.6 ms | 1.04 |  |
| lean-core | 34.6 µs | 371 µs | 3.80 ms | 41.9 ms | 1.04 |  |

### `flat_array`, `write`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 42.1 µs | 422 µs | 4.41 ms | 81.9 ms ! | **1.27** |  |
| ours:new-tree | 18.5 µs | 195 µs | 1.93 ms | 19.8 ms ! | 1.01 |  |
| simdjson | 2.91 µs | 28.4 µs | 342 µs | 3.66 ms | 1.03 |  |
| yyjson | 1.71 µs | 16.8 µs | 173 µs | 2.01 ms ! | 1.07 |  |
| lean-core | 41.9 µs | 431 µs | 4.16 ms | 77.2 ms | **1.27** |  |

### `flat_array`, `write-indented`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 170 µs | 1.79 ms | crash |  | 1.02 | stack overflow |
| ours:new-tree | 30.9 µs | 304 µs | 3.13 ms | 32.2 ms | 1.01 |  |
| simdjson | 4.63 µs | 51.4 µs | 797 µs | 8.67 ms ! | 1.04 |  |
| yyjson | 2.38 µs | 24.4 µs | 232 µs | 2.43 ms ! | 1.02 |  |
| lean-core | 168 µs | 1.76 ms | crash |  | 1.02 | stack overflow |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 57.6 µs ! | 442 µs | crash |  |  | stack overflow |
| ours:new-tree | 109 µs ! | 339 µs | 6.92 ms ! | 35.5 ms | 0.71 |  |
| ours:new-document | 20.0 µs ! | 87.4 µs | 1.69 ms ! | 10.7 ms | 0.80 |  |
| simdjson | 3.78 µs ! | 14.1 µs (rejected) | 169 µs (rejected) ! | 1.17 ms (rejected) | 0.84 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 2.60 µs ! | 37.0 µs | 380 µs ! | 3.36 ms | 0.95 |  |
| python-exact | 41.6 µs ! | 594 µs | 4.20 ms (rejected) ! | 2.37 ms (rejected) | -0.25 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| lean-core | 58.1 µs ! | 466 µs | 551 µs (rejected) ! | 2.11 ms (rejected) | 0.58 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 43.1 µs | 492 µs | crash |  |  | stack overflow |
| ours:new-tree | 27.4 µs | 281 µs | 5.14 ms ! | 31.5 ms | 0.79 |  |
| simdjson | 2.65 µs ! | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 1.77 µs | 17.5 µs | 238 µs ! | 2.06 ms | 0.94 |  |
| lean-core | 42.8 µs | 483 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 367 µs | 2.66 ms | crash |  | 0.86 | stack overflow |
| ours:new-tree | 1.69 ms | 175 ms | memory |  | **2.01** | INTERNAL PANIC: out of memory |
| simdjson | 1.62 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 228 µs | 68.4 ms | memory |  | **2.48** | the limit of 4 GB, most likely |
| lean-core | 400 µs | 2.71 ms | input rejected | input rejected | 0.83 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 67.4 µs | 753 µs | crash |  |  | stack overflow |
| ours:new-tree | 66.5 µs | 669 µs | 6.97 ms | 72.6 ms | 1.02 |  |
| ours:new-document | 21.4 µs | 222 µs | 2.24 ms | 23.6 ms | 1.02 |  |
| simdjson | 5.76 µs | 22.5 µs (rejected) | 192 µs (rejected) | 1.89 ms (rejected) | 0.99 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 4.61 µs | 90.1 µs | 567 µs | 10.3 ms | **1.26** |  |
| python-exact | 61.0 µs | 897 µs | 3.09 ms (rejected) | 3.47 ms (rejected) | 0.05 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string |
| lean-core | 70.3 µs | 749 µs | 1.07 ms (rejected) | 5.84 ms (rejected) | 0.74 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 62.1 µs | 700 µs | crash |  |  | stack overflow |
| ours:new-tree | 30.5 µs | 320 µs | 3.35 ms | 34.8 ms | 1.02 |  |
| simdjson | 6.54 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 3.25 µs | 32.2 µs | 322 µs | 5.35 ms | **1.22** |  |
| lean-core | 62.5 µs | 714 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 84.8 µs | 835 µs | 8.55 ms | 84.3 ms | 0.99 |  |
| ours:new-tree | 62.4 µs | 648 µs | 6.75 ms | 70.0 ms | 1.02 |  |
| ours:new-document | 20.7 µs | 214 µs | 2.23 ms | 22.7 ms | 1.01 |  |
| simdjson | 6.01 µs | 59.2 µs | 611 µs | 6.24 ms | 1.01 |  |
| yyjson | 3.87 µs | 82.7 µs | 419 µs | 8.35 ms | **1.30** |  |
| python-exact | 36.1 µs | 347 µs | 3.46 ms | 34.8 ms | 1.00 |  |
| lean-core | 5.51 µs (rejected) | 51.5 µs (rejected) | 516 µs (rejected) | 5.39 ms (rejected) | 1.02 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 786 µs | 8.24 ms | 95.8 ms | 1.18 |  |
| ours:new-tree | 579 µs | 6.48 ms | 66.8 ms | 1.12 |  |
| ours:new-document | 96.8 µs | 945 µs | 9.06 ms | 1.09 |  |
| simdjson | 18.6 µs | 181 µs | 2.28 ms | **1.22** |  |
| yyjson | 40.3 µs | 471 µs | 5.11 ms | 1.15 |  |
| python-exact | 206 µs | 2.25 ms | 27.5 ms | **1.20** |  |
| lean-core | 861 µs | 9.20 ms | 106 ms | 1.18 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 3.42 µs (rejected) | 30.2 µs (rejected) | 299 µs (rejected) | 3.11 ms (rejected) | 1.02 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:new-tree | 19.8 µs (rejected) | 206 µs (rejected) | 1.95 ms (rejected) | 19.8 ms (rejected) | 1.01 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| ours:new-document | 20.1 µs (rejected) | 197 µs (rejected) | 1.96 ms (rejected) | 19.7 ms (rejected) | 1.00 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| simdjson | 1.26 µs (rejected) | 1.73 µs (rejected) | 6.40 µs (rejected) | 52.6 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 1.38 µs (rejected) | 3.34 µs (rejected) | 23.5 µs (rejected) | 239 µs (rejected) |  | unexpected end of data |
| python-exact | 4.49 µs (rejected) | 9.42 µs (rejected) | 60.3 µs (rejected) | 581 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 3.39 µs (rejected) | 30.2 µs (rejected) | 300 µs (rejected) | 3.07 ms (rejected) | 1.01 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 26.5 µs (rejected) | 318 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:new-tree | 29.4 µs (rejected) | 304 µs (rejected) | 3.19 ms (rejected) | 33.6 ms (rejected) | 1.02 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| ours:new-document | 29.2 µs (rejected) | 295 µs (rejected) | 3.22 ms (rejected) | 33.4 ms (rejected) | 1.02 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| simdjson | 1.77 µs (rejected) | 6.99 µs (rejected) | 58.6 µs (rejected) | 579 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 2.31 µs (rejected) | 11.0 µs (rejected) | 135 µs (rejected) | 1.46 ms (rejected) | 1.03 | unexpected end of data |
| python-exact | 26.6 µs (rejected) | 263 µs (rejected) | 2.17 ms (rejected) | 2.32 ms (rejected) | 0.03 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| lean-core | 27.3 µs (rejected) | 335 µs (rejected) | 418 µs (rejected) | 1.22 ms (rejected) | 0.47 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 39.9 µs (rejected) | 414 µs (rejected) | 4.25 ms (rejected) | 45.3 ms (rejected) | 1.03 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:new-tree | 44.9 µs (rejected) | 447 µs (rejected) | 4.59 ms (rejected) | 46.3 ms (rejected) | 1.00 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| ours:new-document | 45.4 µs (rejected) | 456 µs (rejected) | 4.51 ms (rejected) | 45.8 ms (rejected) | 1.01 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| simdjson | 2.35 µs (rejected) | 12.7 µs (rejected) | 119 µs (rejected) | 1.15 ms (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 4.00 µs (rejected) | 43.3 µs (rejected) | 281 µs (rejected) | 2.86 ms (rejected) | 1.01 | unexpected end of data |
| python-exact | 25.8 µs (rejected) | 221 µs (rejected) | 2.25 ms (rejected) | 23.8 ms (rejected) | 1.02 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| lean-core | 35.0 µs (rejected) | 369 µs (rejected) | 3.76 ms (rejected) | 40.9 ms (rejected) | 1.04 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |

### `different_names`, `read`: one object with N different names

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.48 ms | 6.65 ms | 30.4 ms | 1.10 |  |
| ours:new-tree | 1.26 ms | 5.59 ms | 27.5 ms | 1.15 |  |
| ours:new-document | 123 µs | 477 µs | 1.95 ms | 1.02 |  |
| simdjson | 29.7 µs | 123 µs | 491 µs | 1.00 |  |
| yyjson | 45.5 µs | 112 µs | 516 µs | 1.10 |  |
| python-exact | 470 µs | 2.06 ms | 10.9 ms | **1.20** |  |
| lean-core | 1.90 ms | 8.67 ms | 39.2 ms | 1.09 |  |

### `names_twice`, `read`: one object with N different names, each twice

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 2.59 ms | 11.9 ms | 54.0 ms | 1.09 |  |
| ours:new-tree | 23.7 ms | 380 ms | timeout | **≥ 2.36** | stopped after 10 s |
| ours:new-document | 239 µs | 946 µs | 4.01 ms | 1.04 |  |
| simdjson | 58.7 µs | 244 µs | 1.06 ms | 1.06 |  |
| yyjson | 54.0 µs | 242 µs | 1.07 ms | 1.07 |  |
| python-exact | 758 µs | 3.65 ms | 19.5 ms | **1.21** |  |
| lean-core | 1.95 ms (rejected) | 8.95 ms (rejected) | 40.7 ms (rejected) | 1.09 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `cut_strings`, `read`: N strings, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 465 µs (rejected) | 1.88 ms (rejected) | 7.65 ms (rejected) | 1.01 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |
| ours:new-tree | 1.91 ms (rejected) | 7.68 ms (rejected) | 30.0 ms (rejected) | 0.98 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.92 ms (rejected) | 7.69 ms (rejected) | 30.3 ms (rejected) | 0.99 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| simdjson | 9.33 µs (rejected) | 34.0 µs (rejected) | 132 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 26.8 µs (rejected) | 106 µs (rejected) | 500 µs (rejected) | 1.12 | unexpected end of data |
| python-exact | 165 µs (rejected) | 752 µs (rejected) | 3.32 ms (rejected) | 1.07 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| lean-core | 479 µs (rejected) | 1.83 ms (rejected) | 7.77 ms (rejected) | 1.04 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |

### `wrong_strings`, `read`: N strings, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 452 µs (rejected) | 1.84 ms (rejected) | 7.95 ms (rejected) | 1.05 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |
| ours:new-tree | 1.87 ms (rejected) | 7.47 ms (rejected) | 31.0 ms (rejected) | 1.03 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| ours:new-document | 1.90 ms (rejected) | 7.63 ms (rejected) | 30.5 ms (rejected) | 1.00 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| simdjson | 9.42 µs (rejected) | 34.1 µs (rejected) | 134 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 26.9 µs (rejected) | 105 µs (rejected) | 501 µs (rejected) | 1.13 | unexpected character, expected ',' or ']' |
| python-exact | 168 µs (rejected) | 755 µs (rejected) | 3.41 ms (rejected) | 1.09 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| lean-core | 454 µs (rejected) | 1.80 ms (rejected) | 7.41 ms (rejected) | 1.02 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |

### `cut_strings_escapes`, `read`: N strings with escapes, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.12 ms (rejected) | 4.54 ms (rejected) | 19.0 ms (rejected) | 1.03 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |
| ours:new-tree | 3.05 ms (rejected) | 12.3 ms (rejected) | 49.4 ms (rejected) | 1.00 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| ours:new-document | 3.07 ms (rejected) | 12.3 ms (rejected) | 52.4 ms (rejected) | 1.05 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| simdjson | 12.9 µs (rejected) | 48.5 µs (rejected) | 189 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 73.3 µs (rejected) | 280 µs (rejected) | 1.19 ms (rejected) | 1.05 | unexpected end of data |
| python-exact | 578 µs (rejected) | 2.49 ms (rejected) | 10.9 ms (rejected) | 1.06 | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| lean-core | 1.14 ms (rejected) | 4.71 ms (rejected) | 18.7 ms (rejected) | 1.00 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |

### `wrong_strings_escapes`, `read`: N strings with escapes, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.11 ms (rejected) | 4.58 ms (rejected) | 30.7 ms (rejected) ! | **1.37** | offset 140001: unexpected character in array; offset 560001: unexpected character in array |
| ours:new-tree | 3.13 ms (rejected) | 13.2 ms (rejected) ! | 72.7 ms (rejected) ! | **1.23** | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| ours:new-document | 3.21 ms (rejected) | 12.9 ms (rejected) | 51.3 ms (rejected) ! | 1.00 | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| simdjson | 13.5 µs (rejected) | 49.1 µs (rejected) | 203 µs (rejected) ! |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 74.2 µs (rejected) ! | 292 µs (rejected) | 1.78 ms (rejected) ! | **1.30** | unexpected character, expected ',' or ']' |
| python-exact | 603 µs (rejected) | 2.56 ms (rejected) ! | 18.5 ms (rejected) ! | **1.42** | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| lean-core | 1.15 ms (rejected) | 4.68 ms (rejected) | 21.9 ms (rejected) ! | 1.11 | offset 140001: unexpected character in array; offset 560001: unexpected character in array |

### `cut_strings_non_ascii`, `read`: N strings that are not ASCII, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 503 µs (rejected) ! | 2.12 ms (rejected) ! | 8.95 ms (rejected) ! | 1.04 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |
| ours:new-tree | 2.80 ms (rejected) ! | 14.5 ms (rejected) ! | 40.0 ms (rejected) ! | 0.73 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 2.33 ms (rejected) ! | 15.3 ms (rejected) ! | 48.7 ms (rejected) ! | 0.83 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| simdjson | 14.9 µs (rejected) ! | 56.9 µs (rejected) ! | 282 µs (rejected) ! |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 100 µs (rejected) ! | 309 µs (rejected) ! | 1.35 ms (rejected) ! | 1.07 | unexpected end of data |
| python-exact | 390 µs (rejected) ! | 1.86 ms (rejected) ! | 14.0 ms (rejected) ! | **1.46** | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 528 µs (rejected) ! | 2.34 ms (rejected) ! | 12.1 ms (rejected) ! | 1.19 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |

### `wrong_strings_non_ascii`, `read`: N strings that are not ASCII, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 510 µs (rejected) ! | 3.45 ms (rejected) ! | 9.17 ms (rejected) ! | 0.70 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |
| ours:new-tree | 2.31 ms (rejected) ! | 9.82 ms (rejected) ! | 42.3 ms (rejected) ! | 1.05 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 2.38 ms (rejected) ! | 9.36 ms (rejected) ! | 35.9 ms (rejected) ! | 0.97 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| simdjson | 15.2 µs (rejected) ! | 56.9 µs (rejected) ! | 230 µs (rejected) ! |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 108 µs (rejected) ! | 322 µs (rejected) ! | 1.53 ms (rejected) ! | 1.12 | unexpected character, expected ',' or ']' |
| python-exact | 406 µs (rejected) ! | 1.81 ms (rejected) ! | 8.57 ms (rejected) ! | 1.12 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 518 µs (rejected) ! | 2.10 ms (rejected) ! | 9.30 ms (rejected) ! | 1.07 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |

### `cut_numbers`, `read`: N decimals, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 816 µs (rejected) ! | 3.26 ms (rejected) | 13.0 ms (rejected) | 1.00 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |
| ours:new-tree | 892 µs (rejected) | 3.57 ms (rejected) | 14.4 ms (rejected) | 1.00 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 913 µs (rejected) | 3.62 ms (rejected) | 14.3 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| simdjson | 7.86 µs (rejected) ! | 27.6 µs (rejected) | 107 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 45.3 µs (rejected) ! | 152 µs (rejected) | 619 µs (rejected) | 1.01 | unexpected end of data |
| python-exact | 709 µs (rejected) | 3.69 ms (rejected) | 15.3 ms (rejected) | 1.03 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 815 µs (rejected) | 3.23 ms (rejected) | 12.7 ms (rejected) | 0.99 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |

### `wrong_numbers`, `read`: N decimals, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 806 µs (rejected) | 3.24 ms (rejected) | 13.1 ms (rejected) | 1.01 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |
| ours:new-tree | 908 µs (rejected) | 3.70 ms (rejected) | 13.9 ms (rejected) | 0.95 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 914 µs (rejected) | 3.64 ms (rejected) | 14.4 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| simdjson | 7.81 µs (rejected) | 27.8 µs (rejected) | 107 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 44.4 µs (rejected) | 153 µs (rejected) | 626 µs (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| python-exact | 699 µs (rejected) | 3.64 ms (rejected) | 14.8 ms (rejected) | 1.01 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 785 µs (rejected) | 3.17 ms (rejected) | 13.0 ms (rejected) | 1.01 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |

### `cut_literals`, `read`: N times null, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 163 µs (rejected) | 648 µs (rejected) | 2.70 ms (rejected) | 1.03 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |
| ours:new-tree | 459 µs (rejected) | 1.82 ms (rejected) | 7.66 ms (rejected) | 1.04 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| ours:new-document | 466 µs (rejected) | 1.93 ms (rejected) | 7.25 ms (rejected) | 0.96 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| simdjson | 5.32 µs (rejected) | 17.6 µs (rejected) | 67.2 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 7.93 µs (rejected) | 81.0 µs (rejected) | 115 µs (rejected) |  | unexpected end of data |
| python-exact | 42.3 µs (rejected) | 167 µs (rejected) | 611 µs (rejected) | 0.93 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| lean-core | 164 µs (rejected) | 651 µs (rejected) | 2.66 ms (rejected) | 1.02 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |

### `wrong_literals`, `read`: N times null, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 169 µs (rejected) | 684 µs (rejected) ! | 2.91 ms (rejected) ! | 1.05 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |
| ours:new-tree | 488 µs (rejected) | 1.90 ms (rejected) | 7.75 ms (rejected) ! | 1.01 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| ours:new-document | 476 µs (rejected) | 2.00 ms (rejected) ! | 8.12 ms (rejected) ! | 1.01 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| simdjson | 5.62 µs (rejected) | 24.4 µs (rejected) ! | 70.9 µs (rejected) ! |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 8.13 µs (rejected) | 81.2 µs (rejected) | 123 µs (rejected) ! |  | unexpected character, expected ',' or ']' |
| python-exact | 41.0 µs (rejected) | 171 µs (rejected) ! | 631 µs (rejected) ! | 0.94 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| lean-core | 164 µs (rejected) | 705 µs (rejected) ! | 2.83 ms (rejected) ! | 1.00 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |

### `cut_small_arrays`, `read`: N arrays side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 636 µs (rejected) ! | 3.65 ms (rejected) ! | 18.0 ms (rejected) ! | 1.15 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |
| ours:new-tree | 1.19 ms (rejected) ! | 7.61 ms (rejected) ! | 27.9 ms (rejected) ! | 0.94 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.20 ms (rejected) ! | 11.4 ms (rejected) ! | 41.4 ms (rejected) ! | 0.93 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| simdjson | 73.3 µs (rejected) ! | 303 µs (rejected) ! | 1.90 ms (rejected) ! | **1.32** | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 54.8 µs (rejected) ! | 238 µs (rejected) ! | 1.74 ms (rejected) ! | **1.43** | unexpected end of data |
| python-exact | 1.14 ms (rejected) ! | 5.14 ms (rejected) ! | 28.1 ms (rejected) ! | **1.22** | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| lean-core | 696 µs (rejected) ! | 3.63 ms (rejected) ! | 18.6 ms (rejected) ! | 1.18 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |

### `wrong_small_arrays`, `read`: N arrays side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 894 µs (rejected) ! | 6.07 ms (rejected) ! | 14.5 ms (rejected) ! | 0.63 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |
| ours:new-tree | 2.55 ms (rejected) ! | 10.5 ms (rejected) ! | 23.2 ms (rejected) ! | 0.58 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| ours:new-document | 1.69 ms (rejected) ! | 6.77 ms (rejected) ! | 25.0 ms (rejected) ! | 0.94 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| simdjson | 54.5 µs (rejected) ! | 198 µs (rejected) ! | 809 µs (rejected) ! | 1.01 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 134 µs (rejected) ! | 297 µs (rejected) ! | 1.38 ms (rejected) ! | 1.11 | unexpected character, expected ',' or ']' |
| python-exact | 846 µs (rejected) ! | 8.26 ms (rejected) ! | 30.1 ms (rejected) ! | 0.93 | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| lean-core | 1.17 ms (rejected) ! | 4.72 ms (rejected) ! | 14.3 ms (rejected) ! | 0.80 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |

### `cut_small_objects`, `read`: N objects side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.05 ms (rejected) ! | 7.03 ms (rejected) ! | 25.4 ms (rejected) ! | 0.93 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |
| ours:new-tree | 1.58 ms (rejected) ! | 6.42 ms (rejected) ! | 25.0 ms (rejected) | 0.98 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.63 ms (rejected) ! | 8.58 ms (rejected) ! | 29.2 ms (rejected) ! | 0.88 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| simdjson | 32.5 µs (rejected) ! | 126 µs (rejected) ! | 505 µs (rejected) ! | 1.00 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 128 µs (rejected) ! | 255 µs (rejected) ! | 977 µs (rejected) ! | 0.97 | unexpected end of data |
| python-exact | 688 µs (rejected) ! | 4.28 ms (rejected) ! | 17.4 ms (rejected) | 1.01 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| lean-core | 1.49 ms (rejected) ! | 4.43 ms (rejected) ! | 17.4 ms (rejected) ! | 0.99 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |

### `wrong_small_objects`, `read`: N objects side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 957 µs (rejected) | 3.82 ms (rejected) | 16.1 ms (rejected) | 1.04 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |
| ours:new-tree | 1.53 ms (rejected) | 6.19 ms (rejected) | 24.9 ms (rejected) | 1.00 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| ours:new-document | 1.56 ms (rejected) | 6.16 ms (rejected) | 24.7 ms (rejected) | 1.00 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| simdjson | 29.2 µs (rejected) | 113 µs (rejected) | 446 µs (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 119 µs (rejected) | 222 µs (rejected) | 906 µs (rejected) | 1.01 | unexpected character, expected ',' or ']' |
| python-exact | 641 µs (rejected) | 3.46 ms (rejected) | 17.1 ms (rejected) | 1.15 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| lean-core | 964 µs (rejected) | 3.93 ms (rejected) | 16.7 ms (rejected) | 1.04 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |

### `cut_flat_object`, `read`: one object with N names, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.41 ms (rejected) | 6.57 ms (rejected) | 31.2 ms (rejected) | 1.12 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |
| ours:new-tree | 1.24 ms (rejected) | 5.44 ms (rejected) | 22.7 ms (rejected) | 1.03 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| ours:new-document | 1.28 ms (rejected) | 5.70 ms (rejected) | 22.4 ms (rejected) | 0.99 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| simdjson | 10.1 µs (rejected) | 38.5 µs (rejected) | 150 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 49.0 µs (rejected) | 117 µs (rejected) | 510 µs (rejected) | 1.06 | unexpected end of data |
| python-exact | 467 µs (rejected) | 2.08 ms (rejected) | 11.2 ms (rejected) | **1.21** | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| lean-core | 1.91 ms (rejected) | 8.77 ms (rejected) | 40.1 ms (rejected) | 1.10 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |

### `wrong_flat_object`, `read`: one object with N names, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.41 ms (rejected) | 6.59 ms (rejected) | 31.1 ms (rejected) | 1.12 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |
| ours:new-tree | 1.29 ms (rejected) | 5.34 ms (rejected) | 22.7 ms (rejected) | 1.04 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| ours:new-document | 1.39 ms (rejected) | 5.47 ms (rejected) | 22.3 ms (rejected) | 1.01 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| simdjson | 10.1 µs (rejected) | 37.6 µs (rejected) | 151 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 46.9 µs (rejected) | 115 µs (rejected) | 511 µs (rejected) | 1.08 | unexpected character, expected ',' or '}' |
| python-exact | 472 µs (rejected) | 2.13 ms (rejected) | 11.5 ms (rejected) | **1.22** | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| lean-core | 1.87 ms (rejected) | 8.70 ms (rejected) | 40.0 ms (rejected) | 1.10 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |

### `cut_nested_arrays`, `read`: N arrays in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 183 µs (rejected) | 959 µs (rejected) | crash | 1.20 | offset 9999: unexpected end of input; offset 39999: unexpected end of input |
| ours:new-tree | 259 µs (rejected) | 977 µs (rejected) | 4.04 ms (rejected) | 1.02 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| ours:new-document | 250 µs (rejected) | 1.05 ms (rejected) | 3.98 ms (rejected) | 0.96 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| simdjson | 8.28 µs (rejected) | 25.5 µs (rejected) | 94.3 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 13.4 µs (rejected) | 49.1 µs (rejected) | 242 µs (rejected) |  | unexpected end of data |
| python-exact | 267 µs (rejected) | 1.20 ms (rejected) | 1.96 ms (rejected) | 0.35 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| lean-core | 193 µs (rejected) | 355 µs (rejected) | 472 µs (rejected) | 0.21 | offset 9999: unexpected end of input; offset 10000: nesting deeper than 10000 levels |

### `wrong_nested_arrays`, `read`: N arrays in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 182 µs (rejected) | 906 µs (rejected) | crash | 1.16 | offset 10000: unexpected character in array; offset 40000: unexpected character in array |
| ours:new-tree | 246 µs (rejected) | 978 µs (rejected) | 3.98 ms (rejected) | 1.01 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| ours:new-document | 252 µs (rejected) | 1.01 ms (rejected) | 4.05 ms (rejected) | 1.00 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| simdjson | 6.99 µs (rejected) | 24.2 µs (rejected) | 92.9 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 13.2 µs (rejected) | 48.7 µs (rejected) | 214 µs (rejected) |  | unexpected character, expected ',' or ']' |
| python-exact | 268 µs (rejected) | 1.23 ms (rejected) | 2.19 ms (rejected) | 0.42 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| lean-core | 188 µs (rejected) | 359 µs (rejected) | 471 µs (rejected) | 0.20 | offset 10000: unexpected character in array; offset 10000: nesting deeper than 10000 levels |

### `cut_nested_objects`, `read`: N objects in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 344 µs (rejected) | 1.40 ms (rejected) | crash | 1.01 | offset 30000: unexpected end of input; offset 120000: unexpected end of input |
| ours:new-tree | 611 µs (rejected) | 2.65 ms (rejected) | 9.95 ms (rejected) ! | 0.96 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| ours:new-document | 619 µs (rejected) | 2.46 ms (rejected) | 10.2 ms (rejected) | 1.03 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| simdjson | 13.1 µs (rejected) | 41.5 µs (rejected) | 165 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 33.0 µs (rejected) | 93.9 µs (rejected) | 410 µs (rejected) |  | unexpected end of data |
| python-exact | 378 µs (rejected) | 1.96 ms (rejected) | 2.96 ms (rejected) | 0.30 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| lean-core | 360 µs (rejected) | 652 µs (rejected) | 983 µs (rejected) | 0.30 | offset 30000: unexpected end of input; offset 50000: nesting deeper than 10000 levels |

### `wrong_nested_objects`, `read`: N objects in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 351 µs (rejected) | 1.54 ms (rejected) | crash | 1.07 | offset 30001: unexpected character in object; offset 120001: unexpected character in object |
| ours:new-tree | 618 µs (rejected) | 2.62 ms (rejected) | 9.96 ms (rejected) | 0.96 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| ours:new-document | 616 µs (rejected) | 2.59 ms (rejected) | 10.1 ms (rejected) | 0.98 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| simdjson | 10.7 µs (rejected) | 40.5 µs (rejected) | 156 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 34.3 µs (rejected) | 98.9 µs (rejected) | 443 µs (rejected) |  | unexpected character, expected ',' or '}' |
| python-exact | 391 µs (rejected) | 2.06 ms (rejected) | 3.21 ms (rejected) | 0.32 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| lean-core | 365 µs (rejected) | 671 µs (rejected) | 983 µs (rejected) | 0.27 | offset 30001: unexpected character in object; offset 50000: nesting deeper than 10000 levels |

### `cut_records`, `read`: N records, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.53 ms (rejected) | 23.8 ms (rejected) | 95.8 ms (rejected) ! | 1.00 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |
| ours:new-tree | 11.5 ms (rejected) | 45.6 ms (rejected) | 180 ms (rejected) | 0.99 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| ours:new-document | 11.2 ms (rejected) | 44.4 ms (rejected) | 181 ms (rejected) ! | 1.02 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| simdjson | 75.0 µs (rejected) | 337 µs (rejected) | 1.46 ms (rejected) ! | 1.05 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 393 µs (rejected) | 1.65 ms (rejected) | 6.89 ms (rejected) ! | 1.03 | unexpected end of data |
| python-exact | 3.89 ms (rejected) | 19.0 ms (rejected) | 83.5 ms (rejected) ! | 1.07 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| lean-core | 5.66 ms (rejected) | 24.0 ms (rejected) | 99.2 ms (rejected) ! | 1.02 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |

### `wrong_records`, `read`: N records, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.68 ms (rejected) | 23.2 ms (rejected) | 95.4 ms (rejected) | 1.02 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |
| ours:new-tree | 11.1 ms (rejected) | 44.2 ms (rejected) | 180 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| ours:new-document | 11.4 ms (rejected) | 44.5 ms (rejected) | 178 ms (rejected) | 1.00 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| simdjson | 73.8 µs (rejected) | 339 µs (rejected) | 1.44 ms (rejected) | 1.04 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 389 µs (rejected) | 1.59 ms (rejected) | 6.78 ms (rejected) | 1.05 | unexpected character, expected ',' or ']' |
| python-exact | 3.73 ms (rejected) | 19.6 ms (rejected) | 81.6 ms (rejected) | 1.03 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| lean-core | 5.52 ms (rejected) | 23.7 ms (rejected) | 98.8 ms (rejected) | 1.03 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |

### `cut_whitespace`, `read`: N numbers with white space around them, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 312 µs (rejected) | 1.27 ms (rejected) | 5.12 ms (rejected) | 1.01 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |
| ours:new-tree | 953 µs (rejected) | 3.71 ms (rejected) | 15.1 ms (rejected) | 1.01 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| ours:new-document | 890 µs (rejected) | 3.67 ms (rejected) | 14.8 ms (rejected) | 1.01 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| simdjson | 8.42 µs (rejected) | 29.7 µs (rejected) | 117 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 32.1 µs (rejected) | 184 µs (rejected) | 837 µs (rejected) | 1.09 | unexpected end of data |
| python-exact | 160 µs (rejected) | 677 µs (rejected) | 2.58 ms (rejected) | 0.96 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| lean-core | 276 µs (rejected) | 1.11 ms (rejected) | 4.59 ms (rejected) | 1.02 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |

### `wrong_whitespace`, `read`: N numbers with white space around them, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 310 µs (rejected) | 1.31 ms (rejected) | 5.52 ms (rejected) | 1.04 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |
| ours:new-tree | 916 µs (rejected) | 3.83 ms (rejected) | 15.0 ms (rejected) | 0.98 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| ours:new-document | 962 µs (rejected) | 3.77 ms (rejected) | 15.1 ms (rejected) | 1.00 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| simdjson | 8.51 µs (rejected) | 29.9 µs (rejected) | 114 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 32.0 µs (rejected) | 196 µs (rejected) | 845 µs (rejected) | 1.05 | unexpected character, expected ',' or ']' |
| python-exact | 160 µs (rejected) | 685 µs (rejected) | 2.48 ms (rejected) | 0.93 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| lean-core | 280 µs (rejected) | 1.11 ms (rejected) | 4.63 ms (rejected) | 1.03 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |

### `wrong_digit`, `read`: a number of N digits and a letter

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 149 ms (rejected) | 2.22 s (rejected) | timeout | ≥ 1.09 | offset 62500: expected end of input; offset 250000: expected end of input |
| ours:new-tree | 622 µs (rejected) | 2.68 ms (rejected) | 9.62 ms (rejected) | 0.92 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| ours:new-document | 601 µs (rejected) | 2.51 ms (rejected) | 9.90 ms (rejected) | 0.99 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| simdjson | 58.1 µs (rejected) | 234 µs (rejected) | 923 µs (rejected) | 0.99 | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| yyjson | 18.1 µs (rejected) | 69.1 µs (rejected) | 291 µs (rejected) |  | number is infinity when parsed as double |
| python-exact | 69.7 µs (rejected) | 363 µs (rejected) | 1.45 ms (rejected) | 1.00 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 62500 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 250000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 140 ms (rejected) | 2.23 s (rejected) | timeout | ≥ 1.08 | offset 62500: expected end of input; offset 250000: expected end of input |

### `wrong_escape`, `read`: a string of N escapes, the last wrong

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 648 µs (rejected) | 2.69 ms (rejected) | 10.6 ms (rejected) | 0.99 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |
| ours:new-tree | 2.49 ms (rejected) | 10.4 ms (rejected) | 38.8 ms (rejected) | 0.95 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| ours:new-document | 2.45 ms (rejected) | 9.86 ms (rejected) | 39.1 ms (rejected) | 0.99 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| simdjson | 29.7 µs (rejected) | 114 µs (rejected) | 449 µs (rejected) | 0.99 | STRING_ERROR: Problem while parsing a string |
| yyjson | 56.7 µs (rejected) | 224 µs (rejected) | 906 µs (rejected) | 1.01 | invalid escaped sequence in string |
| python-exact | 162 µs (rejected) | 666 µs (rejected) | 3.40 ms (rejected) | 1.18 | JSONDecodeError: Invalid \escape: line 1 column 125002 (char 125001); JSONDecodeError: Invalid \escape: line 1 column 500002 (char 500001) |
| lean-core | 671 µs (rejected) | 2.64 ms (rejected) | 11.5 ms (rejected) | 1.06 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |

### `wrong_utf8`, `read`: a string of N letters and an invalid byte

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 72.7 µs (rejected) | 290 µs (rejected) | 1.19 ms (rejected) | 1.02 | not UTF-8 |
| ours:new-tree | 2.69 ms (rejected) | 11.3 ms (rejected) | 43.1 ms (rejected) | 0.97 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| ours:new-document | 2.63 ms (rejected) | 10.9 ms (rejected) | 42.4 ms (rejected) | 0.98 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| simdjson | 15.2 µs (rejected) | 58.0 µs (rejected) | 229 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| yyjson | 16.3 µs (rejected) | 67.3 µs (rejected) | 275 µs (rejected) |  | invalid UTF-8 encoding in string |
| python-exact | 55.6 µs (rejected) | 349 µs (rejected) | 1.39 ms (rejected) | 1.00 | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 125001: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 500001: invalid start byte |
| lean-core | 72.1 µs (rejected) | 302 µs (rejected) | 1.15 ms (rejected) | 0.97 | not UTF-8 |

### `wrong_control`, `read`: a string of N letters and a control character

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 211 µs (rejected) | 768 µs (rejected) | 3.09 ms (rejected) | 1.01 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |
| ours:new-tree | 1.23 ms (rejected) | 5.00 ms (rejected) | 19.8 ms (rejected) | 0.99 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| ours:new-document | 1.23 ms (rejected) | 5.15 ms (rejected) | 19.7 ms (rejected) | 0.97 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| simdjson | 4.48 µs (rejected) | 14.1 µs (rejected) | 53.3 µs (rejected) |  | UNESCAPED_CHARS: Within strings, some characters must be escaped, we found unescaped characters |
| yyjson | 15.1 µs (rejected) | 57.4 µs (rejected) | 239 µs (rejected) |  | unexpected control character in string |
| python-exact | 61.8 µs (rejected) | 213 µs (rejected) | 866 µs (rejected) | 1.01 | JSONDecodeError: Invalid control character at: line 1 column 62502 (char 62501); JSONDecodeError: Invalid control character at: line 1 column 250002 (char 250001) |
| lean-core | 210 µs (rejected) | 765 µs (rejected) | 3.10 ms (rejected) | 1.01 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |

### `unclosed_escapes`, `read`: a string of N escapes without its end

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 647 µs (rejected) | 2.62 ms (rejected) | 10.5 ms (rejected) | 1.00 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |
| ours:new-tree | 2.43 ms (rejected) | 9.62 ms (rejected) | 41.6 ms (rejected) | 1.06 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| ours:new-document | 2.57 ms (rejected) | 9.89 ms (rejected) | 38.9 ms (rejected) | 0.99 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| simdjson | 9.00 µs (rejected) | 31.6 µs (rejected) | 123 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 59.4 µs (rejected) | 220 µs (rejected) | 916 µs (rejected) | 1.03 | unexpected end of data |
| python-exact | 129 µs (rejected) | 509 µs (rejected) | 2.52 ms (rejected) | 1.15 | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 696 µs (rejected) | 2.62 ms (rejected) | 10.5 ms (rejected) | 1.00 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |

### `wrong_utf8_last`, `read`: N strings, the last with an invalid byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 60.3 µs (rejected) | 240 µs (rejected) | 973 µs (rejected) | 1.01 | not UTF-8 |
| ours:new-tree | 1.92 ms (rejected) | 7.66 ms (rejected) | 30.8 ms (rejected) | 1.00 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| ours:new-document | 1.90 ms (rejected) | 7.74 ms (rejected) | 33.5 ms (rejected) | 1.06 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| simdjson | 9.46 µs (rejected) | 34.0 µs (rejected) | 135 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| yyjson | 26.9 µs (rejected) | 111 µs (rejected) | 500 µs (rejected) | 1.09 | invalid UTF-8 encoding in string |
| python-exact | 7.75 µs (rejected) | 144 µs (rejected) | 637 µs (rejected) | 1.07 | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 95002: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 380002: invalid start byte |
| lean-core | 59.8 µs (rejected) | 239 µs (rejected) | 967 µs (rejected) | 1.01 | not UTF-8 |

### `wrong_type_last`, `read-typed`: N records, the last with a wrong type

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 6.17 ms (rejected) | 26.2 ms (rejected) | 107 ms (rejected) | 1.01 | Bench.Record.id: Natural number expected |
| ours:new-document | 4.11 ms (rejected) | 16.4 ms (rejected) | 69.6 ms (rejected) | 1.04 | [4999].id: expected number, found string; [19999].id: expected number, found string |
| lean-core | 6.40 ms (rejected) | 26.8 ms (rejected) | 111 ms (rejected) | 1.02 | Bench.Record.id: Natural number expected |

### `repeated_name`, `read`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.42 ms | 7.07 ms | 32.2 ms | 1.09 |  |
| ours:new-tree | 22.7 ms | 344 ms | timeout | **≥ 2.43** | stopped after 10 s |
| ours:new-document | 121 µs | 511 µs | 1.94 ms ! | 0.96 |  |
| simdjson | 30.0 µs | 129 µs ! | 500 µs | 0.98 |  |
| yyjson | 45.3 µs | 119 µs ! | 520 µs | 1.07 |  |
| python-exact | 450 µs | 2.24 ms ! | 12.2 ms | **1.22** |  |
| lean-core | 1.88 ms (rejected) | 8.77 ms (rejected) ! | 40.6 ms (rejected) | 1.11 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `repeated_name`, `read-with`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 1.78 ms (rejected) | 8.88 ms (rejected) ! | 38.8 ms (rejected) | 1.06 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |
| ours:new-document | 1.77 ms (rejected) | 8.68 ms (rejected) ! | 38.8 ms (rejected) | 1.08 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |

### `repeated_colliding_name`, `read`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 3.83 ms | 19.3 ms | 99.4 ms | 1.18 |  |
| ours:new-tree | 24.5 ms | 971 ms | timeout | **≥ 1.68** | stopped after 10 s |
| ours:new-document | 456 µs | 2.03 ms | 9.47 ms | 1.11 |  |
| simdjson | 88.4 µs | 394 µs | 2.43 ms | **1.31** |  |
| yyjson | 205 µs | 1.03 ms | 5.11 ms | 1.16 |  |
| python-exact | 962 µs | 5.45 ms | 30.6 ms | **1.25** |  |
| lean-core | 4.25 ms (rejected) | 21.1 ms (rejected) | 112 ms (rejected) | **1.20** | offset 807107: duplicate object key  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*q; offset 3752163: duplicate object key  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&]8 |

### `repeated_colliding_name`, `read-with`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 3.53 ms (rejected) | 17.7 ms (rejected) | 94.4 ms (rejected) | **1.21** | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |
| ours:new-document | 3.49 ms (rejected) | 18.0 ms (rejected) | 92.7 ms (rejected) | 1.18 | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |

### `repeated_unusual_name`, `read-with`: N different names with lone surrogates, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 2.63 ms (rejected) | 12.4 ms (rejected) | 56.6 ms (rejected) | 1.10 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |
| ours:new-document | 2.62 ms (rejected) | 12.4 ms (rejected) | 57.3 ms (rejected) | 1.11 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |

### `repeated_name_last`, `read-with`: N objects, the last with a repeated name

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 913 µs (rejected) | 3.66 ms (rejected) | 14.6 ms (rejected) | 1.00 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |
| ours:new-document | 914 µs (rejected) | 3.69 ms (rejected) | 14.6 ms (rejected) | 0.99 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |

### `lone_surrogate_last`, `read-with`: N strings, the last with a lone surrogate

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 151 µs (rejected) | 656 µs (rejected) | 2.51 ms (rejected) | 0.97 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |
| ours:new-document | 158 µs (rejected) | 631 µs (rejected) | 2.60 ms (rejected) | 1.02 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |

### `lone_surrogate_long`, `read-with`: a string of N escapes and a lone surrogate

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 507 µs (rejected) | 1.89 ms (rejected) | 7.70 ms (rejected) | 1.01 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |
| ours:new-document | 471 µs (rejected) | 1.90 ms (rejected) | 7.68 ms (rejected) | 1.01 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |

### `limit_bytes`, `read-with`: a string of N bytes, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 72.2 µs (rejected) | 289 µs (rejected) | 1.15 ms (rejected) | 1.00 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |
| ours:new-document | 72.4 µs (rejected) | 296 µs (rejected) | 1.15 ms (rejected) | 0.98 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |

### `limit_depth_last`, `read-with`: N arrays side by side, the last too deep

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 322 µs (rejected) | 1.26 ms (rejected) | 5.11 ms (rejected) | 1.01 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |
| ours:new-document | 315 µs (rejected) | 1.26 ms (rejected) | 5.20 ms (rejected) | 1.02 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |

### `limit_depth_nested`, `read-with`: N arrays in each other, one too many

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 88.0 µs (rejected) | 362 µs (rejected) | 1.47 ms (rejected) | 1.01 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |
| ours:new-document | 83.5 µs (rejected) | 371 µs (rejected) | 1.38 ms (rejected) | 0.95 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |

### `limit_digits_last`, `read-with`: N numbers, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 168 µs (rejected) | 689 µs (rejected) | 2.75 ms (rejected) | 1.00 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |
| ours:new-document | 163 µs (rejected) | 705 µs (rejected) | 2.67 ms (rejected) | 0.96 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |

### `limit_digits_long`, `read-with`: a number of N digits, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 178 µs (rejected) ! | 702 µs (rejected) ! | 2.85 ms (rejected) ! | 1.01 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |
| ours:new-document | 175 µs (rejected) ! | 711 µs (rejected) ! | 2.79 ms (rejected) ! | 0.99 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |

### `limit_length_last`, `read-with`: N strings with escapes, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 810 µs (rejected) ! | 3.23 ms (rejected) ! | 12.9 ms (rejected) | 1.00 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |
| ours:new-document | 857 µs (rejected) ! | 3.16 ms (rejected) | 13.0 ms (rejected) | 1.02 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |

### `limit_length_long`, `read-with`: a string of N characters that are not ASCII, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 1.01 ms (rejected) | 4.15 ms (rejected) | 19.3 ms (rejected) | 1.11 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
| ours:new-document | 1.02 ms (rejected) | 4.10 ms (rejected) | 19.2 ms (rejected) | 1.11 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
