# Benchmark results: rough-2026-12-16-new (rough run, for orientation only)

Started 2026-12-16T20:17:11+01:00, finished 2026-12-16T20:35:26+01:00. Suite at commit `46619aca7bc6183c`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 515 MB.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 449 texts equal; 271 texts and trees equal after rounding to the nearest; 2 with numbers rounded otherwise; 153 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.5% typically; more than 5 % for 19 of 665 results.
* Processes measured: 2893; 21 disturbed, also when repeated (others busy: 20, sibling busy: 11, slow clock: 4).
* Other programs kept 0.0 processors busy (median; at most 9.8).
* Frequency while measuring: 4449 to 4800 MHz, median 4795. Temperature: 43 to 90 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2047261f66` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `2047261f66` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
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

### `read`: read into a generic tree, and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 314 | 732 | 2330 | 11783 | 4079 | 1016 | 315 |
| strings_escapes | 131 | 133 | 436 | 927 | 317 | 190 | 131 |
| strings_unicode_escapes | 102 | 208 | 1235 | 1282 | 1010 | 643 | 101 |
| strings_non_ascii | 261 | 425 | 957 | 6379 | 2391 | 749 | 262 |
| whitespace | 338 | 838 | 1322 t | 4461 ~ | 1459 | 1117 | 349 |
| small_containers | 53.7 | 53.3 | 169 t | 359 | 418 | 37.9 | 53.6 |
| array_flat | 116 | 201 | 339 | 727 | 935 | 462 | 116 |
| object_flat | 41.9 | 50.7 | 682 | 3316 | 2576 | 131 | 32.9 |
| records | 93.8 | 159 | 456 t | 1637 r | 1269 r ~ | 119 | 91.4 |
| nested_100 | 65.3 | 62.0 | 195 t | 822 | 972 | 26.2 | 62.2 |
| integers | 92.9 | 133 | 347 t | 631 | 778 | 126 | 98.9 |
| decimals_17 | 41.9 | 333 | 834 t | 1579 r | 1404 r | 89.1 | 42.4 |
| exponents | 36.4 | 184 | 452 t | 624 r | 658 r | 50.2 | 36.9 |
| integers_20_to_40 | 17.5 | 74.4 | 1091 t | rejected | 1043 r | 303 | 17.5 |
| decimals_1000 | 5.47 | 88.5 | 4259 t | 1510 r | 3757 r | 303 | 5.40 |
| documents_100k | 93.8 | 108 | 356 t | 1492 r | 1153 r | 47.1 | 89.8 |
| size_1KB | 97.9 | 147 | 444 t | 2161 r | 2277 r | 135 | 94.7 |
| size_100KB | 99.9 | 163 | 452 t | 1921 r | 2036 r | 143 | 97.1 |
| size_10MB | 88.7 | 148 | 444 t | 1604 r | 1254 r | 101 | 86.9 |
| twitter | 167 | 317 | 1001 t | 5225 | 1767 | 235 | 156 |
| citm_catalog | 266 | 598 | 1386 t | 5460 | 1817 | 296 | 279 |
| canada | 43.7 | 281 | 723 t | 1577 r | 1455 r | 84.6 | 44.4 |

| `read` | new-tree : baseline | new-document : baseline | new-document : core | exact : new-document | rounding : new-document | text : new-document |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.33 | 7.41 | 7.38 | 5.06 simdjson |  |  |
| strings_escapes | 1.02 | 3.33 | 3.33 | 2.12 simdjson |  |  |
| strings_unicode_escapes | 2.03 | 12.1 | 12.2 | 1.04 simdjson |  |  |
| strings_non_ascii | 1.63 | 3.67 | 3.66 | 6.67 simdjson |  |  |
| whitespace | 2.48 | 3.91 | 3.78 | 3.37 simdjson |  |  |
| small_containers | 0.993 | 3.15 | 3.16 | 2.47 yyjson |  |  |
| array_flat | 1.73 | 2.92 | 2.92 | 2.76 yyjson |  |  |
| object_flat | 1.21 | 16.3 | 20.7 | 4.86 simdjson |  |  |
| records | 1.69 | 4.87 | 5.00 | 0.260 python-exact | 3.59 simdjson |  |
| nested_100 | 0.949 | 2.99 | 3.13 | 4.98 yyjson |  |  |
| integers | 1.43 | 3.74 | 3.51 | 2.24 yyjson |  |  |
| decimals_17 | 7.95 | 19.9 | 19.7 | 0.107 python-exact | 1.89 simdjson |  |
| exponents | 5.05 | 12.4 | 12.3 | 0.111 python-exact | 1.46 yyjson |  |
| integers_20_to_40 | 4.24 | 62.2 | 62.3 | 0.278 python-exact | 0.956 yyjson |  |
| decimals_1000 | 16.2 | 779 | 788 | 0.0712 python-exact | 0.882 yyjson |  |
| documents_100k | 1.15 | 3.80 | 3.97 | 0.252 lean-core | 4.19 simdjson |  |
| size_1KB | 1.50 | 4.54 | 4.69 | 0.303 python-exact | 5.13 yyjson |  |
| size_100KB | 1.64 | 4.52 | 4.65 | 0.317 python-exact | 4.51 yyjson |  |
| size_10MB | 1.67 | 5.01 | 5.11 | 0.227 python-exact | 3.61 simdjson |  |
| twitter | 1.90 | 6.00 | 6.40 | 5.22 simdjson |  |  |
| citm_catalog | 2.25 | 5.22 | 4.96 | 3.94 simdjson |  |  |
| canada | 6.42 | 16.5 | 16.3 | 0.117 python-exact | 2.18 simdjson |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 727 | 712 | 11537 | 4032 | 1565 | 315 |
| strings_escapes | 131 | 134 | 135 | 916 | 318 | 188 | 131 |
| strings_unicode_escapes | 103 | 208 | 205 | 1272 | 1006 | 608 | 102 |
| strings_non_ascii | 259 | 426 | 430 | 6126 | 2353 | 676 | 261 |
| whitespace | 318 | 737 | 859 | 2399 | 1183 | 367 | 330 |
| small_containers | 45.9 | 47.5 | 68.3 | 189 | 213 | 18.1 | 46.1 |
| array_flat | 106 | 175 | 190 | 340 | 550 | 59.2 | 101 |
| object_flat | 42.0 | 49.8 | 157 | 2400 | 1968 | 94.2 | 32.8 |
| records | 89.3 | 151 | 132 | 1026 r | 908 r | 63.5 | 86.9 |
| nested_100 | 53.5 | 54.0 | 73.0 | 308 | 356 | 16.4 | 52.4 |
| integers | 81.8 | 124 | 138 | 496 | 450 | 44.4 | 86.0 |
| decimals_17 | 39.0 | 311 | 330 | 1349 r | 1274 r | 57.2 | 39.1 |
| exponents | 31.4 | 165 | 187 | 555 r | 596 r | 31.8 ~ | 31.9 |
| integers_20_to_40 | 16.5 | 62.8 | 70.3 | rejected | 993 r | 167 | 16.5 |
| decimals_1000 | 5.45 | 87.9 | 87.8 | 1512 r | 3727 r | 293 | 5.41 |
| documents_100k | 82.2 | 95.0 | 108 | 1091 r | 886 r | 31.5 | 78.6 |
| size_1KB | 90.6 | 136 | 127 | 1472 r | 1486 r | 64.4 | 88.0 |
| size_100KB | 94.9 | 153 | 130 | 1159 r | 1190 r | 69.9 | 90.7 |
| size_10MB | 83.0 | 141 | 130 | 1005 r | 883 r | 58.3 | 80.9 |
| twitter | 160 | 308 | 298 | 3936 | 1602 | 152 | 150 |
| citm_catalog | 252 | 571 | 528 | 4063 | 1633 | 186 | 267 |
| canada | 40.6 | 265 | 301 | 1257 r | 1265 r | 50.2 | 41.1 |

| `read-use` | new-tree : baseline | new-document : baseline | new-document : core | exact : new-document | rounding : new-document | text : new-document |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.31 | 2.26 | 2.26 | 16.2 simdjson |  |  |
| strings_escapes | 1.02 | 1.03 | 1.03 | 6.78 simdjson |  |  |
| strings_unicode_escapes | 2.01 | 1.99 | 2.02 | 6.20 simdjson |  |  |
| strings_non_ascii | 1.65 | 1.66 | 1.65 | 14.3 simdjson |  |  |
| whitespace | 2.32 | 2.70 | 2.61 | 2.79 simdjson |  |  |
| small_containers | 1.03 | 1.49 | 1.48 | 3.12 yyjson |  |  |
| array_flat | 1.65 | 1.79 | 1.89 | 2.90 yyjson |  |  |
| object_flat | 1.18 | 3.73 | 4.78 | 15.3 simdjson |  |  |
| records | 1.69 | 1.48 | 1.52 | 0.658 lean-core | 7.77 simdjson |  |
| nested_100 | 1.01 | 1.36 | 1.39 | 4.88 yyjson |  |  |
| integers | 1.51 | 1.69 | 1.61 | 3.59 simdjson |  |  |
| decimals_17 | 7.97 | 8.46 | 8.44 | 0.173 python-exact | 4.09 simdjson |  |
| exponents | 5.25 | 5.96 | 5.86 | 0.171 lean-core | 3.18 yyjson |  |
| integers_20_to_40 | 3.81 | 4.27 | 4.27 | 2.37 python-exact | 14.1 yyjson |  |
| decimals_1000 | 16.1 | 16.1 | 16.2 | 3.34 python-exact | 42.4 yyjson |  |
| documents_100k | 1.16 | 1.32 | 1.38 | 0.725 lean-core | 10.1 simdjson |  |
| size_1KB | 1.51 | 1.40 | 1.44 | 0.694 lean-core | 11.7 yyjson |  |
| size_100KB | 1.61 | 1.37 | 1.44 | 0.696 lean-core | 9.14 yyjson |  |
| size_10MB | 1.69 | 1.56 | 1.60 | 0.624 lean-core | 7.75 simdjson |  |
| twitter | 1.93 | 1.87 | 1.99 | 13.2 simdjson |  |  |
| citm_catalog | 2.27 | 2.10 | 1.98 | 7.69 simdjson |  |  |
| canada | 6.53 | 7.41 | 7.33 | 0.167 python-exact | 4.20 yyjson |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:baseline | ours:new-document | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: | --: |
| records | 81.5 | 143 | 758 | 453 | 77.9 |
| documents_100k | 78.0 | 125 | 1088 | 720 | 75.7 |
| size_1KB | 82.1 | 145 | 1330 | 1138 | 78.6 |
| size_100KB | 85.0 | 145 | 816 | 492 | 81.3 |
| size_10MB | 76.5 | 139 | 746 | 445 | 74.4 |
| canada | 15.2 | 60.3 | 1395 | 1365 | 15.2 |

| `read-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 1.75 | 1.83 | 5.32 simdjson |
| documents_100k | 1.60 | 1.65 | 8.73 simdjson |
| size_1KB | 1.76 | 1.84 | 9.20 simdjson |
| size_100KB | 1.70 | 1.78 | 5.64 simdjson |
| size_10MB | 1.81 | 1.87 | 5.38 simdjson |
| canada | 3.97 | 3.97 | 23.1 simdjson |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 42.5 | 50.1 | 485 | 4743 | 2188 | 131 | 32.5 |
| records | 91.8 | 158 | 449 | 4087 | 1234 | 117 | 91.9 |
| documents_100k | 90.4 | 104 | 218 | 2342 | 1010 | 40.8 | 87.2 |
| size_1KB | 95.3 | 144 | 399 | 5290 | 2226 | 127 | 93.6 |
| size_100KB | 99.5 | 162 ~ | 451 | 7256 | 2042 | 144 | 96.9 |
| size_10MB | 88.5 | 147 | 446 | 5947 | 1264 | 101 | 86.9 |
| twitter | 167 | 316 | 1012 | 8299 | 1749 | 213 | 158 |
| citm_catalog | 260 | 593 | 1381 | 9001 | 1817 | 297 | 279 |

| `lookup` | new-tree : baseline | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: | --: |
| object_flat | 1.18 | 11.4 | 14.9 | 9.78 simdjson |
| records | 1.73 | 4.88 | 4.88 | 9.11 simdjson |
| documents_100k | 1.15 | 2.41 | 2.50 | 10.8 simdjson |
| size_1KB | 1.51 | 4.18 | 4.26 | 13.3 simdjson |
| size_100KB | 1.62 | 4.54 | 4.66 | 16.1 simdjson |
| size_10MB | 1.66 | 5.04 | 5.13 | 13.3 simdjson |
| twitter | 1.89 | 6.05 | 6.42 | 8.20 simdjson |
| citm_catalog | 2.29 | 5.32 | 4.95 | 6.52 simdjson |

### `write`: write a tree compactly

| MB/s | ours:baseline | ours:new-tree | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 964 | 842 | 2077 ~ | 29605 ~ | 970 |
| strings_escapes | 191 | 256 | 448 | 545 | 187 |
| strings_unicode_escapes | 2092 | 2023 | 5215 | 1309 | 2110 |
| strings_non_ascii | 874 | 809 | 1685 | 26199 | 884 |
| whitespace | 924 | 2372 | 4360 | 8766 | 872 |
| small_containers | 53.4 | 105 | 307 | 592 | 54.7 |
| array_flat | 124 | 312 | 503 | 1734 | 108 |
| object_flat | 140 ~ | 560 | 1194 | 4693 | 143 ~ |
| records | 132 | 270 | 760 r | 1566 r | 133 |
| nested_100 | 74.0 | 129 | 685 | 1508 | 73.5 |
| integers | 56.1 | 148 | 744 ~ | 2718 | 56.0 |
| decimals_17 | 73.4 | 107 | 715 r | 1135 r | 73.6 |
| exponents | 0.600 | 77.4 | 481 r | 525 r ~ | 0.594 |
| integers_20_to_40 | 7.70 | 94.6 | rejected | 1658 r | 7.56 |
| decimals_1000 | 2.08 | 83.4 | 64928 r | 81421 r | 2.04 |
| documents_100k | 118 | 251 | 645 r | 1284 r | 118 |
| size_1KB | 131 | 275 | 1399 r | 2635 r | 131 |
| size_100KB | 137 | 274 | 1228 r | 2063 r | 135 |
| size_10MB | 129 | 267 | 729 r | 1553 r | 130 |
| twitter | 454 | 738 | 1895 | 7754 | 459 |
| citm_catalog | 612 | 1166 | 3948 | 12402 | 624 |
| canada | 76.5 | 119 | 822 r | 1328 r | 76.6 |

| `write` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.873 | 0.868 | 35.2 yyjson |  |  |
| strings_escapes | 1.34 | 1.37 | 2.13 yyjson |  |  |
| strings_unicode_escapes | 0.967 | 0.959 | 2.58 simdjson |  |  |
| strings_non_ascii | 0.926 | 0.916 | 32.4 yyjson |  |  |
| whitespace | 2.57 | 2.72 | 3.70 yyjson |  |  |
| small_containers | 1.97 | 1.93 | 5.63 yyjson |  |  |
| array_flat | 2.52 | 2.90 | 5.56 yyjson |  |  |
| object_flat | 4.01 | 3.91 | 8.39 yyjson |  |  |
| records | 2.05 | 2.03 | 0.494 lean-core | 5.80 yyjson |  |
| nested_100 | 1.75 | 1.76 | 11.7 yyjson |  |  |
| integers | 2.64 | 2.64 | 18.4 yyjson |  |  |
| decimals_17 | 1.46 | 1.46 | 0.686 lean-core | 10.6 yyjson |  |
| exponents | 129 | 130 | 0.00768 lean-core | 6.79 yyjson |  |
| integers_20_to_40 | 12.3 | 12.5 | 0.0799 lean-core | 17.5 yyjson |  |
| decimals_1000 | 40.2 | 40.8 | 0.0245 lean-core | 976 yyjson |  |
| documents_100k | 2.14 | 2.13 | 0.468 lean-core | 5.11 yyjson |  |
| size_1KB | 2.10 | 2.10 | 0.477 lean-core | 9.59 yyjson |  |
| size_100KB | 2.01 | 2.03 | 0.492 lean-core | 7.51 yyjson |  |
| size_10MB | 2.07 | 2.06 | 0.486 lean-core | 5.81 yyjson |  |
| twitter | 1.62 | 1.61 | 10.5 yyjson |  |  |
| citm_catalog | 1.91 | 1.87 | 10.6 yyjson |  |  |
| canada | 1.55 | 1.55 | 0.645 lean-core | 11.2 yyjson |  |

### `write-indented`: write a tree with indentation

| MB/s | ours:baseline | ours:new-tree | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 484 | 924 | 1780 ~ | 29578 | 486 |
| strings_escapes | 142 | 254 | 451 | 549 | 141 |
| strings_unicode_escapes | 668 | 2163 | 5081 | 1265 | 654 |
| strings_non_ascii | 401 | 875 | 1911 ~ | 25211 | 396 |
| whitespace | 231 | 1491 | 3193 | 7944 | 228 |
| small_containers | 7.35 | 65.1 | 186 | 490 | 7.19 |
| array_flat | 27.8 | 192 | 390 | 1430 | 26.8 |
| object_flat | 26.5 | 416 | 928 ~ | 3830 | 25.9 |
| records | 17.8 | 196 | 528 r | 1360 r | 17.3 |
| nested_100 | 2.93 | 15.2 | 20.6 | 52.2 | 2.76 |
| integers | 23.3 | 107 | 505 | 2063 | 23.3 |
| decimals_17 | 46.9 | 100 | 616 r ~ | 1083 r | 46.3 |
| exponents | 0.595 | 69.3 | 403 r ~ | 506 r | 0.587 |
| integers_20_to_40 | 7.42 | 90.1 | rejected | 1595 r | 7.31 |
| decimals_1000 | 2.07 | 83.1 | 55522 r | 76490 r | 2.03 |
| documents_100k | 18.2 | 180 | 558 r ~ | 1178 r | 17.8 |
| size_1KB | 17.1 | 198 | 831 r | 2090 r | 16.6 |
| size_100KB | 18.1 | 200 | 551 r | 1515 r | 17.5 |
| size_10MB | 17.6 | 196 | 601 r | 1105 r | 17.1 |
| twitter | 53.3 | 516 | 1020 | 5197 | 51.9 |
| citm_catalog | 72.9 | 613 ~ | 1393 | 7228 | 70.1 |
| canada | 31.1 | 86.8 | 448 r | 1055 r | 30.3 |

| `write-indented` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 1.91 | 1.90 | 32.0 yyjson |  |  |
| strings_escapes | 1.79 | 1.80 | 2.16 yyjson |  |  |
| strings_unicode_escapes | 3.24 | 3.31 | 2.35 simdjson |  |  |
| strings_non_ascii | 2.18 | 2.21 | 28.8 yyjson |  |  |
| whitespace | 6.46 | 6.54 | 5.33 yyjson |  |  |
| small_containers | 8.85 | 9.05 | 7.53 yyjson |  |  |
| array_flat | 6.91 | 7.17 | 7.44 yyjson |  |  |
| object_flat | 15.7 | 16.0 | 9.20 yyjson |  |  |
| records | 11.0 | 11.3 | 0.0885 lean-core | 6.95 yyjson |  |
| nested_100 | 5.17 | 5.50 | 3.44 yyjson |  |  |
| integers | 4.57 | 4.58 | 19.4 yyjson |  |  |
| decimals_17 | 2.14 | 2.16 | 0.463 lean-core | 10.8 yyjson |  |
| exponents | 117 | 118 | 0.00847 lean-core | 7.29 yyjson |  |
| integers_20_to_40 | 12.1 | 12.3 | 0.0811 lean-core | 17.7 yyjson |  |
| decimals_1000 | 40.1 | 40.9 | 0.0244 lean-core | 920 yyjson |  |
| documents_100k | 9.86 | 10.1 | 0.0990 lean-core | 6.56 yyjson |  |
| size_1KB | 11.6 | 11.9 | 0.0838 lean-core | 10.6 yyjson |  |
| size_100KB | 11.0 | 11.4 | 0.0877 lean-core | 7.57 yyjson |  |
| size_10MB | 11.1 | 11.5 | 0.0873 lean-core | 5.64 yyjson |  |
| twitter | 9.68 | 9.93 | 10.1 yyjson |  |  |
| citm_catalog | 8.40 | 8.74 | 11.8 yyjson |  |  |
| canada | 2.79 | 2.86 | 0.349 lean-core | 12.2 yyjson |  |

### `write-typed`: write a value of a given type

| MB/s | ours:baseline | simdjson | yyjson | lean-core |
| --- | --: | --: | --: | --: |
| records | 68.5 | 1063 | 565 | 69.6 |
| documents_100k | 64.2 | 1426 | 784 | 64.8 |
| size_1KB | 66.6 | 2714 | 1381 | 67.3 |
| size_100KB | 69.8 | 1635 | 701 | 70.9 |
| size_10MB | 64.9 | 904 | 606 | 65.0 |
| canada | 43.1 | 1302 | 1039 | 42.8 |

| `write-typed` | baseline : core | fastest : baseline |
| --- | --: | --: |
| records | 0.984 | 15.5 simdjson |
| documents_100k | 0.992 | 22.2 simdjson |
| size_1KB | 0.991 | 40.7 simdjson |
| size_100KB | 0.984 | 23.4 simdjson |
| size_10MB | 0.999 | 13.9 simdjson |
| canada | 1.01 | 30.2 simdjson |

### `update`: read, replace one string at a known place, write

| MB/s | ours:baseline | ours:new-tree | yyjson | lean-core |
| --- | --: | --: | --: | --: |
| object_flat | 33.2 ~ | 46.1 | 534 | 27.1 ~ |
| records | 55.9 | 99.2 | 328 r | 55.2 |
| documents_100k | 48.2 | 70.2 | 421 r | 47.0 |
| size_1KB | 54.2 | 91.7 | 787 r | 53.2 |
| size_100KB | 57.2 | 101 | 337 r | 55.8 |
| size_10MB | 54.1 | 94.9 | 320 r | 53.4 |
| twitter | 120 | 216 | 742 | 116 |
| citm_catalog | 181 | 374 | 1050 | 188 |

| `update` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| object_flat | 1.39 | 1.70 | 11.6 yyjson |  |  |
| records | 1.78 | 1.80 | 0.556 lean-core | 3.31 yyjson |  |
| documents_100k | 1.46 | 1.49 | 0.669 lean-core | 6.00 yyjson |  |
| size_1KB | 1.69 | 1.72 | 0.581 lean-core | 8.59 yyjson |  |
| size_100KB | 1.76 | 1.81 | 0.554 lean-core | 3.35 yyjson |  |
| size_10MB | 1.75 | 1.78 | 0.563 lean-core | 3.38 yyjson |  |
| twitter | 1.80 | 1.87 | 3.43 yyjson |  |  |
| citm_catalog | 2.07 | 2.00 | 2.80 yyjson |  |  |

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

### Length of the output of `write-indented`, for each byte of input

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.28 | 0.98 |  | 0.99 | 0.99 |  | 1.28 |
| strings_unicode_escapes | 0.41 | 0.41 |  | 0.41 | 0.41 |  | 0.41 |
| strings_non_ascii | 1.00 | 1.01 |  | 1.01 | 1.01 |  | 1.00 |
| whitespace | 0.14 | 0.16 |  | 0.20 | 0.20 |  | 0.14 |
| small_containers | 1.44 | 2.72 |  | 3.93 | 3.93 |  | 1.44 |
| array_flat | 1.38 | 1.56 |  | 1.94 | 1.94 |  | 1.38 |
| object_flat | 1.15 | 1.20 |  | 1.30 | 1.30 |  | 1.15 |
| records | 1.23 | 1.55 |  | 1.93 | 1.93 |  | 1.23 |
| nested_100 | 7.47 | 51.38 |  | 101.13 | 101.13 |  | 7.47 |
| integers | 1.37 | 1.56 |  | 1.93 | 1.93 |  | 1.37 |
| decimals_17 | 1.10 | 1.15 |  | 1.22 | 1.22 |  | 1.10 |
| exponents | 8.69 | 1.35 |  | 1.54 | 1.50 |  | 8.69 |
| integers_20_to_40 | 1.06 | 1.10 |  |  | 0.85 |  | 1.06 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 |  | 1.00 |
| documents_100k | 1.15 | 1.33 |  | 1.52 | 1.52 |  | 1.15 |
| size_1KB | 1.24 | 1.57 |  | 1.97 | 1.97 |  | 1.24 |
| size_100KB | 1.23 | 1.55 |  | 1.95 | 1.95 |  | 1.23 |
| size_10MB | 1.23 | 1.55 |  | 1.94 | 1.94 |  | 1.23 |
| twitter | 0.87 | 1.00 |  | 1.22 | 1.22 |  | 0.87 |
| citm_catalog | 0.37 | 0.67 |  | 1.00 | 1.00 |  | 0.37 |
| canada | 1.20 | 2.39 |  | 3.60 | 3.60 |  | 1.20 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 2.10 | 0.0328 | 1.71 | 1.01 | 1.92 | 4.19 |
| strings_escapes | 3.15 | 2.10 | 0.0328 | 0.934 | 1.12 | 1.90 | 3.15 |
| strings_unicode_escapes | 3.14 | 2.10 | 0.0328 | 0.559 | 1.06 | 1.65 | 3.14 |
| strings_non_ascii | 3.15 | 3.15 | 0 | 1.17 | 1.12 | 3.41 | 3.15 |
| whitespace | 5.24 | 5.24 | 1.08 | 1.49 | 1.38 | 1.16 | 4.19 |
| small_containers | 22.0 | 25.2 | 6.32 | 10.9 | 7.36 | 22.5 | 22.0 |
| array_flat | 6.29 | 8.39 | 3.18 | 3.34 | 4.90 | 2.50 | 6.29 |
| object_flat | 10.5 | 12.7 | 2.11 | 4.39 | 3.04 | 8.76 | 10.5 |
| records | 11.5 | 10.5 | 3.18 | 6.05 | 3.58 | 7.80 | 11.5 |
| nested_100 | 25.2 | 23.1 | 6.33 | 10.4 | 7.06 | 37.0 | 25.2 |
| integers | 10.5 | 16.8 | 3.18 | 5.44 | 4.93 | 8.39 | 10.5 |
| decimals_17 | 7.94 | 6.29 | 1.05 | 2.22 | 2.63 | 8.04 | 7.94 |
| exponents | 12.3 | 9.44 | 2.13 | 3.18 | 3.65 | 14.5 | 12.3 |
| integers_20_to_40 | 5.26 | 6.28 | 1.08 |  | 1.61 | 2.80 | 5.26 |
| decimals_1000 | 2.60 | 2.53 | 0.0328 | 0.149 | 0.974 | 1.51 | 2.58 |
| size_10MB | 10.5 | 7.13 | 2.31 | 3.90 | 3.38 | 7.86 | 10.5 |
| twitter | 3.35 | 6.65 | 0.104 | 1.88 | 1.73 | 5.09 | 3.35 |
| citm_catalog | 3.65 | 3.64 | 1.25 | 2.14 | 1.65 | 3.94 | 3.65 |
| canada | 10.9 | 7.49 | 1.89 | 2.05 | 2.94 | 9.95 | 10.9 |

### The first call of `read` in a process, in times of a later one

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.09 | 1.14 | 1.00 | 3.24 | 2.02 | 1.20 | 1.10 |
| strings_escapes | 1.02 | 1.01 | 0.995 | 1.21 | 1.07 | 1.12 | 1.03 |
| strings_unicode_escapes | 1.01 | 1.05 | 1.01 | 1.14 | 1.28 | 1.32 | 1.01 |
| strings_non_ascii | 1.06 | 1.13 | 0.995 | 2.46 | 1.61 | 1.37 | 1.06 |
| whitespace | 1.14 | 1.42 | 1.14 | 1.38 | 1.15 | 1.45 | 1.13 |
| small_containers | 1.06 | 1.11 | 1.10 | 1.42 | 1.53 | 1.04 | 1.06 |
| array_flat | 1.06 | 1.17 | 1.10 | 1.29 | 1.79 | 1.32 | 1.09 |
| object_flat | 1.04 | 1.06 | 1.17 | 2.99 | 2.35 | 1.10 | 1.03 |
| records | 1.09 | 1.18 | 1.15 | 2.12 | 1.69 | 1.16 | 1.09 |
| nested_100 | 1.10 | 1.09 | 1.13 | 1.92 | 2.13 | 1.03 | 1.09 |
| integers | 1.08 | 1.21 | 1.12 | 1.39 | 1.69 | 1.15 | 1.09 |
| decimals_17 | 1.03 | 1.17 | 1.10 | 1.51 | 1.61 | 1.07 | 1.02 |
| exponents | 1.07 | 1.16 | 1.09 | 1.24 | 1.36 | 1.06 | 1.08 |
| integers_20_to_40 | 1.01 | 1.04 | 1.14 | 2.32 | 1.44 | 1.19 | 1.01 |
| decimals_1000 | 1.02 | 1.03 | 1.05 | 1.04 | 1.98 | 1.15 | 1.03 |
| documents_100k | 0.997 | 1.01 | 1.01 | 1.01 | 0.998 | 1.01 | 1.000 |
| size_1KB | 2.01 | 2.82 | 3.91 | 36.0 | 21.5 | 3.14 | 2.11 |
| size_100KB | 1.05 | 1.38 | 1.90 | 2.90 | 3.39 | 1.36 | 1.05 |
| size_10MB | 1.04 | 1.09 | 1.10 | 1.67 | 1.41 | 1.03 | 1.05 |
| twitter | 1.11 | 1.23 | 1.07 | 3.45 | 1.43 | 1.28 | 1.09 |
| citm_catalog | 1.12 | 1.24 | 1.17 | 2.73 | 1.14 | 1.19 | 1.12 |
| canada | 1.05 | 1.16 | 1.08 | 1.46 | 1.76 | 1.16 | 1.06 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 182 µs | 5.28 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| ours:new-tree | 10.9 µs | 148 µs | 2.45 ms | 36.1 ms | 1.2 |  |
| ours:new-document | 296 ns | 2.19 µs | 21.4 µs | 211 µs |  |  |
| simdjson | 2.13 µs (rejected) | 10.2 µs (rejected) | 91.9 µs (rejected) | 931 µs (rejected) |  | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| yyjson | 1.43 µs (rejected) | 3.82 µs (rejected) | 28.2 µs (rejected) | 286 µs (rejected) |  | number is infinity when parsed as double |
| python-exact | 5.78 µs | 13.5 µs (rejected) | 107 µs (rejected) | 1.36 ms (rejected) | 1.1 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 185 µs | 5.36 ms | 355 ms | timeout | 1.8 | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 343 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |
| ours:new-tree | 11.1 µs | 195 µs | 4.69 ms | 95.0 ms | 1.3 |  |
| simdjson | input rejected | input rejected | input rejected | input rejected |  | input: BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 352 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 186 µs | 5.31 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| ours:new-tree | 11.5 µs | 156 µs | 2.67 ms | 39.9 ms | 1.2 |  |
| ours:new-document | 294 ns | 2.18 µs | 21.7 µs | 212 µs |  |  |
| simdjson | 700 ns | 6.17 µs | 62.1 µs | 631 µs |  |  |
| yyjson | 287 ns | 2.64 µs | 27.1 µs | 285 µs |  |  |
| python-exact | 4.71 µs | 32.0 µs | 332 µs | 3.71 ms | 1.0 |  |
| lean-core | 197 µs | 5.40 ms | 360 ms | timeout | 1.8 | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 482 µs | 28.2 ms | timeout |  | 1.8 | stopped after 10 s |
| ours:new-tree | 12.0 µs | 212 µs | 5.15 ms | 103 ms | 1.3 |  |
| simdjson | 23.8 ns | 23.4 ns | 22.9 ns | 22.6 ns |  |  |
| yyjson | 21.9 ns | 21.6 ns | 21.6 ns | 21.3 ns |  |  |
| lean-core | 483 µs | 28.2 ms | timeout |  | 1.8 | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 328 ns | 2.54 µs | 248 ns (rejected) | 261 ns (rejected) | 314 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| ours:new-tree | 92.4 ns | 93.7 ns | 96.6 ns | 96.8 ns | 246 ns |  |  |
| ours:new-document | 67.1 ns | 68.2 ns | 68.6 ns | 67.7 ns | 73.4 ns |  |  |
| simdjson | 27.6 ns | 1.21 µs (rejected) | 1.22 µs (rejected) | 1.22 µs (rejected) | 1.23 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 29.8 ns | 1.15 µs (rejected) | 1.16 µs (rejected) | 1.16 µs (rejected) | 1.18 µs (rejected) |  | number is infinity when parsed as double |
| python-exact | 1.60 µs | 1.54 µs | 1.56 µs | 1.59 µs | 3.02 µs (rejected) |  | InvalidOperation: [<class 'decimal.InvalidOperation'>] |
| lean-core | 319 ns | 2.57 µs | 221 µs | 256 ns (rejected) | 310 ns (rejected) |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 68.8 µs | 3.72 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:new-tree | 76.0 ns | 73.4 ns | 74.6 ns | 75.4 ns | 228 ns |  |  |
| simdjson | 17.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| yyjson | 18.2 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 69.9 µs | 3.74 ms | 1.83 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 126 ns | 128 ns | 143 ns | 150 ns | 196 ns |  |  |
| ours:new-tree | 91.2 ns | 97.3 ns | 96.7 ns | 98.4 ns | 277 ns |  |  |
| ours:new-document | 67.3 ns | 65.5 ns | 68.2 ns | 70.4 ns | 73.3 ns |  |  |
| simdjson | 26.9 ns | 25.2 ns | 26.8 ns | 29.3 ns | 35.3 ns |  |  |
| yyjson | 29.3 ns | 26.1 ns | 27.1 ns | 27.7 ns | 32.0 ns |  |  |
| python-exact | 1.60 µs | 1.57 µs | 1.59 µs | 1.60 µs | 1.65 µs |  |  |
| lean-core | 115 ns | 112 ns | 124 ns | 136 ns | 189 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 285 ns | 281 ns | 281 ns | 281 ns | 503 ns |  |  |
| ours:new-tree | 84.0 ns | 81.9 ns | 82.4 ns | 84.6 ns | 310 ns |  |  |
| simdjson | 17.5 ns | 10.1 ns | 10.0 ns | 10.2 ns | 9.90 ns |  |  |
| yyjson | 17.8 ns | 10.9 ns | 11.0 ns | 10.9 ns | 10.9 ns |  |  |
| lean-core | 275 ns | 276 ns | 272 ns | 276 ns | 497 ns |  |  |

### `flat_array`, `read`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 39.7 µs | 414 µs | 4.18 ms | 45.0 ms | 1.0 |  |
| ours:new-tree | 28.4 µs | 283 µs | 3.22 ms | 34.9 ms | 1.0 |  |
| ours:new-document | 11.0 µs | 108 µs | 1.21 ms | 12.1 ms | 1.0 |  |
| simdjson | 3.70 µs | 36.6 µs | 366 µs | 3.72 ms | 1.0 |  |
| yyjson | 2.82 µs | 41.2 µs | 279 µs | 2.88 ms | 1.0 |  |
| python-exact | 24.2 µs | 218 µs | 2.12 ms | 23.3 ms | 1.0 |  |
| lean-core | 35.5 µs | 362 µs | 3.77 ms | 40.6 ms | 1.0 |  |

### `flat_array`, `write`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 43.1 µs | 428 µs | 4.33 ms | 78.4 ms | 1.3 |  |
| ours:new-tree | 16.3 µs | 161 µs | 1.70 ms | 16.9 ms | 1.0 |  |
| simdjson | 2.84 µs | 27.7 µs | 338 µs | 3.31 ms | 1.0 |  |
| yyjson | 1.70 µs | 16.0 µs | 168 µs | 1.70 ms | 1.0 |  |
| lean-core | 42.4 µs | 413 µs | 4.48 ms | 76.0 ms | 1.2 |  |

### `flat_array`, `write-indented`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 169 µs | 1.76 ms | crash |  | 1.0 | stack overflow |
| ours:new-tree | 28.6 µs | 281 µs | 2.82 ms | 28.6 ms | 1.0 |  |
| simdjson | 4.57 µs | 47.5 µs | 783 µs | 7.02 ms | 1.0 |  |
| yyjson | 2.33 µs | 23.4 µs | 232 µs | 2.37 ms | 1.0 |  |
| lean-core | 172 µs | 1.76 ms | crash |  | 1.0 | stack overflow |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 33.9 µs | 437 µs | crash |  |  | stack overflow |
| ours:new-tree | 28.6 µs | 308 µs | 3.27 ms | 35.0 ms | 1.0 |  |
| ours:new-document | 8.66 µs | 88.1 µs | 948 µs | 10.7 ms | 1.1 |  |
| simdjson | 3.50 µs | 13.8 µs (rejected) | 117 µs (rejected) | 1.16 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 2.41 µs | 37.0 µs | 299 µs | 3.68 ms | 1.1 |  |
| python-exact | 41.5 µs | 582 µs | 2.24 ms (rejected) | 2.33 ms (rejected) | 0.0 | RecursionError: Stack overflow (used 8152 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 34.6 µs | 456 µs | 508 µs (rejected) | 2.10 ms (rejected) | 0.6 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 41.9 µs | 498 µs | crash |  |  | stack overflow |
| ours:new-tree | 26.2 µs | 279 µs | 2.89 ms | 30.6 ms | 1.0 |  |
| simdjson | 2.58 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 1.77 µs | 17.6 µs | 175 µs | 1.92 ms | 1.0 |  |
| lean-core | 41.8 µs | 479 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 373 µs | 2.64 ms | crash |  | 0.9 | stack overflow |
| ours:new-tree | 1.72 ms | 172 ms | memory |  | 2.0 | INTERNAL PANIC: out of memory |
| simdjson | 1.56 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 226 µs | 66.6 ms | memory |  | 2.5 | the limit of 4 GB, most likely |
| lean-core | 382 µs | 2.75 ms | input rejected | input rejected | 0.9 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 67.2 µs | 754 µs | crash |  |  | stack overflow |
| ours:new-tree | 85.4 µs | 692 µs | 7.20 ms | 74.1 ms | 1.0 |  |
| ours:new-document | 26.4 µs | 236 µs | 2.42 ms | 25.0 ms | 1.0 |  |
| simdjson | 5.75 µs | 22.5 µs (rejected) | 192 µs (rejected) | 1.91 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 4.62 µs | 90.0 µs | 565 µs | 10.1 ms | 1.3 |  |
| python-exact | 61.3 µs | 897 µs | 3.14 ms (rejected) | 3.76 ms (rejected) | 0.1 | RecursionError: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string |
| lean-core | 70.1 µs | 759 µs | 1.08 ms (rejected) | 5.82 ms (rejected) | 0.7 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 61.4 µs | 698 µs | crash |  |  | stack overflow |
| ours:new-tree | 29.5 µs | 302 µs | 3.08 ms | 33.1 ms | 1.0 |  |
| simdjson | 6.61 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 3.26 µs | 32.2 µs | 321 µs | 5.42 ms | 1.2 |  |
| lean-core | 71.3 µs | 718 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 87.2 µs | 851 µs | 8.53 ms | 86.0 ms | 1.0 |  |
| ours:new-tree | 64.3 µs | 675 µs | 6.95 ms | 71.3 ms | 1.0 |  |
| ours:new-document | 23.2 µs | 228 µs | 2.34 ms | 22.7 ms | 1.0 |  |
| simdjson | 5.97 µs | 59.2 µs | 609 µs | 6.21 ms | 1.0 |  |
| yyjson | 3.87 µs | 82.2 µs | 417 µs | 8.19 ms | 1.3 |  |
| python-exact | 37.0 µs | 355 µs | 3.46 ms | 34.6 ms | 1.0 |  |
| lean-core | 5.46 µs (rejected) | 51.5 µs (rejected) | 516 µs (rejected) | 5.31 ms (rejected) | 1.0 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 781 µs | 8.32 ms | 95.7 ms | 1.2 |  |
| ours:new-tree | 573 µs | 6.29 ms | 67.1 ms | 1.1 |  |
| ours:new-document | 98.3 µs | 952 µs | 9.13 ms | 1.1 |  |
| simdjson | 19.0 µs | 184 µs | 2.33 ms | 1.2 |  |
| yyjson | 40.4 µs | 470 µs | 4.83 ms | 1.1 |  |
| python-exact | 205 µs | 2.25 ms | 27.8 ms | 1.2 |  |
| lean-core | 863 µs | 9.17 ms | 105 ms | 1.2 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 3.41 µs (rejected) | 30.2 µs (rejected) | 299 µs (rejected) | 3.09 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:new-tree | 20.0 µs (rejected) | 194 µs (rejected) | 1.97 ms (rejected) | 19.6 ms (rejected) | 1.0 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| ours:new-document | 19.9 µs (rejected) | 192 µs (rejected) | 1.95 ms (rejected) | 20.1 ms (rejected) | 1.0 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| simdjson | 1.25 µs (rejected) | 1.74 µs (rejected) | 6.39 µs (rejected) | 52.7 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 1.38 µs (rejected) | 3.35 µs (rejected) | 23.7 µs (rejected) | 238 µs (rejected) |  | unexpected end of data |
| python-exact | 4.17 µs (rejected) | 9.34 µs (rejected) | 62.1 µs (rejected) | 603 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 3.39 µs (rejected) | 30.1 µs (rejected) | 299 µs (rejected) | 3.08 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 26.5 µs (rejected) | 320 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:new-tree | 477 µs (rejected) | 42.9 ms (rejected) | timeout |  | 2.0 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| ours:new-document | 479 µs (rejected) | 42.9 ms (rejected) | timeout |  | 2.0 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| simdjson | 1.76 µs (rejected) | 6.99 µs (rejected) | 58.5 µs (rejected) | 575 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 2.30 µs (rejected) | 11.0 µs (rejected) | 136 µs (rejected) | 1.42 ms (rejected) | 1.0 | unexpected end of data |
| python-exact | 26.8 µs (rejected) | 266 µs (rejected) | 2.14 ms (rejected) | 2.06 ms (rejected) | -0.0 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| lean-core | 27.3 µs (rejected) | 337 µs (rejected) | 418 µs (rejected) | 1.22 ms (rejected) | 0.5 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 39.5 µs (rejected) | 410 µs (rejected) | 4.18 ms (rejected) | 44.7 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:new-tree | 44.5 µs (rejected) | 453 µs (rejected) | 4.57 ms (rejected) | 45.8 ms (rejected) | 1.0 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| ours:new-document | 45.9 µs (rejected) | 437 µs (rejected) | 4.58 ms (rejected) | 46.5 ms (rejected) | 1.0 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| simdjson | 2.35 µs (rejected) | 12.7 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 1.0 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 4.01 µs (rejected) | 43.3 µs (rejected) | 277 µs (rejected) | 2.90 ms (rejected) | 1.0 | unexpected end of data |
| python-exact | 26.7 µs (rejected) | 223 µs (rejected) | 2.22 ms (rejected) | 24.2 ms (rejected) | 1.0 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| lean-core | 34.8 µs (rejected) | 369 µs (rejected) | 3.76 ms (rejected) | 40.6 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
