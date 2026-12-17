# Benchmark results: reference-2026-12-17 (rough run, for orientation only)

Started 2026-12-17T00:44:12+01:00, finished 2026-12-17T01:22:41+01:00. Suite at commit `72f132dc16aa77fd`.

**Remark.** The new library was built from commit 64c42d4ef4, a state of the branch of pull request 28. For commit 2bf5f23 of the branch master, the compiler gives the same C code for every part of the library that runs here, and for the driver: only `Deriving.c` differs, which runs while a program is compiled. So this can be repeated with `steps.toml` as it is.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 515 MB.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 999 texts equal; 294 texts and trees equal after rounding to the nearest; 19 with numbers rounded otherwise; 175 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.4% typically; more than 5 % for 22 of 810 results.
* Processes measured: 3825; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.1 processors busy (median; at most 1.0).
* Frequency while measuring: 4484 to 4800 MHz, median 4795. Temperature: 45 to 80 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `64c42d4ef4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `64c42d4ef4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| serde | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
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

### `validate`: check that the text is JSON, building nothing

| MB/s | serde |
| --- | --: |
| strings_plain | 13689 |
| strings_escapes | 769 |
| strings_unicode_escapes | 2482 |
| strings_non_ascii | 10365 |
| whitespace | 1629 |
| small_containers | 362 |
| array_flat | 714 |
| object_flat | 2112 |
| records | 1249 |
| nested_100 | 794 |
| integers | 654 |
| decimals_17 | 1495 |
| exponents | 870 |
| integers_20_to_40 | 1729 |
| decimals_1000 | 4508 |
| documents_100k | 1075 |
| size_1KB | 1598 |
| size_100KB | 1322 |
| size_10MB | 1233 |
| twitter | 3010 |
| citm_catalog | 2343 |
| canada | 1916 |

### `read`: read into a generic tree, and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 316 | 707 | 2314 | 11765 | 4061 | 3407 | 1016 | 312 |
| strings_escapes | 132 | 134 | 435 | 930 | 318 | 267 | 190 | 130 |
| strings_unicode_escapes | 103 | 208 | 1232 | 1291 | 1010 | 446 | 637 | 104 |
| strings_non_ascii | 263 | 420 | 961 | 6439 | 2391 | 1305 | 775 | 259 |
| whitespace | 341 | 787 | 1197 t | 4464 | 1463 | 1278 | 1117 | 348 |
| small_containers | 53.9 | 53.4 | 169 t | 359 | 407 | 66.6 | 37.9 | 52.7 |
| array_flat | 117 | 198 | 335 | 728 | 938 | 388 | 463 | 116 |
| object_flat | 42.3 | 50.6 | 688 | 3350 | 2577 | 66.5 ~ | 131 | 33.2 |
| records | 94.2 | 157 | 449 t | 1639 r | 1279 r | 131 r | 118 | 90.4 |
| nested_100 | 63.9 ~ | 64.0 | 195 t | 816 ~ | 970 | 29.4 | 26.1 | 62.5 |
| integers | 97.8 | 132 | 341 t | 633 | 779 | 361 | 126 | 98.8 |
| decimals_17 | 43.5 | 306 | 720 t | 1594 r | 1408 r ~ | 729 R | 89.7 | 42.2 |
| exponents | 37.2 | 184 | 461 t | 621 r | 659 r | 465 R | 50.5 | 36.5 |
| integers_20_to_40 | 17.7 | 71.5 | 967 t | rejected | 1045 r | 1017 R | 301 | 17.7 |
| decimals_1000 | 5.50 | 86.2 | 4201 t | 1530 r | 3754 r | 3183 R | 304 | 5.43 |
| documents_100k | 93.6 | 109 | 356 t | 1498 r | 1166 r | 263 r | 46.9 | 89.0 |
| size_1KB | 97.4 | 147 | 444 t | 2157 r | 2334 r | 284 r | 136 | 93.0 |
| size_100KB | 99.9 | 159 | 444 t | 1917 r | 2060 r | 195 r | 144 | 94.3 |
| size_10MB | 89.1 | 146 | 439 t | 1606 r | 1261 r | 133 r | 101 | 85.3 |
| twitter | 165 | 275 | 880 t | 5205 | 1767 | 332 | 215 | 152 |
| citm_catalog | 265 | 560 | 1192 t | 5404 | 1812 | 658 | 297 | 251 |
| canada | 44.8 | 277 | 709 t | 1581 r | 1465 r | 330 R | 84.7 | 43.2 |

| `read` | new-tree : baseline | new-document : baseline | new-document : core | exact : new-document | rounding : new-document | text : new-document |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.24 | 7.32 | 7.41 | 5.08 simdjson |  |  |
| strings_escapes | 1.01 | 3.30 | 3.33 | 2.14 simdjson |  |  |
| strings_unicode_escapes | 2.01 | 11.9 | 11.9 | 1.05 simdjson |  |  |
| strings_non_ascii | 1.60 | 3.66 | 3.71 | 6.70 simdjson |  |  |
| whitespace | 2.31 | 3.51 | 3.44 | 3.73 simdjson |  |  |
| small_containers | 0.991 | 3.13 | 3.20 | 2.42 yyjson |  |  |
| array_flat | 1.69 | 2.86 | 2.89 | 2.80 yyjson |  |  |
| object_flat | 1.20 | 16.3 | 20.8 | 4.87 simdjson |  |  |
| records | 1.67 | 4.76 | 4.96 | 0.262 python-exact | 3.65 simdjson |  |
| nested_100 | 1.00 | 3.06 | 3.13 | 4.96 yyjson |  |  |
| integers | 1.35 | 3.48 | 3.45 | 2.29 yyjson |  |  |
| decimals_17 | 7.05 | 16.6 | 17.1 | 0.124 python-exact | 2.21 simdjson |  |
| exponents | 4.94 | 12.4 | 12.6 | 0.109 python-exact | 1.43 yyjson |  |
| integers_20_to_40 | 4.04 | 54.6 | 54.8 | 0.312 python-exact | 1.08 yyjson |  |
| decimals_1000 | 15.7 | 764 | 773 | 0.0724 python-exact | 0.894 yyjson |  |
| documents_100k | 1.17 | 3.81 | 4.00 | 0.250 lean-core | 4.20 simdjson |  |
| size_1KB | 1.51 | 4.56 | 4.77 | 0.307 python-exact | 5.26 yyjson |  |
| size_100KB | 1.60 | 4.45 | 4.71 | 0.325 python-exact | 4.64 yyjson |  |
| size_10MB | 1.64 | 4.93 | 5.15 | 0.231 python-exact | 3.66 simdjson |  |
| twitter | 1.67 | 5.34 | 5.78 | 5.92 simdjson |  |  |
| citm_catalog | 2.12 | 4.50 | 4.75 | 4.53 simdjson |  |  |
| canada | 6.18 | 15.8 | 16.4 | 0.120 python-exact | 2.23 simdjson |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 316 | 718 | 706 | 11570 | 4057 | 3390 | 1567 | 313 |
| strings_escapes | 131 | 133 | 133 | 920 | 317 | 266 | 186 | 129 |
| strings_unicode_escapes | 103 | 207 | 206 | 1290 | 1008 | 446 | 613 | 103 |
| strings_non_ascii | 260 | 420 | 426 | 6144 | 2362 | 1300 | 687 | 258 |
| whitespace | 322 | 704 | 821 | 2395 | 1196 | 1096 | 367 | 329 |
| small_containers | 46.1 | 47.3 | 68.2 | 189 | 216 | 55.7 | 18.2 | 45.7 |
| array_flat | 107 | 173 | 189 | 343 | 557 | 307 | 59.4 | 101 |
| object_flat | 42.3 | 50.0 | 157 | 2400 | 2002 | 63.9 ~ | 96.3 | 33.3 |
| records | 90.4 | 149 | 132 | 1025 r | 906 r | 123 r | 63.5 | 84.9 |
| nested_100 | 53.7 | 54.6 | 75.2 | 312 | 357 | 25.4 | 16.4 | 52.4 |
| integers | 85.3 | 123 | 138 | 497 | 457 | 331 | 44.7 | 86.0 |
| decimals_17 | 40.1 | 308 | 317 | 1354 r | 1279 r | 685 R | 58.0 | 39.1 |
| exponents | 32.4 | 162 | 184 | 555 r | 604 r | 437 R | 31.8 | 31.7 |
| integers_20_to_40 | 16.6 | 61.4 | 68.3 | rejected | 991 r | 973 R | 164 | 16.6 |
| decimals_1000 | 5.50 | 85.5 | 86.0 | 1523 r | 3727 r | 3165 R ~ | 294 | 5.42 |
| documents_100k | 81.8 | 95.7 | 109 | 1106 r | 888 r | 244 r | 31.6 | 78.9 |
| size_1KB | 89.2 | 136 | 126 | 1468 r | 1504 r | 265 r | 63.3 | 86.6 |
| size_100KB | 93.1 | 149 | 129 | 1156 r ~ | 1199 r | 183 r | 70.5 | 89.4 |
| size_10MB | 82.8 | 138 | 131 | 1005 r | 907 r | 123 r | 58.2 | 79.8 |
| twitter | 157 | 269 | 265 | 3930 | 1595 | 320 | 150 | 146 |
| citm_catalog | 252 | 536 | 516 | 4012 | 1628 | 619 | 186 | 242 |
| canada | 41.7 | 261 | 298 | 1235 r | 1268 r | 317 R | 50.9 | 40.2 |

| `read-use` | new-tree : baseline | new-document : baseline | new-document : core | exact : new-document | rounding : new-document | text : new-document |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.27 | 2.23 | 2.25 | 16.4 simdjson |  |  |
| strings_escapes | 1.01 | 1.01 | 1.03 | 6.92 simdjson |  |  |
| strings_unicode_escapes | 2.01 | 1.99 | 2.00 | 6.27 simdjson |  |  |
| strings_non_ascii | 1.62 | 1.64 | 1.65 | 14.4 simdjson |  |  |
| whitespace | 2.18 | 2.55 | 2.50 | 2.92 simdjson |  |  |
| small_containers | 1.03 | 1.48 | 1.49 | 3.17 yyjson |  |  |
| array_flat | 1.63 | 1.77 | 1.86 | 2.95 yyjson |  |  |
| object_flat | 1.18 | 3.73 | 4.74 | 15.2 simdjson |  |  |
| records | 1.65 | 1.46 | 1.55 | 0.643 lean-core | 7.77 simdjson |  |
| nested_100 | 1.02 | 1.40 | 1.43 | 4.76 yyjson |  |  |
| integers | 1.45 | 1.62 | 1.61 | 3.59 simdjson |  |  |
| decimals_17 | 7.68 | 7.91 | 8.11 | 0.183 python-exact | 4.27 simdjson |  |
| exponents | 5.00 | 5.67 | 5.80 | 0.173 python-exact | 3.28 yyjson |  |
| integers_20_to_40 | 3.70 | 4.11 | 4.12 | 2.40 python-exact | 14.5 yyjson |  |
| decimals_1000 | 15.6 | 15.7 | 15.9 | 3.42 python-exact | 43.3 yyjson |  |
| documents_100k | 1.17 | 1.33 | 1.38 | 0.727 lean-core | 10.2 simdjson |  |
| size_1KB | 1.52 | 1.41 | 1.46 | 0.686 lean-core | 11.9 yyjson |  |
| size_100KB | 1.61 | 1.39 | 1.45 | 0.691 lean-core | 9.27 yyjson |  |
| size_10MB | 1.67 | 1.58 | 1.64 | 0.611 lean-core | 7.70 simdjson |  |
| twitter | 1.71 | 1.69 | 1.82 | 14.8 simdjson |  |  |
| citm_catalog | 2.12 | 2.04 | 2.13 | 7.78 simdjson |  |  |
| canada | 6.27 | 7.15 | 7.43 | 0.171 python-exact | 4.25 yyjson |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:baseline | ours:new-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| records | 81.3 | 137 | 755 | 458 | 373 | 77.3 |
| documents_100k | 76.8 | 120 | 1066 | 728 | 450 | 73.3 |
| size_1KB | 79.9 | 138 | 1291 | 1104 | 540 | 75.8 |
| size_100KB | 82.6 | 137 | 814 | 493 | 343 ~ | 79.6 |
| size_10MB | 76.4 | 132 | 743 | 445 | 317 | 73.3 |
| canada | 15.3 | 59.0 | 1372 | 1376 | 940 | 15.1 |

| `read-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 1.69 | 1.77 | 5.51 simdjson |
| documents_100k | 1.57 | 1.64 | 8.85 simdjson |
| size_1KB | 1.72 | 1.82 | 9.38 simdjson |
| size_100KB | 1.66 | 1.72 | 5.94 simdjson |
| size_10MB | 1.72 | 1.80 | 5.65 simdjson |
| canada | 3.85 | 3.91 | 23.3 yyjson |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 42.9 | 50.4 | 492 | 4637 | 2174 | 60.1 ~ | 131 | 33.7 |
| records | 95.2 | 158 | 442 | 4103 | 1246 | 189 | 118 | 90.9 |
| documents_100k | 89.7 | 105 | 223 | 2361 | 1028 | 214 | 40.9 | 86.3 |
| size_1KB | 95.8 | 145 | 399 | 5316 | 2210 | 269 | 127 | 91.6 |
| size_100KB | 99.5 | 160 | 440 | 7244 | 2024 | 193 | 146 | 94.8 |
| size_10MB | 89.0 | 147 | 439 | 5974 | 1263 | 164 | 102 | 85.1 |
| twitter | 164 | 276 | 883 | 8337 | 1774 | 330 | 212 | 152 |
| citm_catalog | 263 | 560 | 1183 | 9020 | 1807 | 671 | 296 | 251 |

| `lookup` | new-tree : baseline | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: | --: |
| object_flat | 1.18 | 11.5 | 14.6 | 9.42 simdjson |
| records | 1.66 | 4.64 | 4.86 | 9.28 simdjson |
| documents_100k | 1.17 | 2.49 | 2.58 | 10.6 simdjson |
| size_1KB | 1.51 | 4.16 | 4.35 | 13.3 simdjson |
| size_100KB | 1.61 | 4.42 | 4.64 | 16.5 simdjson |
| size_10MB | 1.65 | 4.93 | 5.16 | 13.6 simdjson |
| twitter | 1.68 | 5.37 | 5.79 | 9.44 simdjson |
| citm_catalog | 2.13 | 4.50 | 4.71 | 7.62 simdjson |

### `write`: write a tree compactly

| MB/s | ours:baseline | ours:new-tree | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 964 | 943 | 1786 ~ | 29294 | 4440 | 971 |
| strings_escapes | 190 | 254 | 459 | 544 | 504 | 187 |
| strings_unicode_escapes | 2115 | 2245 | 5230 | 1309 | 9541 | 2113 |
| strings_non_ascii | 884 | 903 | 1704 ~ | 25999 | 4127 | 885 |
| whitespace | 929 | 2254 | 4232 | 8843 | 5873 | 891 |
| small_containers | 53.8 | 104 | 308 | 596 | 255 | 54.3 |
| array_flat | 122 | 306 | 514 | 1744 | 787 | 107 |
| object_flat | 160 ~ | 569 | 1248 ~ | 4768 | 1046 | 161 |
| records | 132 | 266 | 784 r | 1575 r | 881 r | 134 |
| nested_100 | 73.6 | 131 | 720 | 1521 | 177 | 74.9 |
| integers | 56.4 | 144 | 750 | 2721 | 680 | 56.7 |
| decimals_17 | 72.1 | 105 | 729 r | 1140 r | 1508 R | 74.0 |
| exponents | 0.599 | 75.3 | 481 r | 527 r | 583 R | 0.596 |
| integers_20_to_40 | 7.74 | 92.3 | rejected | 1669 r | 2555 R | 7.63 |
| decimals_1000 | 2.09 | 82.4 | 64199 r | 81208 r | 67026 R | 2.05 |
| documents_100k | 116 | 247 | 640 r | 1314 r | 783 r | 117 |
| size_1KB | 129 | 271 | 1428 r ~ | 2695 r | 1103 r | 132 |
| size_100KB | 134 | 270 | 1260 r | 2077 r | 988 r | 135 |
| size_10MB | 127 | 265 | 742 r | 1555 r | 792 r | 130 |
| twitter | 461 | 749 | 1947 | 7775 | 2840 | 461 |
| citm_catalog | 612 | 1120 | 4014 | 12335 | 5039 | 649 |
| canada | 74.5 | 115 | 831 r | 1329 r | 1103 R | 76.2 |

| `write` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.979 | 0.972 | 31.1 yyjson |  |  |
| strings_escapes | 1.33 | 1.36 | 2.14 yyjson |  |  |
| strings_unicode_escapes | 1.06 | 1.06 | 4.25 serde |  |  |
| strings_non_ascii | 1.02 | 1.02 | 28.8 yyjson |  |  |
| whitespace | 2.43 | 2.53 | 3.92 yyjson |  |  |
| small_containers | 1.93 | 1.91 | 5.74 yyjson |  |  |
| array_flat | 2.50 | 2.86 | 5.71 yyjson |  |  |
| object_flat | 3.55 | 3.53 | 8.39 yyjson |  |  |
| records | 2.01 | 1.99 | 0.503 lean-core | 5.93 yyjson |  |
| nested_100 | 1.78 | 1.75 | 11.6 yyjson |  |  |
| integers | 2.55 | 2.53 | 18.9 yyjson |  |  |
| decimals_17 | 1.46 | 1.42 | 0.703 lean-core | 14.3 serde |  |
| exponents | 126 | 126 | 0.00791 lean-core | 7.74 serde |  |
| integers_20_to_40 | 11.9 | 12.1 | 0.0827 lean-core | 27.7 serde |  |
| decimals_1000 | 39.5 | 40.3 | 0.0248 lean-core | 986 yyjson |  |
| documents_100k | 2.13 | 2.11 | 0.474 lean-core | 5.32 yyjson |  |
| size_1KB | 2.09 | 2.06 | 0.486 lean-core | 9.94 yyjson |  |
| size_100KB | 2.01 | 1.99 | 0.501 lean-core | 7.69 yyjson |  |
| size_10MB | 2.08 | 2.04 | 0.491 lean-core | 5.87 yyjson |  |
| twitter | 1.63 | 1.62 | 10.4 yyjson |  |  |
| citm_catalog | 1.83 | 1.73 | 11.0 yyjson |  |  |
| canada | 1.55 | 1.51 | 0.661 lean-core | 11.5 yyjson |  |

### `write-indented`: write a tree with indentation

| MB/s | ours:baseline | ours:new-tree | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 478 | 835 | 1892 ~ | 29495 | 4431 | 488 |
| strings_escapes | 143 | 255 | 459 | 553 | 521 | 142 |
| strings_unicode_escapes | 670 | 1963 | 5106 | 1284 | 9407 | 652 |
| strings_non_ascii | 400 | 795 | 1870 ~ | 25125 | 4080 | 388 |
| whitespace | 230 | 1440 | 3175 | 8127 | 4598 | 227 |
| small_containers | 7.39 | 64.8 | 191 | 489 | 186 | 7.28 |
| array_flat | 28.1 | 190 | 395 ~ | 1424 | 614 | 27.2 |
| object_flat | 26.7 | 418 | 900 ~ | 3846 | 941 | 26.0 |
| records | 17.9 | 196 | 662 r ~ | 1369 r | 630 r | 17.3 |
| nested_100 | 2.92 | 15.4 | 20.8 | 53.4 | 17.1 | 2.86 |
| integers | 23.4 | 102 | 524 | 2063 | 521 | 23.1 |
| decimals_17 | 46.8 | 99.3 | 585 r | 1086 r | 1270 R | 46.2 |
| exponents | 0.584 | 67.3 | 414 r | 506 r | 504 R | 0.588 |
| integers_20_to_40 | 7.42 | 88.2 | rejected | 1597 r | 2135 R | 7.37 |
| decimals_1000 | 2.08 | 82.3 | 54742 r | 76630 r | 59468 R | 2.05 |
| documents_100k | 18.3 | 182 | 558 r | 1185 r | 617 r | 17.8 |
| size_1KB | 17.2 | 199 | 983 r | 2113 r | 753 r | 16.8 |
| size_100KB | 18.1 | 199 | 587 r | 1527 r | 661 r | 17.5 |
| size_10MB | 17.6 | 196 | 641 r | 1123 r | 591 r | 17.1 |
| twitter | 53.5 | 525 | 1049 | 5310 | 1708 | 52.0 |
| citm_catalog | 73.1 | 610 | 1449 | 7363 | 1885 | 70.9 |
| canada | 30.9 | 86.7 | 460 r ~ | 1052 r | 501 R | 30.6 |

| `write-indented` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 1.75 | 1.71 | 35.3 yyjson |  |  |
| strings_escapes | 1.78 | 1.79 | 2.17 yyjson |  |  |
| strings_unicode_escapes | 2.93 | 3.01 | 4.79 serde |  |  |
| strings_non_ascii | 1.99 | 2.05 | 31.6 yyjson |  |  |
| whitespace | 6.27 | 6.35 | 5.64 yyjson |  |  |
| small_containers | 8.77 | 8.90 | 7.54 yyjson |  |  |
| array_flat | 6.75 | 6.99 | 7.50 yyjson |  |  |
| object_flat | 15.7 | 16.1 | 9.19 yyjson |  |  |
| records | 11.0 | 11.3 | 0.0883 lean-core | 6.99 yyjson |  |
| nested_100 | 5.29 | 5.40 | 3.46 yyjson |  |  |
| integers | 4.38 | 4.44 | 20.1 yyjson |  |  |
| decimals_17 | 2.12 | 2.15 | 0.465 lean-core | 12.8 serde |  |
| exponents | 115 | 114 | 0.00874 lean-core | 7.51 yyjson |  |
| integers_20_to_40 | 11.9 | 12.0 | 0.0835 lean-core | 24.2 serde |  |
| decimals_1000 | 39.6 | 40.2 | 0.0249 lean-core | 931 yyjson |  |
| documents_100k | 9.95 | 10.2 | 0.0977 lean-core | 6.50 yyjson |  |
| size_1KB | 11.6 | 11.9 | 0.0842 lean-core | 10.6 yyjson |  |
| size_100KB | 11.0 | 11.3 | 0.0881 lean-core | 7.68 yyjson |  |
| size_10MB | 11.1 | 11.5 | 0.0873 lean-core | 5.74 yyjson |  |
| twitter | 9.82 | 10.1 | 10.1 yyjson |  |  |
| citm_catalog | 8.34 | 8.60 | 12.1 yyjson |  |  |
| canada | 2.80 | 2.84 | 0.353 lean-core | 12.1 yyjson |  |

### `write-typed`: write a value of a given type

| MB/s | ours:baseline | ours:new-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| records | 68.6 | 43.5 | 1060 | 628 ~ | 1158 | 69.4 |
| documents_100k | 63.4 | 42.7 | 1356 | 808 | 1095 | 64.1 |
| size_1KB | 65.7 | 43.2 | 2709 | 1403 | 1486 | 66.9 |
| size_100KB | 69.5 | 42.9 | 1619 | 700 | 1249 | 70.6 |
| size_10MB | 64.5 | 43.1 | 908 | 603 | 1136 | 65.4 |
| canada | 42.6 | 7.25 | 1304 | 1044 | 1430 | 43.0 |

| `write-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 0.634 | 0.626 | 26.6 serde |
| documents_100k | 0.674 | 0.666 | 31.8 simdjson |
| size_1KB | 0.658 | 0.646 | 62.7 simdjson |
| size_100KB | 0.617 | 0.607 | 37.8 simdjson |
| size_10MB | 0.668 | 0.659 | 26.4 serde |
| canada | 0.170 | 0.169 | 197 serde |

### `update`: read, replace one string at a known place, write

| MB/s | ours:baseline | ours:new-tree | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: |
| object_flat | 34.9 | 46.2 | 542 ~ | 59.2 | 27.9 |
| records | 55.8 | 98.2 | 330 r | 154 r | 54.8 |
| documents_100k | 47.7 | 69.8 | 443 r | 171 r | 46.2 |
| size_1KB | 54.0 | 91.9 | 788 r | 170 r | 52.8 |
| size_100KB | 56.8 | 98.6 | 337 r | 162 r | 55.1 |
| size_10MB | 54.1 | 94.1 | 319 r | 134 r | 53.0 |
| twitter | 120 | 210 | 747 | 313 | 113 |
| citm_catalog | 182 | 354 | 1049 | 608 | 179 |

| `update` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| object_flat | 1.32 | 1.65 | 11.7 yyjson |  |  |
| records | 1.76 | 1.79 | 0.559 lean-core | 3.36 yyjson |  |
| documents_100k | 1.46 | 1.51 | 0.661 lean-core | 6.34 yyjson |  |
| size_1KB | 1.70 | 1.74 | 0.574 lean-core | 8.57 yyjson |  |
| size_100KB | 1.74 | 1.79 | 0.559 lean-core | 3.42 yyjson |  |
| size_10MB | 1.74 | 1.77 | 0.564 lean-core | 3.39 yyjson |  |
| twitter | 1.75 | 1.87 | 3.55 yyjson |  |  |
| citm_catalog | 1.95 | 1.98 | 2.96 yyjson |  |  |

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

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.27 | 0.98 |  | 0.98 | 0.98 | 0.98 |  | 1.27 |
| strings_unicode_escapes | 0.40 | 0.40 |  | 0.40 | 0.40 | 0.40 |  | 0.40 |
| strings_non_ascii | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| whitespace | 0.09 | 0.09 |  | 0.09 | 0.09 | 0.09 |  | 0.09 |
| small_containers | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| array_flat | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| object_flat | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| records | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| nested_100 | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| integers | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| decimals_17 | 1.00 | 1.00 |  | 0.96 | 0.96 | 0.96 |  | 1.00 |
| exponents | 8.49 | 1.06 |  | 1.04 | 1.01 | 1.37 |  | 8.49 |
| integers_20_to_40 | 1.00 | 1.00 |  |  | 0.69 | 0.72 |  | 1.00 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 | 0.02 |  | 1.00 |
| documents_100k | 0.99 | 0.99 |  | 0.99 | 0.99 | 0.99 |  | 0.99 |
| size_1KB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_100KB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_10MB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| twitter | 0.74 | 0.74 |  | 0.74 | 0.74 | 0.74 |  | 0.74 |
| citm_catalog | 0.29 | 0.29 |  | 0.29 | 0.29 | 0.29 |  | 0.29 |
| canada | 1.00 | 1.00 |  | 0.93 | 0.93 | 0.92 |  | 1.00 |

### Length of the output of `write-indented`, for each byte of input

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.28 | 0.98 |  | 0.99 | 0.99 | 0.98 |  | 1.28 |
| strings_unicode_escapes | 0.41 | 0.41 |  | 0.41 | 0.41 | 0.41 |  | 0.41 |
| strings_non_ascii | 1.00 | 1.01 |  | 1.01 | 1.01 | 1.01 |  | 1.00 |
| whitespace | 0.14 | 0.16 |  | 0.20 | 0.20 | 0.16 |  | 0.14 |
| small_containers | 1.44 | 2.72 |  | 3.93 | 3.93 | 2.72 |  | 1.44 |
| array_flat | 1.38 | 1.56 |  | 1.94 | 1.94 | 1.56 |  | 1.38 |
| object_flat | 1.15 | 1.20 |  | 1.30 | 1.30 | 1.20 |  | 1.15 |
| records | 1.23 | 1.55 |  | 1.93 | 1.93 | 1.55 |  | 1.23 |
| nested_100 | 7.47 | 51.38 |  | 101.13 | 101.13 | 51.38 |  | 7.47 |
| integers | 1.37 | 1.56 |  | 1.93 | 1.93 | 1.56 |  | 1.37 |
| decimals_17 | 1.10 | 1.15 |  | 1.22 | 1.22 | 1.12 |  | 1.10 |
| exponents | 8.69 | 1.35 |  | 1.54 | 1.50 | 1.66 |  | 8.69 |
| integers_20_to_40 | 1.06 | 1.10 |  |  | 0.85 | 0.81 |  | 1.06 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 | 0.02 |  | 1.00 |
| documents_100k | 1.15 | 1.33 |  | 1.52 | 1.52 | 1.33 |  | 1.15 |
| size_1KB | 1.24 | 1.57 |  | 1.97 | 1.97 | 1.57 |  | 1.24 |
| size_100KB | 1.23 | 1.55 |  | 1.95 | 1.95 | 1.55 |  | 1.23 |
| size_10MB | 1.23 | 1.55 |  | 1.94 | 1.94 | 1.55 |  | 1.23 |
| twitter | 0.87 | 1.00 |  | 1.22 | 1.22 | 1.00 |  | 0.87 |
| citm_catalog | 0.37 | 0.67 |  | 1.00 | 1.00 | 0.67 |  | 0.37 |
| canada | 1.20 | 2.39 |  | 3.60 | 3.60 | 2.30 |  | 1.20 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 2.13 | 2.13 | 1.18 | 1.01 | 0.981 | 1.93 | 4.19 |
| strings_escapes | 3.15 | 3.18 | 2.13 | 1.02 | 1.09 | 0.817 | 1.90 | 3.15 |
| strings_unicode_escapes | 3.14 | 3.21 | 2.13 | 0.561 | 1.09 | 0.459 | 1.68 | 3.14 |
| strings_non_ascii | 3.15 | 3.18 | 2.13 | 1.73 | 1.06 | 1.08 | 3.35 | 3.15 |
| whitespace | 5.24 | 4.23 | 2.13 | 1.53 | 1.35 | 0.731 | 1.19 | 4.19 |
| small_containers | 22.0 | 25.2 | 7.37 | 10.5 | 8.26 | 48.1 | 22.5 | 22.0 |
| array_flat | 6.29 | 10.6 | 4.23 | 4.48 | 3.96 | 6.57 | 2.50 | 6.29 |
| object_flat | 10.5 | 12.7 | 2.14 | 3.72 | 3.64 | 7.66 | 8.69 | 10.5 |
| records | 11.5 | 10.5 | 3.18 | 4.69 | 3.62 | 10.4 | 7.75 | 11.5 |
| nested_100 | 25.2 | 23.1 | 6.32 | 10.4 | 7.09 | 102 | 37.0 | 25.2 |
| integers | 10.5 | 16.8 | 4.23 | 5.47 | 4.96 | 6.64 | 8.39 | 10.5 |
| decimals_17 | 7.94 | 6.36 | 3.18 | 2.28 | 1.86 | 1.63 | 8.07 | 7.94 |
| exponents | 12.3 | 9.47 | 2.13 | 3.39 | 3.62 | 3.83 | 14.5 | 12.3 |
| integers_20_to_40 | 5.26 | 5.26 | 2.13 |  | 1.58 | 1.09 | 2.80 | 5.26 |
| decimals_1000 | 2.60 | 2.57 | 2.13 | 0.156 | 1.01 | 0.0962 | 1.49 | 2.57 |
| size_10MB | 10.5 | 7.14 | 2.31 | 3.99 | 3.38 | 10.4 | 7.85 | 10.5 |
| twitter | 3.35 | 3.42 | 3.42 | 2.01 | 1.83 | 4.18 | 4.90 | 3.35 |
| citm_catalog | 3.65 | 2.47 | 2.47 | 2.21 | 1.65 | 4.96 | 3.92 | 3.65 |
| canada | 10.9 | 7.51 | 0.963 | 2.09 | 2.42 | 4.52 | 9.90 | 10.9 |

### The first call of `read` in a process, in times of a later one

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | yyjson | serde | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.10 | 1.11 | 1.27 | 3.31 | 2.03 | 1.25 | 1.16 | 1.09 |
| strings_escapes | 1.04 | 1.04 | 1.04 | 1.23 | 1.08 | 1.03 | 1.12 | 1.04 |
| strings_unicode_escapes | 1.02 | 1.06 | 1.13 | 1.15 | 1.26 | 1.05 | 1.32 | 1.02 |
| strings_non_ascii | 1.07 | 1.11 | 1.14 | 2.36 | 1.62 | 1.36 | 1.45 | 1.09 |
| whitespace | 1.15 | 1.27 | 1.14 | 1.76 | 1.17 | 1.24 | 1.45 | 1.12 |
| small_containers | 1.06 | 1.10 | 1.11 | 1.40 | 1.53 | 1.53 | 1.03 | 1.06 |
| array_flat | 1.07 | 1.21 | 1.11 | 1.38 | 1.67 | 1.46 | 1.32 | 1.08 |
| object_flat | 1.05 | 1.07 | 1.09 | 2.61 | 2.32 | 1.02 | 1.08 | 1.05 |
| records | 1.10 | 1.16 | 1.11 | 2.10 | 1.70 | 0.955 | 1.14 | 1.08 |
| nested_100 | 1.08 | 1.10 | 1.11 | 1.87 | 2.08 | 1.32 | 1.03 | 1.09 |
| integers | 1.08 | 1.22 | 1.11 | 1.38 | 1.69 | 1.43 | 1.17 | 1.10 |
| decimals_17 | 1.03 | 1.12 | 1.20 | 1.52 | 1.55 | 1.33 | 1.09 | 1.02 |
| exponents | 1.07 | 1.16 | 1.08 | 1.25 | 1.36 | 1.38 | 1.07 | 1.07 |
| integers_20_to_40 | 1.01 | 1.02 | 1.11 | 1.93 | 1.42 | 1.30 | 1.18 | 1.02 |
| decimals_1000 | 1.02 | 1.02 | 1.48 | 1.03 | 2.03 | 1.01 | 1.16 | 1.02 |
| documents_100k | 1.00 | 1.01 | 1.00 | 1.01 | 1.01 | 1.00 | 1.00 | 1.01 |
| size_1KB | 1.98 | 3.03 | 4.16 | 34.8 | 22.9 | 4.39 | 3.12 | 2.08 |
| size_100KB | 1.05 | 1.75 | 1.92 | 2.84 | 3.55 | 1.36 | 1.31 | 1.06 |
| size_10MB | 1.05 | 1.08 | 1.11 | 1.63 | 1.43 | 0.992 | 1.03 | 1.05 |
| twitter | 1.09 | 1.04 | 1.34 | 3.08 | 1.41 | 1.17 | 1.08 | 1.09 |
| citm_catalog | 1.10 | 1.09 | 1.14 | 2.62 | 1.16 | 1.80 | 1.18 | 1.11 |
| canada | 1.05 | 1.22 | 1.07 | 1.48 | 1.65 | 1.10 | 1.17 | 1.04 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic. From 1.2 on it is in bold. `!`: the process was disturbed, also when repeated.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 188 µs | 5.30 ms | 355 ms | timeout | **≥ 1.45** | stopped after 10 s |
| ours:new-tree | 11.2 µs | 150 µs | 2.45 ms | 36.2 ms | 1.17 |  |
| ours:new-document | 317 ns | 2.20 µs | 21.3 µs | 215 µs |  |  |
| yyjson | 1.45 µs (rejected) | 3.83 µs (rejected) | 28.5 µs (rejected) | 291 µs (rejected) |  | number is infinity when parsed as double |
| lean-core | 187 µs | 5.25 ms | 356 ms | timeout | **≥ 1.45** | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 348 µs | 19.6 ms | 1.82 s | timeout | ≥ 0.74 | stopped after 10 s |
| ours:new-tree | 11.2 µs | 196 µs | 4.70 ms | 95.0 ms | **1.31** |  |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 352 µs | 19.6 ms | 1.82 s | timeout | ≥ 0.74 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 184 µs | 5.35 ms | 355 ms | timeout | **≥ 1.45** | stopped after 10 s |
| ours:new-tree | 11.9 µs | 159 µs | 2.69 ms | 40.1 ms | 1.17 |  |
| ours:new-document | 316 ns | 2.21 µs | 21.0 µs | 210 µs |  |  |
| yyjson | 285 ns | 2.69 µs | 27.1 µs | 282 µs |  |  |
| lean-core | 187 µs | 5.31 ms | 355 ms | timeout | **≥ 1.45** | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 479 µs | 28.3 ms | timeout |  | **≥ 2.55** | stopped after 10 s |
| ours:new-tree | 12.4 µs | 213 µs | 5.16 ms | 103 ms | **1.30** |  |
| yyjson | 21.5 ns | 21.4 ns | 21.4 ns | 21.4 ns |  |  |
| lean-core | 486 µs | 28.2 ms | timeout |  | **≥ 2.55** | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 330 ns | 2.57 µs | 244 ns (rejected) | 250 ns (rejected) | 302 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| ours:new-tree | 93.1 ns | 97.3 ns | 96.0 ns | 103 ns | 270 ns |  |  |
| ours:new-document | 65.2 ns | 64.4 ns | 63.1 ns | 64.7 ns | 88.1 ns |  |  |
| yyjson | 28.1 ns | 1.17 µs (rejected) | 1.17 µs (rejected) | 1.17 µs (rejected) | 1.17 µs (rejected) |  | number is infinity when parsed as double |
| lean-core | 331 ns | 2.56 µs | 226 µs | 253 ns (rejected) | 302 ns (rejected) |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 69.7 µs | 3.74 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:new-tree | 75.6 ns | 72.3 ns | 77.7 ns | 76.6 ns | 238 ns |  |  |
| yyjson | 17.7 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| lean-core | 70.3 µs | 3.73 ms | 1.80 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 121 ns | 126 ns | 133 ns | 146 ns | 193 ns |  |  |
| ours:new-tree | 95.4 ns | 96.2 ns | 94.4 ns | 96.8 ns | 297 ns |  |  |
| ours:new-document | 64.1 ns | 61.7 ns | 66.2 ns | 67.7 ns | 88.4 ns |  |  |
| yyjson | 27.8 ns | 28.2 ns | 27.4 ns | 28.9 ns | 31.7 ns |  |  |
| lean-core | 120 ns | 125 ns | 137 ns | 150 ns | 194 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 281 ns | 282 ns | 283 ns | 284 ns | 500 ns |  |  |
| ours:new-tree | 81.9 ns | 81.1 ns | 83.5 ns | 80.5 ns | 316 ns |  |  |
| yyjson | 17.8 ns | 10.9 ns | 10.9 ns | 10.8 ns | 11.0 ns |  |  |
| lean-core | 280 ns | 277 ns | 279 ns | 282 ns | 496 ns |  |  |

### `flat_array`, `read`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 36.1 µs | 383 µs | 3.88 ms | 42.0 ms | 1.03 |  |
| ours:new-tree | 28.2 µs | 288 µs | 3.28 ms | 33.1 ms | 1.00 |  |
| ours:new-document | 10.3 µs | 103 µs | 1.09 ms | 11.2 ms | 1.01 |  |
| yyjson | 2.81 µs | 40.8 µs | 275 µs | 2.84 ms | 1.01 |  |
| lean-core | 36.4 µs | 380 µs | 3.87 ms | 41.3 ms | 1.03 |  |

### `flat_array`, `write`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 40.7 µs | 434 µs | 4.22 ms | 82.8 ms | **1.29** |  |
| ours:new-tree | 18.4 µs | 175 µs | 1.84 ms | 19.0 ms | 1.01 |  |
| yyjson | 1.71 µs | 16.7 µs | 167 µs | 1.71 ms | 1.01 |  |
| lean-core | 41.2 µs | 419 µs | 4.21 ms | 75.8 ms | **1.26** |  |

### `flat_array`, `write-indented`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 164 µs | 1.67 ms | crash |  | 1.01 | stack overflow |
| ours:new-tree | 29.4 µs | 286 µs | 2.93 ms | 29.8 ms | 1.01 |  |
| yyjson | 2.34 µs | 23.2 µs | 232 µs | 2.37 ms | 1.01 |  |
| lean-core | 166 µs | 1.69 ms | crash |  | 1.01 | stack overflow |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 21.6 µs | 291 µs | crash |  |  | stack overflow |
| ours:new-tree | 27.7 µs | 314 µs | 3.31 ms | 36.3 ms | 1.04 |  |
| ours:new-document | 9.57 µs | 105 µs | 1.02 ms | 10.7 ms | 1.02 |  |
| yyjson | 2.42 µs | 37.0 µs | 296 µs | 3.43 ms | 1.06 |  |
| lean-core | 21.1 µs | 327 µs | 375 µs (rejected) | 1.96 ms (rejected) | 0.72 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 41.0 µs | 483 µs | crash |  |  | stack overflow |
| ours:new-tree | 26.0 µs | 268 µs | 2.78 ms | 30.0 ms | 1.03 |  |
| yyjson | 1.77 µs | 17.5 µs | 175 µs | 1.95 ms | 1.05 |  |
| lean-core | 43.2 µs | 481 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 325 µs | 2.54 ms | crash |  | 0.89 | stack overflow |
| ours:new-tree | 1.69 ms | 173 ms | memory |  | **2.01** | INTERNAL PANIC: out of memory |
| yyjson | 227 µs | 66.5 ms | memory |  | **2.47** | the limit of 4 GB, most likely |
| lean-core | 324 µs | 2.53 ms | input rejected | input rejected | 0.89 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 55.8 µs | 602 µs | crash |  |  | stack overflow |
| ours:new-tree | 66.9 µs | 693 µs | 7.25 ms | 73.5 ms | 1.01 |  |
| ours:new-document | 23.5 µs | 240 µs | 2.48 ms | 26.8 ms | 1.03 |  |
| yyjson | 4.60 µs | 91.6 µs | 566 µs | 9.88 ms | **1.24** |  |
| lean-core | 57.4 µs | 650 µs | 964 µs (rejected) | 5.75 ms (rejected) | 0.78 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 61.0 µs | 694 µs | crash |  |  | stack overflow |
| ours:new-tree | 43.2 µs | 316 µs | 3.18 ms | 33.7 ms | 1.03 |  |
| yyjson | 3.25 µs | 32.2 µs | 322 µs | 5.19 ms | **1.21** |  |
| lean-core | 60.6 µs | 690 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 84.2 µs | 844 µs | 8.55 ms | 84.7 ms | 1.00 |  |
| ours:new-tree | 64.9 µs | 677 µs | 6.95 ms | 71.1 ms | 1.01 |  |
| ours:new-document | 21.3 µs | 229 µs | 2.42 ms | 23.0 ms | 0.98 |  |
| yyjson | 3.89 µs | 82.9 µs | 417 µs | 8.16 ms | **1.29** |  |
| lean-core | 5.49 µs (rejected) | 51.5 µs (rejected) | 522 µs (rejected) | 5.26 ms (rejected) | 1.00 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 782 µs | 8.26 ms | 93.2 ms | 1.17 |  |
| ours:new-tree | 572 µs | 6.43 ms | 67.4 ms | 1.13 |  |
| ours:new-document | 104 µs | 1.00 ms | 9.47 ms | 1.08 |  |
| yyjson | 40.4 µs | 469 µs | 5.07 ms | 1.14 |  |
| lean-core | 886 µs | 9.32 ms | 105 ms | 1.17 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 3.39 µs (rejected) | 30.1 µs (rejected) | 300 µs (rejected) | 3.07 ms (rejected) | 1.01 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:new-tree | 19.8 µs (rejected) | 198 µs (rejected) | 1.95 ms (rejected) | 19.3 ms (rejected) | 1.00 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| ours:new-document | 19.7 µs (rejected) | 193 µs (rejected) | 1.96 ms (rejected) | 19.3 ms (rejected) | 0.99 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| yyjson | 1.39 µs (rejected) | 3.32 µs (rejected) | 23.7 µs (rejected) | 238 µs (rejected) |  | unexpected end of data |
| lean-core | 3.45 µs (rejected) | 30.3 µs (rejected) | 301 µs (rejected) | 3.08 ms (rejected) | 1.01 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 14.9 µs (rejected) | 185 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:new-tree | 30.5 µs (rejected) | 313 µs (rejected) | 3.32 ms (rejected) | 34.5 ms (rejected) | 1.02 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| ours:new-document | 30.4 µs (rejected) | 314 µs (rejected) | 3.30 ms (rejected) | 34.1 ms (rejected) | 1.01 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| yyjson | 2.32 µs (rejected) | 10.9 µs (rejected) | 135 µs (rejected) | 1.46 ms (rejected) | 1.04 | unexpected end of data |
| lean-core | 15.3 µs (rejected) | 204 µs (rejected) | 283 µs (rejected) | 1.08 ms (rejected) | 0.58 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 37.0 µs (rejected) | 387 µs (rejected) | 3.91 ms (rejected) | 42.4 ms (rejected) | 1.03 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:new-tree | 45.4 µs (rejected) | 442 µs (rejected) | 4.60 ms (rejected) | 45.5 ms (rejected) | 1.00 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| ours:new-document | 45.0 µs (rejected) | 439 µs (rejected) | 4.63 ms (rejected) | 46.0 ms (rejected) | 1.00 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| yyjson | 4.01 µs (rejected) | 42.9 µs (rejected) | 276 µs (rejected) | 2.88 ms (rejected) | 1.02 | unexpected end of data |
| lean-core | 36.4 µs (rejected) | 381 µs (rejected) | 3.88 ms (rejected) | 41.3 ms (rejected) | 1.03 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |

### `different_names`, `read`: one object with N different names

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.40 ms | 6.29 ms | 27.8 ms | 1.07 |  |
| ours:new-tree | 1.25 ms | 5.62 ms | 27.4 ms | 1.14 |  |
| ours:new-document | 122 µs | 507 µs | 1.97 ms | 0.98 |  |
| yyjson | 46.4 µs | 113 µs | 519 µs | 1.10 |  |
| lean-core | 1.82 ms | 8.04 ms | 35.1 ms | 1.06 |  |

### `names_twice`, `read`: one object with N different names, each twice

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 2.63 ms | 11.5 ms | 49.8 ms | 1.06 |  |
| ours:new-tree | 5.61 ms | 25.4 ms | 120 ms | 1.12 |  |
| ours:new-document | 247 µs | 1.05 ms | 4.12 ms | 0.99 |  |
| yyjson | 54.1 µs | 240 µs | 1.02 ms | 1.04 |  |
| lean-core | 1.86 ms (rejected) | 8.27 ms (rejected) | 36.3 ms (rejected) | 1.07 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `cut_strings`, `read`: N strings, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 460 µs (rejected) | 1.98 ms (rejected) | 7.80 ms (rejected) | 0.99 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |
| ours:new-tree | 1.91 ms (rejected) | 7.53 ms (rejected) | 30.9 ms (rejected) | 1.02 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.95 ms (rejected) | 7.64 ms (rejected) | 30.1 ms (rejected) | 0.99 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| yyjson | 26.8 µs (rejected) | 104 µs (rejected) | 504 µs (rejected) | 1.14 | unexpected end of data |
| lean-core | 531 µs (rejected) | 2.18 ms (rejected) | 8.93 ms (rejected) | 1.02 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |

### `wrong_strings`, `read`: N strings, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 467 µs (rejected) | 1.96 ms (rejected) | 7.88 ms (rejected) | 1.00 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |
| ours:new-tree | 1.88 ms (rejected) | 7.85 ms (rejected) | 30.3 ms (rejected) | 0.98 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| ours:new-document | 1.95 ms (rejected) | 7.78 ms (rejected) | 30.0 ms (rejected) | 0.97 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| yyjson | 26.8 µs (rejected) | 105 µs (rejected) | 502 µs (rejected) | 1.13 | unexpected character, expected ',' or ']' |
| lean-core | 539 µs (rejected) | 2.26 ms (rejected) | 8.85 ms (rejected) | 0.98 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |

### `cut_strings_escapes`, `read`: N strings with escapes, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.12 ms (rejected) | 4.44 ms (rejected) | 17.6 ms (rejected) | 0.99 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |
| ours:new-tree | 3.10 ms (rejected) | 12.3 ms (rejected) | 49.9 ms (rejected) | 1.01 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| ours:new-document | 3.03 ms (rejected) | 13.1 ms (rejected) | 53.1 ms (rejected) | 1.01 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| yyjson | 69.4 µs (rejected) | 279 µs (rejected) | 1.17 ms (rejected) | 1.03 | unexpected end of data |
| lean-core | 1.09 ms (rejected) | 4.45 ms (rejected) | 18.2 ms (rejected) | 1.02 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |

### `wrong_strings_escapes`, `read`: N strings with escapes, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.11 ms (rejected) | 4.66 ms (rejected) | 17.8 ms (rejected) | 0.97 | offset 140001: unexpected character in array; offset 560001: unexpected character in array |
| ours:new-tree | 3.02 ms (rejected) | 12.3 ms (rejected) | 49.8 ms (rejected) | 1.01 | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| ours:new-document | 3.06 ms (rejected) | 12.2 ms (rejected) | 49.6 ms (rejected) | 1.01 | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| yyjson | 70.2 µs (rejected) | 284 µs (rejected) | 1.14 ms (rejected) | 1.00 | unexpected character, expected ',' or ']' |
| lean-core | 1.09 ms (rejected) | 4.39 ms (rejected) | 18.2 ms (rejected) | 1.03 | offset 140001: unexpected character in array; offset 560001: unexpected character in array |

### `cut_strings_non_ascii`, `read`: N strings that are not ASCII, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 484 µs (rejected) | 1.96 ms (rejected) | 7.99 ms (rejected) | 1.01 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |
| ours:new-tree | 2.27 ms (rejected) | 8.62 ms (rejected) | 35.6 ms (rejected) | 1.02 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 2.37 ms (rejected) | 8.87 ms (rejected) | 35.3 ms (rejected) | 1.00 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| yyjson | 79.2 µs (rejected) | 323 µs (rejected) | 1.28 ms (rejected) | 0.99 | unexpected end of data |
| lean-core | 500 µs (rejected) | 1.97 ms (rejected) | 8.17 ms (rejected) | 1.03 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |

### `wrong_strings_non_ascii`, `read`: N strings that are not ASCII, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 494 µs (rejected) | 1.99 ms (rejected) | 7.92 ms (rejected) | 0.99 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |
| ours:new-tree | 2.21 ms (rejected) | 8.89 ms (rejected) | 34.9 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 2.21 ms (rejected) | 8.90 ms (rejected) | 35.7 ms (rejected) | 1.00 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| yyjson | 81.4 µs (rejected) | 316 µs (rejected) | 1.28 ms (rejected) | 1.01 | unexpected character, expected ',' or ']' |
| lean-core | 493 µs (rejected) | 2.01 ms (rejected) | 8.28 ms (rejected) | 1.02 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |

### `cut_numbers`, `read`: N decimals, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 773 µs (rejected) | 3.12 ms (rejected) | 12.5 ms (rejected) | 1.00 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |
| ours:new-tree | 830 µs (rejected) | 3.48 ms (rejected) | 14.3 ms (rejected) | 1.02 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 827 µs (rejected) | 3.53 ms (rejected) | 13.6 ms (rejected) | 0.97 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| yyjson | 44.3 µs (rejected) | 151 µs (rejected) | 620 µs (rejected) | 1.02 | unexpected end of data |
| lean-core | 809 µs (rejected) | 3.28 ms (rejected) | 13.2 ms (rejected) | 1.00 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |

### `wrong_numbers`, `read`: N decimals, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 768 µs (rejected) | 3.15 ms (rejected) | 12.5 ms (rejected) | 0.99 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |
| ours:new-tree | 822 µs (rejected) | 3.61 ms (rejected) | 13.6 ms (rejected) | 0.96 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 860 µs (rejected) | 3.45 ms (rejected) | 14.0 ms (rejected) | 1.01 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| yyjson | 44.2 µs (rejected) | 150 µs (rejected) | 617 µs (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| lean-core | 817 µs (rejected) | 3.27 ms (rejected) | 13.1 ms (rejected) | 1.00 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |

### `cut_literals`, `read`: N times null, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 171 µs (rejected) | 680 µs (rejected) | 2.74 ms (rejected) | 1.01 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |
| ours:new-tree | 477 µs (rejected) | 1.95 ms (rejected) | 7.48 ms (rejected) | 0.97 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| ours:new-document | 479 µs (rejected) | 1.93 ms (rejected) | 7.55 ms (rejected) | 0.98 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| yyjson | 7.93 µs (rejected) | 27.9 µs (rejected) | 116 µs (rejected) |  | unexpected end of data |
| lean-core | 159 µs (rejected) | 635 µs (rejected) | 2.59 ms (rejected) | 1.01 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |

### `wrong_literals`, `read`: N times null, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 170 µs (rejected) | 660 µs (rejected) | 2.73 ms (rejected) | 1.02 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |
| ours:new-tree | 480 µs (rejected) | 1.93 ms (rejected) | 7.61 ms (rejected) | 0.99 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| ours:new-document | 477 µs (rejected) | 1.93 ms (rejected) | 7.59 ms (rejected) | 0.99 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| yyjson | 7.94 µs (rejected) | 28.0 µs (rejected) | 115 µs (rejected) |  | unexpected character, expected ',' or ']' |
| lean-core | 159 µs (rejected) | 634 µs (rejected) | 2.61 ms (rejected) | 1.02 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |

### `cut_small_arrays`, `read`: N arrays side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 572 µs (rejected) | 2.36 ms (rejected) | 9.44 ms (rejected) | 1.00 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |
| ours:new-tree | 1.21 ms (rejected) | 5.00 ms (rejected) | 18.8 ms (rejected) | 0.96 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.20 ms (rejected) | 4.87 ms (rejected) | 18.8 ms (rejected) | 0.97 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| yyjson | 50.4 µs (rejected) | 203 µs (rejected) | 796 µs (rejected) | 0.99 | unexpected end of data |
| lean-core | 597 µs (rejected) | 2.41 ms (rejected) | 9.66 ms (rejected) | 1.00 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |

### `wrong_small_arrays`, `read`: N arrays side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 569 µs (rejected) | 2.32 ms (rejected) | 9.51 ms (rejected) | 1.02 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |
| ours:new-tree | 1.19 ms (rejected) | 4.89 ms (rejected) | 19.2 ms (rejected) | 0.99 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| ours:new-document | 1.18 ms (rejected) | 4.87 ms (rejected) | 19.2 ms (rejected) | 0.99 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| yyjson | 49.9 µs (rejected) | 196 µs (rejected) | 785 µs (rejected) | 1.00 | unexpected character, expected ',' or ']' |
| lean-core | 597 µs (rejected) | 2.44 ms (rejected) | 9.68 ms (rejected) | 1.00 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |

### `cut_small_objects`, `read`: N objects side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 952 µs (rejected) | 3.83 ms (rejected) | 16.1 ms (rejected) | 1.04 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |
| ours:new-tree | 1.63 ms (rejected) | 6.64 ms (rejected) | 25.6 ms (rejected) | 0.97 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.59 ms (rejected) | 6.28 ms (rejected) | 25.3 ms (rejected) | 1.00 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| yyjson | 118 µs (rejected) | 222 µs (rejected) | 892 µs (rejected) | 1.00 | unexpected end of data |
| lean-core | 976 µs (rejected) | 3.91 ms (rejected) | 16.4 ms (rejected) | 1.03 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |

### `wrong_small_objects`, `read`: N objects side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 951 µs (rejected) | 3.82 ms (rejected) | 15.8 ms (rejected) | 1.02 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |
| ours:new-tree | 1.57 ms (rejected) | 6.40 ms (rejected) | 26.9 ms (rejected) | 1.04 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| ours:new-document | 1.58 ms (rejected) | 6.34 ms (rejected) | 25.2 ms (rejected) | 1.00 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| yyjson | 118 µs (rejected) | 222 µs (rejected) | 892 µs (rejected) | 1.00 | unexpected character, expected ',' or ']' |
| lean-core | 977 µs (rejected) | 3.93 ms (rejected) | 16.2 ms (rejected) | 1.02 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |

### `cut_flat_object`, `read`: one object with N names, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.42 ms (rejected) | 6.28 ms (rejected) | 27.5 ms (rejected) | 1.07 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |
| ours:new-tree | 1.34 ms (rejected) | 5.55 ms (rejected) | 22.6 ms (rejected) | 1.01 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| ours:new-document | 1.29 ms (rejected) | 5.67 ms (rejected) | 22.6 ms (rejected) | 1.00 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| yyjson | 47.5 µs (rejected) | 114 µs (rejected) | 521 µs (rejected) | 1.10 | unexpected end of data |
| lean-core | 1.81 ms (rejected) | 8.04 ms (rejected) | 35.1 ms (rejected) | 1.06 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |

### `wrong_flat_object`, `read`: one object with N names, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.40 ms (rejected) | 6.28 ms (rejected) | 27.3 ms (rejected) | 1.06 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |
| ours:new-tree | 1.30 ms (rejected) | 5.45 ms (rejected) | 22.1 ms (rejected) | 1.01 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| ours:new-document | 1.33 ms (rejected) | 5.91 ms (rejected) | 22.4 ms (rejected) | 0.96 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| yyjson | 47.8 µs (rejected) | 114 µs (rejected) | 520 µs (rejected) | 1.09 | unexpected character, expected ',' or '}' |
| lean-core | 1.83 ms (rejected) | 8.01 ms (rejected) | 35.0 ms (rejected) | 1.06 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |

### `cut_nested_arrays`, `read`: N arrays in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 117 µs (rejected) | 655 µs (rejected) | crash | **1.24** | offset 9999: unexpected end of input; offset 39999: unexpected end of input |
| ours:new-tree | 256 µs (rejected) | 1.06 ms (rejected) | 4.18 ms (rejected) | 0.99 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| ours:new-document | 254 µs (rejected) | 1.07 ms (rejected) | 4.15 ms (rejected) | 0.98 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| yyjson | 13.0 µs (rejected) | 48.6 µs (rejected) | 224 µs (rejected) |  | unexpected end of data |
| lean-core | 130 µs (rejected) | 235 µs (rejected) | 339 µs (rejected) | 0.27 | offset 9999: unexpected end of input; offset 10000: nesting deeper than 10000 levels |

### `wrong_nested_arrays`, `read`: N arrays in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 120 µs (rejected) | 657 µs (rejected) | crash | **1.22** | offset 10000: unexpected character in array; offset 40000: unexpected character in array |
| ours:new-tree | 259 µs (rejected) | 1.06 ms (rejected) | 4.07 ms (rejected) | 0.97 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| ours:new-document | 259 µs (rejected) | 1.05 ms (rejected) | 4.18 ms (rejected) | 1.00 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| yyjson | 13.0 µs (rejected) | 54.1 µs (rejected) | 227 µs (rejected) |  | unexpected character, expected ',' or ']' |
| lean-core | 130 µs (rejected) | 229 µs (rejected) | 335 µs (rejected) | 0.27 | offset 10000: unexpected character in array; offset 10000: nesting deeper than 10000 levels |

### `cut_nested_objects`, `read`: N objects in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 283 µs (rejected) | 1.23 ms (rejected) | crash | 1.06 | offset 30000: unexpected end of input; offset 120000: unexpected end of input |
| ours:new-tree | 633 µs (rejected) | 2.76 ms (rejected) | 10.1 ms (rejected) | 0.94 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| ours:new-document | 645 µs (rejected) | 2.52 ms (rejected) | 10.3 ms (rejected) | 1.01 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| yyjson | 33.1 µs (rejected) | 94.8 µs (rejected) | 448 µs (rejected) |  | unexpected end of data |
| lean-core | 304 µs (rejected) | 540 µs (rejected) | 855 µs (rejected) | 0.33 | offset 30000: unexpected end of input; offset 50000: nesting deeper than 10000 levels |

### `wrong_nested_objects`, `read`: N objects in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 280 µs (rejected) | 1.25 ms (rejected) | crash | 1.08 | offset 30001: unexpected character in object; offset 120001: unexpected character in object |
| ours:new-tree | 641 µs (rejected) | 2.50 ms (rejected) | 10.3 ms (rejected) | 1.02 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| ours:new-document | 644 µs (rejected) | 2.56 ms (rejected) | 10.2 ms (rejected) | 1.00 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| yyjson | 32.9 µs (rejected) | 95.0 µs (rejected) | 446 µs (rejected) |  | unexpected character, expected ',' or '}' |
| lean-core | 301 µs (rejected) | 540 µs (rejected) | 865 µs (rejected) | 0.34 | offset 30001: unexpected character in object; offset 50000: nesting deeper than 10000 levels |

### `cut_records`, `read`: N records, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.21 ms (rejected) | 21.2 ms (rejected) | 92.2 ms (rejected) | 1.06 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |
| ours:new-tree | 11.4 ms (rejected) | 44.0 ms (rejected) | 178 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| ours:new-document | 11.0 ms (rejected) | 43.9 ms (rejected) | 178 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| yyjson | 379 µs (rejected) | 1.65 ms (rejected) | 6.67 ms (rejected) | 1.01 | unexpected end of data |
| lean-core | 5.61 ms (rejected) | 22.8 ms (rejected) | 97.1 ms (rejected) | 1.05 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |

### `wrong_records`, `read`: N records, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.27 ms (rejected) | 21.6 ms (rejected) | 91.7 ms (rejected) | 1.04 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |
| ours:new-tree | 11.2 ms (rejected) | 43.9 ms (rejected) | 178 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| ours:new-document | 11.0 ms (rejected) | 44.4 ms (rejected) | 187 ms (rejected) | 1.04 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| yyjson | 377 µs (rejected) | 1.62 ms (rejected) | 6.64 ms (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| lean-core | 5.58 ms (rejected) | 22.5 ms (rejected) | 96.9 ms (rejected) | 1.05 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |

### `cut_whitespace`, `read`: N numbers with white space around them, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 287 µs (rejected) | 1.16 ms (rejected) | 4.68 ms (rejected) | 1.00 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |
| ours:new-tree | 923 µs (rejected) | 3.35 ms (rejected) | 13.8 ms (rejected) | 1.02 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| ours:new-document | 821 µs (rejected) | 3.39 ms (rejected) | 13.0 ms (rejected) | 0.97 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| yyjson | 30.8 µs (rejected) | 178 µs (rejected) | 797 µs (rejected) | 1.08 | unexpected end of data |
| lean-core | 288 µs (rejected) | 1.18 ms (rejected) | 4.63 ms (rejected) | 0.99 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |

### `wrong_whitespace`, `read`: N numbers with white space around them, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 291 µs (rejected) | 1.16 ms (rejected) | 4.74 ms (rejected) | 1.01 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |
| ours:new-tree | 860 µs (rejected) | 3.50 ms (rejected) | 14.1 ms (rejected) | 1.00 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| ours:new-document | 847 µs (rejected) | 3.36 ms (rejected) | 13.1 ms (rejected) | 0.98 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| yyjson | 30.8 µs (rejected) | 185 µs (rejected) | 800 µs (rejected) | 1.06 | unexpected character, expected ',' or ']' |
| lean-core | 285 µs (rejected) | 1.17 ms (rejected) | 4.66 ms (rejected) | 1.00 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |

### `wrong_digit`, `read`: a number of N digits and a letter

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 139 ms (rejected) | 2.20 s (rejected) | timeout | ≥ 1.09 | offset 62500: expected end of input; offset 250000: expected end of input |
| ours:new-tree | 584 µs (rejected) | 2.37 ms (rejected) | 9.43 ms (rejected) | 1.00 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| ours:new-document | 587 µs (rejected) | 2.39 ms (rejected) | 9.40 ms (rejected) | 0.99 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| yyjson | 18.3 µs (rejected) | 69.8 µs (rejected) | 289 µs (rejected) |  | number is infinity when parsed as double |
| lean-core | 139 ms (rejected) | 2.19 s (rejected) | timeout | ≥ 1.10 | offset 62500: expected end of input; offset 250000: expected end of input |

### `wrong_escape`, `read`: a string of N escapes, the last wrong

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 654 µs (rejected) | 2.61 ms (rejected) | 10.4 ms (rejected) | 1.00 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |
| ours:new-tree | 2.49 ms (rejected) | 10.2 ms (rejected) | 40.1 ms (rejected) | 0.99 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| ours:new-document | 2.50 ms (rejected) | 9.76 ms (rejected) | 39.4 ms (rejected) | 1.01 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| yyjson | 55.3 µs (rejected) | 218 µs (rejected) | 901 µs (rejected) | 1.02 | invalid escaped sequence in string |
| lean-core | 652 µs (rejected) | 2.61 ms (rejected) | 10.4 ms (rejected) | 1.00 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |

### `wrong_utf8`, `read`: a string of N letters and an invalid byte

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 72.6 µs (rejected) | 289 µs (rejected) | 1.15 ms (rejected) | 1.00 | not UTF-8 |
| ours:new-tree | 2.70 ms (rejected) | 10.7 ms (rejected) | 42.8 ms (rejected) | 1.00 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| ours:new-document | 2.68 ms (rejected) | 10.8 ms (rejected) | 42.4 ms (rejected) | 0.99 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| yyjson | 16.2 µs (rejected) | 63.1 µs (rejected) | 273 µs (rejected) |  | invalid UTF-8 encoding in string |
| lean-core | 72.1 µs (rejected) | 292 µs (rejected) | 1.16 ms (rejected) | 0.99 | not UTF-8 |

### `wrong_control`, `read`: a string of N letters and a control character

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 209 µs (rejected) | 759 µs (rejected) | 3.08 ms (rejected) | 1.01 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |
| ours:new-tree | 1.20 ms (rejected) | 4.76 ms (rejected) | 19.7 ms (rejected) | 1.02 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| ours:new-document | 1.21 ms (rejected) | 4.86 ms (rejected) | 19.3 ms (rejected) | 0.99 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| yyjson | 15.1 µs (rejected) | 57.1 µs (rejected) | 239 µs (rejected) |  | unexpected control character in string |
| lean-core | 210 µs (rejected) | 761 µs (rejected) | 3.09 ms (rejected) | 1.01 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |

### `unclosed_escapes`, `read`: a string of N escapes without its end

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 646 µs (rejected) | 2.62 ms (rejected) | 10.5 ms (rejected) | 1.01 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |
| ours:new-tree | 2.44 ms (rejected) | 9.89 ms (rejected) | 39.1 ms (rejected) | 0.99 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| ours:new-document | 2.65 ms (rejected) | 9.80 ms (rejected) | 39.5 ms (rejected) | 1.01 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| yyjson | 55.4 µs (rejected) | 219 µs (rejected) | 904 µs (rejected) | 1.02 | unexpected end of data |
| lean-core | 653 µs (rejected) | 2.63 ms (rejected) | 10.5 ms (rejected) | 1.00 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |

### `wrong_utf8_last`, `read`: N strings, the last with an invalid byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 59.6 µs (rejected) | 238 µs (rejected) | 959 µs (rejected) | 1.00 | not UTF-8 |
| ours:new-tree | 1.88 ms (rejected) | 7.49 ms (rejected) | 31.3 ms (rejected) | 1.03 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| ours:new-document | 1.94 ms (rejected) | 7.74 ms (rejected) | 30.4 ms (rejected) | 0.99 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| yyjson | 26.8 µs (rejected) | 106 µs (rejected) | 504 µs (rejected) | 1.13 | invalid UTF-8 encoding in string |
| lean-core | 59.6 µs (rejected) | 238 µs (rejected) | 954 µs (rejected) | 1.00 | not UTF-8 |

### `wrong_type_last`, `read-typed`: N records, the last with a wrong type

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 6.24 ms (rejected) | 26.1 ms (rejected) | 108 ms (rejected) | 1.02 | Bench.Record.id: Natural number expected |
| ours:new-document | 4.38 ms (rejected) | 17.7 ms (rejected) | 73.9 ms (rejected) | 1.03 | line 1, column 510838, at [4999].id: expected number, found string; line 1, column 2057390, at [19999].id: expected number, found string |
| lean-core | 6.53 ms (rejected) | 27.2 ms (rejected) | 112 ms (rejected) | 1.02 | Bench.Record.id: Natural number expected |

### `repeated_name`, `read`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.41 ms | 6.31 ms | 27.1 ms | 1.05 |  |
| ours:new-tree | 4.68 ms | 21.3 ms | 101 ms | 1.13 |  |
| ours:new-document | 126 µs | 508 µs | 2.04 ms | 1.00 |  |
| yyjson | 46.1 µs | 114 µs | 519 µs | 1.10 |  |
| lean-core | 1.82 ms (rejected) | 8.03 ms (rejected) | 35.0 ms (rejected) | 1.06 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `repeated_name`, `read-with`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 1.74 ms (rejected) | 7.81 ms (rejected) | 34.5 ms (rejected) | 1.07 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |
| ours:new-document | 1.74 ms (rejected) | 7.78 ms (rejected) | 34.4 ms (rejected) | 1.07 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |

### `repeated_colliding_name`, `read`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 3.79 ms | 18.4 ms | 93.5 ms | 1.17 |  |
| ours:new-tree | 5.25 ms | 26.3 ms | 138 ms | 1.19 |  |
| ours:new-document | 475 µs | 2.11 ms | 9.44 ms | 1.08 |  |
| yyjson | 206 µs | 1.03 ms | 5.09 ms | 1.15 |  |
| lean-core | 4.29 ms (rejected) | 20.6 ms (rejected) | 106 ms (rejected) | 1.18 | offset 807107: duplicate object key  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*q; offset 3752163: duplicate object key  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&]8 |

### `repeated_colliding_name`, `read-with`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 3.57 ms (rejected) | 17.4 ms (rejected) | 86.7 ms (rejected) | 1.16 | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |
| ours:new-document | 3.52 ms (rejected) | 17.5 ms (rejected) | 86.7 ms (rejected) | 1.15 | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |

### `repeated_unusual_name`, `read-with`: N different names with lone surrogates, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 2.05 ms (rejected) | 9.22 ms (rejected) | 40.4 ms (rejected) | 1.07 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |
| ours:new-document | 2.05 ms (rejected) | 9.24 ms (rejected) | 40.2 ms (rejected) | 1.06 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |

### `repeated_name_last`, `read-with`: N objects, the last with a repeated name

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 983 µs (rejected) | 3.90 ms (rejected) | 15.4 ms (rejected) | 0.99 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |
| ours:new-document | 964 µs (rejected) | 3.96 ms (rejected) | 15.4 ms (rejected) | 0.98 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |

### `lone_surrogate_last`, `read-with`: N strings, the last with a lone surrogate

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 158 µs (rejected) | 622 µs (rejected) | 2.58 ms (rejected) | 1.03 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |
| ours:new-document | 159 µs (rejected) | 623 µs (rejected) | 2.63 ms (rejected) | 1.04 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |

### `lone_surrogate_long`, `read-with`: a string of N escapes and a lone surrogate

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 478 µs (rejected) | 1.90 ms (rejected) | 7.63 ms (rejected) | 1.00 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |
| ours:new-document | 477 µs (rejected) | 1.90 ms (rejected) | 7.74 ms (rejected) | 1.01 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |

### `limit_bytes`, `read-with`: a string of N bytes, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 72.2 µs (rejected) | 291 µs (rejected) | 1.15 ms (rejected) | 0.99 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |
| ours:new-document | 72.0 µs (rejected) | 291 µs (rejected) | 1.16 ms (rejected) | 1.00 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |

### `limit_depth_last`, `read-with`: N arrays side by side, the last too deep

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 322 µs (rejected) | 1.32 ms (rejected) | 5.23 ms (rejected) | 1.00 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |
| ours:new-document | 323 µs (rejected) | 1.28 ms (rejected) | 5.20 ms (rejected) | 1.01 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |

### `limit_depth_nested`, `read-with`: N arrays in each other, one too many

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 82.8 µs (rejected) | 342 µs (rejected) | 1.60 ms (rejected) | 1.11 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |
| ours:new-document | 89.2 µs (rejected) | 359 µs (rejected) | 1.58 ms (rejected) | 1.07 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |

### `limit_digits_last`, `read-with`: N numbers, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 163 µs (rejected) | 671 µs (rejected) | 2.71 ms (rejected) | 1.01 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |
| ours:new-document | 162 µs (rejected) | 652 µs (rejected) | 2.72 ms (rejected) | 1.03 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |

### `limit_digits_long`, `read-with`: a number of N digits, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 170 µs (rejected) | 683 µs (rejected) | 2.76 ms (rejected) | 1.01 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |
| ours:new-document | 170 µs (rejected) | 690 µs (rejected) | 2.74 ms (rejected) | 1.00 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |

### `limit_length_last`, `read-with`: N strings with escapes, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 210 µs (rejected) | 824 µs (rejected) | 3.39 ms (rejected) | 1.02 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |
| ours:new-document | 209 µs (rejected) | 833 µs (rejected) | 3.38 ms (rejected) | 1.01 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |

### `limit_length_long`, `read-with`: a string of N characters that are not ASCII, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 203 µs (rejected) | 811 µs (rejected) | 3.26 ms (rejected) | 1.00 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
| ours:new-document | 203 µs (rejected) | 811 µs (rejected) | 3.25 ms (rejected) | 1.00 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
