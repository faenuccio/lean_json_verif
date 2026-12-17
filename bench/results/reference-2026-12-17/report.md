# Benchmark results: reference-2026-12-17 (rough run, for orientation only)

Started 2026-12-17T02:35:17+01:00, finished 2026-12-17T03:44:48+01:00. Suite at commit `af75c3d46efadfe5`.

Measured by:

```
bench/bench.py run --name part-scanning --repeats 3 --points scanning --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-structure --repeats 3 --points structure --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-numbers1 --repeats 3 --points integers decimals_17 --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-numbers2 --repeats 3 --points exponents integers_20_to_40 --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-numbers3 --repeats 3 --points decimals_1000 --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-size --repeats 3 --points size_1KB size_100KB size_10MB --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-lines --repeats 3 --points documents_100k lines_1KB --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-whole --repeats 3 --points twitter citm_catalog canada --libraries ours:baseline 'ours:new-*' 'simdjson*' 'yyjson*' 'rapidjson*' nlohmann 'serde*' 'python*' lean-core
bench/bench.py run --name part-adv1 --repeats 3 --points adversarial --libraries ours:baseline 'ours:new-*' lean-core yyjson
bench/bench.py run --name part-adv2 --repeats 3 --points adversarial --libraries 'simdjson*' yyjson-raw 'rapidjson*' nlohmann 'serde*' 'python*'
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 155 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 2897 texts equal; 757 texts and trees equal after rounding to the nearest; 60 with numbers rounded otherwise; 390 results of `read-use` equal, where numbers are not compared; 15 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * rapidjson-length, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * rapidjson, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * serde-exact, rounded otherwise: canada (read-typed), canada (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
  * python, WRONG: exponent (write)
  * rapidjson-length, WRONG: accepted: wrong_utf8 (read), wrong_utf8_last (read)
  * rapidjson, WRONG: accepted: wrong_utf8 (read), wrong_utf8_last (read)
* Standard deviation between rounds, relative to the mean: 0.5% typically; more than 5 % for 98 of 2099 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 44 of 2517 (python-exact: 22, python: 22).
* Processes measured: 10077; 17 disturbed, also when repeated (slow clock: 12, waited: 9).
* Other programs kept 0.1 processors busy (median; at most 1.4).
* Frequency while measuring: 4458 to 4800 MHz, median 4795. Temperature: 28 to 81 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| simdjson-bigint | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| yyjson-raw | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| rapidjson | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DRAPIDJSON_SSE42 |
| rapidjson-length | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DRAPIDJSON_SSE42 |
| rapidjson-strict | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread |
| serde | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| serde-roundtrip | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native --features roundtrip |
| serde-exact | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native --features exact |
| python | 3.14.8 |  |  | prebuilt |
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
group is, and which it is. `(t)` after the name of ours: its numbers are not converted in this task, so a comparison with a library
that converts them flatters ours. Where no number matters (`validate`, `lookup`) or the type decides (`read-typed`, `write-typed`)
there is one column, `fastest : ...`.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for this: `twitter` contains a single decimal.

`~`: the standard deviation between the rounds is over 5 %. `p`: the process got so many new pages of memory from the system that they
took more than 5 % of the time (about 0.8 µs each). `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `validate`: check that the text is JSON, building nothing

| MB/s | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 10281 ~ | 1412 | 473 ~ | 317 | 12641 | 13651 | 13558 |
| strings_escapes | 452 | 497 | 351 | 175 | 766 | 754 | 751 |
| strings_unicode_escapes | 412 | 447 | 427 | 260 | 2494 | 2482 | 2495 |
| strings_non_ascii | 8624 ~ | 1392 | 467 | 311 | 10975 | 10951 ~ | 10901 |
| whitespace | 1839 | 2522 | 1750 | 448 | 1613 | 1643 | 1623 |
| small_containers | 299 | 289 | 283 | 121 | 349 | 357 | 358 |
| array_flat | 520 | 466 | 554 | 227 | 726 | 715 | 695 |
| object_flat | 1019 | 1108 | 548 | 255 | 2023 | 2043 | 2062 |
| records | 658 | 701 | 461 | 193 | 1200 | 1169 | 1236 |
| nested_100 | 371 | 337 | 339 | 188 | 830 | 811 | 779 |
| integers | 532 | 514 | 463 | 130 | 627 | 629 | 611 |
| decimals_17 | 1056 | 968 | 362 | 128 | 1453 | 1396 | 1468 |
| exponents | 698 | 635 | 356 | 63.8 | 850 | 884 | 874 |
| integers_20_to_40 | 1019 | 906 | 435 | 150 | 1568 | 1532 ~ | 1573 |
| decimals_1000 | 4714 | 2954 | 2062 | 233 | 4476 | 4396 ~ | 4505 |
| documents_100k | 606 | 640 | 416 | 150 | 1066 | 1029 | 1065 |
| lines_1KB | 644 | 676 | 428 | 184 | 1175 | 1127 | 1152 |
| size_1KB | 910 | 979 | 502 | 187 | 1651 | 1606 | 1622 |
| size_100KB | 713 | 731 | 445 | 189 | 1277 | 1221 | 1288 |
| size_10MB | 663 | 709 | 457 | 194 | 1214 | 1178 | 1217 |
| twitter | 975 | 1285 | 534 | 293 | 3092 | 2985 | 2908 |
| citm_catalog | 2741 | 2853 | 1599 | 335 | 2344 | 2278 | 2304 |
| canada | 1290 | 1130 | 418 | 130 | 1851 | 1638 | 1834 |

### `read`: read into a generic tree, and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 314 | 706 | 2329 | 11798 | 11839 | 4061 | 4067 | 10734 ~ | 1388 | 428 ~ | 310 | 7032 | 7032 | 6896 | 1626 | 1621 | 314 |
| strings_escapes | 132 | 133 | 432 | 924 | 925 | 320 | 319 | 457 | 491 | 343 | 172 | 276 | 276 | 271 | 189 | 190 | 131 |
| strings_unicode_escapes | 108 | 209 | 1227 | 1286 | 1286 | 1012 | 1008 | 408 | 429 | 419 | 257 | 445 | 440 | 441 | 639 | 642 | 104 |
| strings_non_ascii | 261 | 422 | 980 | 6510 | 6481 | 2395 | 2382 | 9167 | 1351 | 471 | 306 | 1307 | 1372 | 1277 | 851 | 862 | 259 |
| whitespace | 339 | 793 | 1215 t | 4464 | 4483 | 2313 | 2252 t | 1788 | 2169 | 1773 | 411 | 1294 | 1300 | 985 t | 1115 | 1116 | 346 |
| small_containers | 53.1 | 54.3 | 173 t | 359 | 359 | 415 | 388 t | 243 | 223 | 231 | 41.2 | 67.7 | 67.6 | 49.4 t | 38.3 p | 38.8 p | 52.9 |
| array_flat | 118 | 198 | 331 | 726 | 726 | 942 | 940 | 537 | 431 | 534 | 165 | 382 | 383 | 387 | 465 | 466 | 116 |
| object_flat | 42.7 | 51.1 | 706 | 3359 | 3368 | 2579 | 2576 | 818 | 730 | 353 | 42.2 | 66.2 ~ | 66.0 ~ | 65.4 ~ | 163 p | 163 p | 33.4 |
| records | 95.3 | 165 | 468 t | 1638 r | 1637 r | 1278 r | 1270 t | 539 r | 543 r | 381 r | 92.3 r | 192 r | 194 r | 167 t | 143 r p | 119 p | 89.7 |
| nested_100 | 65.3 | 65.3 | 210 t | 822 | 822 | 975 | 954 t | 222 | 214 | 227 | 45.9 | 48.5 | 48.4 | 41.7 t | 26.2 p | 26.1 p | 62.2 |
| integers | 94.8 | 140 | 376 t | 635 | 633 | 784 | 1042 t | 455 | 452 | 409 | 108 | 355 | 346 | 127 t | 125 p | 124 p | 97.3 |
| decimals_17 | 42.7 | 313 | 839 t | 1587 r | 1596 r | 1421 r | 1660 t | 886 R | 890 R | 355 r | 122 r | 736 R | 489 r | 217 t | 127 r | 89.6 p | 42.9 ~ |
| exponents | 36.8 | 194 | 516 t | 627 r | 627 r | 655 r | 1021 t | 609 R | 592 R | 333 r | 61.2 r | 462 R | 288 r | 183 t | 55.3 r | 50.4 p | 36.4 |
| integers_20_to_40 | 17.4 | 73.1 | 1165 t | rejected | 882 t | 1042 r | 1444 t | 940 R | 884 R | 418 r | 145 r | 1018 R | 375 r | 216 t | 294 p | 303 p | 17.6 |
| decimals_1000 | 5.38 | 88.1 | 4308 t | 1515 r | 1515 r | 3746 r | 5074 t | 4406 R | 3720 R | 2054 r | 230 r | 3235 R | 1879 r | 621 t | 919 r | 297 | 5.53 |
| documents_100k | 93.6 | 109 | 366 t | 1496 r | 1491 r | 1164 r | 1164 t | 363 r | 354 r | 283 r | 97.6 r | 261 r | 272 r | 224 t | 77.0 r | 47.9 | 89.7 |
| lines_1KB | 98.7 | 142 | 432 t | 1549 r | 1548 r | 1237 r | 1222 t | 502 r | 503 r | 358 r | 104 r | 227 r | 229 r | 198 t | 165 r | 130 | 93.3 |
| size_1KB | 97.3 | 152 | 466 t | 2160 r | 2155 r | 2307 r | 2294 t | 665 r | 607 r | 411 r | 107 r | 281 r | 288 r | 238 t | 174 r | 136 | 93.5 |
| size_100KB | 101 | 167 | 459 t | 1899 r | 1916 r | 2056 r | 1983 t | 565 r | 546 r | 381 r | 97.7 r | 197 r | 200 r | 174 t | 189 r | 142 | 95.1 |
| size_10MB | 90.0 | 152 | 457 t | 1608 r | 1610 r | 1274 r | 1266 t | 530 r | 534 r | 372 r | 79.9 r | 172 r | 175 r | 151 t | 118 r p | 101 p | 85.8 |
| twitter | 167 | 279 | 918 t | 5279 | 5280 | 3729 | 3668 t | 875 | 1202 | 461 | 174 | 332 | 335 | 311 t | 250 | 249 | 155 |
| citm_catalog | 271 | 586 | 1266 t | 5501 | 5426 | 3784 | 3724 t | 2169 | 2478 | 1458 | 236 | 639 ~ | 654 | 569 t | 298 p | 288 p | 266 |
| canada | 44.1 | 290 | 806 t | 1581 r | 1580 r | 1459 r | 1758 t | 1045 R | 978 R | 398 r | 100 r | 464 R | 380 r | 173 t | 118 r | 84.5 p | 44.1 |

| `read` | new-tree : baseline | new-document (t) : baseline | new-document (t) : core | exact : new-document (t) | rounding : new-document (t) | text : new-document (t) |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.25 | 7.42 | 7.41 | 5.08 simdjson-bigint |  |  |
| strings_escapes | 1.01 | 3.28 | 3.30 | 2.14 simdjson-bigint |  |  |
| strings_unicode_escapes | 1.94 | 11.4 | 11.8 | 1.05 simdjson-bigint |  |  |
| strings_non_ascii | 1.62 | 3.76 | 3.78 | 9.35 rapidjson |  |  |
| whitespace | 2.34 | 3.58 | 3.51 | 3.69 simdjson-bigint |  | 1.85 yyjson-raw |
| small_containers | 1.02 | 3.25 | 3.27 | 2.40 yyjson |  | 2.25 yyjson-raw |
| array_flat | 1.68 | 2.81 | 2.85 | 2.85 yyjson |  |  |
| object_flat | 1.20 | 16.5 | 21.1 | 4.77 simdjson-bigint |  |  |
| records | 1.73 | 4.91 | 5.21 | 0.253 python-exact | 3.50 simdjson | 2.71 yyjson-raw |
| nested_100 | 1.000 | 3.21 | 3.37 | 4.65 yyjson |  | 4.55 yyjson-raw |
| integers | 1.47 | 3.96 | 3.86 | 2.09 yyjson |  | 2.77 yyjson-raw |
| decimals_17 | 7.35 | 19.7 | 19.6 | 0.107 python-exact | 1.90 simdjson-bigint | 1.98 yyjson-raw |
| exponents | 5.27 | 14.0 | 14.2 | 0.0977 python-exact | 1.27 yyjson | 1.98 yyjson-raw |
| integers_20_to_40 | 4.20 | 66.9 | 66.1 | 0.260 python-exact | 0.895 yyjson | 1.24 yyjson-raw |
| decimals_1000 | 16.4 | 801 | 779 | 0.0689 python-exact | 1.02 rapidjson | 1.18 yyjson-raw |
| documents_100k | 1.17 | 3.91 | 4.08 | 0.245 lean-core | 4.09 simdjson | 3.18 yyjson-raw |
| lines_1KB | 1.44 | 4.37 | 4.62 | 0.302 python-exact | 3.59 simdjson | 2.83 yyjson-raw |
| size_1KB | 1.56 | 4.79 | 4.99 | 0.291 python-exact | 4.94 yyjson | 4.92 yyjson-raw |
| size_100KB | 1.65 | 4.55 | 4.83 | 0.310 python-exact | 4.48 yyjson | 4.32 yyjson-raw |
| size_10MB | 1.69 | 5.08 | 5.33 | 0.221 python-exact | 3.52 simdjson-bigint | 2.77 yyjson-raw |
| twitter | 1.67 | 5.51 | 5.93 | 5.75 simdjson-bigint |  | 4.00 yyjson-raw |
| citm_catalog | 2.16 | 4.67 | 4.76 | 4.35 simdjson |  | 2.94 yyjson-raw |
| canada | 6.58 | 18.3 | 18.3 | 0.105 python-exact | 1.96 simdjson | 2.18 yyjson-raw |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 314 | 708 | 745 | 11535 | 11622 | 4062 | 4001 | 9757 | 1384 | 468 ~ | 310 | 7072 | 7124 | 6906 | 1570 | 1564 | 314 |
| strings_escapes | 131 | 132 | 132 | 921 | 920 | 319 | 319 | 454 | 490 | 344 | 171 | 275 | 276 | 271 | 186 | 187 | 131 |
| strings_unicode_escapes | 108 | 207 | 208 | 1289 | 1278 | 1008 | 1009 | 408 | 427 | 412 | 255 | 445 | 442 | 441 | 613 | 601 | 103 |
| strings_non_ascii | 258 | 426 | 431 | 6235 | 6184 | 2368 | 2355 | 8773 | 1341 | 462 | 315 | 1304 | 1368 | 1273 | 801 | 790 | 259 |
| whitespace | 321 | 713 | 819 | 2413 | 2403 | 1726 | 1416 | 1402 | 1647 | 1399 | 382 | 1096 | 1111 | 861 | 369 | 368 | 327 |
| small_containers | 45.6 | 48.5 | 69.0 | 190 | 189 | 218 | 148 | 165 | 154 | 159 | 35.0 ~ | 56.6 | 56.3 | 42.5 | 18.1 p | 18.3 p | 45.3 |
| array_flat | 107 | 171 | 187 | 341 | 343 | 557 | 558 | 382 | 325 | 384 | 137 | 304 | 302 | 308 | 59.6 | 59.5 | 100 |
| object_flat | 41.9 | 50.5 | 158 | 2401 | 2405 | 2004 | 2005 | 750 | 673 | 342 | 40.6 | 64.1 ~ | 63.9 ~ | 64.7 ~ | 111 p | 112 p | 33.0 |
| records | 90.4 | 156 | 136 | 1027 r | 1027 r | 910 r | 602 r | 460 r | 462 r | 334 r | 85.4 r | 176 r | 179 r | 152 r | 72.1 r p | 64.0 p | 85.4 |
| nested_100 | 54.2 | 55.7 | 76.9 | 312 | 311 | 360 | 348 | 159 | 152 | 159 | 37.8 | 38.9 | 38.9 | 34.1 | 16.5 p | 16.5 p | 52.3 |
| integers | 82.3 | 131 | 138 | 493 | 497 | 459 | 196 | 404 ~ | 403 | 365 | 95.1 | 326 | 319 | 105 | 43.9 | 44.3 | 84.5 |
| decimals_17 | 39.5 | 325 | 326 ~ | 1359 r | 1359 r | 1286 r | 238 r | 850 R | 830 R | 352 r | 119 r | 688 R | 471 r | 172 r | 81.9 r | 58.1 p | 39.7 |
| exponents | 31.9 | 170 | 190 | 555 r | 548 r | 597 r | 83.9 r | 561 R | 549 R | 317 r | 60.1 r | 430 R | 279 r | 132 r | 37.9 r | 32.0 p | 31.5 |
| integers_20_to_40 | 16.3 | 62.4 | 70.3 | rejected | 290 r | 993 r | 377 r | 891 R | 853 R | 397 r | 143 r | 972 R | 369 r | 150 r | 164 | 168 | 16.5 |
| decimals_1000 | 5.39 | 86.5 | 86.5 | 1509 r | 1512 r | 3708 r | 755 r | 4392 R | 3698 R | 2049 r | 234 r | 3219 R | 1880 r | 565 r | 856 r | 293 | 5.54 |
| documents_100k | 81.2 | 97.7 | 109 | 1059 r | 1058 r | 892 r | 561 r | 323 r | 325 r | 259 r | 89.4 r | 243 r | 251 r | 201 r | 45.4 r | 31.7 | 79.2 |
| lines_1KB | 91.0 | 132 | 123 | 970 r | 969 r | 873 r | 578 r | 427 r | 430 r | 322 r | 95.6 r | 211 r | 214 r | 181 r | 73.3 r | 63.4 | 86.6 |
| size_1KB | 90.7 | 141 | 125 | 1461 r | 1463 r | 1479 r | 793 r | 580 r | 529 r | 369 r | 97.6 r | 263 r | 269 r | 218 r | 75.0 r ~ | 64.3 | 86.6 |
| size_100KB | 95.1 | 157 | 132 | 1157 r | 1164 r | 1188 r | 708 r | 475 r | 475 r | 332 r | 90.9 r | 186 r | 188 r | 161 r | 83.1 r | 69.8 | 89.9 |
| size_10MB | 83.8 | 144 | 133 | 1007 r | 1004 r | 906 r | 600 r | 450 r | 450 r | 331 r | 74.6 r | 156 r | 158 r | 136 r | 65.9 r p | 58.2 p | 80.0 |
| twitter | 161 | 273 | 267 | 3939 | 3967 | 3031 | 2493 | 819 | 1104 | 431 | 166 ~ | 322 | 324 | 300 | 167 | 166 | 148 |
| citm_catalog | 259 | 558 | 525 | 4029 | 4033 | 3098 | 2035 | 1951 | 2164 | 1308 | 223 | 616 | 621 | 534 | 185 | 181 | 255 |
| canada | 41.1 | 274 | 314 | 1228 r ~ | 1235 r | 1267 r | 236 r | 958 R | 889 R | 383 r | 97.4 r | 440 R | 360 r | 148 r | 68.3 r | 50.5 | 41.0 |

| `read-use` | new-tree : baseline | new-document : baseline | new-document : core | exact : new-document | rounding : new-document | text : new-document |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.25 | 2.37 | 2.37 | 15.6 simdjson-bigint |  |  |
| strings_escapes | 1.00 | 1.01 | 1.00 | 6.99 simdjson |  |  |
| strings_unicode_escapes | 1.93 | 1.94 | 2.01 | 6.19 simdjson |  |  |
| strings_non_ascii | 1.65 | 1.67 | 1.66 | 20.4 rapidjson |  |  |
| whitespace | 2.22 | 2.55 | 2.51 | 2.94 simdjson |  |  |
| small_containers | 1.06 | 1.51 | 1.52 | 3.16 yyjson |  |  |
| array_flat | 1.60 | 1.74 | 1.86 | 2.99 yyjson-raw |  |  |
| object_flat | 1.21 | 3.78 | 4.81 | 15.2 simdjson-bigint |  |  |
| records | 1.72 | 1.50 | 1.59 | 0.630 lean-core | 7.57 simdjson |  |
| nested_100 | 1.03 | 1.42 | 1.47 | 4.68 yyjson |  |  |
| integers | 1.59 | 1.68 | 1.63 | 3.59 simdjson-bigint |  |  |
| decimals_17 | 8.24 | 8.25 | 8.20 | 0.178 python-exact | 4.17 simdjson |  |
| exponents | 5.33 | 5.95 | 6.02 | 0.169 python-exact | 3.14 yyjson |  |
| integers_20_to_40 | 3.82 | 4.31 | 4.26 | 2.38 python-exact | 14.1 yyjson |  |
| decimals_1000 | 16.1 | 16.1 | 15.6 | 3.39 python-exact | 50.8 rapidjson |  |
| documents_100k | 1.20 | 1.34 | 1.37 | 0.728 lean-core | 9.73 simdjson |  |
| lines_1KB | 1.45 | 1.35 | 1.42 | 0.705 lean-core | 7.89 simdjson |  |
| size_1KB | 1.56 | 1.38 | 1.44 | 0.694 lean-core | 11.8 yyjson |  |
| size_100KB | 1.65 | 1.39 | 1.47 | 0.680 lean-core | 8.99 yyjson |  |
| size_10MB | 1.72 | 1.59 | 1.67 | 0.600 lean-core | 7.55 simdjson |  |
| twitter | 1.70 | 1.66 | 1.80 | 14.8 simdjson-bigint |  |  |
| citm_catalog | 2.16 | 2.03 | 2.06 | 7.69 simdjson-bigint |  |  |
| canada | 6.67 | 7.63 | 7.66 | 0.161 python-exact | 4.04 yyjson |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:baseline | ours:new-document | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 82.0 | 141 | 753 | 757 | 657 | 340 | 339 | 274 | 78.5 | 376 ~ | 374 | 387 | 84.3 p | 78.0 |
| documents_100k | 78.1 | 123 | 1098 | 1092 | 720 | 269 | 274 | 221 | 84.7 | 445 | 462 | 472 | 57.7 | 75.0 |
| lines_1KB | 81.9 | 133 | 798 | 796 | 661 | 324 | 323 | 258 | 85.9 | 401 | 405 | 407 | 101 | 78.0 |
| size_1KB | 79.9 | 141 | 1270 | 1285 | 1107 | 411 | 392 | 300 | 91.9 | 539 | 542 | 542 | 105 | 78.2 |
| size_100KB | 85.0 | 142 | 917 | 915 | 782 | 357 | 355 | 280 | 83.3 | 381 | 383 | 388 | 110 | 80.5 |
| size_10MB | 77.5 | 136 | 746 | 747 | 637 | 336 | 333 | 264 | 69.9 | 371 | 369 | 379 | 69.6 p | 74.1 |
| canada | 15.2 | 59.8 | 1443 | 1468 | 1370 | 1012 | 944 | 392 | 98.4 | 1002 | 583 | 972 |  | 15.3 |

| `read-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 1.72 | 1.81 | 5.36 simdjson-bigint |
| documents_100k | 1.58 | 1.64 | 8.90 simdjson |
| lines_1KB | 1.62 | 1.70 | 6.00 simdjson |
| size_1KB | 1.76 | 1.80 | 9.13 simdjson-bigint |
| size_100KB | 1.66 | 1.76 | 6.48 simdjson |
| size_10MB | 1.75 | 1.83 | 5.49 simdjson-bigint |
| canada | 3.94 | 3.91 | 24.5 simdjson-bigint |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 42.3 | 50.6 | 503 | 4792 ~ | 4663 | 2199 | 2180 | 773 | 700 | 342 | 42.1 | 60.1 ~ | 59.8 ~ | 60.2 ~ | 162 p | 162 p | 33.1 |
| records | 96.1 | 160 | 463 | 4128 | 4121 | 1244 | 1239 | 540 | 544 | 388 | 91.0 | 193 | 195 | 167 | 143 p | 120 p | 91.0 |
| documents_100k | 90.3 | 106 | 226 | 2353 | 2395 | 1006 | 993 | 319 | 314 | 250 | 89.5 | 209 | 216 ~ | 184 | 62.8 | 40.8 | 87.4 |
| lines_1KB | 97.0 | 140 | 386 | 4441 | 4450 | 1191 | 1183 | 494 | 494 | 348 | 103 | 218 | 221 | 191 | 153 | 124 | 92.5 |
| size_1KB | 96.3 | 149 | 413 | 5428 | 5459 | 2220 | 2207 | 645 | 590 | 386 | 106 | 267 | 273 | 230 | 161 | 129 | 91.5 |
| size_100KB | 100 | 166 | 460 | 7246 | 7245 | 2053 | 1981 | 561 | 556 | 378 | 97.6 | 197 | 199 | 170 | 186 | 144 | 95.2 |
| size_10MB | 89.7 | 152 | 459 | 5989 | 5993 | 1271 | 1266 | 531 | 533 | 370 | 79.6 ~ | 171 | 173 | 149 | 119 p | 101 p | 85.8 |
| twitter | 168 | 279 | 915 | 8376 | 8401 | 3707 | 3667 | 871 | 1200 | 482 | 167 | 332 | 335 | 311 | 250 | 247 | 155 |
| citm_catalog | 268 | 582 | 1253 | 9178 | 9118 | 3757 | 3722 | 2188 | 2475 | 1436 | 237 | 669 | 677 | 570 | 295 p | 297 p | 263 |

| `lookup` | new-tree : baseline | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: | --: |
| object_flat | 1.20 | 11.9 | 15.2 | 9.53 simdjson |
| records | 1.67 | 4.82 | 5.09 | 8.91 simdjson |
| documents_100k | 1.17 | 2.50 | 2.58 | 10.6 simdjson-bigint |
| lines_1KB | 1.44 | 3.98 | 4.17 | 11.5 simdjson-bigint |
| size_1KB | 1.55 | 4.29 | 4.52 | 13.2 simdjson-bigint |
| size_100KB | 1.65 | 4.58 | 4.83 | 15.8 simdjson |
| size_10MB | 1.69 | 5.11 | 5.35 | 13.1 simdjson-bigint |
| twitter | 1.66 | 5.45 | 5.91 | 9.18 simdjson-bigint |
| citm_catalog | 2.17 | 4.68 | 4.76 | 7.32 simdjson |

### `write`: write a tree compactly

| MB/s | ours:baseline | ours:new-tree | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 964 | 942 | 8856 | 8896 | 29581 | 28210 | 13405 | 13774 ~ | 13773 | 355 | 4313 | 4443 | 4459 | 457 | 965 |
| strings_escapes | 190 ~ | 256 | 574 | 571 | 544 | 545 | 486 | 486 | 485 | 239 | 534 | 553 | 546 | 222 | 193 |
| strings_unicode_escapes | 2088 | 2247 | 25737 | 25503 | 1316 | 1322 | 17110 ~ | 15235 ~ | 17713 ~ | 843 | 9290 | 9347 | 9317 | 1398 | 2097 |
| strings_non_ascii | 872 | 895 | 8363 | 8338 | 26029 | 25916 | 11146 ~ | 9547 ~ | 8538 ~ | 619 | 4143 | 4087 | 4106 | 813 | 883 |
| whitespace | 926 | 2282 | 4860 | 4880 | 8864 | 8461 t | 5034 | 5015 | 5035 | 4447 | 5865 | 5797 | 5897 t | 2886 | 880 |
| small_containers | 53.4 | 102 | 354 | 351 | 593 | 570 t | 298 | 297 | 296 | 249 | 259 | 258 | 261 t | 82.7 | 53.0 |
| array_flat | 125 | 309 | 633 | 638 | 1736 | 1746 | 579 | 583 | 583 | 508 | 785 | 786 | 776 | 401 | 106 |
| object_flat | 161 ~ | 561 | 2358 | 2349 | 4763 | 4749 | 1160 | 1171 | 1177 | 304 | 1004 | 978 | 1003 | 342 | 139 |
| records | 132 | 264 | 1126 r | 1128 r | 1567 r | 2116 t | 530 r | 574 r | 544 r ~ | 364 r | 850 r | 833 r | 881 t | 181 r | 133 |
| nested_100 | 73.5 | 129 | 1013 | 1017 | 1524 | 1519 t | 332 | 339 | 331 | 253 | 179 | 179 | 172 t | 61.1 | 73.1 |
| integers | 56.9 | 143 | 1059 | 1058 | 2719 | 2392 t | 649 | 645 | 651 | 462 | 666 | 666 | 1448 t | 249 | 56.6 |
| decimals_17 | 73.4 | 106 | 1000 r | 997 r | 1142 r | 11544 t ~ | 356 R | 356 R | 355 r | 394 r | 1497 R | 1506 r | 5786 t | 83.2 r | 71.5 |
| exponents | 0.590 | 73.5 | 592 r | 590 r | 528 r | 5468 t | 197 R | 197 R | 229 r | 217 r | 577 R | 770 r | 3190 t | 34.3 r | 0.606 |
| integers_20_to_40 | 7.59 | 93.0 | rejected | 3327 t | 1663 r | 6677 t | 467 R | 467 R | 468 r | 587 r | 2570 R | 2570 r | 5544 t | 583 | 7.71 |
| decimals_1000 | 2.07 | 82.6 | 64311 r | 64494 r | 76825 r | 30985 t | 24193 R | 24306 R | 24227 r | 23490 r | 64424 R | 65867 r | 30070 t | 4441 r | 2.08 |
| documents_100k | 116 | 246 | 646 r | 655 r | 1314 r | 1612 t | 513 r | 492 r ~ | 511 r | 289 r | 769 r | 762 r | 773 t | 56.8 r | 115 |
| lines_1KB | 127 | 260 | 959 r | 941 r | 1434 r | 1874 t | 453 r | 490 r ~ | 495 r | 327 r | 666 r | 659 r | 682 t | 128 r | 127 |
| size_1KB | 130 | 267 | 1455 r | 1455 r | 2472 r | 3129 t | 679 r ~ | 549 r ~ | 531 r ~ | 394 r | 1033 r | 998 r | 1148 t | 141 r | 130 |
| size_100KB | 134 | 268 | 1287 r | 1294 r | 2066 r | 2653 t | 561 r ~ | 616 r ~ | 556 r ~ | 375 r | 932 r | 911 r | 997 t | 179 r | 135 |
| size_10MB | 127 | 262 | 1021 r | 1021 r | 1557 r | 2076 t | 542 r | 546 r | 541 r | 358 r | 779 r | 767 r | 796 t | 179 r | 128 |
| twitter | 452 | 727 | 4640 | 4810 | 7819 | 7884 t | 1171 ~ | 1189 ~ | 1265 ~ | 746 | 2181 | 2196 | 2219 t | 520 | 456 |
| citm_catalog | 623 | 1121 | 6502 | 6492 | 12411 | 13576 t | 2724 ~ | 2770 ~ | 2783 ~ | 1873 | 4368 | 4339 | 4790 t | 795 | 631 |
| canada | 76.7 | 115 | 1163 r | 1163 r | 1329 r | 7333 t | 427 R | 427 R | 425 r | 423 r | 1097 R | 1131 r | 2582 t | 80.0 r | 75.0 |

| `write` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.978 | 0.977 | 31.4 yyjson |  |  |
| strings_escapes | 1.35 | 1.32 | 2.25 simdjson |  |  |
| strings_unicode_escapes | 1.08 | 1.07 | 11.5 simdjson |  |  |
| strings_non_ascii | 1.03 | 1.01 | 29.1 yyjson |  |  |
| whitespace | 2.46 | 2.59 | 3.88 yyjson |  | 3.71 yyjson-raw |
| small_containers | 1.90 | 1.92 | 5.83 yyjson |  | 5.61 yyjson-raw |
| array_flat | 2.48 | 2.91 | 5.65 yyjson-raw |  |  |
| object_flat | 3.49 | 4.04 | 8.49 yyjson |  |  |
| records | 2.01 | 1.98 | 0.504 lean-core | 5.93 yyjson | 8.01 yyjson-raw |
| nested_100 | 1.75 | 1.76 | 11.9 yyjson |  | 11.8 yyjson-raw |
| integers | 2.51 | 2.53 | 19.0 yyjson |  | 16.7 yyjson-raw |
| decimals_17 | 1.45 | 1.49 | 0.673 lean-core | 14.2 serde-roundtrip | 109 yyjson-raw |
| exponents | 125 | 121 | 0.00824 lean-core | 10.5 serde-roundtrip | 74.4 yyjson-raw |
| integers_20_to_40 | 12.2 | 12.1 | 6.27 python | 27.6 serde | 71.8 yyjson-raw |
| decimals_1000 | 39.9 | 39.6 | 0.0252 lean-core | 930 yyjson | 375 yyjson-raw |
| documents_100k | 2.12 | 2.14 | 0.468 lean-core | 5.34 yyjson | 6.54 yyjson-raw |
| lines_1KB | 2.05 | 2.04 | 0.490 lean-core | 5.53 yyjson | 7.22 yyjson-raw |
| size_1KB | 2.05 | 2.06 | 0.486 lean-core | 9.28 yyjson | 11.7 yyjson-raw |
| size_100KB | 2.00 | 1.99 | 0.503 lean-core | 7.70 yyjson | 9.89 yyjson-raw |
| size_10MB | 2.07 | 2.05 | 0.489 lean-core | 5.94 yyjson | 7.92 yyjson-raw |
| twitter | 1.61 | 1.59 | 10.8 yyjson |  | 10.9 yyjson-raw |
| citm_catalog | 1.80 | 1.78 | 11.1 yyjson |  | 12.1 yyjson-raw |
| canada | 1.51 | 1.54 | 0.650 lean-core | 11.5 yyjson | 63.5 yyjson-raw |

### `write-indented`: write a tree with indentation

| MB/s | ours:baseline | ours:new-tree | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 484 | 838 | 8905 | 8899 | 29376 | 29517 | 14493 ~ | 14410 ~ | 14440 ~ | 355 | 4372 | 4430 | 4414 | 452 | 489 |
| strings_escapes | 144 ~ | 255 | 573 | 568 | 550 | 550 | 483 | 483 | 482 | 238 | 533 | 551 | 530 | 223 | 146 |
| strings_unicode_escapes | 661 | 1973 | 24820 | 24483 | 1287 | 1272 | 14065 ~ | 16431 ~ | 16078 ~ | 841 | 8751 | 9130 | 9133 | 1381 | 668 |
| strings_non_ascii | 397 | 797 | 8177 | 8185 | 25290 ~ | 25140 | 8906 ~ | 9196 ~ | 8401 | 620 | 3033 ~ | 4024 | 4056 | 809 | 401 |
| whitespace | 229 | 1441 | 4216 | 4210 | 8106 | 7506 t | 3716 | 3727 | 3720 | 3133 | 4727 | 4644 | 4800 t | 2947 | 229 |
| small_containers | 7.09 | 64.3 | 242 | 241 | 484 | 472 t | 216 | 216 | 217 | 166 | 189 | 189 | 186 t | 73.3 | 7.36 |
| array_flat | 28.1 | 192 | 511 | 514 | 1434 | 1438 | 438 | 437 | 438 | 375 | 623 | 627 | 620 | 406 | 27.5 |
| object_flat | 25.8 | 351 | 1818 | 1819 | 3875 | 3854 | 1008 | 989 | 991 | 292 | 889 | 887 | 886 | 354 | 26.4 |
| records | 17.1 | 195 | 851 r | 843 r | 1373 r | 1754 t | 476 r ~ | 434 r ~ | 496 r ~ | 305 r | 611 r | 609 r | 644 t | 174 r | 17.9 |
| nested_100 | 2.75 | 15.6 | 49.8 | 49.7 | 111 | 110 t | 118 | 119 | 119 | 62.9 | 20.2 | 20.3 | 19.8 t | 36.4 | 2.92 |
| integers | 23.4 | 102 | 771 | 765 | 2053 | 1932 t | 525 | 526 | 526 | 339 | 523 | 518 | 903 t | 250 | 23.4 |
| decimals_17 | 46.6 | 99.0 | 915 r | 917 r | 1088 r | 9049 t | 348 R | 347 R | 346 r | 350 r | 1276 R | 1284 r | 3672 t | 82.4 r | 46.7 |
| exponents | 0.585 | 66.9 | 532 r | 533 r | 507 r | 4488 t | 192 R | 192 R | 221 r | 195 r | 505 R | 654 r ~ | 1901 t | 34.5 r | 0.596 |
| integers_20_to_40 | 7.31 | 88.4 | rejected | 2564 t | 1599 r | 6017 t | 466 R | 464 R | 465 r | 534 r | 2124 R | 2128 r | 3992 t | 583 | 7.48 |
| decimals_1000 | 2.06 | 82.2 | 54045 r | 54016 r | 76683 r | 30817 t | 22523 R | 23068 R | 22881 r | 21009 r | 58294 R | 58731 r | 29572 t | 4426 r | 2.08 |
| documents_100k | 17.6 | 181 | 562 r | 565 r | 1188 r | 1461 t | 453 r | 464 r | 462 r | 255 r | 604 r | 607 r | 646 t | 51.2 r | 18.4 |
| lines_1KB | 16.5 | 189 | 742 r ~ | 744 r | 1265 r | 1581 t | 426 r | 429 r | 433 r | 281 r | 515 r | 512 r | 545 t | 117 r | 17.2 |
| size_1KB | 16.5 | 195 | 1005 r ~ | 1048 r | 2123 r | 2307 t | 513 r ~ | 533 r ~ | 570 r | 321 r | 702 r | 693 r | 730 t | 132 r | 17.3 |
| size_100KB | 17.4 | 196 | 942 r | 929 r | 1523 r | 1987 t | 435 r | 505 r ~ | 507 r | 317 r | 645 r | 640 r | 680 t | 173 r | 18.1 |
| size_10MB | 16.6 | 194 | 738 r | 746 r | 1359 r | 1735 t | 483 r | 491 r | 497 r | 300 r | 589 r | 585 r | 620 t | 172 r | 17.7 |
| twitter | 51.3 | 509 | 3016 | 2912 | 5262 | 5258 t | 1342 ~ | 1543 ~ | 1435 | 659 | 1499 | 1486 | 1509 t | 444 | 53.2 |
| citm_catalog | 69.2 | 602 | 3270 | 3219 | 7424 | 7526 t | 2738 | 2706 ~ | 2688 | 1417 | 1817 | 1813 | 1900 t | 609 | 72.5 |
| canada | 30.2 | 86.6 | 775 r | 774 r | 1061 r | 2834 t | 395 R | 394 R | 394 r | 324 r | 512 R | 527 r | 643 t | 76.5 r | 31.1 |

| `write-indented` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 1.73 | 1.71 | 35.2 yyjson-raw |  |  |
| strings_escapes | 1.78 | 1.75 | 2.25 simdjson |  |  |
| strings_unicode_escapes | 2.99 | 2.95 | 12.6 simdjson |  |  |
| strings_non_ascii | 2.01 | 1.99 | 31.7 yyjson |  |  |
| whitespace | 6.28 | 6.28 | 5.63 yyjson |  | 5.21 yyjson-raw |
| small_containers | 9.07 | 8.74 | 7.52 yyjson |  | 7.34 yyjson-raw |
| array_flat | 6.83 | 6.96 | 7.50 yyjson-raw |  |  |
| object_flat | 13.6 | 13.3 | 11.0 yyjson |  |  |
| records | 11.4 | 10.9 | 0.0921 lean-core | 7.04 yyjson | 9.00 yyjson-raw |
| nested_100 | 5.69 | 5.36 | 7.61 rapidjson-strict |  | 7.02 yyjson-raw |
| integers | 4.36 | 4.37 | 20.1 yyjson |  | 18.9 yyjson-raw |
| decimals_17 | 2.12 | 2.12 | 0.472 lean-core | 13.0 serde-roundtrip | 91.4 yyjson-raw |
| exponents | 114 | 112 | 0.00891 lean-core | 9.77 serde-roundtrip | 67.1 yyjson-raw |
| integers_20_to_40 | 12.1 | 11.8 | 6.60 python | 24.1 serde-roundtrip | 68.1 yyjson-raw |
| decimals_1000 | 39.9 | 39.5 | 0.0253 lean-core | 933 yyjson | 375 yyjson-raw |
| documents_100k | 10.3 | 9.86 | 0.101 lean-core | 6.56 yyjson | 8.07 yyjson-raw |
| lines_1KB | 11.4 | 11.0 | 0.0909 lean-core | 6.69 yyjson | 8.36 yyjson-raw |
| size_1KB | 11.8 | 11.3 | 0.0885 lean-core | 10.9 yyjson | 11.8 yyjson-raw |
| size_100KB | 11.2 | 10.8 | 0.0927 lean-core | 7.78 yyjson | 10.2 yyjson-raw |
| size_10MB | 11.7 | 11.0 | 0.0911 lean-core | 6.99 yyjson | 8.93 yyjson-raw |
| twitter | 9.93 | 9.57 | 10.3 yyjson |  | 10.3 yyjson-raw |
| citm_catalog | 8.71 | 8.30 | 12.3 yyjson |  | 12.5 yyjson-raw |
| canada | 2.87 | 2.78 | 0.360 lean-core | 12.3 yyjson | 32.7 yyjson-raw |

### `write-typed`: write a value of a given type

| MB/s | ours:baseline | ours:new-document | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 67.9 | 42.8 | 1872 | 1869 | 988 | 576 ~ | 587 ~ | 689 ~ | 122 | 1089 | 1015 | 1087 | 140 | 68.5 |
| documents_100k | 64.2 | 42.0 | 1364 | 1373 | 804 | 597 | 594 | 626 | 146 | 1046 | 992 | 1028 | 53.5 | 64.6 |
| lines_1KB | 67.0 | 42.1 | 1783 | 1780 | 882 | 525 | 506 ~ | 524 ~ | 139 | 953 | 900 | 955 | 108 | 67.0 |
| size_1KB | 66.4 | 42.5 | 2731 | 2737 | 1400 | 588 ~ | 619 ~ | 556 ~ | 155 | 1312 | 1256 | 1312 | 119 | 66.2 |
| size_100KB | 70.1 | 42.4 | 2587 | 2577 | 1168 | 728 ~ | 612 ~ | 637 ~ | 134 | 1171 | 1079 | 1158 | 147 | 70.0 |
| size_10MB | 64.8 | 42.6 | 1530 | 1535 | 889 | 569 | 604 | 574 | 102 | 1089 | 1020 | 1085 | 127 | 64.5 |
| canada | 43.5 | 7.15 | 1301 | 1300 | 1043 | 455 | 456 | 452 | 267 | 1422 | 1480 ~ | 1428 |  | 42.7 |

| `write-typed` | new-document : baseline | new-document : core | fastest : new-document |
| --- | --: | --: | --: |
| records | 0.630 | 0.625 | 43.8 simdjson |
| documents_100k | 0.653 | 0.649 | 32.7 simdjson-bigint |
| lines_1KB | 0.628 | 0.628 | 42.4 simdjson |
| size_1KB | 0.640 | 0.642 | 64.4 simdjson-bigint |
| size_100KB | 0.605 | 0.605 | 61.1 simdjson |
| size_10MB | 0.658 | 0.661 | 36.0 simdjson-bigint |
| canada | 0.164 | 0.167 | 207 serde-roundtrip |

### `update`: read, replace one string at a known place, write

| MB/s | ours:baseline | ours:new-tree | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 33.9 | 46.4 | 1029 | 1029 | 466 | 440 | 265 | 39.3 | 59.4 ~ | 59.4 | 59.6 ~ | 110 p | 27.9 |
| records | 56.2 | 99.7 | 510 r | 539 t | 289 r ~ | 262 r | 219 r | 72.8 r | 155 r | 155 r | 139 t | 78.8 r p | 54.8 |
| documents_100k | 48.3 | 71.2 | 437 r | 463 t | 194 r | 190 r | 168 r | 67.4 r | 166 r | 173 r | 157 t | 28.3 r | 46.5 |
| lines_1KB | 54.5 | 88.4 | 476 r | 499 t | 251 r | 247 r | 200 r | 76.6 r | 167 r | 166 r | 155 t | 67.4 r | 52.7 |
| size_1KB | 54.5 | 93.1 | 797 r | 811 t | 283 r | 300 r ~ | 221 r | 82.4 r | 169 r | 170 r | 150 t | 72.4 r | 52.9 |
| size_100KB | 56.9 | 101 | 597 r | 640 t | 289 r | 271 r | 219 r ~ | 76.7 r | 160 r | 161 r | 147 t | 90.5 r | 55.6 |
| size_10MB | 53.7 | 96.0 | 471 r | 495 t | 265 r | 274 r | 225 r | 64.9 r | 140 r | 141 r | 126 t | 70.4 r p | 52.6 |
| twitter | 121 | 211 | 1634 | 1586 t | 507 | 577 ~ | 337 | 134 | 308 | 308 | 290 t | 165 | 115 |
| citm_catalog | 184 | 365 | 2326 | 2250 t | 1184 ~ | 1391 ~ | 930 | 210 | 594 | 593 | 513 t | 212 | 182 |

| `update` | new-tree : baseline | new-tree : core | exact : new-tree | rounding : new-tree | text : new-tree |
| --- | --: | --: | --: | --: | --: |
| object_flat | 1.37 | 1.67 | 22.2 yyjson |  |  |
| records | 1.77 | 1.82 | 0.550 lean-core | 5.11 yyjson | 5.41 yyjson-raw |
| documents_100k | 1.48 | 1.53 | 0.652 lean-core | 6.13 yyjson | 6.49 yyjson-raw |
| lines_1KB | 1.62 | 1.68 | 0.596 lean-core | 5.39 yyjson | 5.65 yyjson-raw |
| size_1KB | 1.71 | 1.76 | 0.568 lean-core | 8.56 yyjson | 8.71 yyjson-raw |
| size_100KB | 1.77 | 1.81 | 0.551 lean-core | 5.92 yyjson | 6.34 yyjson-raw |
| size_10MB | 1.79 | 1.83 | 0.548 lean-core | 4.91 yyjson | 5.16 yyjson-raw |
| twitter | 1.75 | 1.84 | 7.74 yyjson |  | 7.51 yyjson-raw |
| citm_catalog | 1.98 | 2.00 | 6.38 yyjson |  | 6.17 yyjson-raw |

### `line-reader`: JSON Lines from a file: `LineReader` gets blocks of 64 KB; every document is freed

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 227 |
| lines_1KB | 289 |

### `fold-lines`: JSON Lines from a file: `Doc.foldLines`, which reads byte by byte to give each line at once

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 34.6 |
| lines_1KB | 37.7 |

### `fold-lines-blocks`: JSON Lines from a file: `Doc.foldLines` with `blocks := true`, which reads blocks of 64 KB

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 223 |
| lines_1KB | 288 |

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
| size_1KB | 11 | 0 | 11 |
| size_100KB | 1,027 | 0 | 951 |
| size_10MB | 101,870 | 0 | 93,590 |
| documents_100k | 103,973 | 0 | 96,027 |
| lines_1KB | 43,921 | 0 | 40,563 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.27 | 0.98 |  | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 |  | 1.27 |
| strings_unicode_escapes | 0.40 | 0.40 |  | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 |  | 0.40 |
| strings_non_ascii | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| whitespace | 0.09 | 0.09 |  | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 |  | 0.09 |
| small_containers | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| array_flat | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| object_flat | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| records | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| nested_100 | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| integers | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| decimals_17 | 1.00 | 1.00 |  | 0.96 | 0.96 | 0.96 | 1.00 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 1.00 | 0.96 |  | 1.00 |
| exponents | 8.49 | 1.06 |  | 1.04 | 1.04 | 1.01 | 1.00 | 1.33 | 1.33 | 1.01 | 1.05 | 1.37 | 1.04 | 1.05 | 1.05 |  | 8.49 |
| integers_20_to_40 | 1.00 | 1.00 |  |  | 1.00 | 0.69 | 1.00 | 0.69 | 0.69 | 0.69 | 0.72 | 0.72 | 0.72 | 1.00 | 1.00 |  | 1.00 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 |  | 1.00 |
| documents_100k | 0.99 | 0.99 |  | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 |  | 0.99 |
| lines_1KB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_1KB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_100KB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_10MB | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| twitter | 0.74 | 0.74 |  | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |  | 0.74 |
| citm_catalog | 0.29 | 0.29 |  | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |  | 0.29 |
| canada | 1.00 | 1.00 |  | 0.93 | 0.93 | 0.93 | 1.00 | 0.91 | 0.91 | 0.93 | 0.93 | 0.92 | 0.93 | 1.00 | 0.93 |  | 1.00 |

### Length of the output of `write-indented`, for each byte of input

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.28 | 0.98 |  | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.98 | 0.98 | 0.98 | 0.99 |  | 1.28 |
| strings_unicode_escapes | 0.41 | 0.41 |  | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 |  | 0.41 |
| strings_non_ascii | 1.00 | 1.01 |  | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 |  | 1.00 |
| whitespace | 0.14 | 0.16 |  | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.16 | 0.16 | 0.16 | 0.20 |  | 0.14 |
| small_containers | 1.44 | 2.72 |  | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 2.72 | 2.72 | 2.72 | 3.93 |  | 1.44 |
| array_flat | 1.38 | 1.56 |  | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.56 | 1.56 | 1.56 | 1.94 |  | 1.38 |
| object_flat | 1.15 | 1.20 |  | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.20 | 1.20 | 1.20 | 1.30 |  | 1.15 |
| records | 1.23 | 1.55 |  | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.55 | 1.55 | 1.55 | 1.93 |  | 1.23 |
| nested_100 | 7.47 | 51.38 |  | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 51.38 | 51.38 | 51.38 | 101.13 |  | 7.47 |
| integers | 1.37 | 1.56 |  | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.56 | 1.56 | 1.56 | 1.93 |  | 1.37 |
| decimals_17 | 1.10 | 1.15 |  | 1.22 | 1.22 | 1.22 | 1.26 | 1.22 | 1.22 | 1.22 | 1.22 | 1.12 | 1.12 | 1.15 | 1.22 |  | 1.10 |
| exponents | 8.69 | 1.35 |  | 1.54 | 1.54 | 1.50 | 1.49 | 1.82 | 1.82 | 1.51 | 1.54 | 1.66 | 1.34 | 1.35 | 1.54 |  | 8.69 |
| integers_20_to_40 | 1.06 | 1.10 |  |  | 1.16 | 0.85 | 1.16 | 0.85 | 0.85 | 0.85 | 0.88 | 0.81 | 0.81 | 1.10 | 1.16 |  | 1.06 |
| decimals_1000 | 1.00 | 1.00 |  | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 |  | 1.00 |
| documents_100k | 1.15 | 1.33 |  | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.33 | 1.33 | 1.33 | 1.52 |  | 1.15 |
| lines_1KB | 1.24 | 1.56 |  | 1.97 | 1.97 | 1.96 | 1.96 | 1.96 | 1.96 | 1.96 | 1.96 | 1.56 | 1.56 | 1.56 | 1.96 |  | 1.24 |
| size_1KB | 1.24 | 1.57 |  | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.57 | 1.57 | 1.57 | 1.97 |  | 1.24 |
| size_100KB | 1.23 | 1.55 |  | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.55 | 1.55 | 1.55 | 1.95 |  | 1.23 |
| size_10MB | 1.23 | 1.55 |  | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.55 | 1.55 | 1.55 | 1.94 |  | 1.23 |
| twitter | 0.87 | 1.00 |  | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.00 | 1.00 | 1.00 | 1.22 |  | 0.87 |
| citm_catalog | 0.37 | 0.67 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 0.67 | 0.67 | 0.67 | 1.00 |  | 0.37 |
| canada | 1.20 | 2.39 |  | 3.60 | 3.60 | 3.60 | 3.67 | 3.59 | 3.59 | 3.60 | 3.60 | 2.30 | 2.32 | 2.39 | 3.60 |  | 1.20 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 2.16 | 2.13 | 2.31 | 1.18 | 1.11 | 1.14 | 1.12 | 1.12 | 1.12 | 1.12 | 1.11 | 1.06 | 1.09 | 2.03 | 2.03 | 4.19 |
| strings_escapes | 3.15 | 3.18 | 2.13 | 1.01 | 0.975 | 1.13 | 1.17 | 1.03 | 1.03 | 1.03 | 1.06 | 0.961 | 0.961 | 0.950 | 2.01 | 2.01 | 3.15 |
| strings_unicode_escapes | 3.14 | 3.18 | 2.13 | 1.53 | 0.559 | 1.13 | 1.15 | 0.573 | 0.541 | 0.571 | 0.586 | 0.530 | 0.553 | 0.549 | 1.73 | 1.73 | 3.14 |
| strings_non_ascii | 3.15 | 3.18 | 2.13 | 1.75 | 1.46 | 1.13 | 1.16 | 1.19 | 1.19 | 1.19 | 1.22 | 1.16 | 1.14 | 1.17 | 4.74 | 5.03 | 3.15 |
| whitespace | 5.24 | 4.23 | 2.13 | 0.594 | 0.555 | 1.46 | 1.46 | 0.793 | 0.786 | 0.793 | 0.948 | 0.786 | 0.793 | 1.02 | 1.27 | 1.27 | 4.19 |
| small_containers | 22.0 | 25.2 | 7.37 | 10.3 | 11.5 | 8.48 | 8.48 | 9.98 | 10.2 | 9.78 | 26.7 | 47.5 | 47.6 | 52.8 | 22.5 | 22.5 | 22.0 |
| array_flat | 6.29 | 10.5 | 4.23 | 4.12 | 4.04 | 5.12 | 5.15 | 6.87 | 6.71 | 6.90 | 8.09 | 7.35 | 7.14 | 7.12 | 2.59 | 2.59 | 6.29 |
| object_flat | 10.5 | 12.7 | 2.14 | 4.36 | 4.05 | 3.29 | 3.69 | 3.29 | 3.26 | 3.29 | 8.10 | 7.66 | 7.66 | 7.65 | 9.36 | 9.29 | 10.5 |
| records | 11.5 | 10.5 | 3.18 | 5.15 | 5.37 | 3.39 | 3.61 | 2.79 | 2.75 | 2.79 | 9.01 | 10.4 | 10.4 | 11.1 | 6.89 | 7.82 | 11.5 |
| nested_100 | 25.2 | 23.1 | 6.32 | 10.2 | 9.97 | 8.20 | 8.25 | 6.21 | 6.21 | 6.21 | 28.0 | 102 | 102 | 102 | 37.1 | 37.1 | 25.2 |
| integers | 10.5 | 16.8 | 4.23 | 5.73 | 6.03 | 5.08 | 5.12 | 6.51 | 6.58 | 6.87 | 7.80 | 7.06 | 7.08 | 14.5 | 9.44 | 8.39 | 10.5 |
| decimals_17 | 7.94 | 6.33 | 3.18 | 2.21 | 2.40 | 2.63 | 1.93 | 1.72 | 1.71 | 1.72 | 1.93 | 1.72 | 2.77 | 4.50 | 3.07 | 8.06 | 7.94 |
| exponents | 12.3 | 9.47 | 2.13 | 4.01 | 4.05 | 3.51 | 3.53 | 3.26 | 3.22 | 3.24 | 3.87 | 4.27 | 4.27 | 8.12 | 4.92 | 14.5 | 12.3 |
| integers_20_to_40 | 5.26 | 5.26 | 2.13 |  | 1.90 | 1.62 | 1.62 | 1.14 | 1.10 | 1.11 | 1.11 | 1.10 | 1.07 | 3.09 | 2.82 | 2.79 | 5.26 |
| decimals_1000 | 2.57 | 2.57 | 2.13 | 1.23 | 0.197 | 1.12 | 1.12 | 0.137 | 0.0901 | 0.111 | 0.113 | 0.0901 | 0.102 | 1.16 | 1.05 | 1.59 | 2.57 |
| size_10MB | 10.5 | 7.14 | 2.31 | 3.77 | 3.81 | 3.45 | 3.39 | 2.69 | 2.74 | 2.74 | 9.00 | 10.6 | 10.5 | 11.1 | 6.89 | 7.84 | 10.5 |
| twitter | 3.35 | 3.42 | 3.43 | 2.03 | 2.03 | 2.01 | 2.11 | 1.54 | 1.43 | 1.43 | 3.40 | 4.12 | 4.20 | 4.28 | 5.31 | 5.32 | 3.35 |
| citm_catalog | 3.65 | 2.47 | 2.47 | 2.19 | 1.18 | 1.71 | 1.74 | 0.754 | 0.707 | 0.716 | 2.32 | 4.97 | 4.97 | 5.24 | 4.02 | 4.06 | 3.65 |
| canada | 10.9 | 7.48 | 0.961 | 2.90 | 3.54 | 3.01 | 2.54 | 1.44 | 1.40 | 1.41 | 2.63 | 4.59 | 4.59 | 6.89 | 5.09 | 9.89 | 10.9 |

### The first call of `read` in a process, in times of a later one

|  | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.09 | 1.09 | 1.23 | 4.10 | 3.50 | 1.94 | 2.04 | 3.54 | 1.36 | 1.14 | 1.07 | 2.37 | 2.36 | 2.36 | 1.82 | 1.82 | 1.17 |
| strings_escapes | 1.04 | 1.04 | 1.05 | 1.17 | 1.20 | 1.09 | 1.08 | 1.11 | 1.14 | 1.12 | 1.05 | 1.06 | 1.05 | 1.05 | 1.11 | 1.11 | 1.03 |
| strings_unicode_escapes | 1.02 | 1.05 | 1.12 | 1.25 | 1.15 | 1.22 | 1.20 | 1.04 | 1.03 | 1.06 | 1.03 | 1.05 | 1.04 | 1.06 | 1.31 | 1.33 | 1.04 |
| strings_non_ascii | 1.07 | 1.07 | 1.08 | 2.28 | 2.09 | 1.51 | 1.46 | 3.26 | 1.31 | 1.06 | 1.07 | 1.32 | 1.32 | 1.26 | 1.59 | 1.66 | 1.06 |
| whitespace | 1.14 | 1.29 | 1.13 | 1.49 | 1.41 | 1.63 | 1.69 | 1.27 | 1.27 | 1.35 | 1.07 | 1.18 | 1.24 | 1.20 | 1.39 | 1.42 | 1.12 |
| small_containers | 1.06 | 1.11 | 1.11 | 1.40 | 1.37 | 1.46 | 1.40 | 1.45 | 1.36 | 1.38 | 1.24 | 1.64 | 1.63 | 1.53 | 1.05 | 1.06 | 1.06 |
| array_flat | 1.06 | 1.17 | 1.10 | 1.31 | 1.37 | 1.64 | 1.67 | 1.71 | 1.40 | 1.67 | 1.17 | 1.39 | 1.41 | 1.42 | 1.29 | 1.30 | 1.10 |
| object_flat | 1.04 | 1.06 | 1.08 | 2.85 | 2.94 | 2.08 | 2.24 | 1.63 | 1.50 | 1.29 | 1.00 | 1.01 | 1.01 | 1.00 | 1.29 | 1.30 | 1.03 |
| records | 1.10 | 1.17 | 1.12 | 1.97 | 1.96 | 1.73 | 1.62 | 1.35 | 1.32 | 1.26 | 1.22 | 1.49 | 1.50 | 1.45 | 1.17 | 1.13 | 1.08 |
| nested_100 | 1.10 | 1.10 | 1.11 | 1.92 | 1.89 | 2.01 | 1.92 | 1.29 | 1.32 | 1.32 | 1.34 | 1.99 | 1.95 | 1.86 | 1.03 | 1.02 | 1.09 |
| integers | 1.09 | 1.23 | 1.14 | 1.38 | 1.37 | 1.60 | 1.74 | 1.44 | 1.51 | 1.39 | 1.12 | 1.37 | 1.36 | 1.24 | 1.16 | 1.13 | 1.10 |
| decimals_17 | 1.03 | 1.13 | 1.22 | 1.54 | 1.52 | 1.57 | 1.61 | 1.32 | 1.28 | 1.10 | 1.06 | 1.26 | 1.26 | 1.19 | 1.11 | 1.08 | 1.03 |
| exponents | 1.08 | 1.18 | 1.05 | 1.28 | 1.27 | 1.31 | 1.44 | 1.43 | 1.33 | 1.25 | 1.05 | 1.32 | 1.23 | 1.20 | 1.07 | 1.06 | 1.07 |
| integers_20_to_40 | 1.02 | 1.02 | 1.14 | 1.87 | 1.33 | 1.31 | 1.42 | 1.19 | 1.18 | 1.03 | 1.04 | 1.24 | 1.07 | 1.16 | 1.13 | 1.17 | 1.01 |
| decimals_1000 | 1.01 | 1.03 | 1.45 | 1.21 | 1.02 | 1.86 | 2.24 | 1.06 | 1.04 | 1.03 | 0.999 | 1.02 | 1.05 | 1.05 | 1.31 | 1.15 | 1.01 |
| documents_100k | 1.00 | 1.01 | 1.01 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 | 1.01 | 1.01 | 1.01 | 1.00 | 1.01 | 1.00 |
| lines_1KB | 1.01 | 1.01 | 1.01 | 1.03 | 1.03 | 1.02 | 1.02 | 1.03 | 1.01 | 1.02 | 0.999 | 1.01 | 1.01 | 1.00 | 1.00 | 1.01 | 1.01 |
| size_1KB | 2.06 | 3.64 | 5.16 | 34.6 | 35.0 | 25.5 | 20.5 | 7.90 | 5.39 | 4.62 | 2.82 | 4.00 | 4.34 | 4.11 | 2.71 | 3.18 | 2.10 |
| size_100KB | 1.05 | 1.71 | 1.98 | 2.67 | 2.70 | 3.16 | 3.50 | 1.52 | 1.45 | 1.29 | 1.22 | 1.38 | 1.37 | 1.34 | 1.34 | 1.30 | 1.05 |
| size_10MB | 1.05 | 1.09 | 1.11 | 1.67 | 1.63 | 1.43 | 1.42 | 1.33 | 1.34 | 1.23 | 1.19 | 1.43 | 1.44 | 1.43 | 1.03 | 1.04 | 1.05 |
| twitter | 1.09 | 1.04 | 1.35 | 3.28 | 3.35 | 2.96 | 2.98 | 1.36 | 1.53 | 1.25 | 1.12 | 1.15 | 1.16 | 1.14 | 1.31 | 1.30 | 1.10 |
| citm_catalog | 1.15 | 1.10 | 1.16 | 2.70 | 2.26 | 2.34 | 2.35 | 1.38 | 1.44 | 1.34 | 1.11 | 1.74 | 1.78 | 1.70 | 1.19 | 1.14 | 1.12 |
| canada | 1.05 | 1.22 | 1.10 | 1.55 | 1.53 | 1.60 | 1.72 | 1.30 | 1.30 | 1.14 | 1.07 | 1.49 | 1.41 | 1.28 | 1.16 | 1.16 | 1.05 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic. From 1.2 on it is in bold. `!`: the process was disturbed, also when repeated.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 188 µs | 5.39 ms | 356 ms | timeout | **≥ 1.45** | stopped after 10 s |
| ours:new-tree | 11.3 µs | 151 µs | 2.39 ms | 35.2 ms | 1.17 |  |
| ours:new-document | 316 ns | 2.19 µs | 21.0 µs | 210 µs |  |  |
| simdjson | 2.13 µs (rejected) | 10.2 µs (rejected) | 92.0 µs (rejected) | 923 µs (rejected) |  | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 1.09 µs | 10.5 µs | 106 µs | 1.10 ms | 1.02 |  |
| yyjson | 1.46 µs (rejected) | 3.81 µs (rejected) | 28.2 µs (rejected) | 286 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 245 ns | 2.17 µs | 22.4 µs | 237 µs |  |  |
| rapidjson | 2.08 µs (rejected) | 9.63 µs (rejected) | 84.9 µs (rejected) | 840 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-length | 2.26 µs (rejected) | 9.77 µs (rejected) | 85.1 µs (rejected) | 838 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 2.78 µs (rejected) | 16.0 µs (rejected) | 148 µs (rejected) | 1.47 ms (rejected) | 1.00 | Number too big to be stored in double. |
| nlohmann | 10.4 µs (rejected) | 57.3 µs (rejected) | 521 µs (rejected) | 5.44 ms (rejected) | 1.02 | [json.exception.out_of_range.406] number overflow parsing '7603459163426240944748084899161103082751236268824423901602793286533274287892874355149439990; [json.exception.out_of_range.406] number overflow parsing '5967660851991830358935857634719998238467371259940202478977360608348346955637607107312626290 |
| serde | 291 ns (rejected) | 2.60 µs (rejected) | 26.5 µs (rejected) | 264 µs (rejected) |  | number out of range at line 1 column 1000; number out of range at line 1 column 10000 |
| serde-roundtrip | 555 ns (rejected) | 6.45 µs (rejected) | 48.6 µs (rejected) | 498 µs (rejected) |  | number out of range at line 1 column 1000; number out of range at line 1 column 10000 |
| serde-exact | 1.38 µs | 12.8 µs | 137 µs | 1.38 ms | 1.00 |  |
| python | 5.03 µs | 12.1 µs (rejected) | 106 µs (rejected) | 1.07 ms (rejected) | 1.01 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| python-exact | 5.81 µs | 13.1 µs (rejected) | 107 µs (rejected) | 1.08 ms (rejected) | 1.01 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 184 µs | 5.27 ms | 355 ms | timeout | **≥ 1.45** | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 373 µs | 20.2 ms | 1.82 s | timeout | ≥ 0.74 | stopped after 10 s |
| ours:new-tree | 11.2 µs | 196 µs | 4.69 ms | 94.8 ms | **1.31** |  |
| simdjson | input rejected | input rejected | input rejected | input rejected |  | input: BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 32.9 ns | 141 ns | 3.12 µs | 62.9 µs |  |  |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 18.9 ns | 68.7 ns | 1.53 µs | 29.8 µs |  |  |
| rapidjson | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-length | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '760345916342624094474808489916110308275123626882442390160279328653327428789287435514; input: [json.exception.out_of_range.406] number overflow parsing '596766085199183035893585763471999823846737125994020247897736060834834695563760710731 |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 1000; input: number out of range at line 1 column 10000 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 1000; input: number out of range at line 1 column 10000 |
| serde-exact | 40.8 ns | 166 ns | 1.58 µs | 30.6 µs |  |  |
| python | 8.18 µs | input rejected | input rejected | input rejected |  | input: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the limit; input: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the limit |
| lean-core | 348 µs | 19.6 ms | 1.82 s | timeout | ≥ 0.74 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 189 µs | 5.39 ms | 356 ms | timeout | **≥ 1.45** | stopped after 10 s |
| ours:new-tree | 11.5 µs | 158 µs | 2.64 ms | 38.8 ms | 1.17 |  |
| ours:new-document | 318 ns | 2.20 µs | 21.0 µs | 211 µs |  |  |
| simdjson | 700 ns | 6.19 µs | 61.6 µs | 630 µs |  |  |
| simdjson-bigint | 715 ns | 6.22 µs | 61.9 µs | 635 µs |  |  |
| yyjson | 286 ns | 2.65 µs | 27.5 µs | 285 µs |  |  |
| yyjson-raw | 183 ns | 1.54 µs | 17.6 µs | 178 µs |  |  |
| rapidjson | 262 ns | 1.96 µs | 18.6 µs | 188 µs |  |  |
| rapidjson-length | 324 ns | 2.63 µs | 25.6 µs | 256 µs |  |  |
| rapidjson-strict | 630 ns | 4.55 µs | 48.0 µs | 483 µs |  |  |
| nlohmann | 4.09 µs | 38.2 µs | 425 µs | 4.43 ms | 1.02 |  |
| serde | 306 ns | 2.81 µs | 28.7 µs | 287 µs |  |  |
| serde-roundtrip | 900 ns | 4.45 µs | 48.0 µs | 484 µs |  |  |
| serde-exact | 1.36 µs | 12.8 µs | 138 µs | 1.39 ms | 1.00 |  |
| python | 2.04 µs | 8.37 µs | 79.6 µs | 776 µs |  |  |
| python-exact | 4.77 µs | 31.9 µs | 312 µs | 3.06 ms | 0.99 |  |
| lean-core | 183 µs | 5.33 ms | 355 ms | timeout | **≥ 1.45** | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 482 µs | 28.3 ms | timeout |  | **≥ 2.55** | stopped after 10 s |
| ours:new-tree | 12.3 µs | 219 µs | 5.20 ms | 102 ms | **1.29** |  |
| simdjson | 23.5 ns | 23.7 ns | 22.8 ns | 22.7 ns |  |  |
| simdjson-bigint | 23.4 ns | 23.5 ns | 22.6 ns | 22.7 ns |  |  |
| yyjson | 21.0 ns | 21.0 ns | 21.1 ns | 20.8 ns |  |  |
| yyjson-raw | 18.9 ns | 69.0 ns | 1.53 µs | 29.2 µs |  |  |
| rapidjson | 41.0 ns | 44.6 ns | 43.3 ns | 45.0 ns |  |  |
| rapidjson-length | 42.9 ns | 43.0 ns | 42.4 ns | 41.5 ns |  |  |
| rapidjson-strict | 39.7 ns | 42.8 ns | 43.9 ns | 42.4 ns |  |  |
| nlohmann | 62.5 ns | 64.7 ns | 66.0 ns | 63.4 ns |  |  |
| serde | 24.4 ns | 24.8 ns | 21.8 ns | 22.2 ns |  |  |
| serde-roundtrip | 24.4 ns | 25.1 ns | 24.7 ns | 22.0 ns |  |  |
| serde-exact | 35.5 ns | 103 ns | 1.60 µs | 29.6 µs |  |  |
| python | 1.26 µs | 1.32 µs | 1.34 µs | 1.28 µs |  |  |
| lean-core | 481 µs | 28.2 ms | timeout |  | **≥ 2.55** | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 320 ns | 2.55 µs | 248 ns (rejected) | 256 ns (rejected) | 308 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| ours:new-tree | 89.0 ns | 90.8 ns | 92.0 ns | 96.0 ns | 264 ns |  |  |
| ours:new-document | 60.2 ns | 65.0 ns | 59.8 ns | 63.0 ns | 84.8 ns |  |  |
| simdjson | 28.2 ns | 1.22 µs (rejected) | 1.22 µs (rejected) | 1.23 µs (rejected) | 1.24 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 29.0 ns | 1.22 µs (rejected) | 1.23 µs (rejected) | 1.23 µs (rejected) | 1.24 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 30.5 ns | 1.18 µs (rejected) | 1.17 µs (rejected) | 1.18 µs (rejected) | 1.18 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 25.6 ns | 25.9 ns | 26.0 ns | 27.8 ns | 28.5 ns |  |  |
| rapidjson | 55.8 ns | 1.27 µs (rejected) | 1.27 µs (rejected) | 1.27 µs (rejected) | 1.27 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-length | 57.3 ns | 1.43 µs (rejected) | 1.43 µs (rejected) | 1.43 µs (rejected) | 1.43 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 79.6 ns | 1.28 µs (rejected) | 1.27 µs (rejected) | 1.28 µs (rejected) | 1.30 µs (rejected) |  | Number too big to be stored in double. |
| nlohmann | 140 ns | 4.78 µs (rejected) | 4.80 µs (rejected) | 4.83 µs (rejected) | 4.98 µs (rejected) |  | [json.exception.out_of_range.406] number overflow parsing '1e4000'; [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 17.3 ns | 28.4 ns (rejected) | 29.0 ns (rejected) | 30.4 ns (rejected) | 31.6 ns (rejected) |  | number out of range at line 1 column 6; number out of range at line 1 column 8 |
| serde-roundtrip | 24.2 ns | 29.2 ns (rejected) | 29.8 ns (rejected) | 31.7 ns (rejected) | 30.9 ns (rejected) |  | number out of range at line 1 column 6; number out of range at line 1 column 8 |
| serde-exact | 45.2 ns | 44.8 ns | 48.2 ns | 50.0 ns | 130 ns |  |  |
| python | 908 ns | 775 ns | 788 ns | 795 ns | 798 ns |  |  |
| python-exact | 1.58 µs | 1.58 µs | 1.63 µs | 1.62 µs | 2.98 µs (rejected) |  | InvalidOperation: [<class 'decimal.InvalidOperation'>] |
| lean-core | 326 ns | 2.56 µs | 222 µs | 254 ns (rejected) | 309 ns (rejected) |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 71.5 µs | 3.76 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:new-tree | 73.4 ns | 79.3 ns | 78.3 ns | 78.0 ns | 236 ns |  |  |
| simdjson | 17.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 17.4 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| yyjson | 17.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 10.4 ns | 10.4 ns | 10.4 ns | 10.3 ns | 10.4 ns |  |  |
| rapidjson | 27.7 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-length | 27.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | 27.2 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | 41.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '1e4000'; input: [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 19.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 6; input: number out of range at line 1 column 8 |
| serde-roundtrip | 19.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 6; input: number out of range at line 1 column 8 |
| serde-exact | 19.4 ns | 19.8 ns | 19.6 ns | 19.4 ns | 20.0 ns |  |  |
| python | 1.27 µs | 1.03 µs | 1.01 µs | 1.03 µs | 1.04 µs |  |  |
| lean-core | 69.7 µs | 3.74 ms | 1.82 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 122 ns | 127 ns | 142 ns | 150 ns | 202 ns |  |  |
| ours:new-tree | 92.4 ns | 96.8 ns | 97.4 ns | 97.3 ns | 292 ns |  |  |
| ours:new-document | 62.0 ns | 63.4 ns | 61.0 ns | 64.0 ns | 86.4 ns |  |  |
| simdjson | 26.6 ns | 24.8 ns | 26.8 ns | 28.3 ns | 36.4 ns |  |  |
| simdjson-bigint | 27.6 ns | 25.4 ns | 26.6 ns | 29.2 ns | 35.4 ns |  |  |
| yyjson | 27.6 ns | 27.7 ns | 30.8 ns | 27.6 ns | 32.5 ns |  |  |
| yyjson-raw | 25.8 ns | 27.6 ns | 27.7 ns | 29.4 ns | 29.9 ns |  |  |
| rapidjson | 57.5 ns | 56.4 ns | 57.4 ns | 58.8 ns | 61.9 ns |  |  |
| rapidjson-length | 57.4 ns | 57.5 ns | 61.8 ns | 62.1 ns | 65.0 ns |  |  |
| rapidjson-strict | 79.9 ns | 74.1 ns | 73.5 ns | 75.4 ns | 77.8 ns |  |  |
| nlohmann | 188 ns | 107 ns | 125 ns | 133 ns | 208 ns |  |  |
| serde | 17.4 ns | 51.3 ns | 52.1 ns | 52.1 ns | 21.3 ns |  |  |
| serde-roundtrip | 23.9 ns | 20.4 ns | 21.0 ns | 21.7 ns | 21.9 ns |  |  |
| serde-exact | 45.9 ns | 45.6 ns | 49.4 ns | 50.9 ns | 122 ns |  |  |
| python | 944 ns | 780 ns | 784 ns | 780 ns | 790 ns |  |  |
| python-exact | 1.58 µs | 1.58 µs | 1.61 µs | 1.60 µs | 1.67 µs |  |  |
| lean-core | 123 ns | 127 ns | 139 ns | 150 ns | 197 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:baseline | 275 ns | 273 ns | 274 ns | 277 ns | 499 ns |  |  |
| ours:new-tree | 82.4 ns | 84.1 ns | 85.1 ns | 82.5 ns | 313 ns |  |  |
| simdjson | 17.3 ns | 11.1 ns | 11.2 ns | 10.4 ns | 11.3 ns |  |  |
| simdjson-bigint | 17.5 ns | 11.1 ns | 10.9 ns | 11.1 ns | 10.9 ns |  |  |
| yyjson | 17.4 ns | 11.5 ns | 10.9 ns | 11.1 ns | 10.8 ns |  |  |
| yyjson-raw | 10.0 ns | 10.4 ns | 10.5 ns | 10.5 ns | 10.3 ns |  |  |
| rapidjson | 27.1 ns | 21.7 ns | 21.6 ns | 22.1 ns | 22.3 ns |  |  |
| rapidjson-length | 27.2 ns | 20.8 ns | 21.2 ns | 20.8 ns | 21.2 ns |  |  |
| rapidjson-strict | 27.0 ns | 21.8 ns | 21.9 ns | 21.9 ns | 20.9 ns |  |  |
| nlohmann | 42.8 ns | 28.3 ns | 28.6 ns | 32.9 ns | 31.5 ns |  |  |
| serde | 19.6 ns | 16.4 ns | 16.5 ns | 16.2 ns | 16.3 ns |  |  |
| serde-roundtrip | 19.5 ns | 16.2 ns | 16.1 ns | 16.2 ns | 16.3 ns |  |  |
| serde-exact | 19.6 ns | 20.1 ns | 19.5 ns | 19.4 ns | 19.5 ns |  |  |
| python | 1.32 µs | 1.03 µs | 1.05 µs | 1.04 µs | 1.05 µs |  |  |
| lean-core | 279 ns | 280 ns | 278 ns | 288 ns | 499 ns |  |  |

### `flat_array`, `read`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 38.2 µs | 405 µs | 4.17 ms | 44.7 ms | 1.03 |  |
| ours:new-tree | 26.1 µs | 284 µs | 3.11 ms | 32.4 ms | 1.02 |  |
| ours:new-document | 10.1 µs | 110 µs | 1.11 ms | 10.8 ms | 0.99 |  |
| simdjson | 3.64 µs | 36.6 µs | 366 µs | 3.74 ms | 1.01 |  |
| simdjson-bigint | 3.65 µs | 36.6 µs | 366 µs | 3.72 ms | 1.01 |  |
| yyjson | 2.81 µs | 27.2 µs | 276 µs | 2.83 ms | 1.01 |  |
| yyjson-raw | 3.09 µs | 29.9 µs | 304 µs | 3.08 ms | 1.01 |  |
| rapidjson | 4.47 µs | 43.0 µs | 460 µs | 4.66 ms | 1.01 |  |
| rapidjson-length | 4.72 µs | 45.1 µs | 478 µs | 4.78 ms | 1.00 |  |
| rapidjson-strict | 6.72 µs | 66.2 µs | 680 µs | 7.19 ms | 1.02 |  |
| nlohmann | 26.3 µs | 280 µs | 2.87 ms | 29.5 ms | 1.01 |  |
| serde | 12.6 µs | 127 µs | 1.27 ms | 13.6 ms | 1.03 |  |
| serde-roundtrip | 13.2 µs | 135 µs | 1.36 ms | 14.5 ms | 1.03 |  |
| serde-exact | 33.4 µs | 328 µs | 3.49 ms | 34.5 ms | 1.00 |  |
| python | 24.3 µs | 223 µs | 2.23 ms | 21.2 ms | 0.98 |  |
| python-exact | 23.9 µs | 217 µs | 2.14 ms | 21.2 ms | 1.00 |  |
| lean-core | 37.2 µs | 396 µs | 4.07 ms | 43.1 ms | 1.03 |  |

### `flat_array`, `write`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 42.6 µs | 419 µs | 4.36 ms | 75.9 ms | **1.24** |  |
| ours:new-tree | 18.2 µs | 178 µs | 1.82 ms | 18.6 ms | 1.01 |  |
| simdjson | 2.91 µs | 28.3 µs | 283 µs | 2.93 ms | 1.01 |  |
| simdjson-bigint | 2.89 µs | 28.1 µs | 285 µs | 2.93 ms | 1.01 |  |
| yyjson | 1.71 µs | 16.3 µs | 167 µs | 1.73 ms | 1.01 |  |
| yyjson-raw | 1.83 µs | 17.8 µs | 179 µs | 1.83 ms | 1.01 |  |
| rapidjson | 4.71 µs | 46.3 µs | 485 µs | 4.49 ms | 0.97 |  |
| rapidjson-length | 4.73 µs | 44.6 µs | 442 µs | 4.54 ms | 1.01 |  |
| rapidjson-strict | 4.99 µs | 44.8 µs | 446 µs | 4.46 ms | 1.00 |  |
| nlohmann | 4.75 µs | 45.6 µs | 451 µs | 4.64 ms ! | 1.01 |  |
| serde | 4.54 µs | 43.3 µs | 432 µs | 4.45 ms | 1.01 |  |
| serde-roundtrip | 4.75 µs | 45.8 µs | 449 µs | 4.69 ms | 1.02 |  |
| serde-exact | 3.75 µs | 34.6 µs | 358 µs | 3.97 ms | 1.04 |  |
| python | 16.9 µs | 150 µs | 1.51 ms | 14.9 ms | 0.99 |  |
| lean-core | 40.5 µs | 410 µs | 4.18 ms | 76.2 ms | **1.26** |  |

### `flat_array`, `write-indented`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 170 µs | 1.80 ms | crash |  | 1.02 | stack overflow |
| ours:new-tree | 29.4 µs | 299 µs | 2.92 ms | 29.8 ms | 1.01 |  |
| simdjson | 4.31 µs | 43.7 µs | 452 µs | 4.73 ms | 1.02 |  |
| simdjson-bigint | 4.32 µs | 43.5 µs | 456 µs | 4.74 ms | 1.02 |  |
| yyjson | 2.33 µs | 23.7 µs | 231 µs | 2.37 ms | 1.01 |  |
| yyjson-raw | 2.34 µs | 23.1 µs | 232 µs | 2.39 ms | 1.01 |  |
| rapidjson | 6.56 µs | 63.5 µs | 659 µs | 6.09 ms | 0.97 |  |
| rapidjson-length | 6.47 µs | 61.3 µs | 644 µs | 6.04 ms | 0.97 |  |
| rapidjson-strict | 7.13 µs | 60.7 µs | 621 µs | 6.04 ms | 0.99 |  |
| nlohmann | 9.15 µs | 89.3 µs | 832 µs | 8.70 ms | 1.02 |  |
| serde | 7.08 µs | 69.5 µs | 670 µs | 6.57 ms | 0.99 |  |
| serde-roundtrip | 7.10 µs | 70.4 µs | 659 µs | 6.72 ms | 1.01 |  |
| serde-exact | 6.08 µs | 56.5 µs | 550 µs | 5.81 ms | 1.02 |  |
| python | 17.0 µs | 149 µs | 1.48 ms | 15.1 ms | 1.01 |  |
| lean-core | 169 µs | 1.81 ms | crash |  | 1.03 | stack overflow |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 34.4 µs | 454 µs | crash |  |  | stack overflow |
| ours:new-tree | 28.4 µs | 317 µs | 3.29 ms | 35.4 ms | 1.03 |  |
| ours:new-document | 9.34 µs | 103 µs | 991 µs | 10.5 ms | 1.02 |  |
| simdjson | 3.50 µs | 13.8 µs (rejected) | 117 µs (rejected) | 1.15 ms (rejected) | 0.99 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 3.50 µs | 13.8 µs (rejected) | 117 µs (rejected) | 1.15 ms (rejected) | 0.99 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 2.43 µs | 23.8 µs | 295 µs | 3.71 ms | 1.10 |  |
| yyjson-raw | 2.42 µs | 23.5 µs | 296 µs | 3.75 ms | 1.10 |  |
| rapidjson | 13.9 µs | 142 µs | 1.87 ms | crash | 1.12 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 15.2 µs | 160 µs | 2.14 ms | crash | 1.13 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 13.9 µs | 141 µs | 1.87 ms | crash | 1.12 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 58.2 µs | 577 µs | 5.85 ms | 56.4 ms | 0.98 |  |
| serde | 3.05 µs (rejected) | 2.89 µs (rejected) | 2.86 µs (rejected) | 2.83 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 3.07 µs (rejected) | 2.87 µs (rejected) | 2.87 µs (rejected) | 2.88 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 3.10 µs (rejected) | 2.91 µs (rejected) | 2.91 µs (rejected) | 2.91 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 40.3 µs | 584 µs | 2.13 ms (rejected) | 2.40 ms (rejected) | 0.05 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| python-exact | 41.0 µs | 579 µs | 2.23 ms (rejected) | 2.30 ms (rejected) | 0.01 | RecursionError: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 34.9 µs | 456 µs | 510 µs (rejected) | 2.09 ms (rejected) | 0.61 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 42.3 µs | 485 µs | crash |  |  | stack overflow |
| ours:new-tree | 25.7 µs | 274 µs | 2.82 ms | 30.2 ms | 1.03 |  |
| simdjson | 2.56 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 2.56 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 1.77 µs | 17.5 µs | 175 µs | 1.97 ms | 1.05 |  |
| yyjson-raw | 1.78 µs | 17.5 µs | 175 µs | 1.92 ms | 1.04 |  |
| rapidjson | 11.6 µs | 125 µs | 1.64 ms | crash | 1.12 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 11.6 µs | 124 µs | 1.63 ms | crash | 1.12 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 11.7 µs | 121 µs | 1.65 ms | crash | 1.13 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 13.2 µs | 151 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 56.9 µs | 557 µs | input rejected | input rejected |  | input: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string; input: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 43.2 µs | 473 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 379 µs | 2.76 ms | crash |  | 0.86 | stack overflow |
| ours:new-tree | 1.68 ms | 173 ms | memory |  | **2.01** | INTERNAL PANIC: out of memory |
| simdjson | 355 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 354 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 225 µs | 28.1 ms | memory |  | **2.10** | the limit of 4 GB, most likely |
| yyjson-raw | 226 µs | 28.3 ms | memory |  | **2.10** | the limit of 4 GB, most likely |
| rapidjson | 162 µs | 66.3 ms | memory |  | **2.61** | the limit of 4 GB, most likely |
| rapidjson-length | 163 µs | 66.7 ms | memory |  | **2.61** | the limit of 4 GB, most likely |
| rapidjson-strict | 162 µs | 66.6 ms | memory |  | **2.61** | the limit of 4 GB, most likely |
| nlohmann | 361 µs | 51.4 ms | memory |  | **2.15** | std::bad_alloc |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 638 µs | 174 ms | input rejected | input rejected | **2.44** | input: Stack overflow (used 8152 kB) while decoding a JSON array from a unicode string; input: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| lean-core | 374 µs | 2.72 ms | input rejected | input rejected | 0.86 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 67.8 µs | 753 µs | crash |  |  | stack overflow |
| ours:new-tree | 65.0 µs | 679 µs | 7.11 ms | 71.7 ms | 1.00 |  |
| ours:new-document | 22.3 µs | 227 µs | 2.38 ms | 25.4 ms | 1.03 |  |
| simdjson | 5.82 µs | 22.5 µs (rejected) | 192 µs (rejected) | 1.90 ms (rejected) | 1.00 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 5.87 µs | 22.5 µs (rejected) | 193 µs (rejected) | 1.93 ms (rejected) | 1.00 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 4.61 µs | 45.8 µs | 565 µs | 6.41 ms | 1.05 |  |
| yyjson-raw | 4.57 µs | 46.2 µs | 566 µs | 6.43 ms | 1.06 |  |
| rapidjson | 22.3 µs | 227 µs | 2.61 ms | crash | 1.06 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 24.1 µs | 244 µs | 2.75 ms | crash | 1.05 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 22.8 µs | 229 µs | 2.65 ms | crash | 1.06 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 81.6 µs | 897 µs | 9.87 ms | 92.7 ms | 0.97 |  |
| serde | 5.48 µs (rejected) | 5.44 µs (rejected) | 5.60 µs (rejected) | 5.53 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | 5.58 µs (rejected) | 5.62 µs (rejected) | 5.56 µs (rejected) | 5.57 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-exact | 5.62 µs (rejected) | 5.54 µs (rejected) | 5.62 µs (rejected) | 5.63 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| python | 61.0 µs | 893 µs | 3.07 ms (rejected) | 3.62 ms (rejected) | 0.07 | RecursionError: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| python-exact | 60.8 µs | 898 µs | 3.07 ms (rejected) | 3.66 ms (rejected) | 0.08 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| lean-core | 71.6 µs | 761 µs | 1.08 ms (rejected) | 5.84 ms (rejected) | 0.73 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 61.4 µs | 707 µs | crash |  |  | stack overflow |
| ours:new-tree | 30.4 µs | 315 µs | 3.16 ms | 33.9 ms | 1.03 |  |
| simdjson | 6.21 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 6.15 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 3.25 µs | 32.1 µs | 322 µs | 3.72 ms | 1.06 |  |
| yyjson-raw | 3.25 µs | 32.1 µs | 321 µs | 3.82 ms | 1.07 |  |
| rapidjson | 14.8 µs | 167 µs | 1.89 ms | crash | 1.05 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 14.9 µs | 166 µs | 2.00 ms | crash | 1.08 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 14.9 µs | 166 µs | 1.92 ms | crash | 1.06 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 18.5 µs | 218 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| python | 83.2 µs | 880 µs | input rejected | input rejected |  | input: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| lean-core | 59.5 µs | 695 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 84.1 µs | 823 µs | 8.38 ms | 83.7 ms | 1.00 |  |
| ours:new-tree | 61.0 µs | 672 µs | 6.83 ms | 69.7 ms | 1.01 |  |
| ours:new-document | 20.5 µs | 208 µs | 2.23 ms | 21.5 ms | 0.98 |  |
| simdjson | 5.90 µs | 59.0 µs | 599 µs | 6.18 ms | 1.01 |  |
| simdjson-bigint | 5.99 µs | 59.5 µs | 599 µs | 6.13 ms | 1.01 |  |
| yyjson | 3.89 µs | 38.9 µs | 418 µs | 4.54 ms | 1.04 |  |
| yyjson-raw | 4.56 µs | 45.2 µs | 486 µs | 5.08 ms | 1.02 |  |
| rapidjson | 15.0 µs | 146 µs | 1.48 ms | 14.9 ms | 1.00 |  |
| rapidjson-length | 15.9 µs | 151 µs | 1.57 ms | 16.2 ms | 1.01 |  |
| rapidjson-strict | 16.1 µs | 157 µs | 1.58 ms | 16.4 ms | 1.02 |  |
| nlohmann | 48.2 µs | 478 µs | 4.73 ms | 47.1 ms | 1.00 |  |
| serde | 28.3 µs | 283 µs | 2.82 ms | 28.4 ms | 1.00 |  |
| serde-roundtrip | 28.5 µs | 278 µs | 2.83 ms | 28.5 ms | 1.00 |  |
| serde-exact | 42.6 µs | 432 µs | 4.27 ms | 42.7 ms | 1.00 |  |
| python | 36.1 µs | 358 µs | 3.44 ms | 35.2 ms | 1.01 |  |
| python-exact | 37.0 µs | 344 µs | 3.47 ms | 34.6 ms | 1.00 |  |
| lean-core | 5.48 µs (rejected) | 51.4 µs (rejected) | 515 µs (rejected) | 5.25 ms (rejected) | 1.01 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 788 µs | 8.29 ms | 94.5 ms | 1.17 |  |
| ours:new-tree | 575 µs | 6.31 ms | 67.0 ms | 1.14 |  |
| ours:new-document | 102 µs | 980 µs | 9.27 ms | 1.08 |  |
| simdjson | 17.8 µs | 174 µs | 2.37 ms | **1.26** |  |
| simdjson-bigint | 17.6 µs | 176 µs | 2.35 ms | **1.24** |  |
| yyjson | 40.7 µs | 468 µs | 4.57 ms | 1.10 |  |
| yyjson-raw | 41.2 µs | 484 µs | 4.57 ms | 1.08 |  |
| rapidjson | 37.3 µs | 331 µs | 3.20 ms | 1.09 |  |
| rapidjson-length | 139 µs | 1.40 ms | 13.9 ms | 1.10 |  |
| rapidjson-strict | 370 µs | 4.19 ms | 41.0 ms | 1.10 |  |
| nlohmann | 735 µs | 8.22 ms | 90.0 ms | 1.15 |  |
| serde | 166 µs | 2.07 ms | 25.9 ms | **1.22** |  |
| serde-roundtrip | 172 µs | 2.13 ms | 33.3 ms | **1.32** |  |
| serde-exact | 206 µs | 2.52 ms | 28.5 ms | 1.17 |  |
| python | 206 µs | 2.25 ms | 27.6 ms | **1.21** |  |
| python-exact | 205 µs | 2.25 ms | 27.9 ms | **1.21** |  |
| lean-core | 871 µs | 9.24 ms | 106 ms | 1.17 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 3.41 µs (rejected) | 32.8 µs (rejected) | 299 µs (rejected) | 3.09 ms (rejected) | 1.01 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:new-tree | 19.7 µs (rejected) | 192 µs (rejected) | 1.98 ms (rejected) | 19.1 ms (rejected) | 0.98 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| ours:new-document | 20.3 µs (rejected) | 197 µs (rejected) | 1.98 ms (rejected) | 19.5 ms (rejected) | 0.99 | line 1, column 1002: expected the rest of a string, found the end of the text; line 1, column 10002: expected the rest of a string, found the end of the text |
| simdjson | 1.27 µs (rejected) | 1.74 µs (rejected) | 6.39 µs (rejected) | 52.7 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| simdjson-bigint | 1.26 µs (rejected) | 1.73 µs (rejected) | 6.39 µs (rejected) | 52.6 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 1.39 µs (rejected) | 3.33 µs (rejected) | 23.5 µs (rejected) | 238 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 1.38 µs (rejected) | 3.31 µs (rejected) | 23.6 µs (rejected) | 240 µs (rejected) |  | unexpected end of data |
| rapidjson | 1.45 µs (rejected) | 1.97 µs (rejected) | 7.16 µs (rejected) | 63.1 µs (rejected) |  | Missing a closing quotation mark in string. |
| rapidjson-length | 2.38 µs (rejected) | 8.88 µs (rejected) | 71.8 µs (rejected) | 701 µs (rejected) |  | Missing a closing quotation mark in string. |
| rapidjson-strict | 3.60 µs (rejected) | 23.5 µs (rejected) | 219 µs (rejected) | 2.39 ms (rejected) | 1.04 | Missing a closing quotation mark in string. |
| nlohmann | 9.16 µs (rejected) | 48.3 µs (rejected) | 439 µs (rejected) | 4.63 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 1, column 1002: syntax error while parsing value - invalid string: missing closing quote; last re; [json.exception.parse_error.101] parse error at line 1, column 10002: syntax error while parsing value - invalid string: missing closing quote; last r |
| serde | 103 ns (rejected) | 781 ns (rejected) | 7.68 µs (rejected) | 78.1 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| serde-roundtrip | 103 ns (rejected) | 747 ns (rejected) | 7.27 µs (rejected) | 77.2 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| serde-exact | 111 ns (rejected) | 777 ns (rejected) | 7.68 µs (rejected) | 78.2 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| python | 3.02 µs (rejected) | 8.03 µs (rejected) | 59.0 µs (rejected) | 581 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| python-exact | 4.44 µs (rejected) | 9.24 µs (rejected) | 60.1 µs (rejected) | 598 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 3.49 µs (rejected) | 30.3 µs (rejected) | 299 µs (rejected) | 3.09 ms (rejected) | 1.01 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 26.5 µs (rejected) | 319 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:new-tree | 31.9 µs (rejected) | 329 µs (rejected) | 3.53 ms (rejected) | 37.1 ms (rejected) | 1.02 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| ours:new-document | 31.8 µs (rejected) | 338 µs (rejected) | 3.40 ms (rejected) | 36.6 ms (rejected) | 1.03 | line 1, column 1001: expected a value or ']', found the end of the text; line 1, column 10001: expected a value or ']', found the end of the text |
| simdjson | 1.78 µs (rejected) | 6.99 µs (rejected) | 58.1 µs (rejected) | 574 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 1.78 µs (rejected) | 6.96 µs (rejected) | 58.2 µs (rejected) | 575 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 2.30 µs (rejected) | 11.0 µs (rejected) | 134 µs (rejected) | 1.49 ms (rejected) | 1.05 | unexpected end of data |
| yyjson-raw | 2.29 µs (rejected) | 10.9 µs (rejected) | 133 µs (rejected) | 1.48 ms (rejected) | 1.04 | unexpected end of data |
| rapidjson | 9.61 µs (rejected) | 85.7 µs (rejected) | 1.06 ms (rejected) | crash |  | Invalid value.; SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 10.6 µs (rejected) | 102 µs (rejected) | 1.31 ms (rejected) | crash | 1.11 | Invalid value.; SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 9.69 µs (rejected) | 84.7 µs (rejected) | 1.04 ms (rejected) | crash |  | Invalid value.; SIGSEGV (stack overflow, most likely) |
| nlohmann | 60.5 µs (rejected) | 548 µs (rejected) | 5.45 ms (rejected) | 53.8 ms (rejected) | 0.99 | [json.exception.parse_error.101] parse error at line 1, column 1001: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 10001: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 2.87 µs (rejected) | 2.84 µs (rejected) | 2.87 µs (rejected) | 2.84 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 2.92 µs (rejected) | 2.88 µs (rejected) | 2.87 µs (rejected) | 2.88 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.85 µs (rejected) | 2.90 µs (rejected) | 2.93 µs (rejected) | 2.90 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 24.6 µs (rejected) | 261 µs (rejected) | 2.16 ms (rejected) | 2.24 ms (rejected) | 0.02 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| python-exact | 26.7 µs (rejected) | 256 µs (rejected) | 2.23 ms (rejected) | 2.29 ms (rejected) | 0.01 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| lean-core | 27.9 µs (rejected) | 339 µs (rejected) | 422 µs (rejected) | 1.22 ms (rejected) | 0.46 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:baseline | 39.4 µs (rejected) | 435 µs (rejected) | 4.19 ms (rejected) | 44.8 ms (rejected) | 1.03 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:new-tree | 46.1 µs (rejected) | 457 µs (rejected) | 4.82 ms (rejected) | 47.6 ms (rejected) | 0.99 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| ours:new-document | 45.9 µs (rejected) | 450 µs (rejected) | 4.79 ms (rejected) | 47.1 ms (rejected) | 0.99 | line 1, column 2002: expected a value, found the end of the text; line 1, column 20002: expected a value, found the end of the text |
| simdjson | 2.36 µs (rejected) | 12.7 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 2.35 µs (rejected) | 12.7 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 1.00 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 3.98 µs (rejected) | 28.4 µs (rejected) | 278 µs (rejected) | 2.87 ms (rejected) | 1.01 | unexpected end of data |
| yyjson-raw | 4.29 µs (rejected) | 31.0 µs (rejected) | 303 µs (rejected) | 3.11 ms (rejected) | 1.01 | unexpected end of data |
| rapidjson | 5.69 µs (rejected) | 41.7 µs (rejected) | 401 µs (rejected) | 4.07 ms (rejected) | 1.01 | Invalid value. |
| rapidjson-length | 6.14 µs (rejected) | 44.1 µs (rejected) | 424 µs (rejected) | 4.24 ms (rejected) | 1.00 | Invalid value. |
| rapidjson-strict | 8.29 µs (rejected) | 64.4 µs (rejected) | 630 µs (rejected) | 6.29 ms (rejected) | 1.00 | Invalid value. |
| nlohmann | 32.2 µs (rejected) | 288 µs (rejected) | 2.88 ms (rejected) | 30.0 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 1, column 2002: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 20002: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 12.7 µs (rejected) | 127 µs (rejected) | 1.28 ms (rejected) | 13.7 ms (rejected) | 1.03 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| serde-roundtrip | 13.5 µs (rejected) | 135 µs (rejected) | 1.35 ms (rejected) | 14.4 ms (rejected) | 1.03 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| serde-exact | 28.1 µs (rejected) | 335 µs (rejected) | 3.43 ms (rejected) | 34.7 ms (rejected) | 1.00 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| python | 25.4 µs (rejected) | 222 µs (rejected) | 2.18 ms (rejected) | 22.0 ms (rejected) | 1.00 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| python-exact | 27.0 µs (rejected) | 225 µs (rejected) | 2.20 ms (rejected) | 22.0 ms (rejected) | 1.00 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| lean-core | 37.7 µs (rejected) | 396 µs (rejected) | 4.03 ms (rejected) | 43.0 ms (rejected) | 1.03 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |

### `different_names`, `read`: one object with N different names

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.39 ms | 6.56 ms | 30.0 ms | 1.10 |  |
| ours:new-tree | 1.21 ms | 5.58 ms | 27.3 ms | 1.15 |  |
| ours:new-document | 118 µs | 475 µs | 1.90 ms | 1.00 |  |
| simdjson | 29.8 µs | 119 µs | 485 µs | 1.01 |  |
| simdjson-bigint | 29.3 µs | 120 µs | 486 µs | 1.01 |  |
| yyjson | 27.1 µs | 113 µs | 515 µs | 1.09 |  |
| yyjson-raw | 30.3 µs | 126 µs | 562 µs | 1.08 |  |
| rapidjson | 86.7 µs | 357 µs | 1.46 ms | 1.01 |  |
| rapidjson-length | 90.2 µs | 368 µs | 1.47 ms | 1.00 |  |
| rapidjson-strict | 147 µs | 636 µs | 2.65 ms | 1.03 |  |
| nlohmann | 955 µs | 4.16 ms | 17.1 ms | 1.02 |  |
| serde | 663 µs | 3.51 ms | 15.3 ms | 1.06 |  |
| serde-roundtrip | 659 µs | 3.50 ms | 15.5 ms | 1.07 |  |
| serde-exact | 724 µs | 3.92 ms | 16.9 ms | 1.06 |  |
| python | 399 µs | 1.82 ms | 9.73 ms | **1.21** |  |
| python-exact | 403 µs | 1.84 ms | 9.78 ms | **1.21** |  |
| lean-core | 1.87 ms | 8.59 ms | 39.2 ms | 1.10 |  |

### `names_twice`, `read`: one object with N different names, each twice

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 2.56 ms | 11.7 ms | 53.7 ms | 1.10 |  |
| ours:new-tree | 5.71 ms | 26.5 ms | 129 ms | 1.14 |  |
| ours:new-document | 236 µs | 986 µs | 3.90 ms | 0.99 |  |
| simdjson | 59.0 µs | 241 µs | 972 µs | 1.01 |  |
| simdjson-bigint | 58.9 µs | 241 µs | 978 µs | 1.01 |  |
| yyjson | 54.0 µs | 243 µs | 1.03 ms | 1.04 |  |
| yyjson-raw | 60.6 µs | 267 µs | 1.12 ms | 1.03 |  |
| rapidjson | 171 µs | 726 µs | 2.90 ms | 1.00 |  |
| rapidjson-length | 177 µs | 731 µs | 2.97 ms | 1.01 |  |
| rapidjson-strict | 294 µs | 1.29 ms | 5.45 ms | 1.04 |  |
| nlohmann | 1.66 ms | 7.04 ms | 29.5 ms | 1.03 |  |
| serde | 1.11 ms | 5.57 ms | 24.5 ms | 1.07 |  |
| serde-roundtrip | 1.09 ms | 5.55 ms | 24.5 ms | 1.07 |  |
| serde-exact | 1.32 ms | 6.89 ms | 29.2 ms | 1.04 |  |
| python | 747 µs | 3.32 ms | 17.3 ms | 1.19 |  |
| python-exact | 749 µs | 3.33 ms | 17.5 ms | 1.20 |  |
| lean-core | 1.91 ms (rejected) | 8.91 ms (rejected) | 40.0 ms (rejected) | 1.08 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `cut_strings`, `read`: N strings, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 456 µs (rejected) | 1.98 ms (rejected) | 7.81 ms (rejected) | 0.99 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |
| ours:new-tree | 1.91 ms (rejected) | 7.70 ms (rejected) | 30.4 ms (rejected) | 0.99 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.96 ms (rejected) | 7.76 ms (rejected) | 30.2 ms (rejected) | 0.98 | line 1, column 95001: expected ',' or ']', found the end of the text; line 1, column 380001: expected ',' or ']', found the end of the text |
| simdjson | 9.33 µs (rejected) | 33.5 µs (rejected) | 130 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 9.30 µs (rejected) | 33.4 µs (rejected) | 130 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 26.8 µs (rejected) | 105 µs (rejected) | 504 µs (rejected) | 1.13 | unexpected end of data |
| yyjson-raw | 26.8 µs (rejected) | 108 µs (rejected) | 504 µs (rejected) | 1.11 | unexpected end of data |
| rapidjson | 87.3 µs (rejected) | 345 µs (rejected) | 1.30 ms (rejected) | 0.96 | Missing a comma or ']' after an array element. |
| rapidjson-length | 115 µs (rejected) | 456 µs (rejected) | 1.85 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 267 µs (rejected) | 1.05 ms (rejected) | 4.27 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| nlohmann | 555 µs (rejected) | 2.24 ms (rejected) | 9.10 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 95001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 380001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 184 µs (rejected) | 746 µs (rejected) | 3.11 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 95000; EOF while parsing a list at line 1 column 380000 |
| serde-roundtrip | 182 µs (rejected) | 745 µs (rejected) | 3.11 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 95000; EOF while parsing a list at line 1 column 380000 |
| serde-exact | 192 µs (rejected) | 787 µs (rejected) | 3.27 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 95000; EOF while parsing a list at line 1 column 380000 |
| python | 160 µs (rejected) | 681 µs (rejected) | 3.44 ms (rejected) | 1.17 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| python-exact | 163 µs (rejected) | 704 µs (rejected) | 3.43 ms (rejected) | 1.14 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| lean-core | 460 µs (rejected) | 1.89 ms (rejected) | 7.50 ms (rejected) | 0.99 | offset 95000: unexpected end of input; offset 380000: unexpected end of input |

### `wrong_strings`, `read`: N strings, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 456 µs (rejected) | 4.82 ms (rejected) ! | 7.83 ms (rejected) | 0.35 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |
| ours:new-tree | 1.96 ms (rejected) | 7.73 ms (rejected) | 30.9 ms (rejected) | 1.00 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| ours:new-document | 1.88 ms (rejected) | 7.62 ms (rejected) | 32.2 ms (rejected) | 1.04 | line 1, column 95001: expected ',' or ']', found 'x'; line 1, column 380001: expected ',' or ']', found 'x' |
| simdjson | 9.45 µs (rejected) | 33.8 µs (rejected) | 132 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 9.43 µs (rejected) | 33.9 µs (rejected) | 132 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 26.8 µs (rejected) | 105 µs (rejected) | 504 µs (rejected) | 1.13 | unexpected character, expected ',' or ']' |
| yyjson-raw | 26.8 µs (rejected) | 105 µs (rejected) | 505 µs (rejected) | 1.13 | unexpected character, expected ',' or ']' |
| rapidjson | 81.9 µs (rejected) | 308 µs (rejected) | 1.38 ms (rejected) | 1.08 | Missing a comma or ']' after an array element. |
| rapidjson-length | 103 µs (rejected) | 423 µs (rejected) | 1.79 ms (rejected) | 1.04 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 262 µs (rejected) | 1.06 ms (rejected) | 4.24 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 551 µs (rejected) | 2.23 ms (rejected) | 9.07 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 95001: syntax error while parsing array - invalid literal; last read: ' sixteen letters; [json.exception.parse_error.101] parse error at line 1, column 380001: syntax error while parsing array - invalid literal; last read: ' sixteen letter |
| serde | 183 µs (rejected) | 762 µs (rejected) | 3.10 ms (rejected) | 1.01 | expected `,` or `]` at line 1 column 95001; expected `,` or `]` at line 1 column 380001 |
| serde-roundtrip | 184 µs (rejected) | 744 µs (rejected) | 3.10 ms (rejected) | 1.03 | expected `,` or `]` at line 1 column 95001; expected `,` or `]` at line 1 column 380001 |
| serde-exact | 191 µs (rejected) | 782 µs (rejected) | 3.46 ms (rejected) | 1.07 | expected `,` or `]` at line 1 column 95001; expected `,` or `]` at line 1 column 380001 |
| python | 170 µs (rejected) | 672 µs (rejected) | 3.41 ms (rejected) | 1.17 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| python-exact | 162 µs (rejected) | 661 µs (rejected) | 3.46 ms (rejected) | 1.19 | JSONDecodeError: Expecting ',' delimiter: line 1 column 95001 (char 95000); JSONDecodeError: Expecting ',' delimiter: line 1 column 380001 (char 380000) |
| lean-core | 495 µs (rejected) | 2.00 ms (rejected) | 7.49 ms (rejected) | 0.95 | offset 95001: unexpected character in array; offset 380001: unexpected character in array |

### `cut_strings_escapes`, `read`: N strings with escapes, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.02 ms (rejected) | 4.35 ms (rejected) | 17.3 ms (rejected) | 0.99 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |
| ours:new-tree | 3.07 ms (rejected) | 12.4 ms (rejected) | 49.7 ms (rejected) | 1.00 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| ours:new-document | 3.21 ms (rejected) | 12.4 ms (rejected) | 49.1 ms (rejected) | 0.99 | line 1, column 140001: expected ',' or ']', found the end of the text; line 1, column 560001: expected ',' or ']', found the end of the text |
| simdjson | 12.9 µs (rejected) | 48.2 µs (rejected) | 187 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 12.8 µs (rejected) | 48.1 µs (rejected) | 187 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 69.9 µs (rejected) | 281 µs (rejected) | 1.19 ms (rejected) | 1.04 | unexpected end of data |
| yyjson-raw | 71.6 µs (rejected) | 276 µs (rejected) | 1.18 ms (rejected) | 1.05 | unexpected end of data |
| rapidjson | 126 µs (rejected) | 484 µs (rejected) | 1.95 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 131 µs (rejected) | 510 µs (rejected) | 2.01 ms (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 138 µs (rejected) | 545 µs (rejected) | 2.16 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 583 µs (rejected) | 2.37 ms (rejected) | 9.22 ms (rejected) | 0.98 | [json.exception.parse_error.101] parse error at line 1, column 140001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 560001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 282 µs (rejected) | 1.14 ms (rejected) | 4.58 ms (rejected) | 1.01 | EOF while parsing a list at line 1 column 140000; EOF while parsing a list at line 1 column 560000 |
| serde-roundtrip | 275 µs (rejected) | 1.14 ms (rejected) | 4.73 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 140000; EOF while parsing a list at line 1 column 560000 |
| serde-exact | 285 µs (rejected) | 1.18 ms (rejected) | 4.71 ms (rejected) | 1.00 | EOF while parsing a list at line 1 column 140000; EOF while parsing a list at line 1 column 560000 |
| python | 562 µs (rejected) | 2.48 ms (rejected) | 10.8 ms (rejected) | 1.06 | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| python-exact | 549 µs (rejected) | 2.45 ms (rejected) | 10.6 ms (rejected) | 1.06 | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| lean-core | 1.12 ms (rejected) | 4.36 ms (rejected) | 17.4 ms (rejected) | 1.00 | offset 140000: unexpected end of input; offset 560000: unexpected end of input |

### `wrong_strings_escapes`, `read`: N strings with escapes, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.04 ms (rejected) | 4.25 ms (rejected) | 17.6 ms (rejected) | 1.03 | offset 140001: unexpected character in array; offset 560001: unexpected character in array |
| ours:new-tree | 3.07 ms (rejected) | 12.5 ms (rejected) | 49.8 ms (rejected) | 1.00 | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| ours:new-document | 3.06 ms (rejected) | 12.4 ms (rejected) | 49.9 ms (rejected) | 1.01 | line 1, column 140001: expected ',' or ']', found 'x'; line 1, column 560001: expected ',' or ']', found 'x' |
| simdjson | 12.8 µs (rejected) | 47.5 µs (rejected) | 192 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 12.8 µs (rejected) | 47.5 µs (rejected) | 190 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 71.6 µs (rejected) | 286 µs (rejected) | 1.20 ms (rejected) | 1.04 | unexpected character, expected ',' or ']' |
| yyjson-raw | 70.6 µs (rejected) | 285 µs (rejected) | 1.22 ms (rejected) | 1.05 | unexpected character, expected ',' or ']' |
| rapidjson | 123 µs (rejected) | 472 µs (rejected) | 1.88 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-length | 132 µs (rejected) | 518 µs (rejected) | 2.04 ms (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 137 µs (rejected) | 546 µs (rejected) | 2.20 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| nlohmann | 583 µs (rejected) | 2.36 ms (rejected) | 9.27 ms (rejected) | 0.99 | [json.exception.parse_error.101] parse error at line 1, column 140001: syntax error while parsing array - invalid literal; last read: ' a nb  c u00e9 ; [json.exception.parse_error.101] parse error at line 1, column 560001: syntax error while parsing array - invalid literal; last read: ' a nb  c u00e9  |
| serde | 286 µs (rejected) | 1.16 ms (rejected) | 4.55 ms (rejected) | 0.99 | expected `,` or `]` at line 1 column 140001; expected `,` or `]` at line 1 column 560001 |
| serde-roundtrip | 280 µs (rejected) | 1.17 ms (rejected) | 4.52 ms (rejected) | 0.98 | expected `,` or `]` at line 1 column 140001; expected `,` or `]` at line 1 column 560001 |
| serde-exact | 285 µs (rejected) | 1.20 ms (rejected) | 4.81 ms (rejected) | 1.00 | expected `,` or `]` at line 1 column 140001; expected `,` or `]` at line 1 column 560001 |
| python | 561 µs (rejected) | 2.49 ms (rejected) | 10.8 ms (rejected) | 1.06 | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| python-exact | 549 µs (rejected) | 2.47 ms (rejected) | 10.6 ms (rejected) | 1.05 | JSONDecodeError: Expecting ',' delimiter: line 1 column 140001 (char 140000); JSONDecodeError: Expecting ',' delimiter: line 1 column 560001 (char 560000) |
| lean-core | 1.11 ms (rejected) | 4.59 ms (rejected) | 17.1 ms (rejected) | 0.95 | offset 140001: unexpected character in array; offset 560001: unexpected character in array |

### `cut_strings_non_ascii`, `read`: N strings that are not ASCII, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 494 µs (rejected) | 1.94 ms (rejected) | 7.97 ms (rejected) | 1.02 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |
| ours:new-tree | 2.23 ms (rejected) | 8.94 ms (rejected) | 35.5 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 2.25 ms (rejected) | 8.79 ms (rejected) | 35.8 ms (rejected) | 1.01 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| simdjson | 14.3 µs (rejected) | 53.3 µs (rejected) | 210 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 14.3 µs (rejected) | 53.2 µs (rejected) | 210 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 76.2 µs (rejected) | 308 µs (rejected) | 1.28 ms (rejected) | 1.03 | unexpected end of data |
| yyjson-raw | 78.7 µs (rejected) | 306 µs (rejected) | 1.27 ms (rejected) | 1.03 | unexpected end of data |
| rapidjson | 78.7 µs (rejected) | 316 µs (rejected) | 1.29 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 119 µs (rejected) | 458 µs (rejected) | 1.99 ms (rejected) | 1.06 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 195 µs (rejected) | 780 µs (rejected) | 3.70 ms (rejected) | 1.12 | Missing a comma or ']' after an array element. |
| nlohmann | 514 µs (rejected) | 2.11 ms (rejected) | 8.58 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 100001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 400001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 193 µs (rejected) | 775 µs (rejected) | 3.24 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 100000; EOF while parsing a list at line 1 column 400000 |
| serde-roundtrip | 192 µs (rejected) | 776 µs (rejected) | 3.19 ms (rejected) | 1.02 | EOF while parsing a list at line 1 column 100000; EOF while parsing a list at line 1 column 400000 |
| serde-exact | 196 µs (rejected) | 810 µs (rejected) | 3.36 ms (rejected) | 1.03 | EOF while parsing a list at line 1 column 100000; EOF while parsing a list at line 1 column 400000 |
| python | 340 µs (rejected) | 1.57 ms (rejected) | 7.31 ms (rejected) | 1.11 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| python-exact | 339 µs (rejected) | 1.53 ms (rejected) | 7.20 ms (rejected) | 1.12 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 483 µs (rejected) | 1.91 ms (rejected) | 7.95 ms (rejected) | 1.03 | offset 100000: unexpected end of input; offset 400000: unexpected end of input |

### `wrong_strings_non_ascii`, `read`: N strings that are not ASCII, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 496 µs (rejected) | 1.96 ms (rejected) | 8.14 ms (rejected) | 1.03 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |
| ours:new-tree | 2.27 ms (rejected) | 9.51 ms (rejected) | 35.2 ms (rejected) | 0.94 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 2.41 ms (rejected) | 8.71 ms (rejected) | 35.4 ms (rejected) | 1.01 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| simdjson | 14.3 µs (rejected) | 53.6 µs (rejected) | 210 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 14.3 µs (rejected) | 53.3 µs (rejected) | 211 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 77.9 µs (rejected) | 318 µs (rejected) | 1.23 ms (rejected) | 0.97 | unexpected character, expected ',' or ']' |
| yyjson-raw | 76.8 µs (rejected) | 309 µs (rejected) | 1.29 ms (rejected) | 1.03 | unexpected character, expected ',' or ']' |
| rapidjson | 78.9 µs (rejected) | 339 µs (rejected) | 1.31 ms (rejected) | 0.98 | Missing a comma or ']' after an array element. |
| rapidjson-length | 112 µs (rejected) | 471 µs (rejected) | 2.02 ms (rejected) | 1.05 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 209 µs (rejected) | 829 µs (rejected) | 3.32 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 521 µs (rejected) | 2.11 ms (rejected) | 8.56 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 100001: syntax error while parsing array - invalid literal; last read: '   tre         ; [json.exception.parse_error.101] parse error at line 1, column 400001: syntax error while parsing array - invalid literal; last read: '   tre          |
| serde | 191 µs (rejected) | 777 µs (rejected) | 3.27 ms (rejected) | 1.04 | expected `,` or `]` at line 1 column 100001; expected `,` or `]` at line 1 column 400001 |
| serde-roundtrip | 188 µs (rejected) | 779 µs (rejected) | 3.23 ms (rejected) | 1.03 | expected `,` or `]` at line 1 column 100001; expected `,` or `]` at line 1 column 400001 |
| serde-exact | 198 µs (rejected) | 813 µs (rejected) | 3.39 ms (rejected) | 1.03 | expected `,` or `]` at line 1 column 100001; expected `,` or `]` at line 1 column 400001 |
| python | 340 µs (rejected) | 1.55 ms (rejected) | 7.29 ms (rejected) | 1.12 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| python-exact | 337 µs (rejected) | 1.54 ms (rejected) | 7.20 ms (rejected) | 1.11 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 483 µs (rejected) | 1.91 ms (rejected) | 7.78 ms (rejected) | 1.01 | offset 100001: unexpected character in array; offset 400001: unexpected character in array |

### `cut_numbers`, `read`: N decimals, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 807 µs (rejected) | 3.28 ms (rejected) | 13.0 ms (rejected) | 1.00 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |
| ours:new-tree | 866 µs (rejected) | 3.48 ms (rejected) | 13.7 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| ours:new-document | 860 µs (rejected) | 3.53 ms (rejected) | 13.9 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found the end of the text; line 1, column 260001: expected ',' or ']', found the end of the text |
| simdjson | 7.69 µs (rejected) | 26.9 µs (rejected) | 105 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 7.71 µs (rejected) | 27.0 µs (rejected) | 105 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 38.5 µs (rejected) | 151 µs (rejected) | 623 µs (rejected) | 1.02 | unexpected end of data |
| yyjson-raw | 29.8 µs (rejected) | 116 µs (rejected) | 572 µs (rejected) | 1.15 | unexpected end of data |
| rapidjson | 54.7 µs (rejected) | 210 µs (rejected) | 866 µs (rejected) | 1.02 | Missing a comma or ']' after an array element. |
| rapidjson-length | 58.7 µs (rejected) | 210 µs (rejected) | 830 µs (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 66.6 µs (rejected) | 258 µs (rejected) | 1.03 ms (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| nlohmann | 546 µs (rejected) | 2.12 ms (rejected) | 8.54 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 65001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 260001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 94.3 µs (rejected) | 380 µs (rejected) | 1.54 ms (rejected) | 1.01 | EOF while parsing a list at line 1 column 65000; EOF while parsing a list at line 1 column 260000 |
| serde-roundtrip | 101 µs (rejected) | 404 µs (rejected) | 1.59 ms (rejected) | 0.99 | EOF while parsing a list at line 1 column 65000; EOF while parsing a list at line 1 column 260000 |
| serde-exact | 256 µs (rejected) | 1.07 ms (rejected) | 4.34 ms (rejected) | 1.01 | EOF while parsing a list at line 1 column 65000; EOF while parsing a list at line 1 column 260000 |
| python | 251 µs (rejected) | 965 µs (rejected) | 4.29 ms (rejected) | 1.08 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| python-exact | 699 µs (rejected) | 3.57 ms (rejected) | 14.8 ms (rejected) | 1.03 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 806 µs (rejected) | 3.31 ms (rejected) | 13.1 ms (rejected) | 1.00 | offset 65000: unexpected end of input; offset 260000: unexpected end of input |

### `wrong_numbers`, `read`: N decimals, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 813 µs (rejected) | 3.27 ms (rejected) | 13.0 ms (rejected) | 1.00 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |
| ours:new-tree | 859 µs (rejected) | 3.48 ms (rejected) | 13.7 ms (rejected) | 0.99 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| ours:new-document | 875 µs (rejected) | 3.61 ms (rejected) | 13.7 ms (rejected) | 0.96 | line 1, column 65001: expected ',' or ']', found 'x'; line 1, column 260001: expected ',' or ']', found 'x' |
| simdjson | 7.81 µs (rejected) | 27.5 µs (rejected) | 107 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 7.88 µs (rejected) | 27.5 µs (rejected) | 106 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 38.5 µs (rejected) | 151 µs (rejected) | 618 µs (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| yyjson-raw | 29.6 µs (rejected) | 117 µs (rejected) | 541 µs (rejected) | 1.11 | unexpected character, expected ',' or ']' |
| rapidjson | 56.7 µs (rejected) | 217 µs (rejected) | 849 µs (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| rapidjson-length | 56.9 µs (rejected) | 215 µs (rejected) | 849 µs (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 65.5 µs (rejected) | 265 µs (rejected) | 1.02 ms (rejected) | 0.97 | Missing a comma or ']' after an array element. |
| nlohmann | 565 µs (rejected) | 2.12 ms (rejected) | 8.70 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 1, column 65001: syntax error while parsing array - invalid literal; last read: '-123.4567e-8x'; ; [json.exception.parse_error.101] parse error at line 1, column 260001: syntax error while parsing array - invalid literal; last read: '-123.4567e-8x'; |
| serde | 94.1 µs (rejected) | 379 µs (rejected) | 1.55 ms (rejected) | 1.02 | expected `,` or `]` at line 1 column 65001; expected `,` or `]` at line 1 column 260001 |
| serde-roundtrip | 98.6 µs (rejected) | 402 µs (rejected) | 1.59 ms (rejected) | 0.99 | expected `,` or `]` at line 1 column 65001; expected `,` or `]` at line 1 column 260001 |
| serde-exact | 265 µs (rejected) | 1.06 ms (rejected) | 4.45 ms (rejected) | 1.03 | expected `,` or `]` at line 1 column 65001; expected `,` or `]` at line 1 column 260001 |
| python | 241 µs (rejected) | 951 µs (rejected) | 4.31 ms (rejected) | 1.09 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| python-exact | 707 µs (rejected) | 3.57 ms (rejected) | 14.8 ms (rejected) | 1.03 | JSONDecodeError: Expecting ',' delimiter: line 1 column 65001 (char 65000); JSONDecodeError: Expecting ',' delimiter: line 1 column 260001 (char 260000) |
| lean-core | 814 µs (rejected) | 3.26 ms (rejected) | 13.1 ms (rejected) | 1.00 | offset 65001: unexpected character in array; offset 260001: unexpected character in array |

### `cut_literals`, `read`: N times null, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 166 µs (rejected) | 647 µs (rejected) | 2.62 ms (rejected) | 1.01 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |
| ours:new-tree | 453 µs (rejected) | 1.88 ms (rejected) | 7.15 ms (rejected) | 0.96 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| ours:new-document | 459 µs (rejected) | 1.84 ms (rejected) | 7.33 ms (rejected) | 1.00 | line 1, column 25001: expected ',' or ']', found the end of the text; line 1, column 100001: expected ',' or ']', found the end of the text |
| simdjson | 5.33 µs (rejected) | 17.7 µs (rejected) | 67.0 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 5.32 µs (rejected) | 17.7 µs (rejected) | 67.3 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 7.93 µs (rejected) | 28.0 µs (rejected) | 115 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 7.94 µs (rejected) | 27.9 µs (rejected) | 116 µs (rejected) |  | unexpected end of data |
| rapidjson | 15.8 µs (rejected) | 57.9 µs (rejected) | 232 µs (rejected) |  | Missing a comma or ']' after an array element. |
| rapidjson-length | 19.8 µs (rejected) | 73.5 µs (rejected) | 289 µs (rejected) |  | Missing a comma or ']' after an array element. |
| rapidjson-strict | 15.8 µs (rejected) | 57.9 µs (rejected) | 232 µs (rejected) |  | Missing a comma or ']' after an array element. |
| nlohmann | 137 µs (rejected) | 536 µs (rejected) | 2.22 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 1, column 25001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 100001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 59.5 µs (rejected) | 238 µs (rejected) | 966 µs (rejected) | 1.01 | EOF while parsing a list at line 1 column 25000; EOF while parsing a list at line 1 column 100000 |
| serde-roundtrip | 59.0 µs (rejected) | 236 µs (rejected) | 966 µs (rejected) | 1.02 | EOF while parsing a list at line 1 column 25000; EOF while parsing a list at line 1 column 100000 |
| serde-exact | 49.1 µs (rejected) | 190 µs (rejected) | 789 µs (rejected) | 1.03 | EOF while parsing a list at line 1 column 25000; EOF while parsing a list at line 1 column 100000 |
| python | 40.6 µs (rejected) | 149 µs (rejected) | 587 µs (rejected) | 0.99 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| python-exact | 41.4 µs (rejected) | 154 µs (rejected) | 591 µs (rejected) | 0.97 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| lean-core | 161 µs (rejected) | 656 µs (rejected) | 2.65 ms (rejected) | 1.01 | offset 25000: unexpected end of input; offset 100000: unexpected end of input |

### `wrong_literals`, `read`: N times null, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 162 µs (rejected) | 651 µs (rejected) | 2.62 ms (rejected) | 1.00 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |
| ours:new-tree | 457 µs (rejected) | 1.83 ms (rejected) | 7.16 ms (rejected) | 0.98 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| ours:new-document | 454 µs (rejected) | 1.81 ms (rejected) | 7.18 ms (rejected) | 0.99 | line 1, column 25001: expected ',' or ']', found 'x'; line 1, column 100001: expected ',' or ']', found 'x' |
| simdjson | 5.38 µs (rejected) | 17.6 µs (rejected) | 66.9 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 5.37 µs (rejected) | 17.6 µs (rejected) | 66.8 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 7.93 µs (rejected) | 28.0 µs (rejected) | 115 µs (rejected) |  | unexpected character, expected ',' or ']' |
| yyjson-raw | 7.94 µs (rejected) | 27.9 µs (rejected) | 116 µs (rejected) |  | unexpected character, expected ',' or ']' |
| rapidjson | 15.8 µs (rejected) | 58.0 µs (rejected) | 232 µs (rejected) |  | Missing a comma or ']' after an array element. |
| rapidjson-length | 19.8 µs (rejected) | 73.4 µs (rejected) | 289 µs (rejected) |  | Missing a comma or ']' after an array element. |
| rapidjson-strict | 15.8 µs (rejected) | 57.9 µs (rejected) | 233 µs (rejected) |  | Missing a comma or ']' after an array element. |
| nlohmann | 160 µs (rejected) | 600 µs (rejected) | 2.45 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 25001: syntax error while parsing array - invalid literal; last read: '[null,null,null,; [json.exception.parse_error.101] parse error at line 1, column 100001: syntax error while parsing array - invalid literal; last read: '[null,null,null |
| serde | 59.5 µs (rejected) | 237 µs (rejected) | 964 µs (rejected) | 1.01 | expected `,` or `]` at line 1 column 25001; expected `,` or `]` at line 1 column 100001 |
| serde-roundtrip | 58.8 µs (rejected) | 240 µs (rejected) | 968 µs (rejected) | 1.01 | expected `,` or `]` at line 1 column 25001; expected `,` or `]` at line 1 column 100001 |
| serde-exact | 48.8 µs (rejected) | 187 µs (rejected) | 756 µs (rejected) | 1.01 | expected `,` or `]` at line 1 column 25001; expected `,` or `]` at line 1 column 100001 |
| python | 40.0 µs (rejected) | 149 µs (rejected) | 588 µs (rejected) | 0.99 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| python-exact | 42.1 µs (rejected) | 153 µs (rejected) | 590 µs (rejected) | 0.97 | JSONDecodeError: Expecting ',' delimiter: line 1 column 25001 (char 25000); JSONDecodeError: Expecting ',' delimiter: line 1 column 100001 (char 100000) |
| lean-core | 162 µs (rejected) | 662 µs (rejected) | 2.67 ms (rejected) | 1.01 | offset 25001: unexpected character in array; offset 100001: unexpected character in array |

### `cut_small_arrays`, `read`: N arrays side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 595 µs (rejected) | 2.40 ms (rejected) | 9.67 ms (rejected) | 1.00 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |
| ours:new-tree | 1.24 ms (rejected) | 4.90 ms (rejected) | 18.9 ms (rejected) | 0.97 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.20 ms (rejected) | 4.97 ms (rejected) | 18.9 ms (rejected) | 0.96 | line 1, column 45001: expected ',' or ']', found the end of the text; line 1, column 180001: expected ',' or ']', found the end of the text |
| simdjson | 70.2 µs (rejected) | 279 µs (rejected) | 1.11 ms (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 70.1 µs (rejected) | 278 µs (rejected) | 1.11 ms (rejected) | 1.00 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 51.6 µs (rejected) | 195 µs (rejected) | 806 µs (rejected) | 1.02 | unexpected end of data |
| yyjson-raw | 57.1 µs (rejected) | 215 µs (rejected) | 863 µs (rejected) | 1.00 | unexpected end of data |
| rapidjson | 135 µs (rejected) | 549 µs (rejected) | 2.26 ms (rejected) | 1.02 | Missing a comma or ']' after an array element. |
| rapidjson-length | 142 µs (rejected) | 581 µs (rejected) | 2.31 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 145 µs (rejected) | 590 µs (rejected) | 2.38 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 998 µs (rejected) | 4.09 ms (rejected) | 16.5 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 45001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 180001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 507 µs (rejected) | 2.16 ms (rejected) | 8.20 ms (rejected) | 0.96 | EOF while parsing a list at line 1 column 45000; EOF while parsing a list at line 1 column 180000 |
| serde-roundtrip | 516 µs (rejected) | 2.14 ms (rejected) | 8.57 ms (rejected) | 1.00 | EOF while parsing a list at line 1 column 45000; EOF while parsing a list at line 1 column 180000 |
| serde-exact | 752 µs (rejected) | 3.13 ms (rejected) | 11.7 ms (rejected) | 0.95 | EOF while parsing a list at line 1 column 45000; EOF while parsing a list at line 1 column 180000 |
| python | 608 µs (rejected) | 3.08 ms (rejected) | 15.4 ms (rejected) | 1.16 | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| python-exact | 600 µs (rejected) | 4.34 ms (rejected) | 15.4 ms (rejected) | 0.92 | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| lean-core | 608 µs (rejected) | 2.48 ms (rejected) | 10.1 ms (rejected) | 1.02 | offset 45000: unexpected end of input; offset 180000: unexpected end of input |

### `wrong_small_arrays`, `read`: N arrays side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 595 µs (rejected) | 2.40 ms (rejected) | 9.85 ms (rejected) | 1.02 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |
| ours:new-tree | 1.22 ms (rejected) | 4.91 ms (rejected) | 19.0 ms (rejected) | 0.98 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| ours:new-document | 1.19 ms (rejected) | 4.79 ms (rejected) | 19.1 ms (rejected) | 1.00 | line 1, column 45001: expected ',' or ']', found 'x'; line 1, column 180001: expected ',' or ']', found 'x' |
| simdjson | 27.0 µs (rejected) | 104 µs (rejected) | 412 µs (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 27.0 µs (rejected) | 104 µs (rejected) | 415 µs (rejected) | 1.00 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 50.2 µs (rejected) | 197 µs (rejected) | 791 µs (rejected) | 1.00 | unexpected character, expected ',' or ']' |
| yyjson-raw | 58.5 µs (rejected) | 209 µs (rejected) | 862 µs (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| rapidjson | 135 µs (rejected) | 548 µs (rejected) | 2.22 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 141 µs (rejected) | 574 µs (rejected) | 2.34 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 145 µs (rejected) | 589 µs (rejected) | 2.38 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| nlohmann | 993 µs (rejected) | 4.17 ms (rejected) | 16.5 ms (rejected) | 0.99 | [json.exception.parse_error.101] parse error at line 1, column 45001: syntax error while parsing array - invalid literal; last read: '1],[]]x'; expect; [json.exception.parse_error.101] parse error at line 1, column 180001: syntax error while parsing array - invalid literal; last read: '1],[]]x'; expec |
| serde | 517 µs (rejected) | 2.13 ms (rejected) | 8.13 ms (rejected) | 0.97 | expected `,` or `]` at line 1 column 45001; expected `,` or `]` at line 1 column 180001 |
| serde-roundtrip | 512 µs (rejected) | 2.10 ms (rejected) | 8.42 ms (rejected) | 1.00 | expected `,` or `]` at line 1 column 45001; expected `,` or `]` at line 1 column 180001 |
| serde-exact | 743 µs (rejected) | 3.15 ms (rejected) | 11.6 ms (rejected) | 0.94 | expected `,` or `]` at line 1 column 45001; expected `,` or `]` at line 1 column 180001 |
| python | 602 µs (rejected) | 3.15 ms (rejected) | 15.3 ms (rejected) | 1.14 | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| python-exact | 618 µs (rejected) | 3.08 ms (rejected) | 15.4 ms (rejected) | 1.16 | JSONDecodeError: Expecting ',' delimiter: line 1 column 45001 (char 45000); JSONDecodeError: Expecting ',' delimiter: line 1 column 180001 (char 180000) |
| lean-core | 610 µs (rejected) | 2.48 ms (rejected) | 10.00 ms (rejected) | 1.01 | offset 45001: unexpected character in array; offset 180001: unexpected character in array |

### `cut_small_objects`, `read`: N objects side by side, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 938 µs (rejected) | 3.79 ms (rejected) | 15.7 ms (rejected) | 1.02 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |
| ours:new-tree | 1.60 ms (rejected) | 6.35 ms (rejected) | 25.4 ms (rejected) | 1.00 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| ours:new-document | 1.61 ms (rejected) | 6.43 ms (rejected) | 25.4 ms (rejected) | 0.99 | line 1, column 75001: expected ',' or ']', found the end of the text; line 1, column 300001: expected ',' or ']', found the end of the text |
| simdjson | 28.8 µs (rejected) | 115 µs (rejected) | 442 µs (rejected) | 0.97 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 29.2 µs (rejected) | 113 µs (rejected) | 447 µs (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 55.2 µs (rejected) | 220 µs (rejected) | 889 µs (rejected) | 1.01 | unexpected end of data |
| yyjson-raw | 57.7 µs (rejected) | 237 µs (rejected) | 969 µs (rejected) | 1.01 | unexpected end of data |
| rapidjson | 177 µs (rejected) | 710 µs (rejected) | 2.84 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-length | 187 µs (rejected) | 752 µs (rejected) | 3.01 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 190 µs (rejected) | 768 µs (rejected) | 3.08 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 1.19 ms (rejected) | 4.94 ms (rejected) | 19.8 ms (rejected) | 1.00 | [json.exception.parse_error.101] parse error at line 1, column 75001: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 300001: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 718 µs (rejected) | 2.97 ms (rejected) | 11.4 ms (rejected) | 0.97 | EOF while parsing a list at line 1 column 75000; EOF while parsing a list at line 1 column 300000 |
| serde-roundtrip | 723 µs (rejected) | 3.02 ms (rejected) | 11.3 ms (rejected) | 0.95 | EOF while parsing a list at line 1 column 75000; EOF while parsing a list at line 1 column 300000 |
| serde-exact | 868 µs (rejected) | 3.51 ms (rejected) | 13.6 ms (rejected) | 0.98 | EOF while parsing a list at line 1 column 75000; EOF while parsing a list at line 1 column 300000 |
| python | 646 µs (rejected) | 3.39 ms (rejected) | 16.6 ms (rejected) | 1.15 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| python-exact | 655 µs (rejected) | 3.38 ms (rejected) | 16.2 ms (rejected) | 1.13 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| lean-core | 978 µs (rejected) | 3.94 ms (rejected) | 16.4 ms (rejected) | 1.03 | offset 75000: unexpected end of input; offset 300000: unexpected end of input |

### `wrong_small_objects`, `read`: N objects side by side, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 933 µs (rejected) | 3.81 ms (rejected) | 15.5 ms (rejected) | 1.01 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |
| ours:new-tree | 1.58 ms (rejected) | 6.47 ms (rejected) | 25.6 ms (rejected) | 0.99 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| ours:new-document | 1.58 ms (rejected) | 6.40 ms (rejected) | 25.2 ms (rejected) | 0.99 | line 1, column 75001: expected ',' or ']', found 'x'; line 1, column 300001: expected ',' or ']', found 'x' |
| simdjson | 28.9 µs (rejected) | 113 µs (rejected) | 447 µs (rejected) | 0.99 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 29.1 µs (rejected) | 113 µs (rejected) | 449 µs (rejected) | 1.00 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 54.7 µs (rejected) | 222 µs (rejected) | 898 µs (rejected) | 1.01 | unexpected character, expected ',' or ']' |
| yyjson-raw | 58.0 µs (rejected) | 238 µs (rejected) | 939 µs (rejected) | 0.99 | unexpected character, expected ',' or ']' |
| rapidjson | 290 µs (rejected) | 707 µs (rejected) | 2.83 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-length | 191 µs (rejected) | 753 µs (rejected) | 3.00 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 192 µs (rejected) | 773 µs (rejected) | 3.11 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 1.18 ms (rejected) | 4.85 ms (rejected) | 19.8 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 1, column 75001: syntax error while parsing array - invalid literal; last read: '1}x'; expected '; [json.exception.parse_error.101] parse error at line 1, column 300001: syntax error while parsing array - invalid literal; last read: '1}x'; expected  |
| serde | 720 µs (rejected) | 3.02 ms (rejected) | 11.4 ms (rejected) | 0.96 | expected `,` or `]` at line 1 column 75001; expected `,` or `]` at line 1 column 300001 |
| serde-roundtrip | 730 µs (rejected) | 3.05 ms (rejected) | 11.4 ms (rejected) | 0.95 | expected `,` or `]` at line 1 column 75001; expected `,` or `]` at line 1 column 300001 |
| serde-exact | 868 µs (rejected) | 3.51 ms (rejected) | 13.6 ms (rejected) | 0.98 | expected `,` or `]` at line 1 column 75001; expected `,` or `]` at line 1 column 300001 |
| python | 1.25 ms (rejected) | 3.45 ms (rejected) | 16.3 ms (rejected) | 1.12 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| python-exact | 646 µs (rejected) | 3.35 ms (rejected) | 16.1 ms (rejected) | 1.13 | JSONDecodeError: Expecting ',' delimiter: line 1 column 75001 (char 75000); JSONDecodeError: Expecting ',' delimiter: line 1 column 300001 (char 300000) |
| lean-core | 973 µs (rejected) | 4.00 ms (rejected) | 16.0 ms (rejected) | 1.00 | offset 75001: unexpected character in array; offset 300001: unexpected character in array |

### `cut_flat_object`, `read`: one object with N names, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.39 ms (rejected) | 6.62 ms (rejected) | 29.9 ms (rejected) | 1.09 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |
| ours:new-tree | 1.29 ms (rejected) | 5.43 ms (rejected) | 22.0 ms (rejected) | 1.01 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| ours:new-document | 1.27 ms (rejected) | 5.39 ms (rejected) | 22.2 ms (rejected) | 1.02 | line 1, column 63891: expected ',' or '}', found the end of the text; line 1, column 268891: expected ',' or '}', found the end of the text |
| simdjson | 10.1 µs (rejected) | 37.4 µs (rejected) | 148 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 10.1 µs (rejected) | 37.4 µs (rejected) | 148 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 28.3 µs (rejected) | 114 µs (rejected) | 521 µs (rejected) | 1.09 | unexpected end of data |
| yyjson-raw | 31.5 µs (rejected) | 127 µs (rejected) | 561 µs (rejected) | 1.07 | unexpected end of data |
| rapidjson | 85.8 µs (rejected) | 339 µs (rejected) | 1.36 ms (rejected) | 1.00 | Missing a comma or '}' after an object member. |
| rapidjson-length | 88.3 µs (rejected) | 348 µs (rejected) | 1.42 ms (rejected) | 1.01 | Missing a comma or '}' after an object member. |
| rapidjson-strict | 153 µs (rejected) | 627 µs (rejected) | 2.58 ms (rejected) | 1.02 | Missing a comma or '}' after an object member. |
| nlohmann | 962 µs (rejected) | 4.11 ms (rejected) | 17.2 ms (rejected) | 1.03 | [json.exception.parse_error.101] parse error at line 1, column 63891: syntax error while parsing object - unexpected end of input; expected '}'; [json.exception.parse_error.101] parse error at line 1, column 268891: syntax error while parsing object - unexpected end of input; expected '}' |
| serde | 672 µs (rejected) | 3.51 ms (rejected) | 15.6 ms (rejected) | 1.08 | EOF while parsing an object at line 1 column 63890; EOF while parsing an object at line 1 column 268890 |
| serde-roundtrip | 681 µs (rejected) | 3.54 ms (rejected) | 15.3 ms (rejected) | 1.06 | EOF while parsing an object at line 1 column 63890; EOF while parsing an object at line 1 column 268890 |
| serde-exact | 728 µs (rejected) | 3.90 ms (rejected) | 17.0 ms (rejected) | 1.06 | EOF while parsing an object at line 1 column 63890; EOF while parsing an object at line 1 column 268890 |
| python | 435 µs (rejected) | 1.93 ms (rejected) | 10.1 ms (rejected) | 1.19 | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| python-exact | 430 µs (rejected) | 1.94 ms (rejected) | 10.2 ms (rejected) | 1.20 | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| lean-core | 1.86 ms (rejected) | 8.60 ms (rejected) | 39.2 ms (rejected) | 1.09 | offset 63890: unexpected end of input; offset 268890: unexpected end of input |

### `wrong_flat_object`, `read`: one object with N names, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.39 ms (rejected) | 6.62 ms (rejected) | 30.1 ms (rejected) | 1.09 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |
| ours:new-tree | 1.32 ms (rejected) | 5.37 ms (rejected) | 22.2 ms (rejected) | 1.02 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| ours:new-document | 1.35 ms (rejected) | 5.29 ms (rejected) | 22.1 ms (rejected) | 1.03 | line 1, column 63891: expected ',' or '}', found 'x'; line 1, column 268891: expected ',' or '}', found 'x' |
| simdjson | 10.1 µs (rejected) | 37.4 µs (rejected) | 149 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 10.1 µs (rejected) | 37.8 µs (rejected) | 148 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 28.3 µs (rejected) | 114 µs (rejected) | 518 µs (rejected) | 1.09 | unexpected character, expected ',' or '}' |
| yyjson-raw | 31.5 µs (rejected) | 126 µs (rejected) | 562 µs (rejected) | 1.08 | unexpected character, expected ',' or '}' |
| rapidjson | 84.2 µs (rejected) | 335 µs (rejected) | 1.39 ms (rejected) | 1.03 | Missing a comma or '}' after an object member. |
| rapidjson-length | 90.9 µs (rejected) | 351 µs (rejected) | 1.37 ms (rejected) | 0.98 | Missing a comma or '}' after an object member. |
| rapidjson-strict | 154 µs (rejected) | 653 µs (rejected) | 2.69 ms (rejected) | 1.02 | Missing a comma or '}' after an object member. |
| nlohmann | 987 µs (rejected) | 4.10 ms (rejected) | 17.1 ms (rejected) | 1.03 | [json.exception.parse_error.101] parse error at line 1, column 63891: syntax error while parsing object - invalid literal; last read: '1x'; expected '; [json.exception.parse_error.101] parse error at line 1, column 268891: syntax error while parsing object - invalid literal; last read: '1x'; expected  |
| serde | 675 µs (rejected) | 3.51 ms (rejected) | 15.5 ms (rejected) | 1.07 | expected `,` or `}` at line 1 column 63891; expected `,` or `}` at line 1 column 268891 |
| serde-roundtrip | 668 µs (rejected) | 3.52 ms (rejected) | 15.6 ms (rejected) | 1.07 | expected `,` or `}` at line 1 column 63891; expected `,` or `}` at line 1 column 268891 |
| serde-exact | 726 µs (rejected) | 3.98 ms (rejected) | 17.1 ms (rejected) | 1.05 | expected `,` or `}` at line 1 column 63891; expected `,` or `}` at line 1 column 268891 |
| python | 441 µs (rejected) | 1.93 ms (rejected) | 10.0 ms (rejected) | 1.19 | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| python-exact | 428 µs (rejected) | 1.92 ms (rejected) | 10.2 ms (rejected) | **1.20** | JSONDecodeError: Expecting ',' delimiter: line 1 column 63891 (char 63890); JSONDecodeError: Expecting ',' delimiter: line 1 column 268891 (char 268890) |
| lean-core | 1.88 ms (rejected) | 8.74 ms (rejected) | 39.2 ms (rejected) | 1.08 | offset 63891: unexpected character in object; offset 268891: unexpected character in object |

### `cut_nested_arrays`, `read`: N arrays in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 187 µs (rejected) | 977 µs (rejected) | crash | 1.19 | offset 9999: unexpected end of input; offset 39999: unexpected end of input |
| ours:new-tree | 259 µs (rejected) | 1.08 ms (rejected) | 4.35 ms (rejected) | 1.01 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| ours:new-document | 263 µs (rejected) | 1.15 ms (rejected) | 4.22 ms (rejected) | 0.94 | line 1, column 10000: expected ',' or ']', found the end of the text; line 1, column 40000: expected ',' or ']', found the end of the text |
| simdjson | 8.14 µs (rejected) | 25.3 µs (rejected) | 94.0 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 8.10 µs (rejected) | 25.2 µs (rejected) | 94.2 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 13.0 µs (rejected) | 54.0 µs (rejected) | 226 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 13.0 µs (rejected) | 53.4 µs (rejected) | 221 µs (rejected) |  | unexpected end of data |
| rapidjson | 71.0 µs (rejected) | 313 µs (rejected) | 1.48 ms (rejected) | 1.12 | Missing a comma or ']' after an array element. |
| rapidjson-length | 76.9 µs (rejected) | 377 µs (rejected) | 1.78 ms (rejected) | 1.12 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 70.8 µs (rejected) | 314 µs (rejected) | 1.47 ms (rejected) | 1.11 | Missing a comma or ']' after an array element. |
| nlohmann | 301 µs (rejected) | 1.21 ms (rejected) | 4.79 ms (rejected) | 0.99 | [json.exception.parse_error.101] parse error at line 1, column 10000: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 40000: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 2.84 µs (rejected) | 2.86 µs (rejected) | 2.93 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 2.93 µs (rejected) | 2.90 µs (rejected) | 2.96 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.93 µs (rejected) | 2.88 µs (rejected) | 2.88 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 265 µs (rejected) | 1.20 ms (rejected) | 2.18 ms (rejected) | 0.43 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| python-exact | 271 µs (rejected) | 1.19 ms (rejected) | 2.14 ms (rejected) | 0.42 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| lean-core | 186 µs (rejected) | 369 µs (rejected) | 475 µs (rejected) | 0.18 | offset 9999: unexpected end of input; offset 10000: nesting deeper than 10000 levels |

### `wrong_nested_arrays`, `read`: N arrays in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 189 µs (rejected) | 972 µs (rejected) | crash | 1.18 | offset 10000: unexpected character in array; offset 40000: unexpected character in array |
| ours:new-tree | 259 µs (rejected) | 1.06 ms (rejected) | 4.27 ms (rejected) | 1.00 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| ours:new-document | 261 µs (rejected) | 1.06 ms (rejected) | 4.27 ms (rejected) | 1.00 | line 1, column 10000: expected ',' or ']', found 'x'; line 1, column 40000: expected ',' or ']', found 'x' |
| simdjson | 6.94 µs (rejected) | 24.2 µs (rejected) | 92.5 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 6.97 µs (rejected) | 24.2 µs (rejected) | 92.6 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 13.0 µs (rejected) | 49.9 µs (rejected) | 232 µs (rejected) |  | unexpected character, expected ',' or ']' |
| yyjson-raw | 13.0 µs (rejected) | 48.3 µs (rejected) | 228 µs (rejected) |  | unexpected character, expected ',' or ']' |
| rapidjson | 71.0 µs (rejected) | 313 µs (rejected) | 1.46 ms (rejected) | 1.11 | Missing a comma or ']' after an array element. |
| rapidjson-length | 77.3 µs (rejected) | 376 µs (rejected) | 1.70 ms (rejected) | 1.09 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 71.2 µs (rejected) | 318 µs (rejected) | 1.49 ms (rejected) | 1.11 | Missing a comma or ']' after an array element. |
| nlohmann | 307 µs (rejected) | 1.22 ms (rejected) | 4.88 ms (rejected) | 1.00 | [json.exception.parse_error.101] parse error at line 1, column 10000: syntax error while parsing array - invalid literal; last read: '[[[[[[[[[[[[[[[[; [json.exception.parse_error.101] parse error at line 1, column 40000: syntax error while parsing array - invalid literal; last read: '[[[[[[[[[[[[[[[[ |
| serde | 2.87 µs (rejected) | 2.86 µs (rejected) | 2.97 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 2.89 µs (rejected) | 2.96 µs (rejected) | 2.86 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.92 µs (rejected) | 2.88 µs (rejected) | 2.87 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 259 µs (rejected) | 1.18 ms (rejected) | 2.16 ms (rejected) | 0.43 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| python-exact | 262 µs (rejected) | 1.18 ms (rejected) | 2.13 ms (rejected) | 0.42 | JSONDecodeError: Expecting ',' delimiter: line 1 column 10000 (char 9999); JSONDecodeError: Expecting ',' delimiter: line 1 column 40000 (char 39999) |
| lean-core | 193 µs (rejected) | 366 µs (rejected) | 472 µs (rejected) | 0.18 | offset 10000: unexpected character in array; offset 10000: nesting deeper than 10000 levels |

### `cut_nested_objects`, `read`: N objects in each other, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 350 µs (rejected) | 1.56 ms (rejected) | crash | 1.08 | offset 30000: unexpected end of input; offset 120000: unexpected end of input |
| ours:new-tree | 631 µs (rejected) | 2.54 ms (rejected) | 10.3 ms (rejected) | 1.01 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| ours:new-document | 638 µs (rejected) | 2.53 ms (rejected) | 10.0 ms (rejected) | 0.99 | line 1, column 30001: expected ',' or '}', found the end of the text; line 1, column 120001: expected ',' or '}', found the end of the text |
| simdjson | 13.2 µs (rejected) | 41.3 µs (rejected) | 155 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 13.2 µs (rejected) | 41.2 µs (rejected) | 154 µs (rejected) |  | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 24.4 µs (rejected) | 94.6 µs (rejected) | 444 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 24.2 µs (rejected) | 94.1 µs (rejected) | 448 µs (rejected) |  | unexpected end of data |
| rapidjson | 111 µs (rejected) | 482 µs (rejected) | 2.05 ms (rejected) | 1.04 | Missing a comma or '}' after an object member. |
| rapidjson-length | 123 µs (rejected) | 530 µs (rejected) | 2.19 ms (rejected) | 1.02 | Missing a comma or '}' after an object member. |
| rapidjson-strict | 115 µs (rejected) | 480 µs (rejected) | 2.12 ms (rejected) | 1.07 | Missing a comma or '}' after an object member. |
| nlohmann | 424 µs (rejected) | 1.95 ms (rejected) | 7.94 ms (rejected) | 1.01 | [json.exception.parse_error.101] parse error at line 1, column 30001: syntax error while parsing object - unexpected end of input; expected '}'; [json.exception.parse_error.101] parse error at line 1, column 120001: syntax error while parsing object - unexpected end of input; expected '}' |
| serde | 5.50 µs (rejected) | 5.48 µs (rejected) | 5.40 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | 5.66 µs (rejected) | 5.59 µs (rejected) | 5.65 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-exact | 5.55 µs (rejected) | 5.58 µs (rejected) | 5.66 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| python | 399 µs (rejected) | 1.99 ms (rejected) | 3.11 ms (rejected) | 0.32 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| python-exact | 402 µs (rejected) | 2.00 ms (rejected) | 3.07 ms (rejected) | 0.31 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| lean-core | 364 µs (rejected) | 651 µs (rejected) | 973 µs (rejected) | 0.29 | offset 30000: unexpected end of input; offset 50000: nesting deeper than 10000 levels |

### `wrong_nested_objects`, `read`: N objects in each other, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 352 µs (rejected) | 1.56 ms (rejected) | crash | 1.07 | offset 30001: unexpected character in object; offset 120001: unexpected character in object |
| ours:new-tree | 643 µs (rejected) | 2.52 ms (rejected) | 10.2 ms (rejected) | 1.00 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| ours:new-document | 639 µs (rejected) | 2.52 ms (rejected) | 10.3 ms (rejected) | 1.01 | line 1, column 30001: expected ',' or '}', found 'x'; line 1, column 120001: expected ',' or '}', found 'x' |
| simdjson | 10.7 µs (rejected) | 39.1 µs (rejected) | 152 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 10.6 µs (rejected) | 38.8 µs (rejected) | 151 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 24.4 µs (rejected) | 95.0 µs (rejected) | 448 µs (rejected) |  | unexpected character, expected ',' or '}' |
| yyjson-raw | 24.2 µs (rejected) | 94.3 µs (rejected) | 448 µs (rejected) |  | unexpected character, expected ',' or '}' |
| rapidjson | 112 µs (rejected) | 478 µs (rejected) | 2.04 ms (rejected) | 1.05 | Missing a comma or '}' after an object member. |
| rapidjson-length | 122 µs (rejected) | 530 µs (rejected) | 2.25 ms (rejected) | 1.04 | Missing a comma or '}' after an object member. |
| rapidjson-strict | 115 µs (rejected) | 503 µs (rejected) | 2.13 ms (rejected) | 1.04 | Missing a comma or '}' after an object member. |
| nlohmann | 429 µs (rejected) | 1.90 ms (rejected) | 8.03 ms (rejected) | 1.04 | [json.exception.parse_error.101] parse error at line 1, column 30001: syntax error while parsing object - invalid literal; last read: '1}}}}}}}}}}}}}}; [json.exception.parse_error.101] parse error at line 1, column 120001: syntax error while parsing object - invalid literal; last read: '1}}}}}}}}}}}}} |
| serde | 5.47 µs (rejected) | 5.46 µs (rejected) | 5.54 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | 5.62 µs (rejected) | 5.62 µs (rejected) | 5.58 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-exact | 5.61 µs (rejected) | 5.65 µs (rejected) | 5.60 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| python | 397 µs (rejected) | 2.01 ms (rejected) | 3.10 ms (rejected) | 0.31 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| python-exact | 402 µs (rejected) | 2.03 ms (rejected) | 3.04 ms (rejected) | 0.29 | JSONDecodeError: Expecting ',' delimiter: line 1 column 30001 (char 30000); JSONDecodeError: Expecting ',' delimiter: line 1 column 120001 (char 120000) |
| lean-core | 366 µs (rejected) | 651 µs (rejected) | 973 µs (rejected) | 0.29 | offset 30001: unexpected character in object; offset 50000: nesting deeper than 10000 levels |

### `cut_records`, `read`: N records, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.23 ms (rejected) | 21.2 ms (rejected) | 92.4 ms (rejected) | 1.06 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |
| ours:new-tree | 10.9 ms (rejected) | 43.3 ms (rejected) | 176 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| ours:new-document | 10.8 ms (rejected) | 43.4 ms (rejected) | 175 ms (rejected) | 1.00 | line 1, column 510914: expected ',' or ']', found the end of the text; line 1, column 2057489: expected ',' or ']', found the end of the text |
| simdjson | 70.2 µs (rejected) | 324 µs (rejected) | 1.35 ms (rejected) | 1.03 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 70.0 µs (rejected) | 325 µs (rejected) | 1.35 ms (rejected) | 1.03 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 386 µs (rejected) | 1.61 ms (rejected) | 6.59 ms (rejected) | 1.02 | unexpected end of data |
| yyjson-raw | 386 µs (rejected) | 1.63 ms (rejected) | 6.65 ms (rejected) | 1.01 | unexpected end of data |
| rapidjson | 941 µs (rejected) | 3.86 ms (rejected) | 15.6 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 935 µs (rejected) | 3.78 ms (rejected) | 15.1 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 1.37 ms (rejected) | 5.38 ms (rejected) | 22.2 ms (rejected) | 1.02 | Missing a comma or ']' after an array element. |
| nlohmann | 5.46 ms (rejected) | 22.6 ms (rejected) | 103 ms (rejected) | 1.09 | [json.exception.parse_error.101] parse error at line 1, column 510914: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 1, column 2057489: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 2.67 ms (rejected) | 11.1 ms (rejected) | 48.4 ms (rejected) | 1.06 | EOF while parsing a list at line 1 column 510913; EOF while parsing a list at line 1 column 2057488 |
| serde-roundtrip | 2.60 ms (rejected) | 10.8 ms (rejected) | 47.7 ms (rejected) | 1.07 | EOF while parsing a list at line 1 column 510913; EOF while parsing a list at line 1 column 2057488 |
| serde-exact | 2.99 ms (rejected) | 12.6 ms (rejected) | 55.1 ms (rejected) | 1.06 | EOF while parsing a list at line 1 column 510913; EOF while parsing a list at line 1 column 2057488 |
| python | 3.23 ms (rejected) | 15.3 ms (rejected) | 67.6 ms (rejected) | 1.07 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| python-exact | 3.66 ms (rejected) | 18.0 ms (rejected) | 78.1 ms (rejected) | 1.06 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| lean-core | 5.51 ms (rejected) | 22.3 ms (rejected) | 96.2 ms (rejected) | 1.05 | offset 510913: unexpected end of input; offset 2057488: unexpected end of input |

### `wrong_records`, `read`: N records, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 5.21 ms (rejected) | 21.1 ms (rejected) | 91.2 ms (rejected) | 1.06 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |
| ours:new-tree | 10.8 ms (rejected) | 45.3 ms (rejected) | 175 ms (rejected) | 0.98 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| ours:new-document | 10.7 ms (rejected) | 43.3 ms (rejected) | 175 ms (rejected) | 1.01 | line 1, column 510914: expected ',' or ']', found 'x'; line 1, column 2057489: expected ',' or ']', found 'x' |
| simdjson | 71.0 µs (rejected) | 329 µs (rejected) | 1.38 ms (rejected) | 1.03 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 71.0 µs (rejected) | 329 µs (rejected) | 1.37 ms (rejected) | 1.03 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 379 µs (rejected) | 1.60 ms (rejected) | 6.59 ms (rejected) | 1.02 | unexpected character, expected ',' or ']' |
| yyjson-raw | 378 µs (rejected) | 1.64 ms (rejected) | 6.57 ms (rejected) | 1.00 | unexpected character, expected ',' or ']' |
| rapidjson | 942 µs (rejected) | 3.79 ms (rejected) | 15.4 ms (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 932 µs (rejected) | 3.86 ms (rejected) | 15.4 ms (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 1.38 ms (rejected) | 5.55 ms (rejected) | 21.4 ms (rejected) | 0.97 | Missing a comma or ']' after an array element. |
| nlohmann | 5.49 ms (rejected) | 22.3 ms (rejected) | 102 ms (rejected) | 1.10 | [json.exception.parse_error.101] parse error at line 1, column 510914: syntax error while parsing array - invalid literal; last read: ' tags :[]}x'; e; [json.exception.parse_error.101] parse error at line 1, column 2057489: syntax error while parsing array - invalid literal; last read: ' child ]}x'; e |
| serde | 2.64 ms (rejected) | 11.0 ms (rejected) | 48.6 ms (rejected) | 1.07 | expected `,` or `]` at line 1 column 510914; expected `,` or `]` at line 1 column 2057489 |
| serde-roundtrip | 2.61 ms (rejected) | 10.8 ms (rejected) | 48.4 ms (rejected) | 1.08 | expected `,` or `]` at line 1 column 510914; expected `,` or `]` at line 1 column 2057489 |
| serde-exact | 2.98 ms (rejected) | 12.7 ms (rejected) | 55.3 ms (rejected) | 1.06 | expected `,` or `]` at line 1 column 510914; expected `,` or `]` at line 1 column 2057489 |
| python | 3.37 ms (rejected) | 15.0 ms (rejected) | 67.9 ms (rejected) | 1.09 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| python-exact | 3.70 ms (rejected) | 17.9 ms (rejected) | 78.5 ms (rejected) | 1.07 | JSONDecodeError: Expecting ',' delimiter: line 1 column 510914 (char 510913); JSONDecodeError: Expecting ',' delimiter: line 1 column 2057489 (char 2057488) |
| lean-core | 5.46 ms (rejected) | 22.5 ms (rejected) | 96.4 ms (rejected) | 1.05 | offset 510914: unexpected character in array; offset 2057489: unexpected character in array |

### `cut_whitespace`, `read`: N numbers with white space around them, without the last byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 285 µs (rejected) | 1.13 ms (rejected) | 4.70 ms (rejected) | 1.03 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |
| ours:new-tree | 859 µs (rejected) | 3.64 ms (rejected) | 14.5 ms (rejected) | 1.00 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| ours:new-document | 859 µs (rejected) | 3.64 ms (rejected) | 14.4 ms (rejected) | 0.99 | line 5001, column 13: expected ',' or ']', found the end of the text; line 20001, column 13: expected ',' or ']', found the end of the text |
| simdjson | 8.19 µs (rejected) | 29.5 µs (rejected) | 112 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 8.18 µs (rejected) | 28.9 µs (rejected) | 112 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 23.4 µs (rejected) | 91.9 µs (rejected) | 377 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 26.3 µs (rejected) | 104 µs (rejected) | 466 µs (rejected) | 1.08 | unexpected end of data |
| rapidjson | 43.6 µs (rejected) | 165 µs (rejected) | 664 µs (rejected) | 1.01 | Missing a comma or ']' after an array element. |
| rapidjson-length | 48.4 µs (rejected) | 188 µs (rejected) | 746 µs (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 46.1 µs (rejected) | 176 µs (rejected) | 701 µs (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| nlohmann | 293 µs (rejected) | 1.15 ms (rejected) | 4.74 ms (rejected) | 1.02 | [json.exception.parse_error.101] parse error at line 5001, column 13: syntax error while parsing array - unexpected end of input; expected ']'; [json.exception.parse_error.101] parse error at line 20001, column 13: syntax error while parsing array - unexpected end of input; expected ']' |
| serde | 78.6 µs (rejected) | 315 µs (rejected) | 1.27 ms (rejected) | 1.01 | EOF while parsing a list at line 5001 column 12; EOF while parsing a list at line 20001 column 12 |
| serde-roundtrip | 81.6 µs (rejected) | 327 µs (rejected) | 1.33 ms (rejected) | 1.01 | EOF while parsing a list at line 5001 column 12; EOF while parsing a list at line 20001 column 12 |
| serde-exact | 183 µs (rejected) | 743 µs (rejected) | 3.03 ms (rejected) | 1.01 | EOF while parsing a list at line 5001 column 12; EOF while parsing a list at line 20001 column 12 |
| python | 161 µs (rejected) | 616 µs (rejected) | 2.52 ms (rejected) | 1.02 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| python-exact | 159 µs (rejected) | 613 µs (rejected) | 2.46 ms (rejected) | 1.00 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| lean-core | 290 µs (rejected) | 1.18 ms (rejected) | 4.75 ms (rejected) | 1.00 | offset 70000: unexpected end of input; offset 280000: unexpected end of input |

### `wrong_whitespace`, `read`: N numbers with white space around them, the last byte wrong

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 281 µs (rejected) | 1.18 ms (rejected) | 4.66 ms (rejected) | 0.99 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |
| ours:new-tree | 908 µs (rejected) | 3.61 ms (rejected) | 14.6 ms (rejected) | 1.01 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| ours:new-document | 907 µs (rejected) | 3.74 ms (rejected) | 14.2 ms (rejected) | 0.96 | line 5001, column 13: expected ',' or ']', found 'x'; line 20001, column 13: expected ',' or ']', found 'x' |
| simdjson | 8.17 µs (rejected) | 28.9 µs (rejected) | 113 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 8.19 µs (rejected) | 28.9 µs (rejected) | 112 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 23.5 µs (rejected) | 90.8 µs (rejected) | 382 µs (rejected) |  | unexpected character, expected ',' or ']' |
| yyjson-raw | 26.3 µs (rejected) | 104 µs (rejected) | 469 µs (rejected) | 1.09 | unexpected character, expected ',' or ']' |
| rapidjson | 43.1 µs (rejected) | 165 µs (rejected) | 664 µs (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-length | 48.3 µs (rejected) | 187 µs (rejected) | 749 µs (rejected) | 1.00 | Missing a comma or ']' after an array element. |
| rapidjson-strict | 46.0 µs (rejected) | 176 µs (rejected) | 691 µs (rejected) | 0.99 | Missing a comma or ']' after an array element. |
| nlohmann | 292 µs (rejected) | 1.14 ms (rejected) | 4.87 ms (rejected) | 1.05 | [json.exception.parse_error.101] parse error at line 5001, column 13: syntax error while parsing array - invalid literal; last read: '1 <U+0009> x'; e; [json.exception.parse_error.101] parse error at line 20001, column 13: syntax error while parsing array - invalid literal; last read: '1 <U+0009> x';  |
| serde | 78.6 µs (rejected) | 314 µs (rejected) | 1.27 ms (rejected) | 1.01 | expected `,` or `]` at line 5001 column 13; expected `,` or `]` at line 20001 column 13 |
| serde-roundtrip | 82.0 µs (rejected) | 329 µs (rejected) | 1.32 ms (rejected) | 1.00 | expected `,` or `]` at line 5001 column 13; expected `,` or `]` at line 20001 column 13 |
| serde-exact | 182 µs (rejected) | 763 µs (rejected) | 3.04 ms (rejected) | 1.00 | expected `,` or `]` at line 5001 column 13; expected `,` or `]` at line 20001 column 13 |
| python | 160 µs (rejected) | 610 µs (rejected) | 2.51 ms (rejected) | 1.02 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| python-exact | 160 µs (rejected) | 625 µs (rejected) | 2.45 ms (rejected) | 0.99 | JSONDecodeError: Expecting ',' delimiter: line 5001 column 13 (char 70000); JSONDecodeError: Expecting ',' delimiter: line 20001 column 13 (char 280000) |
| lean-core | 290 µs (rejected) | 1.18 ms (rejected) | 4.74 ms (rejected) | 1.00 | offset 70001: unexpected character in array; offset 280001: unexpected character in array |

### `wrong_digit`, `read`: a number of N digits and a letter

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 139 ms (rejected) | 2.16 s (rejected) | timeout | ≥ 1.11 | offset 62500: expected end of input; offset 250000: expected end of input |
| ours:new-tree | 582 µs (rejected) | 2.35 ms (rejected) | 9.41 ms (rejected) | 1.00 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| ours:new-document | 587 µs (rejected) | 2.34 ms (rejected) | 9.35 ms (rejected) | 1.00 | line 1, column 62501: expected the end of the text, found 'x'; line 1, column 250001: expected the end of the text, found 'x' |
| simdjson | 57.7 µs (rejected) | 228 µs (rejected) | 921 µs (rejected) | 1.01 | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 66.5 µs (rejected) | 262 µs (rejected) | 1.06 ms (rejected) | 1.01 | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 18.0 µs (rejected) | 68.7 µs (rejected) | 285 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 15.2 µs (rejected) | 57.1 µs (rejected) | 239 µs (rejected) |  | unexpected content after document |
| rapidjson | 53.6 µs (rejected) | 210 µs (rejected) | 837 µs (rejected) | 1.00 | Number too big to be stored in double. |
| rapidjson-length | 53.7 µs (rejected) | 211 µs (rejected) | 839 µs (rejected) | 1.00 | Number too big to be stored in double. |
| rapidjson-strict | 92.8 µs (rejected) | 368 µs (rejected) | 1.47 ms (rejected) | 1.00 | Number too big to be stored in double. |
| nlohmann | 333 µs (rejected) | 1.32 ms (rejected) | 5.47 ms (rejected) | 1.03 | [json.exception.out_of_range.406] number overflow parsing '1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 |
| serde | 17.3 µs (rejected) | 66.0 µs (rejected) | 292 µs (rejected) |  | number out of range at line 1 column 62500; number out of range at line 1 column 250000 |
| serde-roundtrip | 30.5 µs (rejected) | 122 µs (rejected) | 707 µs (rejected) | **1.26** | number out of range at line 1 column 62500; number out of range at line 1 column 250000 |
| serde-exact | 86.5 µs (rejected) | 347 µs (rejected) | 1.40 ms (rejected) | 1.01 | trailing characters at line 1 column 62501; trailing characters at line 1 column 250001 |
| python | 66.9 µs (rejected) | 262 µs (rejected) | 1.06 ms (rejected) | 1.01 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 62500 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 250000 digits; use sys.set_int_max_str_digits() to increase the l |
| python-exact | 67.8 µs (rejected) | 264 µs (rejected) | 1.10 ms (rejected) | 1.03 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 62500 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 250000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 139 ms (rejected) | 2.15 s (rejected) | timeout | ≥ 1.11 | offset 62500: expected end of input; offset 250000: expected end of input |

### `wrong_escape`, `read`: a string of N escapes, the last wrong

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 648 µs (rejected) | 2.62 ms (rejected) | 10.8 ms (rejected) | 1.02 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |
| ours:new-tree | 2.37 ms (rejected) | 10.0 ms (rejected) | 38.4 ms (rejected) | 0.97 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| ours:new-document | 2.41 ms (rejected) | 9.51 ms (rejected) | 38.4 ms (rejected) | 1.01 | line 1, column 125003: expected an escape, found 'x'; line 1, column 500003: expected an escape, found 'x' |
| simdjson | 29.8 µs (rejected) | 114 µs (rejected) | 451 µs (rejected) | 0.99 | STRING_ERROR: Problem while parsing a string |
| simdjson-bigint | 29.7 µs (rejected) | 114 µs (rejected) | 457 µs (rejected) | 1.00 | STRING_ERROR: Problem while parsing a string |
| yyjson | 55.7 µs (rejected) | 219 µs (rejected) | 908 µs (rejected) | 1.02 | invalid escaped sequence in string |
| yyjson-raw | 55.3 µs (rejected) | 219 µs (rejected) | 906 µs (rejected) | 1.03 | invalid escaped sequence in string |
| rapidjson | 52.4 µs (rejected) | 210 µs (rejected) | 839 µs (rejected) | 1.00 | Invalid escape character in string. |
| rapidjson-length | 58.9 µs (rejected) | 231 µs (rejected) | 913 µs (rejected) | 0.99 | Invalid escape character in string. |
| rapidjson-strict | 36.7 µs (rejected) | 143 µs (rejected) | 566 µs (rejected) | 0.99 | Invalid escape character in string. |
| nlohmann | 471 µs (rejected) | 1.92 ms (rejected) | 8.03 ms (rejected) | 1.03 | [json.exception.parse_error.101] parse error at line 1, column 125003: syntax error while parsing value - invalid string: forbidden character after ba; [json.exception.parse_error.101] parse error at line 1, column 500003: syntax error while parsing value - invalid string: forbidden character after ba |
| serde | 160 µs (rejected) | 637 µs (rejected) | 2.58 ms (rejected) | 1.01 | invalid escape at line 1 column 125003; invalid escape at line 1 column 500003 |
| serde-roundtrip | 158 µs (rejected) | 636 µs (rejected) | 2.54 ms (rejected) | 1.00 | invalid escape at line 1 column 125003; invalid escape at line 1 column 500003 |
| serde-exact | 159 µs (rejected) | 637 µs (rejected) | 2.56 ms (rejected) | 1.00 | invalid escape at line 1 column 125003; invalid escape at line 1 column 500003 |
| python | 161 µs (rejected) | 639 µs (rejected) | 2.56 ms (rejected) | 1.00 | JSONDecodeError: Invalid \escape: line 1 column 125002 (char 125001); JSONDecodeError: Invalid \escape: line 1 column 500002 (char 500001) |
| python-exact | 165 µs (rejected) | 642 µs (rejected) | 2.57 ms (rejected) | 1.00 | JSONDecodeError: Invalid \escape: line 1 column 125002 (char 125001); JSONDecodeError: Invalid \escape: line 1 column 500002 (char 500001) |
| lean-core | 646 µs (rejected) | 2.59 ms (rejected) | 10.6 ms (rejected) | 1.02 | offset 125003: illegal  u escape; offset 500003: illegal  u escape |

### `wrong_utf8`, `read`: a string of N letters and an invalid byte

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 71.9 µs (rejected) | 288 µs (rejected) | 1.16 ms (rejected) | 1.00 | not UTF-8 |
| ours:new-tree | 2.67 ms (rejected) | 10.8 ms (rejected) | 42.3 ms (rejected) | 0.99 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| ours:new-document | 2.69 ms (rejected) | 11.0 ms (rejected) | 43.6 ms (rejected) | 0.99 | line 1, column 62502: invalid UTF-8; line 1, column 250002: invalid UTF-8 |
| simdjson | 15.2 µs (rejected) | 57.3 µs (rejected) | 229 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| simdjson-bigint | 15.2 µs (rejected) | 57.2 µs (rejected) | 230 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| yyjson | 16.3 µs (rejected) | 63.2 µs (rejected) | 273 µs (rejected) |  | invalid UTF-8 encoding in string |
| yyjson-raw | 16.3 µs (rejected) | 62.8 µs (rejected) | 275 µs (rejected) |  | invalid UTF-8 encoding in string |
| rapidjson | 9.45 µs | 41.9 µs | 189 µs |  |  |
| rapidjson-length | 89.8 µs | 363 µs | 1.47 ms | 1.01 |  |
| rapidjson-strict | 198 µs (rejected) | 793 µs (rejected) | 3.15 ms (rejected) | 1.00 | Invalid encoding in string. |
| nlohmann | 530 µs (rejected) | 2.16 ms (rejected) | 9.12 ms (rejected) | 1.04 | [json.exception.parse_error.101] parse error at line 1, column 125002: syntax error while parsing value - invalid string: ill-formed UTF-8 byte; last ; [json.exception.parse_error.101] parse error at line 1, column 500002: syntax error while parsing value - invalid string: ill-formed UTF-8 byte; last  |
| serde | 55.4 µs (rejected) | 223 µs (rejected) | 893 µs (rejected) | 1.00 | invalid unicode code point at line 1 column 125002; invalid unicode code point at line 1 column 500002 |
| serde-roundtrip | 55.1 µs (rejected) | 221 µs (rejected) | 899 µs (rejected) | 1.01 | invalid unicode code point at line 1 column 125002; invalid unicode code point at line 1 column 500002 |
| serde-exact | 55.2 µs (rejected) | 221 µs (rejected) | 900 µs (rejected) | 1.01 | invalid unicode code point at line 1 column 125002; invalid unicode code point at line 1 column 500002 |
| python | 55.5 µs (rejected) | 223 µs (rejected) | 912 µs (rejected) | 1.02 | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 125001: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 500001: invalid start byte |
| python-exact | 55.7 µs (rejected) | 222 µs (rejected) | 903 µs (rejected) | 1.01 | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 125001: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 500001: invalid start byte |
| lean-core | 72.2 µs (rejected) | 331 µs (rejected) | 1.15 ms (rejected) | 0.90 | not UTF-8 |

### `wrong_control`, `read`: a string of N letters and a control character

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 210 µs (rejected) | 766 µs (rejected) | 3.08 ms (rejected) | 1.00 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |
| ours:new-tree | 1.22 ms (rejected) | 4.75 ms (rejected) | 18.9 ms (rejected) | 1.00 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| ours:new-document | 1.19 ms (rejected) | 4.88 ms (rejected) | 18.9 ms (rejected) | 0.98 | line 1, column 62502: control character in a string (byte 1); line 1, column 250002: control character in a string (byte 1) |
| simdjson | 4.47 µs (rejected) | 14.1 µs (rejected) | 52.6 µs (rejected) |  | UNESCAPED_CHARS: Within strings, some characters must be escaped, we found unescaped characters |
| simdjson-bigint | 4.46 µs (rejected) | 14.1 µs (rejected) | 53.1 µs (rejected) |  | UNESCAPED_CHARS: Within strings, some characters must be escaped, we found unescaped characters |
| yyjson | 15.2 µs (rejected) | 57.3 µs (rejected) | 240 µs (rejected) |  | unexpected control character in string |
| yyjson-raw | 15.1 µs (rejected) | 57.6 µs (rejected) | 239 µs (rejected) |  | unexpected control character in string |
| rapidjson | 5.09 µs (rejected) | 15.6 µs (rejected) | 62.7 µs (rejected) |  | Invalid encoding in string. |
| rapidjson-length | 45.7 µs (rejected) | 177 µs (rejected) | 703 µs (rejected) | 0.99 | Invalid encoding in string. |
| rapidjson-strict | 153 µs (rejected) | 544 µs (rejected) | 2.39 ms (rejected) | 1.07 | Invalid encoding in string. |
| nlohmann | 277 µs (rejected) | 1.12 ms (rejected) | 4.68 ms (rejected) | 1.03 | [json.exception.parse_error.101] parse error at line 1, column 62502: syntax error while parsing value - invalid string: control character U+0001 (SOH; [json.exception.parse_error.101] parse error at line 1, column 250002: syntax error while parsing value - invalid string: control character U+0001 (SO |
| serde | 4.54 µs (rejected) | 18.8 µs (rejected) | 78.0 µs (rejected) |  | control character (\u0000-\u001F) found while parsing a string at line 1 column 62502; control character (\u0000-\u001F) found while parsing a string at line 1 column 250002 |
| serde-roundtrip | 4.79 µs (rejected) | 19.6 µs (rejected) | 77.3 µs (rejected) |  | control character (\u0000-\u001F) found while parsing a string at line 1 column 62502; control character (\u0000-\u001F) found while parsing a string at line 1 column 250002 |
| serde-exact | 4.64 µs (rejected) | 19.3 µs (rejected) | 77.9 µs (rejected) |  | control character (\u0000-\u001F) found while parsing a string at line 1 column 62502; control character (\u0000-\u001F) found while parsing a string at line 1 column 250002 |
| python | 57.2 µs (rejected) | 212 µs (rejected) | 859 µs (rejected) | 1.01 | JSONDecodeError: Invalid control character at: line 1 column 62502 (char 62501); JSONDecodeError: Invalid control character at: line 1 column 250002 (char 250001) |
| python-exact | 56.6 µs (rejected) | 213 µs (rejected) | 855 µs (rejected) | 1.00 | JSONDecodeError: Invalid control character at: line 1 column 62502 (char 62501); JSONDecodeError: Invalid control character at: line 1 column 250002 (char 250001) |
| lean-core | 210 µs (rejected) | 761 µs (rejected) | 3.09 ms (rejected) | 1.01 | offset 62502: unexpected character in string; offset 250002: unexpected character in string |

### `unclosed_escapes`, `read`: a string of N escapes without its end

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 657 µs (rejected) | 2.61 ms (rejected) | 10.6 ms (rejected) | 1.01 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |
| ours:new-tree | 2.50 ms (rejected) | 9.49 ms (rejected) | 38.6 ms (rejected) | 1.01 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| ours:new-document | 2.35 ms (rejected) | 9.89 ms (rejected) | 38.0 ms (rejected) | 0.97 | line 1, column 125002: expected the rest of a string, found the end of the text; line 1, column 500002: expected the rest of a string, found the end of the text |
| simdjson | 8.76 µs (rejected) | 31.9 µs (rejected) | 122 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| simdjson-bigint | 8.77 µs (rejected) | 31.2 µs (rejected) | 122 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 55.3 µs (rejected) | 221 µs (rejected) | 905 µs (rejected) | 1.02 | unexpected end of data |
| yyjson-raw | 55.4 µs (rejected) | 220 µs (rejected) | 906 µs (rejected) | 1.02 | unexpected end of data |
| rapidjson | 51.7 µs (rejected) | 201 µs (rejected) | 837 µs (rejected) | 1.03 | Missing a closing quotation mark in string. |
| rapidjson-length | 59.1 µs (rejected) | 230 µs (rejected) | 919 µs (rejected) | 1.00 | Missing a closing quotation mark in string. |
| rapidjson-strict | 36.7 µs (rejected) | 144 µs (rejected) | 561 µs (rejected) | 0.98 | Missing a closing quotation mark in string. |
| nlohmann | 471 µs (rejected) | 1.91 ms (rejected) | 7.96 ms (rejected) | 1.03 | [json.exception.parse_error.101] parse error at line 1, column 125002: syntax error while parsing value - invalid string: missing closing quote; last ; [json.exception.parse_error.101] parse error at line 1, column 500002: syntax error while parsing value - invalid string: missing closing quote; last  |
| serde | 159 µs (rejected) | 638 µs (rejected) | 2.56 ms (rejected) | 1.00 | EOF while parsing a string at line 1 column 125001; EOF while parsing a string at line 1 column 500001 |
| serde-roundtrip | 158 µs (rejected) | 635 µs (rejected) | 2.59 ms (rejected) | 1.01 | EOF while parsing a string at line 1 column 125001; EOF while parsing a string at line 1 column 500001 |
| serde-exact | 159 µs (rejected) | 638 µs (rejected) | 2.59 ms (rejected) | 1.01 | EOF while parsing a string at line 1 column 125001; EOF while parsing a string at line 1 column 500001 |
| python | 127 µs (rejected) | 507 µs (rejected) | 2.01 ms (rejected) | 0.99 | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| python-exact | 129 µs (rejected) | 509 µs (rejected) | 2.02 ms (rejected) | 1.00 | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 646 µs (rejected) | 2.63 ms (rejected) | 10.4 ms (rejected) | 1.00 | offset 125001: unexpected end of input; offset 500001: unexpected end of input |

### `wrong_utf8_last`, `read`: N strings, the last with an invalid byte

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 59.7 µs (rejected) | 240 µs (rejected) | 966 µs (rejected) | 1.00 | not UTF-8 |
| ours:new-tree | 1.93 ms (rejected) | 7.76 ms (rejected) | 32.8 ms (rejected) | 1.04 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| ours:new-document | 1.88 ms (rejected) | 7.67 ms (rejected) | 30.9 ms (rejected) | 1.01 | line 1, column 95003: invalid UTF-8; line 1, column 380003: invalid UTF-8 |
| simdjson | 9.43 µs (rejected) | 33.9 µs (rejected) | 132 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| simdjson-bigint | 9.44 µs (rejected) | 34.0 µs (rejected) | 132 µs (rejected) |  | UTF8_ERROR: The input is not valid UTF-8 |
| yyjson | 26.8 µs (rejected) | 106 µs (rejected) | 506 µs (rejected) | 1.12 | invalid UTF-8 encoding in string |
| yyjson-raw | 26.8 µs (rejected) | 106 µs (rejected) | 504 µs (rejected) | 1.13 | invalid UTF-8 encoding in string |
| rapidjson | 82.4 µs | 328 µs | 1.34 ms | 1.02 |  |
| rapidjson-length | 110 µs | 477 µs | 1.85 ms | 0.98 |  |
| rapidjson-strict | 259 µs (rejected) | 1.05 ms (rejected) | 4.36 ms (rejected) | 1.03 | Invalid encoding in string. |
| nlohmann | 547 µs (rejected) | 2.28 ms (rejected) | 16.6 ms (rejected) ! | **1.43** | [json.exception.parse_error.101] parse error at line 1, column 95003: syntax error while parsing value - invalid string: ill-formed UTF-8 byte; last r; [json.exception.parse_error.101] parse error at line 1, column 380003: syntax error while parsing value - invalid string: ill-formed UTF-8 byte; last  |
| serde | 181 µs (rejected) | 747 µs (rejected) | 3.05 ms (rejected) | 1.02 | invalid unicode code point at line 1 column 95003; invalid unicode code point at line 1 column 380003 |
| serde-roundtrip | 182 µs (rejected) | 741 µs (rejected) | 3.03 ms (rejected) | 1.02 | invalid unicode code point at line 1 column 95003; invalid unicode code point at line 1 column 380003 |
| serde-exact | 190 µs (rejected) | 773 µs (rejected) | 3.24 ms (rejected) | 1.03 | invalid unicode code point at line 1 column 95003; invalid unicode code point at line 1 column 380003 |
| python | 7.55 µs (rejected) | 27.1 µs (rejected) | 138 µs (rejected) |  | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 95002: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 380002: invalid start byte |
| python-exact | 7.85 µs (rejected) | 26.6 µs (rejected) | 136 µs (rejected) |  | UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 95002: invalid start byte; UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 380002: invalid start byte |
| lean-core | 61.9 µs (rejected) | 240 µs (rejected) | 956 µs (rejected) | 1.00 | not UTF-8 |

### `wrong_type_last`, `read-typed`: N records, the last with a wrong type

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 6.16 ms (rejected) | 25.7 ms (rejected) | 106 ms (rejected) | 1.02 | Bench.Record.id: Natural number expected |
| ours:new-document | 4.25 ms (rejected) | 17.1 ms (rejected) | 72.6 ms (rejected) | 1.04 | line 1, column 510838, at [4999].id: expected number, found string; line 1, column 2057390, at [19999].id: expected number, found string |
| lean-core | 6.51 ms (rejected) | 27.0 ms (rejected) | 110 ms (rejected) | 1.01 | Bench.Record.id: Natural number expected |

### `repeated_name`, `read`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 1.40 ms | 6.55 ms | 29.8 ms | 1.09 |  |
| ours:new-tree | 4.76 ms | 22.4 ms | 109 ms | 1.14 |  |
| ours:new-document | 117 µs | 476 µs | 1.89 ms | 0.99 |  |
| simdjson | 29.6 µs | 119 µs | 478 µs | 1.00 |  |
| simdjson-bigint | 29.3 µs | 119 µs | 484 µs | 1.01 |  |
| yyjson | 27.2 µs | 113 µs | 520 µs | 1.10 |  |
| yyjson-raw | 30.3 µs | 126 µs | 560 µs | 1.08 |  |
| rapidjson | 86.1 µs | 354 µs | 1.47 ms | 1.03 |  |
| rapidjson-length | 88.7 µs | 364 µs | 1.47 ms | 1.00 |  |
| rapidjson-strict | 157 µs | 636 µs | 2.80 ms | 1.07 |  |
| nlohmann | 990 µs | 4.24 ms | 17.9 ms | 1.04 |  |
| serde | 651 µs | 3.50 ms | 15.7 ms | 1.08 |  |
| serde-roundtrip | 649 µs | 3.54 ms | 15.7 ms | 1.07 |  |
| serde-exact | 717 µs | 3.92 ms | 16.9 ms | 1.05 |  |
| python | 404 µs | 1.82 ms | 9.73 ms | **1.21** |  |
| python-exact | 406 µs | 1.84 ms | 9.68 ms | 1.20 |  |
| lean-core | 1.86 ms (rejected) | 8.61 ms (rejected) | 39.2 ms (rejected) | 1.09 | offset 63898: duplicate object key  name0 ; offset 268898: duplicate object key  name0  |

### `repeated_name`, `read-with`: N different names, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 1.77 ms (rejected) | 8.24 ms (rejected) | 37.5 ms (rejected) | 1.09 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |
| ours:new-document | 1.76 ms (rejected) | 8.19 ms (rejected) | 37.6 ms (rejected) | 1.10 | line 1, column 63892: repeated name  name0 ; line 1, column 268892: repeated name  name0  |

### `repeated_colliding_name`, `read`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:baseline | 3.85 ms | 18.6 ms | 94.8 ms | 1.18 |  |
| ours:new-tree | 5.50 ms | 26.7 ms | 143 ms | **1.21** |  |
| ours:new-document | 462 µs | 2.11 ms | 9.34 ms | 1.07 |  |
| simdjson | 82.5 µs | 377 µs | 2.31 ms | **1.31** |  |
| simdjson-bigint | 83.2 µs | 375 µs | 2.30 ms | **1.31** |  |
| yyjson | 207 µs | 1.03 ms | 4.57 ms | 1.07 |  |
| yyjson-raw | 212 µs | 1.07 ms | 4.68 ms | 1.06 |  |
| rapidjson | 169 µs | 776 µs | 3.20 ms | 1.02 |  |
| rapidjson-length | 655 µs | 3.05 ms | 13.8 ms | 1.09 |  |
| rapidjson-strict | 1.77 ms | 9.08 ms | 39.6 ms | 1.06 |  |
| nlohmann | 3.64 ms | 18.1 ms | 89.4 ms | 1.15 |  |
| serde | 894 µs | 4.64 ms | 26.0 ms | **1.24** |  |
| serde-roundtrip | 942 µs | 4.74 ms | 26.3 ms | **1.24** |  |
| serde-exact | 1.06 ms | 5.62 ms | 29.8 ms | **1.20** |  |
| python | 966 µs | 5.16 ms | 28.0 ms | **1.22** |  |
| python-exact | 1.00 ms | 5.15 ms | 27.7 ms | **1.21** |  |
| lean-core | 4.26 ms (rejected) | 20.5 ms (rejected) | 108 ms (rejected) | 1.20 | offset 807107: duplicate object key  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*q; offset 3752163: duplicate object key  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&]8 |

### `repeated_colliding_name`, `read-with`: N names with the same hash in Lean, then the first again

| N = | 4,096 | 16,384 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 3.54 ms (rejected) | 17.7 ms (rejected) | 87.0 ms (rejected) | 1.15 | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |
| ours:new-document | 3.52 ms (rejected) | 17.6 ms (rejected) | 85.3 ms (rejected) | 1.14 | line 1, column 806914: repeated name  +O*N4uC,/T3Co-AN~{q7$kQz|M/RvnQX)ZTy!#`-XA+Q4(e!qv;AASO~gBVEQ*78|c.W?U$EiIu)^h4k%9?b&8w7>E?u;9iD,[VM:3!kCB(eyKW*; line 1, column 3751938: repeated name  aUDK%)3q4l5Z&>+AD7*c$3&`)C3; C$.JH2DH>?k[v'Xsgt},DC'9eGVCfbuvgg)f$M-~cYT5&RD?KNl(zQ%C&WH(g^(3SZ`REovDT0~BQvE/&] |

### `repeated_unusual_name`, `read-with`: N different names with lone surrogates, then the first again

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 2.10 ms (rejected) | 9.69 ms (rejected) | 43.9 ms (rejected) | 1.09 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |
| ours:new-document | 2.09 ms (rejected) | 9.66 ms (rejected) | 43.5 ms (rejected) | 1.08 | line 1, column 73892: repeated name   0 ; line 1, column 308892: repeated name   0  |

### `repeated_name_last`, `read-with`: N objects, the last with a repeated name

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 959 µs (rejected) | 3.87 ms (rejected) | 15.1 ms (rejected) | 0.98 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |
| ours:new-document | 962 µs (rejected) | 3.86 ms (rejected) | 15.1 ms (rejected) | 0.98 | line 1, column 70009: repeated name  a ; line 1, column 280009: repeated name  a  |

### `lone_surrogate_last`, `read-with`: N strings, the last with a lone surrogate

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 161 µs (rejected) | 640 µs (rejected) | 2.66 ms (rejected) | 1.03 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |
| ours:new-document | 160 µs (rejected) | 648 µs (rejected) | 2.61 ms (rejected) | 1.00 | line 1, column 30003: lone surrogate (code unit 55296); line 1, column 120003: lone surrogate (code unit 55296) |

### `lone_surrogate_long`, `read-with`: a string of N escapes and a lone surrogate

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 476 µs (rejected) | 1.90 ms (rejected) | 7.74 ms (rejected) | 1.01 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |
| ours:new-document | 475 µs (rejected) | 1.91 ms (rejected) | 7.64 ms (rejected) | 1.00 | line 1, column 125002: lone surrogate (code unit 55296); line 1, column 500002: lone surrogate (code unit 55296) |

### `limit_bytes`, `read-with`: a string of N bytes, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 72.7 µs (rejected) | 288 µs (rejected) | 1.15 ms (rejected) | 1.00 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |
| ours:new-document | 72.8 µs (rejected) | 289 µs (rejected) | 1.16 ms (rejected) | 1.00 | line 1, column 62500: more than 62499 bytes; line 1, column 250000: more than 249999 bytes |

### `limit_depth_last`, `read-with`: N arrays side by side, the last too deep

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 317 µs (rejected) | 1.26 ms (rejected) | 5.47 ms (rejected) | 1.06 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |
| ours:new-document | 312 µs (rejected) | 1.27 ms (rejected) | 5.35 ms (rejected) | 1.04 | line 1, column 30011: more than 10 levels of nesting; line 1, column 120011: more than 10 levels of nesting |

### `limit_depth_nested`, `read-with`: N arrays in each other, one too many

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 86.3 µs (rejected) | 352 µs (rejected) | 1.55 ms (rejected) | 1.07 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |
| ours:new-document | 85.9 µs (rejected) | 354 µs (rejected) | 1.65 ms (rejected) | 1.11 | line 1, column 5000: more than 4999 levels of nesting; line 1, column 20000: more than 19999 levels of nesting |

### `limit_digits_last`, `read-with`: N numbers, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 174 µs (rejected) | 685 µs (rejected) | 2.90 ms (rejected) ! | 1.04 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |
| ours:new-document | 169 µs (rejected) | 708 µs (rejected) | 2.91 ms (rejected) ! | 1.02 | line 1, column 35022: more than 20 digits in a number; line 1, column 140022: more than 20 digits in a number |

### `limit_digits_long`, `read-with`: a number of N digits, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 181 µs (rejected) | 726 µs (rejected) | 2.89 ms (rejected) ! | 1.00 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |
| ours:new-document | 182 µs (rejected) | 726 µs (rejected) | 2.93 ms (rejected) ! | 1.01 | line 1, column 62500: more than 62499 digits in a number; line 1, column 250000: more than 249999 digits in a number |

### `limit_length_last`, `read-with`: N strings with escapes, the last too long

| N = | 5,000 | 20,000 | 80,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 222 µs (rejected) | 897 µs (rejected) | 3.62 ms (rejected) ! | 1.01 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |
| ours:new-document | 209 µs (rejected) | 903 µs (rejected) | 3.62 ms (rejected) ! | 1.00 | line 1, column 55002: more than 3 UTF-16 code units in a string; line 1, column 220002: more than 3 UTF-16 code units in a string |

### `limit_length_long`, `read-with`: a string of N characters that are not ASCII, one too many

| N = | 62,500 | 250,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:new-tree | 216 µs (rejected) | 865 µs (rejected) | 3.48 ms (rejected) ! | 1.00 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
| ours:new-document | 216 µs (rejected) | 865 µs (rejected) | 3.48 ms (rejected) ! | 1.00 | line 1, column 1: more than 62499 UTF-16 code units in a string; line 1, column 1: more than 249999 UTF-16 code units in a string |
