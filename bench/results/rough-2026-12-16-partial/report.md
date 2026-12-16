# Benchmark results: rough-2026-12-16 (rough run, for orientation only)

**Partial**: this run was stopped after 17 minutes, during `documents_100k`. The points of the group `size` and `whole` and the adversarial inputs are missing.

Started 2026-12-16T16:08:32+01:00, finished 2026-12-16T16:25:45+01:00. Suite at commit `164974db8be6d150`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 6 GB and 30 s.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* g++ (Debian 14.2.0-19) 14.2.0; gcc (Debian 14.2.0-19) 14.2.0; rustc 1.100.1 (20ddd0171 2026-11-25).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 463 texts equal; 359 texts and trees equal after rounding to the nearest; 36 with numbers rounded otherwise; 255 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * rapidjson, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented)
  * rapidjson-length, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented)
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented)
* Standard deviation between rounds, relative to the mean: 0.8% typically; more than 5 % for 97 of 1117 results.
* Processes measured: 3652; during 0 of them the processor was throttled, during 23 the sibling thread was busy.
* Other programs kept 0.1 processors busy (median; at most 18.4).
* Frequency while measuring: 4465 to 4800 MHz, median 4791. Temperature: 48 to 85 °C.

## Libraries

| library | version | commit | built with |
| --- | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | lake build (release: -O3, no -march) |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| simdjson-bigint | 5.4.1 | `e1aec421bd` | g++ -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc -O3 -DNDEBUG -march=native |
| yyjson-raw | 0.13.0 | `6447536015` | gcc -O3 -DNDEBUG -march=native |
| rapidjson | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| rapidjson-length | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| rapidjson-strict | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ -O3 -DNDEBUG -march=native |
| serde | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| serde-roundtrip | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| serde-exact | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| python | 3.14.8 |  | prebuilt |
| python-exact | 3.14.8 |  | prebuilt |
| lean-core | leanprover/lean4:v4.37.0 |  | lake build (release: -O3, no -march) |

## Speed

In MB (10^6 bytes) of *input text* per second, for writing too. More is better. The libraries do not
all do the same work, so the marks and the second table of each task keep them apart by what they do with numbers:

* no mark: the numbers of this input are held exactly;
* `r`: some are rounded, each to the nearest 64-bit floating-point number; `R`: rounded, and in this run not always to the nearest;
* `t`: some are kept as text and not converted, work which is left to the user. In `read-use` they are converted, to 64 bits.

`read` does not touch the result, so a library that leaves work for later looks fast in it; **compare designs
by `read-use`**. Writing to a longer text is more work: see the lengths of the outputs below.

In the second table, `ours : core` above 1 means that our library (the last step) is faster than Lean's.
`exact : ours`, `rounding : ours` and `text : ours` say how many times faster than ours the fastest reference of that
group is, and which it is. Where no number matters (`validate`, `lookup`) or the type decides (`read-typed`, `write-typed`)
there is one column, `fastest : ours`.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for this: `twitter` contains a single decimal.

`~`: the standard deviation between the rounds is over 5 %. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `validate`: check that the text is JSON, building nothing

| MB/s | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 9669 ~ | 1396 | 464 | 318 | 12422 | 13796 | 12402 |
| strings_escapes | 450 | 498 ~ | 352 | 177 | 755 | 753 | 756 |
| strings_unicode_escapes | 400 | 442 | 420 | 261 | 2493 | 2489 | 2499 |
| strings_non_ascii | 8364 ~ | 1384 | 457 | 344 | 10619 | 11189 | 10772 |
| whitespace | 1828 | 2544 | 1752 | 485 | 1674 | 1645 | 1637 |
| small_containers | 300 | 282 | 282 | 128 | 350 | 361 | 361 |
| array_flat | 515 | 467 | 546 | 230 | 736 | 712 | 717 |
| object_flat | 1100 | 1073 | 531 | 285 | 2014 | 2045 | 2000 |
| records | 661 | 678 | 466 | 218 | 1193 | 1225 | 1221 |
| nested_100 | 375 | 345 | 337 | 228 | 798 | 777 | 773 |
| integers | 530 | 483 | 464 | 150 | 663 | 644 | 657 |
| decimals_17 | 1081 | 939 | 358 | 135 | 1469 | 1459 | 1483 |
| exponents | 694 | 648 | 350 | 65.0 | 868 | 848 | 869 |
| integers_20_to_40 | 1021 | 891 | 427 | 154 | 1700 | 1568 | 1694 |
| decimals_1000 | 4693 | 3361 ~ | 2040 | 234 | 4494 | 4439 | 4481 |
| documents_100k | 604 | 626 | 408 | 167 | 1026 | 1008 | 1058 |

### `read`: read into a generic tree, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 310 | 11719 ~ | 11712 | 3914 | 4009 | 3314 | 1004 | 372 ~ | 302 | 3357 | 3340 | 3382 | 1015 ~ | 1016 | 314 |
| strings_escapes | 131 | 132 | 924 | 924 | 318 | 317 | 415 | 441 | 308 | 173 | 262 | 261 | 268 | 188 | 191 | 131 |
| strings_unicode_escapes | 99.9 | 99.9 | 1272 | 1287 | 1007 | 1008 | 383 | 415 | 388 | 256 | 446 | 443 | 450 | 639 | 639 | 100 |
| strings_non_ascii | 264 | 264 | 6425 | 6454 | 2382 | 2392 | 2892 | 976 | 457 | 329 ~ | 1285 | 1386 | 1294 | 766 | 726 | 263 |
| whitespace | 340 | 339 | 4478 | 4474 | 1462 | 1440 t | 1752 | 2282 | 1783 | 472 ~ | 1286 | 1277 | 967 t | 1103 | 1116 | 349 |
| small_containers | 54.5 | 54.5 | 360 | 358 | 411 | 380 t | 194 | 175 | 182 | 42.2 | 67.4 | 65.7 | 35.9 t | 37.9 | 37.7 | 53.5 |
| array_flat | 115 | 115 | 714 ~ | 714 | 928 | 936 | 487 | 417 | 470 | 147 | 363 ~ | 379 | 372 ~ | 453 | 463 | 115 |
| object_flat | 41.4 | 40.4 | 3327 | 3306 | 2590 | 2620 | 771 | 807 | 334 | 41.7 ~ | 64.0 | 65.6 ~ | 66.2 ~ | 128 ~ | 131 | 32.9 |
| records | 95.6 | 95.6 | 1639 r | 1640 r | 1283 r | 1270 t | 429 r | 441 r | 312 r | 96.6 r | 138 r | 134 r | 121 t | 143 r | 119 | 90.9 |
| nested_100 | 65.2 | 64.5 | 815 | 821 | 974 | 959 t | 171 | 163 | 165 | 48.7 | 29.3 | 29.3 | 41.2 t | 25.9 | 25.9 | 61.1 |
| integers | 98.4 | 99.9 | 633 | 632 | 783 | 1049 t | 462 | 441 | 402 | 109 | 352 | 343 | 101 t | 126 | 126 | 98.6 |
| decimals_17 | 43.0 | 42.6 | 1582 r | 1584 r | 1414 r | 1653 t | 914 R | 869 R | 352 r | 120 r | 729 R | 485 r | 189 t | 128 r | 89.4 | 42.4 |
| exponents | 36.9 | 37.1 | 630 r | 627 r | 654 r | 1023 t | 667 R | 624 R | 323 r | 59.8 r | 467 R | 289 r | 181 t | 55.3 r | 50.2 | 37.2 |
| integers_20_to_40 | 17.5 | 17.6 | rejected | 876 t | 1044 r | 1445 t | 974 R | 903 R | 397 r | 144 r | 1026 R | 405 r | 208 t | 299 | 301 | 17.8 |
| decimals_1000 | 5.40 | 5.35 | 1528 r | 1523 r | 3761 r | 5106 t | 4402 R | 3729 R | 2050 r | 234 r | 3174 R | 1871 r ~ | 569 t | 924 r | 304 | 5.49 |
| documents_100k | 87.7 | 89.3 | 1503 r | 1505 r | 1130 r | 1146 t | 381 r | 379 r | 284 r | 105 r | 284 r | 277 r | 236 t | 75.1 r | 46.8 | 85.5 |

| `read` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.988 | 37.7 simdjson |  |  |
| strings_escapes | 1.01 | 6.99 simdjson-bigint |  |  |
| strings_unicode_escapes | 0.996 | 12.9 simdjson-bigint |  |  |
| strings_non_ascii | 1.00 | 24.5 simdjson-bigint |  |  |
| whitespace | 0.971 | 13.2 simdjson |  | 4.25 yyjson-raw |
| small_containers | 1.02 | 7.53 yyjson |  | 6.97 yyjson-raw |
| array_flat | 0.996 | 8.15 yyjson-raw |  |  |
| object_flat | 1.23 | 82.3 simdjson |  |  |
| records | 1.05 | 1.25 python-exact | 17.1 simdjson-bigint | 13.3 yyjson-raw |
| nested_100 | 1.05 | 15.1 yyjson |  | 14.9 yyjson-raw |
| integers | 1.01 | 7.84 yyjson |  | 10.5 yyjson-raw |
| decimals_17 | 1.00 | 2.10 python-exact | 37.2 simdjson-bigint | 38.8 yyjson-raw |
| exponents | 0.996 | 1.35 python-exact | 18.0 rapidjson | 27.6 yyjson-raw |
| integers_20_to_40 | 0.988 | 17.1 python-exact | 59.3 yyjson | 82.1 yyjson-raw |
| decimals_1000 | 0.975 | 56.8 python-exact | 823 rapidjson | 954 yyjson-raw |
| documents_100k | 1.04 | 0.957 lean-core | 16.9 simdjson-bigint | 12.8 yyjson-raw |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 313 | 315 ~ | 11458 ~ | 11283 ~ | 4049 | 3972 | 3286 | 1014 | 395 | 308 | 3305 | 3355 | 3174 | 1525 | 1561 | 316 |
| strings_escapes | 131 | 132 | 915 | 917 | 319 | 318 | 414 | 449 | 313 | 174 | 264 | 262 | 268 | 186 | 187 | 132 |
| strings_unicode_escapes | 99.9 | 102 | 1275 | 1273 | 1005 | 1009 | 380 | 416 | 385 | 256 | 444 | 442 | 447 | 617 | 612 | 101 |
| strings_non_ascii | 261 | 263 | 6117 | 6144 | 2357 | 2360 | 2861 | 976 | 457 | 331 | 1285 | 1376 | 1294 | 682 | 693 | 263 |
| whitespace | 321 | 320 | 2401 | 2397 | 1190 | 1038 | 1398 | 1699 | 1396 | 406 | 1093 | 1084 | 851 | 370 | 369 | 330 |
| small_containers | 46.6 | 46.4 | 191 | 191 | 215 | 146 | 136 | 132 | 137 | 36.3 | 55.8 | 55.6 | 32.0 | 18.2 | 18.2 | 45.7 |
| array_flat | 104 | 106 | 338 | 329 | 538 | 525 | 358 | 309 | 355 | 121 ~ | 290 | 299 ~ | 291 ~ | 58.8 | 57.7 | 98.9 |
| object_flat | 39.6 ~ | 41.3 | 2377 | 2415 | 1966 | 1965 | 725 | 736 | 339 | 40.2 ~ | 63.9 ~ | 62.8 | 61.7 | 94.8 | 94.3 | 32.2 ~ |
| records | 89.7 | 91.3 | 1020 r | 1026 r | 908 r | 603 r | 380 r | 385 r | 284 r | 89.5 r | 129 r | 125 r | 111 r | 72.7 r | 63.4 | 87.2 |
| nested_100 | 54.5 | 53.1 | 308 | 309 | 357 | 346 | 125 | 123 | 124 | 40.0 | 25.5 | 24.6 | 34.0 | 16.4 | 16.4 | 51.2 |
| integers | 85.9 | 85.2 | 498 | 496 | 448 | 194 | 407 | 390 | 351 | 96.7 | 319 | 318 | 85.6 | 44.4 | 44.4 | 86.2 |
| decimals_17 | 39.7 | 39.4 | 1349 r | 1356 r | 1272 r | 236 r | 854 R | 814 R | 340 r | 119 r | 679 R | 466 r | 154 r | 82.6 r | 57.7 | 39.8 |
| exponents | 32.0 | 32.1 | 555 r | 551 r | 600 r | 83.6 r | 601 R | 566 R | 311 r | 59.3 r | 439 R | 277 r ~ | 131 r | 37.5 r | 31.8 | 32.3 ~ |
| integers_20_to_40 | 16.4 | 16.5 | rejected | 288 r | 992 r | 373 r | 931 R | 863 R | 390 r | 142 r | 976 R | 396 r | 149 r | 167 | 167 | 16.7 |
| decimals_1000 | 5.43 | 5.36 | 1512 r | 1516 r | 3725 r | 762 r | 4356 R | 3693 R | 2012 r | 234 r | 3158 R | 1829 r ~ | 519 r | 853 r | 293 | 5.50 |
| documents_100k | 83.2 | 83.5 | 1097 r | 1099 r | 851 r | 532 r | 335 r | 338 r | 261 r | 97.1 r | 264 r | 254 r | 215 r | 45.1 r | 31.7 | 78.9 |

| `read-use` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.998 | 36.4 simdjson |  |  |
| strings_escapes | 0.999 | 6.97 simdjson-bigint |  |  |
| strings_unicode_escapes | 1.01 | 12.5 simdjson |  |  |
| strings_non_ascii | 1.00 | 23.4 simdjson-bigint |  |  |
| whitespace | 0.970 | 7.50 simdjson |  |  |
| small_containers | 1.02 | 4.63 yyjson |  |  |
| array_flat | 1.07 | 5.09 yyjson |  |  |
| object_flat | 1.28 | 58.5 simdjson-bigint |  |  |
| records | 1.05 | 0.955 lean-core | 11.2 simdjson-bigint |  |
| nested_100 | 1.04 | 6.71 yyjson |  |  |
| integers | 0.989 | 5.85 simdjson |  |  |
| decimals_17 | 0.990 | 1.47 python-exact | 34.4 simdjson-bigint |  |
| exponents | 0.994 | 1.01 lean-core | 18.7 rapidjson |  |
| integers_20_to_40 | 0.988 | 10.1 python-exact | 60.0 yyjson |  |
| decimals_1000 | 0.976 | 54.7 python-exact | 813 rapidjson |  |
| documents_100k | 1.06 | 0.946 lean-core | 13.2 simdjson-bigint |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 82.3 | 81.4 | 765 | 765 | 462 | 288 | 296 | 237 | 79.9 | 392 | 382 | 383 | 84.7 | 78.1 |
| documents_100k | 75.8 | 76.2 | 1096 | 1095 | 714 | 280 | 290 | 230 | 91.3 | 460 | 467 | 466 | 58.3 | 72.1 |

| `read-typed` | ours : core | fastest : ours |
| --- | --: | --: |
| records | 1.04 | 9.40 simdjson |
| documents_100k | 1.06 | 14.4 simdjson |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 41.3 | 41.2 ~ | 4717 | 4757 | 2211 | 2220 | 738 | 767 ~ | 334 | 41.1 ~ | 64.5 ~ | 64.1 ~ | 64.4 ~ | 128 | 130 ~ | 32.9 ~ |
| records | 95.7 | 95.9 | 4273 | 4277 | 1241 | 1228 | 430 | 440 | 315 | 96.1 | 202 | 197 | 169 | 141 | 118 | 92.2 |
| documents_100k | 85.5 | 86.5 | 2414 | 2386 | 978 | 992 | 342 | 336 | 261 | 96.9 | 229 | 225 | 198 | 62.5 | 41.5 | 82.5 |

| `lookup` | ours : core | fastest : ours |
| --- | --: | --: |
| object_flat | 1.25 | 116 simdjson-bigint |
| records | 1.04 | 44.6 simdjson-bigint |
| documents_100k | 1.05 | 27.9 simdjson |

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 964 | 948 | 1755 ~ | 1958 ~ | 29336 | 27938 | 11865 ~ | 12507 ~ | 13751 ~ | 289 | 4423 | 4424 | 4374 | 418 | 963 |
| strings_escapes | 189 | 191 | 458 ~ | 490 ~ | 541 | 543 | 485 | 486 | 486 | 217 | 546 | 515 | 501 | 213 | 187 |
| strings_unicode_escapes | 762 | 2111 | 5201 | 5206 | 1323 | 1306 | 17835 ~ | 16315 ~ | 21565 ~ | 732 | 9375 | 9605 | 9523 | 1411 | 2104 |
| strings_non_ascii | 426 | 880 | 1879 ~ | 2098 ~ | 26093 | 25889 | 9154 ~ | 9244 | 10560 ~ | 493 | 4090 | 4145 | 4114 | 810 | 883 |
| whitespace | 933 | 927 | 4356 | 4355 | 8833 | 8450 t | 5124 | 5154 | 5177 | 4388 | 5856 | 5817 | 6069 t | 2908 | 893 |
| small_containers | 53.2 | 53.1 | 308 | 310 | 588 | 566 t | 275 | 289 ~ | 287 | 250 | 255 | 257 | 258 t | 79.7 | 54.1 |
| array_flat | 86.5 ~ | 68.4 ~ | 470 ~ | 474 | 1676 | 1632 | 548 | 569 | 568 | 491 | 763 | 786 | 749 ~ | 366 | 68.8 ~ |
| object_flat | 161 ~ | 145 ~ | 1203 | 1201 ~ | 4669 | 4718 | 1143 ~ | 1164 ~ | 1162 | 254 | 1009 | 1070 | 1040 | 352 | 148 ~ |
| records | 135 | 133 | 771 r ~ | 771 r | 1563 r | 2096 t | 498 r ~ | 535 r ~ | 547 r | 285 r ~ | 854 r ~ | 884 r | 941 t ~ | 172 r | 131 |
| nested_100 | 73.5 | 71.8 | 683 ~ | 683 | 1526 | 1501 t | 320 | 322 | 328 | 220 | 175 | 173 | 167 t | 59.5 | 74.3 |
| integers | 56.6 | 57.2 | 752 | 750 | 2721 | 2387 t | 686 | 688 | 685 | 461 | 676 | 660 | 1480 t | 229 | 57.6 |
| decimals_17 | 74.4 | 74.0 | 728 r | 732 r | 1142 r | 10482 t ~ | 355 R | 357 R | 356 r | 342 r | 1606 R | 1503 r | 5897 t | 81.3 r | 73.5 |
| exponents | 0.596 | 0.591 | 481 r | 481 r | 526 r | 5387 t | 197 R | 198 R | 228 r | 192 r | 585 R | 777 r | 3317 t | 34.3 r | 0.605 |
| integers_20_to_40 | 7.57 | 7.56 | rejected | 1478 t | 1668 r | 6754 t | 476 R | 474 R | 474 r | 495 r | 2685 R | 2573 r | 5593 t | 526 | 7.66 |
| decimals_1000 | 2.04 | 2.03 | 64116 r | 64004 r ~ | 78743 r | 30993 t | 24370 R | 24180 R | 24134 r | 23217 r | 66195 R | 66043 r | 29785 t | 4431 r ~ | 2.07 |
| documents_100k | 111 | 109 | 638 r | 640 r | 1241 r | 1604 t | 496 r | 540 r | 492 r | 286 r | 765 r | 753 r | 783 t | 57.4 r | 107 |

| `write` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.984 | 30.9 yyjson |  |  |
| strings_escapes | 1.02 | 2.86 serde |  |  |
| strings_unicode_escapes | 1.00 | 10.2 rapidjson-strict |  |  |
| strings_non_ascii | 0.997 | 29.6 yyjson |  |  |
| whitespace | 1.04 | 9.53 yyjson |  | 9.11 yyjson-raw |
| small_containers | 0.982 | 11.1 yyjson |  | 10.7 yyjson-raw |
| array_flat | 0.994 | 24.5 yyjson |  |  |
| object_flat | 0.975 | 32.6 yyjson-raw |  |  |
| records | 1.01 | 0.988 lean-core | 11.8 yyjson | 15.8 yyjson-raw |
| nested_100 | 0.967 | 21.3 yyjson |  | 20.9 yyjson-raw |
| integers | 0.993 | 47.6 yyjson |  | 41.8 yyjson-raw |
| decimals_17 | 1.01 | 0.994 lean-core | 21.7 serde | 142 yyjson-raw |
| exponents | 0.977 | 1.02 lean-core | 1315 serde-roundtrip | 9110 yyjson-raw |
| integers_20_to_40 | 0.987 | 69.7 python | 355 serde | 894 yyjson-raw |
| decimals_1000 | 0.983 | 1.02 lean-core | 38749 yyjson | 15251 yyjson-raw |
| documents_100k | 1.02 | 0.982 lean-core | 11.4 yyjson | 14.7 yyjson-raw |

### `write-indented`: write a tree with indentation

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 470 | 469 | 1874 | 2199 ~ | 27438 ~ | 29339 | 12095 ~ | 14460 | 13018 ~ | 294 | 4432 | 4428 | 4424 | 413 | 488 |
| strings_escapes | 141 | 141 | 484 | 462 | 550 | 548 | 480 | 466 | 483 | 213 | 548 | 513 | 497 | 213 | 142 |
| strings_unicode_escapes | 404 | 667 | 5120 | 5127 | 1245 | 1252 | 18155 ~ | 18791 ~ | 15928 ~ | 728 | 9101 | 9384 | 9363 | 1381 | 648 |
| strings_non_ascii | 259 | 399 | 1678 | 1855 ~ | 25169 | 25298 | 9538 ~ | 10561 ~ | 10242 ~ | 490 | 4026 | 4089 | 4073 | 808 | 396 |
| whitespace | 230 | 230 | 3194 | 3197 | 8068 | 7478 t | 3599 | 3602 | 3600 | 2440 | 4588 | 4741 | 4846 t | 2934 | 228 |
| small_containers | 7.33 | 7.37 | 189 | 187 | 490 | 477 t | 217 | 217 | 215 | 135 | 184 | 185 | 185 t | 71.4 | 7.24 |
| array_flat | 27.5 | 26.9 | 381 | 393 | 1440 | 1416 | 413 | 413 | 412 | 343 | 609 | 606 | 609 | 353 | 26.9 |
| object_flat | 26.8 | 26.4 | 907 ~ | 914 | 3849 | 3861 | 946 ~ | 851 ~ | 922 ~ | 246 | 882 | 931 | 948 | 355 | 26.1 |
| records | 17.7 | 17.7 | 603 r ~ | 544 r ~ | 1361 r | 1752 t | 442 r | 424 r | 473 r | 249 r | 596 r | 650 r | 679 t | 163 r | 17.5 |
| nested_100 | 2.86 | 2.83 | 20.6 | 20.7 | 52.7 | 51.4 t | 54.5 | 53.6 | 54.0 | 26.2 ~ | 16.9 | 17.8 | 17.9 t | 20.0 | 2.73 |
| integers | 23.1 | 23.2 | 509 | 511 ~ | 2060 | 1927 t | 527 | 527 | 529 | 327 | 519 | 542 | 968 t | 233 | 23.5 |
| decimals_17 | 46.5 | 46.6 | 602 r | 613 r | 1086 r | 8999 t | 348 R | 349 R | 346 r | 299 r | 1345 R | 1286 r | 3857 t | 80.1 r | 46.2 |
| exponents | 0.587 | 0.580 | 380 r ~ | 398 r ~ | 503 r | 4409 t | 193 R | 193 R | 224 r | 172 r | 513 R | 653 r | 1948 t | 33.6 r | 0.593 |
| integers_20_to_40 | 7.30 | 7.27 | rejected | 1022 t | 1599 r | 6028 t | 469 R | 470 R | 471 r | 447 r | 2235 R | 2129 r | 4091 t | 477 | 7.38 |
| decimals_1000 | 2.03 | 2.03 | 55174 r | 55145 r | 77000 r | 30917 t | 22850 R | 22967 R | 22726 r | 20796 r | 58530 R | 57846 r | 29461 t | 4470 r | 2.08 |
| documents_100k | 17.8 | 17.9 | 549 r | 550 r | 1188 r | 1444 t | 425 r | 443 r | 424 r | 247 r | 590 r | 620 r | 669 t | 50.9 r | 17.6 |

| `write-indented` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.961 | 62.6 yyjson-raw |  |  |
| strings_escapes | 0.992 | 3.90 yyjson |  |  |
| strings_unicode_escapes | 1.03 | 28.2 rapidjson-length |  |  |
| strings_non_ascii | 1.01 | 63.4 yyjson-raw |  |  |
| whitespace | 1.01 | 35.0 yyjson |  | 32.5 yyjson-raw |
| small_containers | 1.02 | 66.5 yyjson |  | 64.8 yyjson-raw |
| array_flat | 0.999 | 53.5 yyjson |  |  |
| object_flat | 1.01 | 146 yyjson-raw |  |  |
| records | 1.01 | 0.990 lean-core | 77.0 yyjson | 99.2 yyjson-raw |
| nested_100 | 1.04 | 19.2 rapidjson |  | 18.1 yyjson-raw |
| integers | 0.987 | 88.9 yyjson |  | 83.2 yyjson-raw |
| decimals_17 | 1.01 | 0.990 lean-core | 28.8 serde | 193 yyjson-raw |
| exponents | 0.978 | 1.02 lean-core | 1125 serde-roundtrip | 7601 yyjson-raw |
| integers_20_to_40 | 0.985 | 65.6 python | 308 serde | 829 yyjson-raw |
| decimals_1000 | 0.976 | 1.02 lean-core | 37994 yyjson | 15255 yyjson-raw |
| documents_100k | 1.02 | 0.983 lean-core | 66.3 yyjson | 80.6 yyjson-raw |

### `write-typed`: write a value of a given type

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 68.2 | 67.4 | 1035 | 1062 | 541 | 560 | 616 ~ | 622 ~ | 111 | 1091 | 1176 | 1158 | 130 | 68.9 |
| documents_100k | 61.5 | 61.8 | 1359 | 1387 | 792 | 582 | 605 | 581 | 144 |  |  |  |  |  |

| `write-typed` | ours : core | fastest : ours |
| --- | --: | --: |
| records | 0.979 | 17.4 serde-roundtrip |
| documents_100k |  | 22.5 simdjson-bigint |

### `update`: read, replace one string at a known place, write

| MB/s | ours:before-utf8-fix | ours:baseline | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 33.5 | 32.9 | 519 | 556 | 453 | 464 | 250 | 38.7 | 63.9 | 63.3 | 64.8 | 97.8 | 27.3 |
| records | 56.0 | 56.1 | 328 r | 335 t | 224 r | 228 r | 188 r | 72.2 r | 162 r | 156 r | 141 t | 75.9 r | 54.8 |

| `update` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| object_flat | 1.21 | 16.9 yyjson-raw |  |  |
| records | 1.02 | 0.978 lean-core | 5.85 yyjson | 5.97 yyjson-raw |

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

### Length of the output of `write`, for each byte of input

|  | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.27 | 1.27 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 |  | 1.27 |
| strings_unicode_escapes | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 |  | 0.40 |
| strings_non_ascii | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| whitespace | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 |  | 0.09 |
| small_containers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| array_flat | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| object_flat | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| records | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| nested_100 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| integers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| decimals_17 | 1.00 | 1.00 | 0.96 | 0.96 | 0.96 | 1.00 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 1.00 | 0.96 |  | 1.00 |
| exponents | 8.49 | 8.49 | 1.04 | 1.04 | 1.01 | 1.00 | 1.33 | 1.33 | 1.01 | 1.05 | 1.37 | 1.04 | 1.05 | 1.05 |  | 8.49 |
| integers_20_to_40 | 1.00 | 1.00 |  | 1.00 | 0.69 | 1.00 | 0.69 | 0.69 | 0.69 | 0.72 | 0.72 | 0.72 | 1.00 | 1.00 |  | 1.00 |
| decimals_1000 | 1.00 | 1.00 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 |  | 1.00 |
| documents_100k | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 |  | 0.99 |

### Length of the output of `write-indented`, for each byte of input

|  | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| strings_escapes | 1.28 | 1.28 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.98 | 0.98 | 0.98 | 0.99 |  | 1.28 |
| strings_unicode_escapes | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 | 0.41 |  | 0.41 |
| strings_non_ascii | 1.00 | 1.00 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 |  | 1.00 |
| whitespace | 0.14 | 0.14 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.20 | 0.16 | 0.16 | 0.16 | 0.20 |  | 0.14 |
| small_containers | 1.44 | 1.44 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 3.93 | 2.72 | 2.72 | 2.72 | 3.93 |  | 1.44 |
| array_flat | 1.38 | 1.38 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.56 | 1.56 | 1.56 | 1.94 |  | 1.38 |
| object_flat | 1.15 | 1.15 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.20 | 1.20 | 1.20 | 1.30 |  | 1.15 |
| records | 1.23 | 1.23 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.55 | 1.55 | 1.55 | 1.93 |  | 1.23 |
| nested_100 | 7.47 | 7.47 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 101.13 | 51.38 | 51.38 | 51.38 | 101.13 |  | 7.47 |
| integers | 1.37 | 1.37 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.93 | 1.56 | 1.56 | 1.56 | 1.93 |  | 1.37 |
| decimals_17 | 1.10 | 1.10 | 1.22 | 1.22 | 1.22 | 1.26 | 1.22 | 1.22 | 1.22 | 1.22 | 1.12 | 1.12 | 1.15 | 1.22 |  | 1.10 |
| exponents | 8.69 | 8.69 | 1.54 | 1.54 | 1.50 | 1.49 | 1.82 | 1.82 | 1.51 | 1.54 | 1.66 | 1.34 | 1.35 | 1.54 |  | 8.69 |
| integers_20_to_40 | 1.06 | 1.06 |  | 1.16 | 0.85 | 1.16 | 0.85 | 0.85 | 0.85 | 0.88 | 0.81 | 0.81 | 1.10 | 1.16 |  | 1.06 |
| decimals_1000 | 1.00 | 1.00 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 | 1.00 | 0.02 |  | 1.00 |
| documents_100k | 1.15 | 1.15 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.52 | 1.33 | 1.33 | 1.33 | 1.52 |  | 1.15 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 4.19 | 1.16 | 1.74 | 0.972 | 1.01 | 1.05 | 1.05 | 1.05 | 1.11 | 0.985 | 1.01 | 1.01 | 1.95 | 1.98 | 4.19 |
| strings_escapes | 3.15 | 3.15 | 1.75 | 0.979 | 1.09 | 1.09 | 0.973 | 0.973 | 0.971 | 1.04 | 0.817 | 0.850 | 0.852 | 1.95 | 1.99 | 3.15 |
| strings_unicode_escapes | 3.14 | 3.14 | 0.551 | 0.584 | 1.09 | 1.14 | 0.481 | 0.481 | 0.448 | 0.594 | 0.452 | 0.452 | 0.452 | 1.62 | 1.63 | 3.14 |
| strings_non_ascii | 4.19 | 4.19 | 1.17 | 1.27 | 1.09 | 1.09 | 1.13 | 1.13 | 1.14 | 1.21 | 1.10 | 1.13 | 1.06 | 3.41 | 3.38 | 4.19 |
| whitespace | 5.24 | 5.24 | 0.553 | 0.565 | 1.38 | 1.42 | 0.809 | 0.807 | 0.809 | 0.772 | 0.770 | 0.799 | 0.936 | 1.22 | 1.22 | 4.19 |
| small_containers | 22.0 | 22.0 | 10.5 | 10.4 | 8.20 | 8.23 | 8.96 | 8.95 | 8.94 | 27.0 | 47.5 | 47.7 | 52.1 | 22.6 | 22.6 | 22.0 |
| array_flat | 6.29 | 6.29 | 3.35 | 3.50 | 4.00 | 4.96 | 6.10 | 6.09 | 6.06 | 8.88 | 6.88 | 6.37 | 6.26 | 2.53 | 2.53 | 6.29 |
| object_flat | 10.5 | 10.5 | 4.59 | 3.71 | 3.13 | 3.04 | 3.31 | 3.28 | 3.29 | 8.07 | 7.62 | 7.66 | 7.62 | 8.70 | 8.72 | 10.5 |
| records | 11.5 | 11.5 | 4.30 | 6.06 | 3.58 | 3.31 | 2.61 | 2.61 | 2.61 | 8.92 | 10.4 | 10.4 | 11.0 | 6.87 | 7.89 | 11.5 |
| nested_100 | 25.2 | 25.2 | 10.4 | 10.4 | 7.06 | 7.06 | 6.10 | 6.13 | 6.13 | 27.9 | 102 | 102 | 102 | 37.0 | 37.0 | 25.2 |
| integers | 10.5 | 10.5 | 5.46 | 5.45 | 4.93 | 4.96 | 6.00 | 6.00 | 6.03 | 6.53 | 6.31 | 6.50 | 12.4 | 8.43 | 8.43 | 10.5 |
| decimals_17 | 7.94 | 7.94 | 1.77 | 1.77 | 1.82 | 1.82 | 1.68 | 1.71 | 1.71 | 1.69 | 1.64 | 1.64 | 4.16 | 3.10 | 8.13 | 7.94 |
| exponents | 12.3 | 12.3 | 3.20 | 3.20 | 3.03 | 3.06 | 3.19 | 3.18 | 3.24 | 3.23 | 3.72 | 3.94 | 7.18 | 4.98 | 14.6 | 12.3 |
| integers_20_to_40 | 6.31 | 6.31 |  | 1.79 | 1.58 | 2.57 | 1.13 | 1.14 | 1.14 | 1.10 | 1.10 | 1.10 | 2.95 | 2.86 | 2.89 | 6.31 |
| decimals_1000 | 2.60 | 2.60 | 0.168 | 0.168 | 0.972 | 1.01 | 0.0901 | 0.123 | 0.0880 | 0.0962 | 0.0983 | 0.0737 | 1.06 | 0.968 | 1.54 | 2.60 |
