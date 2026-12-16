# Benchmark results: rough-2026-12-16-full (rough run, for orientation only)

Started 2026-12-16T19:26:35+01:00, finished 2026-12-16T20:00:46+01:00. Suite at commit `1e57a73fef692d21`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 518 MB.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 1217 texts equal; 678 texts and trees equal after rounding to the nearest; 61 with numbers rounded otherwise; 351 results of `read-use` equal, where numbers are not compared; 3 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * rapidjson, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * rapidjson-length, rounded otherwise: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed), fraction_digits (write)
  * serde-exact, rounded otherwise: canada (read-typed), canada (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:before-utf8-fix, rounded otherwise: canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
  * python, WRONG: exponent (write)
* Standard deviation between rounds, relative to the mean: 0.8% typically; more than 5 % for 134 of 1638 results.
* Results without any undisturbed round (marked `!`): 91 of 2208.
* Processes measured: 7398; 1621 disturbed, also when repeated (others busy: 1417, sibling busy: 837, slow clock: 117, waited: 85, throttled (package): 6).
* Other programs kept 0.3 processors busy (median; at most 17.1).
* Frequency while measuring: 4334 to 4800 MHz, median 4790. Temperature: 51 to 97 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release) | lake build (release: -O3, no -march) |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| simdjson-bigint | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native |
| yyjson-raw | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native |
| rapidjson | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| rapidjson-length | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| rapidjson-strict | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native |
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

In the second table, `ours : core` above 1 means that our library (the last step) is faster than Lean's.
`exact : ours`, `rounding : ours` and `text : ours` say how many times faster than ours the fastest reference of that
group is, and which it is. Where no number matters (`validate`, `lookup`) or the type decides (`read-typed`, `write-typed`)
there is one column, `fastest : ours`.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for this: `twitter` contains a single decimal.

`~`: the standard deviation between the rounds is over 5 %. `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `validate`: check that the text is JSON, building nothing

| MB/s | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 11691 ~ | 1416 | 476 ~ | 318 | 13180 | 13798 | 12770 |
| strings_escapes | 452 | 456 | 354 | 177 | 751 | 742 | 751 |
| strings_unicode_escapes | 324 ~ ! | 355 ~ ! | 328 ! | 182 ~ ! | 1432 ~ ! | 1340 ~ ! | 1208 ~ ! |
| strings_non_ascii | 9035 ~ | 1367 | 473 | 347 | 10389 | 10638 | 10575 |
| whitespace | 1803 | 2545 | 1749 | 468 | 1658 | 1632 | 1629 |
| small_containers | 298 | 286 | 277 | 125 | 346 | 355 | 349 |
| array_flat | 518 | 464 | 552 | 230 | 734 | 696 | 704 |
| object_flat | 1078 | 1085 | 513 | 288 | 2001 | 1972 | 2074 |
| records | 670 | 699 | 454 | 219 | 1191 | 1204 | 1233 |
| nested_100 | 377 | 344 | 335 | 227 | 765 | 785 | 757 |
| integers | 522 | 484 | 453 | 147 | 637 | 631 | 640 |
| decimals_17 | 1056 | 919 | 354 | 135 | 1396 | 1402 | 1372 |
| exponents | 670 | 653 | 349 | 65.2 | 880 | 884 | 893 |
| integers_20_to_40 | 1017 | 891 | 418 | 153 | 1543 | 1422 | 1547 |
| decimals_1000 | 4700 | 3076 ~ | 2060 | 235 | 4093 ~ | 4434 | 4101 ~ |
| documents_100k | 612 | 624 | 409 | 164 | 1039 | 1060 | 1025 |
| size_1KB | 818 ~ ! | 568 ~ ! | 475 ! | 198 ~ ! | 1525 ~ ! | 1496 ! | 1527 ! |
| size_100KB | 717 | 715 | 458 | 219 | 1291 | 1284 | 1286 |
| size_10MB | 673 | 677 | 456 | 216 | 1182 | 1217 | 1189 |
| twitter | 988 | 1278 ~ | 526 | 337 | 2911 | 2985 | 3017 |
| citm_catalog | 2746 | 2846 | 1543 | 392 | 2379 | 2298 | 2246 |
| canada | 1291 | 1131 | 414 | 135 | 1628 | 1594 | 1625 |

### `read`: read into a generic tree, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 314 | 11716 | 11751 | 4057 | 4055 | 3395 | 994 | 375 | 310 ~ | 3395 | 3392 | 3350 | 1018 | 1019 | 313 |
| strings_escapes | 132 | 131 | 919 | 925 | 317 | 316 | 415 | 442 | 311 | 176 | 264 | 263 | 261 | 187 | 188 | 131 |
| strings_unicode_escapes | 104 | 107 | 1259 ~ ! | 965 | 850 ~ ! | 999 | 345 ~ ! | 415 | 391 | 251 | 321 ~ ! | 442 | 322 ~ ! | 505 ~ ! | 362 ~ ! | 101 |
| strings_non_ascii | 256 | 262 | 6412 | 6410 | 2387 | 2391 | 2913 | 930 | 446 | 331 | 1293 | 1268 | 1365 | 779 | 729 | 261 |
| whitespace | 339 | 338 | 4450 | 4435 | 1449 | 1435 t | 1744 | 2428 | 1796 | 427 ~ | 1271 | 1269 | 980 t | 1115 | 1115 | 346 |
| small_containers | 52.1 | 52.0 | 342 | 346 ~ | 403 | 377 t | 176 | 173 | 177 | 40.7 | 63.6 | 63.3 | 35.0 t | 36.2 | 34.6 | 52.0 |
| array_flat | 115 | 115 | 726 | 722 | 914 | 932 | 481 ~ | 417 | 499 | 148 | 368 | 370 | 375 | 448 | 460 | 115 |
| object_flat | 41.2 ~ | 39.6 | 3285 | 3294 | 2656 | 2616 | 788 | 756 | 342 | 37.1 ~ | 62.1 ~ | 64.7 ~ | 62.1 ~ | 127 | 123 | 31.1 ~ |
| records | 88.2 | 90.0 | 1626 r | 1627 r | 1291 r | 1269 t | 407 r | 414 r ! | 303 r | 92.1 r | 129 r | 124 r ! | 116 t | 134 r | 117 | 85.9 |
| nested_100 | 64.5 | 63.7 | 753 ~ | 806 | 1019 | 1009 t | 164 | 159 | 164 | 48.1 | 28.8 | 28.9 | 40.4 t | 25.3 | 25.3 | 61.2 |
| integers | 94.1 | 93.1 | 630 | 630 | 781 | 1048 t | 451 | 457 | 403 | 106 | 340 | 340 | 100 t | 125 | 125 | 96.2 |
| decimals_17 | 42.9 | 42.4 | 1587 r | 1579 r | 1414 r | 1655 t | 937 R | 905 R | 351 r | 117 r | 717 R | 486 r | 190 t | 127 r | 88.3 | 43.1 |
| exponents | 36.3 | 36.1 | 623 r | 628 r | 661 r | 1023 t | 668 R | 631 R | 331 r | 59.6 r | 457 R | 289 r | 182 t | 55.3 r | 50.3 | 36.5 |
| integers_20_to_40 | 17.5 | 17.4 | rejected | 868 t | 1031 r | 1435 t | 972 R | 923 R | 401 r | 143 r | 1015 R | 374 r | 210 t | 295 | 299 | 17.4 |
| decimals_1000 | 5.39 | 5.47 | 1512 r | 1511 r | 3753 r | 5083 t | 4381 R | 3276 R ~ | 2054 r | 236 r | 3088 R | 1878 r | 572 t | 921 r | 301 | 5.29 |
| documents_100k | 87.1 | 87.4 | 1489 r | 1486 r | 1162 r | 1158 t | 379 r | 382 r | 288 r | 104 r | 278 r | 282 r | 233 t | 76.8 r | 47.7 | 85.2 |
| size_1KB | 94.9 | 94.1 | 2150 r | 2097 r | 2296 r | 2322 t | 670 r | 635 r | 405 r | 114 r | 287 r | 294 r | 248 t | 167 r ! | 133 | 94.5 |
| size_100KB | 99.3 | 100 | 1840 r | 1923 r | 2004 r | 1977 t | 470 r | 464 r | 329 r | 102 r | 201 r | 206 r | 176 t | 183 r | 143 | 96.4 |
| size_10MB | 88.9 | 88.8 | 1604 r | 1605 r | 1268 r | 1259 t | 401 r | 405 r | 297 r | 83.6 r | 136 r | 138 r | 120 t | 120 r | 101 | 87.3 |
| twitter | 169 | 168 | 5218 | 5219 | 1774 | 1755 t | 734 | 863 | 397 | 193 | 339 | 339 | 313 t | 213 | 223 ~ | 157 |
| citm_catalog | 272 | 268 | 5416 | 5420 | 1809 | 1778 t ~ | 1643 | 1761 | 1104 | 273 | 657 | 670 ~ | 576 t | 296 | 295 | 266 |
| canada | 44.3 | 44.0 | 1577 r | 1578 r | 1447 r | 1695 t | 872 R | 797 R | 356 r | 104 r | 326 R | 281 r | 177 t | 118 r | 84.6 | 44.6 |

| `read` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 1.00 | 37.4 simdjson-bigint |  |  |
| strings_escapes | 1.01 | 7.05 simdjson-bigint |  |  |
| strings_unicode_escapes | 1.05 | 11.8 simdjson |  |  |
| strings_non_ascii | 1.00 | 24.5 simdjson |  |  |
| whitespace | 0.975 | 13.2 simdjson |  | 4.25 yyjson-raw |
| small_containers | 1.00 | 7.74 yyjson |  | 7.25 yyjson-raw |
| array_flat | 1.00 | 8.08 yyjson-raw |  |  |
| object_flat | 1.27 | 83.2 simdjson-bigint |  |  |
| records | 1.05 | 1.30 python-exact | 18.1 simdjson-bigint | 14.1 yyjson-raw |
| nested_100 | 1.04 | 16.0 yyjson |  | 15.8 yyjson-raw |
| integers | 0.968 | 8.38 yyjson |  | 11.2 yyjson-raw |
| decimals_17 | 0.982 | 2.08 python-exact | 37.4 simdjson | 39.1 yyjson-raw |
| exponents | 0.990 | 1.39 python-exact | 18.5 rapidjson | 28.3 yyjson-raw |
| integers_20_to_40 | 0.999 | 17.2 python-exact | 59.2 yyjson | 82.4 yyjson-raw |
| decimals_1000 | 1.03 | 55.0 python-exact | 801 rapidjson | 929 yyjson-raw |
| documents_100k | 1.03 | 0.975 lean-core | 17.0 simdjson | 13.2 yyjson-raw |
| size_1KB | 0.995 | 1.41 python-exact | 24.4 yyjson | 24.7 yyjson-raw |
| size_100KB | 1.04 | 1.42 python-exact | 20.0 yyjson | 19.7 yyjson-raw |
| size_10MB | 1.02 | 1.14 python-exact | 18.1 simdjson-bigint | 14.2 yyjson-raw |
| twitter | 1.07 | 31.1 simdjson-bigint |  | 10.4 yyjson-raw |
| citm_catalog | 1.01 | 20.2 simdjson-bigint |  | 6.64 yyjson-raw |
| canada | 0.988 | 1.92 python-exact | 35.8 simdjson-bigint | 38.5 yyjson-raw |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 314 | 11500 | 11497 | 4046 | 4054 | 3377 | 989 | 381 | 311 | 3381 | 3375 | 3345 | 1564 | 1563 | 314 |
| strings_escapes | 131 | 131 | 913 | 913 | 318 | 312 | 407 | 445 | 310 | 174 | 261 | 259 | 259 | 181 | 184 | 129 |
| strings_unicode_escapes | 105 | 103 | 1269 | 1279 | 983 ~ ! | 1006 | 391 ~ ! | 414 | 377 ~ ! | 255 | 441 | 451 | 440 | 621 | 577 | 106 |
| strings_non_ascii | 257 | 257 | 6101 | 6156 | 2356 | 2357 ~ | 2876 | 923 | 451 | 332 | 1283 | 1280 | 1346 | 711 ~ | 673 | 259 |
| whitespace | 320 | 315 | 2389 | 2313 | 1197 | 1038 | 1378 | 1731 | 1350 ~ | 398 | 1083 | 1076 | 861 | 365 | 359 | 326 |
| small_containers | 44.6 | 44.9 | 186 | 188 | 214 | 144 | 117 ~ ! | 132 | 130 | 34.4 | 51.1 | 52.4 | 30.7 | 17.5 | 17.2 | 44.8 |
| array_flat | 106 | 106 | 338 | 336 | 544 | 542 | 357 | 316 | 358 | 127 | 287 | 296 | 293 | 58.3 | 58.6 | 99.1 |
| object_flat | 39.0 | 37.3 | 2338 | 2374 | 2015 | 1991 | 714 | 720 | 327 | 35.4 | 61.4 | 58.0 ~ | 60.1 | 91.7 | 92.5 | 31.1 |
| records | 83.5 | 84.5 | 1003 r | 1001 r ! | 913 r ! | 603 r ! | 365 r ! | 370 r ! | 278 r | 82.4 r ! | 113 r ! | 116 r | 102 r | 68.5 r ! | 61.1 | 81.2 ! |
| nested_100 | 53.4 | 53.1 | 305 | 303 | 332 ~ | 344 | 124 | 118 | 122 | 38.8 | 24.9 | 25.3 | 32.9 | 16.2 | 16.1 | 51.3 |
| integers | 83.1 | 81.6 | 495 | 494 | 451 | 194 | 401 | 398 | 359 | 94.9 | 319 | 315 | 85.1 | 44.5 | 44.5 | 84.1 |
| decimals_17 | 39.6 | 39.3 | 1352 r | 1347 r | 1269 r | 237 r | 841 R | 831 R | 352 r | 118 r | 679 R | 461 r | 155 r | 82.5 r | 57.6 | 39.8 |
| exponents | 31.7 | 31.5 | 555 r | 547 r | 602 r | 83.8 r | 600 R | 573 R | 313 r | 58.6 r | 429 R | 278 r | 131 r | 37.9 r | 31.9 | 32.0 |
| integers_20_to_40 | 16.5 | 16.4 | rejected | 284 r | 990 r | 379 r | 937 R | 888 R | 422 r | 142 r | 970 R | 369 r | 148 r | 164 | 166 | 16.4 |
| decimals_1000 | 5.40 | 5.46 | 1526 r | 1500 r | 3729 r | 766 r | 4570 R | 3076 R ~ | 2031 r | 235 r | 3097 R | 1871 r | 522 r | 851 r | 294 | 5.30 |
| documents_100k | 81.8 | 82.4 | 1096 r | 1102 r | 884 r | 554 r | 341 r | 344 r | 261 r | 96.1 r | 253 r | 259 r | 208 r | 44.8 r | 31.5 | 79.7 |
| size_1KB | 88.5 | 89.5 | 1456 r | 1461 r | 1476 r | 795 r | 567 r | 557 r | 367 r | 103 r | 266 r | 271 r | 217 r | 73.7 r | 63.2 | 87.3 |
| size_100KB | 93.2 | 93.9 | 1146 r | 1139 r | 1186 r | 712 r | 407 r | 404 r | 297 r | 94.8 r | 191 r | 192 r | 164 r | 81.1 r | 70.2 | 90.6 |
| size_10MB | 82.9 | 82.5 | 1003 r | 1007 r | 904 r | 606 r | 351 r | 356 r | 269 r | 77.9 r | 126 r | 127 r | 111 r | 65.5 r | 58.3 | 81.3 |
| twitter | 158 | 160 | 3963 | 3935 | 1589 | 1427 | 688 | 830 | 382 | 184 | 329 | 329 | 300 | 152 | 150 | 149 |
| citm_catalog | 262 | 257 | 4061 | 4063 | 1629 | 1263 | 1532 | 1599 | 1039 | 267 | 625 | 632 | 544 | 182 | 183 | 255 |
| canada | 41.4 | 40.9 | 1261 r | 1260 r | 1260 r | 235 r | 804 R | 740 R | 346 r | 103 r | 316 R | 274 r | 152 r | 67.9 r | 50.7 | 41.5 |

| `read-use` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.999 | 36.7 simdjson |  |  |
| strings_escapes | 1.01 | 6.98 simdjson |  |  |
| strings_unicode_escapes | 0.969 | 12.4 simdjson-bigint |  |  |
| strings_non_ascii | 0.990 | 24.0 simdjson-bigint |  |  |
| whitespace | 0.965 | 7.59 simdjson |  |  |
| small_containers | 1.00 | 4.76 yyjson |  |  |
| array_flat | 1.07 | 5.14 yyjson |  |  |
| object_flat | 1.20 | 63.6 simdjson-bigint |  |  |
| records | 1.04 | 0.961 lean-core | 11.9 simdjson |  |
| nested_100 | 1.03 | 6.48 yyjson-raw |  |  |
| integers | 0.971 | 6.06 simdjson |  |  |
| decimals_17 | 0.989 | 1.46 python-exact | 34.4 simdjson |  |
| exponents | 0.984 | 1.02 lean-core | 19.1 yyjson |  |
| integers_20_to_40 | 1.00 | 10.2 python-exact | 60.5 yyjson |  |
| decimals_1000 | 1.03 | 53.8 python-exact | 837 rapidjson |  |
| documents_100k | 1.03 | 0.967 lean-core | 13.4 simdjson-bigint |  |
| size_1KB | 1.03 | 0.975 lean-core | 16.5 yyjson |  |
| size_100KB | 1.04 | 0.965 lean-core | 12.6 yyjson |  |
| size_10MB | 1.01 | 0.985 lean-core | 12.2 simdjson-bigint |  |
| twitter | 1.08 | 24.7 simdjson |  |  |
| citm_catalog | 1.01 | 15.8 simdjson-bigint |  |  |
| canada | 0.987 | 1.24 python-exact | 30.8 simdjson |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 75.6 | 78.4 | 745 | 762 | 422 ~ | 281 | 286 | 227 | 73.4 | 372 | 388 | 365 | 82.0 | 77.5 |
| documents_100k | 73.9 | 74.5 | 1079 | 1088 | 722 | 281 | 291 | 229 | 90.0 | 457 | 468 | 458 | 58.2 | 71.6 |
| size_1KB | 79.7 | 80.2 | 1325 | 1318 | 1106 | 416 | 403 | 288 | 95.7 | 529 | 505 | 514 | 104 | 67.5 ~ |
| size_100KB | 83.2 | 83.8 | 818 | 816 | 490 | 323 | 325 | 253 | 87.4 | 342 | 350 | 341 | 108 | 80.7 |
| size_10MB | 77.0 | 76.6 | 735 ~ | 747 | 444 | 286 | 289 | 231 | 71.1 | 318 | 328 | 316 | 68.7 | 74.4 |
| canada | 15.3 | 15.2 | 1379 | 1390 | 1369 | 1027 | 917 | 381 | 103 | 925 | 556 | 881 |  | 15.3 |

| `read-typed` | ours : core | fastest : ours |
| --- | --: | --: |
| records | 1.01 | 9.73 simdjson-bigint |
| documents_100k | 1.04 | 14.6 simdjson-bigint |
| size_1KB | 1.19 | 16.5 simdjson |
| size_100KB | 1.04 | 9.75 simdjson |
| size_10MB | 1.03 | 9.76 simdjson-bigint |
| canada | 0.997 | 91.3 simdjson-bigint |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 40.9 | 40.3 | 4564 | 4471 | 2232 | 2228 | 743 | 746 | 328 | 40.9 | 61.9 | 63.4 | 63.2 | 128 | 119 | 31.4 |
| records | 88.6 | 89.0 | 4060 | 4047 | 1246 | 1253 | 417 | 426 | 309 | 87.6 | 192 | 187 | 161 | 133 | 112 ! | 87.1 |
| documents_100k | 83.5 | 85.3 | 2294 | 2333 | 1015 | 984 | 333 | 345 | 261 | 96.1 | 226 | 229 | 197 | 62.7 | 40.7 | 82.6 |
| size_1KB | 93.8 | 94.8 | 5311 | 3380 | 2210 | 2226 | 643 | 618 | 374 | 111 | 277 | 281 | 229 | 161 | 128 | 86.5 ! |
| size_100KB | 98.5 | 97.6 | 7234 | 7235 | 2028 | 1946 | 471 | 466 | 327 | 102 | 201 | 206 | 176 | 185 | 143 | 96.5 |
| size_10MB | 89.1 | 88.7 | 5957 | 5938 | 1266 | 1263 | 398 | 403 | 294 | 83.8 | 169 | 171 | 144 | 120 | 101 | 87.4 |
| twitter | 169 | 165 | 8303 | 8273 | 1766 | 1762 | 710 | 872 | 397 | 193 | 336 | 335 | 313 | 214 | 235 | 156 |
| citm_catalog | 276 | 269 | 9040 | 9029 | 1811 | 1777 | 1676 | 1774 | 1102 | 273 | 665 | 688 | 627 | 296 | 296 | 266 |

| `lookup` | ours : core | fastest : ours |
| --- | --: | --: |
| object_flat | 1.28 | 113 simdjson |
| records | 1.02 | 45.6 simdjson |
| documents_100k | 1.03 | 27.3 simdjson-bigint |
| size_1KB | 1.10 | 56.0 simdjson |
| size_100KB | 1.01 | 74.1 simdjson-bigint |
| size_10MB | 1.02 | 67.1 simdjson |
| twitter | 1.06 | 50.3 simdjson |
| citm_catalog | 1.01 | 33.7 simdjson |

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 962 | 962 | 1780 ~ | 2068 ~ | 29654 | 29654 | 11995 ~ | 12253 ~ | 10991 ~ | 294 | 4438 | 4455 | 4422 | 409 | 973 |
| strings_escapes | 184 | 140 ~ ! | 337 ~ ! | 358 ~ ! | 472 ~ ! | 543 | 474 | 439 ~ ! | 456 ~ ! | 198 ~ ! | 435 | 550 | 546 | 210 | 163 ~ ! |
| strings_unicode_escapes | 714 | 2076 | 5244 | 3811 ~ ! | 1262 | 1293 | 16929 | 14759 ~ ! | 16840 ~ | 689 | 8340 | 5546 ~ ! | 8089 ~ ! | 1369 | 2098 |
| strings_non_ascii | 395 | 875 | 1702 ~ | 1690 ~ | 26017 ~ | 26145 | 9057 | 8526 ~ | 8823 ~ | 494 | 4126 | 4086 | 4087 | 818 | 878 |
| whitespace | 958 | 934 | 4349 | 4303 | 8667 | 8427 t | 4776 | 4802 | 4823 | 4424 | 5913 | 5852 | 6159 t | 2911 | 861 |
| small_containers | 52.2 ~ ! | 51.7 | 293 | 294 ! | 596 | 553 t ! | 286 | 294 | 294 | 241 ! | 241 | 242 ~ ! | 239 t | 77.4 ~ ! | 52.5 ! |
| array_flat | 70.6 | 70.0 | 499 | 489 | 1724 | 1730 | 542 | 539 | 525 | 499 | 760 | 790 | 785 | 371 | 69.3 |
| object_flat | 137 | 140 ~ | 1193 | 962 ~ | 4629 | 4741 | 1295 | 1291 | 1293 | 223 | 952 ~ | 881 ~ | 932 | 345 | 133 ~ |
| records | 131 ! | 131 | 747 r | 744 r | 1556 r | 2075 t | 542 r | 555 r ! | 530 r | 285 r | 837 r | 802 r | 815 t | 169 r ! | 128 |
| nested_100 | 74.7 | 74.3 | 674 | 676 | 1486 | 1452 t | 300 | 302 | 307 | 217 | 170 | 172 | 167 t | 59.0 | 73.2 |
| integers | 72.5 | 71.2 | 747 | 719 | 2712 | 2372 t | 686 | 685 | 677 | 467 | 675 | 652 | 1474 t | 226 | 69.8 |
| decimals_17 | 71.5 | 74.0 | 732 r | 732 r ~ | 1142 r | 10621 t ~ | 359 R | 358 R | 358 r | 342 r | 1590 R | 1579 r | 5889 t | 81.5 r | 72.7 |
| exponents | 0.596 | 0.600 | 483 r | 481 r | 526 r | 5475 t | 197 R | 197 R | 229 r | 194 r | 584 R | 795 r | 3291 t | 34.3 r | 0.588 |
| integers_20_to_40 | 7.50 | 7.58 | rejected | 1598 t ~ | 1666 r | 6520 t ~ | 476 R | 477 R | 475 r | 498 r | 2637 R | 2662 r | 5602 t | 528 | 7.50 |
| decimals_1000 | 2.05 | 2.07 | 65754 r | 64878 r | 80852 r | 30968 t | 24147 R | 24315 R | 23969 r | 23420 r | 66955 R | 66519 r | 29989 t | 4467 r | 2.06 |
| documents_100k | 110 | 110 | 641 r | 641 r | 1284 r | 1593 t | 496 r | 511 r | 520 r | 286 r | 778 r | 738 r | 762 t | 57.4 r | 108 |
| size_1KB | 128 | 127 | 1402 r | 1395 r | 2623 r | 2986 t | 810 r | 527 r | 669 r ~ | 398 r | 1064 r | 1016 r | 1072 t | 134 r ~ | 130 |
| size_100KB | 134 | 134 | 1219 r | 1221 r | 2047 r | 2569 t | 573 r ~ | 531 r ~ | 539 r ~ | 344 r | 965 r | 908 r | 971 t | 180 r | 132 |
| size_10MB | 130 | 129 | 727 r | 727 r | 1550 r | 2053 t | 546 r | 544 r | 558 r ~ | 315 r | 793 r | 776 r | 789 t | 168 r | 129 |
| twitter | 441 | 453 | 1878 | 1886 | 7742 | 7734 t | 1164 | 1207 | 1213 | 628 | 2808 | 2232 | 2264 t | 521 | 463 |
| citm_catalog | 636 | 624 | 3943 | 3938 | 12436 | 13267 t | 3051 ~ | 2752 ~ | 2703 ~ | 1473 | 4939 | 4424 | 4840 t | 815 | 627 |
| canada | 75.9 | 76.7 | 829 r ~ | 821 r ~ | 1329 r | 7271 t | 426 R | 420 R | 422 r | 341 r | 947 R | 1148 r | 2662 t | 79.8 r | 76.2 |

| `write` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.989 | 30.8 yyjson-raw |  |  |
| strings_escapes | 0.858 | 3.93 serde-roundtrip |  |  |
| strings_unicode_escapes | 0.990 | 8.15 rapidjson |  |  |
| strings_non_ascii | 0.996 | 29.9 yyjson-raw |  |  |
| whitespace | 1.09 | 9.28 yyjson |  | 9.02 yyjson-raw |
| small_containers | 0.985 | 11.5 yyjson |  | 10.7 yyjson-raw |
| array_flat | 1.01 | 24.7 yyjson-raw |  |  |
| object_flat | 1.05 | 33.9 yyjson-raw |  |  |
| records | 1.02 | 0.977 lean-core | 11.9 yyjson | 15.9 yyjson-raw |
| nested_100 | 1.01 | 20.0 yyjson |  | 19.6 yyjson-raw |
| integers | 1.02 | 38.1 yyjson |  | 33.3 yyjson-raw |
| decimals_17 | 1.02 | 0.982 lean-core | 21.5 serde | 143 yyjson-raw |
| exponents | 1.02 | 0.980 lean-core | 1326 serde-roundtrip | 9127 yyjson-raw |
| integers_20_to_40 | 1.01 | 69.7 python | 351 serde-roundtrip | 861 yyjson-raw |
| decimals_1000 | 1.01 | 0.991 lean-core | 38974 yyjson | 14928 yyjson-raw |
| documents_100k | 1.02 | 0.977 lean-core | 11.6 yyjson | 14.4 yyjson-raw |
| size_1KB | 0.979 | 1.02 lean-core | 20.6 yyjson | 23.5 yyjson-raw |
| size_100KB | 1.01 | 0.986 lean-core | 15.3 yyjson | 19.1 yyjson-raw |
| size_10MB | 0.998 | 1.00 lean-core | 12.0 yyjson | 15.9 yyjson-raw |
| twitter | 0.977 | 17.1 yyjson |  | 17.1 yyjson-raw |
| citm_catalog | 0.995 | 19.9 yyjson |  | 21.2 yyjson-raw |
| canada | 1.01 | 0.994 lean-core | 17.3 yyjson | 94.8 yyjson-raw |

### `write-indented`: write a tree with indentation

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 488 | 489 | 2150 ~ | 1771 | 29546 | 29397 | 11573 ~ | 11547 ~ | 10069 | 294 | 4431 | 4425 | 4431 | 417 | 494 |
| strings_escapes | 140 | 130 | 451 | 450 | 550 | 551 | 470 | 470 | 470 | 211 | 504 | 544 | 548 | 214 | 144 |
| strings_unicode_escapes | 391 | 654 | 5039 | 4996 | 1261 | 1265 | 10754 ~ ! | 15637 ~ ! | 13163 | 714 | 9365 | 8359 ~ | 8081 ~ | 1360 | 655 |
| strings_non_ascii | 245 | 396 | 1776 ~ | 1684 | 25234 | 25059 | 9707 ~ | 8780 ~ | 8312 ~ | 495 | 3973 | 4017 | 3987 | 808 | 389 |
| whitespace | 228 | 230 | 3197 | 3189 | 7947 | 7452 t | 4089 | 4080 | 4081 | 2474 | 4562 | 4709 | 4798 t | 2930 | 228 |
| small_containers | 7.23 | 7.28 | 187 | 184 | 494 | 472 t | 221 | 224 | 226 | 130 | 178 | 183 | 178 t | 69.5 | 7.26 |
| array_flat | 27.4 | 26.9 | 372 | 395 ~ | 1408 | 1424 | 453 | 434 | 460 | 355 | 606 | 604 | 610 | 350 | 26.8 |
| object_flat | 25.9 | 25.4 | 816 | 902 | 3827 | 3829 | 1094 | 1096 | 1109 | 209 ~ | 869 | 774 | 864 | 352 | 26.3 |
| records | 17.1 | 17.2 | 498 r ! | 523 r | 1337 r | 1722 t ! | 460 r ! | 453 r ~ ! | 439 r | 242 r | 604 r ! | 583 r ! | 625 t | 150 r ! | 17.7 ! |
| nested_100 | 2.76 | 2.76 | 20.4 | 19.9 | 52.5 | 51.8 t | 53.4 | 53.7 | 53.4 | 27.3 | 17.1 | 17.7 | 17.9 t | 19.9 | 2.89 |
| integers | 23.8 | 23.6 | 507 | 503 ~ | 2066 | 1913 t | 536 | 545 | 549 | 331 | 502 | 534 | 960 t | 233 | 23.6 |
| decimals_17 | 46.3 | 46.3 | 611 r | 634 r ~ | 1083 r | 9054 t | 350 R | 352 R | 349 r | 288 r | 1337 R | 1346 r | 3817 t | 80.1 r | 45.6 |
| exponents | 0.585 | 0.589 | 403 r | 403 r | 505 r | 4469 t | 194 R | 194 R | 225 r | 178 r | 516 R | 675 r | 1968 t | 33.7 r | 0.576 |
| integers_20_to_40 | 7.36 | 7.34 | rejected | 1079 t ~ | 1601 r | 6060 t | 470 R | 470 R | 470 r | 448 r | 2208 R | 2217 r | 4024 t | 477 | 7.25 |
| decimals_1000 | 2.05 | 2.07 | 55190 r | 55563 r | 74470 r | 31046 t | 22924 R | 22944 R | 22859 r | 20928 r | 58980 R | 59129 r | 29419 t | 4458 r | 2.04 |
| documents_100k | 17.7 | 17.6 | 550 r | 552 r | 1170 r | 1449 t | 447 r | 456 r | 460 r | 246 r | 621 r | 587 r | 640 t | 51.1 r | 18.1 |
| size_1KB | 17.0 | 16.4 | 828 r | 834 r | 2081 r | 2252 t | 549 r ~ | 539 r | 574 r ~ | 317 r | 753 r | 700 r | 720 t | 131 r | 17.0 |
| size_100KB | 17.9 | 17.7 | 547 r | 542 r | 1517 r | 1962 t | 517 r ~ | 518 r ~ | 536 r ~ | 259 r | 659 r | 636 r | 680 t | 155 r | 17.9 |
| size_10MB | 17.4 | 17.3 | 610 r | 611 r | 1081 r | 1321 t | 474 r | 468 r | 469 r | 247 r | 605 r | 593 r | 619 t | 158 r | 17.6 |
| twitter | 52.3 | 52.6 | 1018 | 1022 | 5233 | 5262 t | 1212 | 1341 ~ | 1236 | 496 | 1726 | 1558 | 1544 t | 306 ~ | 53.6 |
| citm_catalog | 71.2 | 70.7 | 1401 | 1399 ~ | 7335 | 7557 t | 2544 | 2578 | 2593 ~ | 914 | 1905 | 1856 | 1900 t | 475 | 71.7 |
| canada | 30.9 | 30.7 | 455 r | 457 r | 1056 r | 2856 t | 399 R | 398 R | 393 r | 222 r | 494 R | 531 r | 682 t | 71.6 r | 31.0 |

| `write-indented` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| strings_plain | 0.990 | 60.4 yyjson |  |  |
| strings_escapes | 0.908 | 4.22 yyjson-raw |  |  |
| strings_unicode_escapes | 0.998 | 23.9 rapidjson-length |  |  |
| strings_non_ascii | 1.02 | 63.7 yyjson |  |  |
| whitespace | 1.01 | 34.6 yyjson |  | 32.4 yyjson-raw |
| small_containers | 1.00 | 67.9 yyjson |  | 64.9 yyjson-raw |
| array_flat | 1.00 | 52.9 yyjson-raw |  |  |
| object_flat | 0.966 | 151 yyjson-raw |  |  |
| records | 0.973 | 1.03 lean-core | 77.8 yyjson | 100 yyjson-raw |
| nested_100 | 0.955 | 19.5 rapidjson-length |  | 18.8 yyjson-raw |
| integers | 1.000 | 87.7 yyjson |  | 81.2 yyjson-raw |
| decimals_17 | 1.02 | 0.984 lean-core | 29.1 serde-roundtrip | 196 yyjson-raw |
| exponents | 1.02 | 0.979 lean-core | 1145 serde-roundtrip | 7588 yyjson-raw |
| integers_20_to_40 | 1.01 | 65.0 python | 302 serde-roundtrip | 826 yyjson-raw |
| decimals_1000 | 1.01 | 0.990 lean-core | 36037 yyjson | 15023 yyjson-raw |
| documents_100k | 0.974 | 1.03 lean-core | 66.5 yyjson | 82.4 yyjson-raw |
| size_1KB | 0.965 | 1.04 lean-core | 127 yyjson | 137 yyjson-raw |
| size_100KB | 0.988 | 1.01 lean-core | 85.7 yyjson | 111 yyjson-raw |
| size_10MB | 0.982 | 1.02 lean-core | 62.6 yyjson | 76.5 yyjson-raw |
| twitter | 0.982 | 99.5 yyjson |  | 100 yyjson-raw |
| citm_catalog | 0.986 | 104 yyjson |  | 107 yyjson-raw |
| canada | 0.991 | 1.01 lean-core | 34.4 yyjson | 93.0 yyjson-raw |

### `write-typed`: write a value of a given type

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 64.7 ! | 65.2 | 1047 | 1043 ! | 502 | 581 ~ ! | 582 | 589 ! | 98.6 | 1149 ! | 1066 ! | 1055 | 126 ! | 65.7 ! |
| documents_100k | 61.4 | 61.9 | 1424 | 1416 | 777 | 605 | 586 | 578 | 145 | 1097 | 1016 | 1009 | 53.0 | 61.3 |
| size_1KB | 64.6 | 65.1 | 2723 | 2711 | 1307 | 513 | 523 ~ | 546 | 154 | 1555 | 1234 | 1302 | 118 | 65.2 |
| size_100KB | 69.5 | 69.5 | 1619 | 1629 | 705 | 642 | 577 | 654 ~ | 129 | 1251 | 1159 | 1130 | 146 | 70.1 |
| size_10MB | 64.6 | 65.1 | 954 ~ | 900 | 600 | 570 | 593 | 593 | 98.4 | 1120 | 1067 | 1056 | 120 | 64.8 |
| canada | 43.2 | 43.1 | 1300 | 1304 | 1042 | 459 | 459 | 454 | 235 | 1495 | 1553 | 1425 |  | 43.0 |

| `write-typed` | ours : core | fastest : ours |
| --- | --: | --: |
| records | 0.993 | 17.6 serde |
| documents_100k | 1.01 | 23.0 simdjson |
| size_1KB | 0.998 | 41.8 simdjson |
| size_100KB | 0.991 | 23.4 simdjson-bigint |
| size_10MB | 1.00 | 17.2 serde |
| canada | 1.00 | 36.0 serde-roundtrip |

### `update`: read, replace one string at a known place, write

| MB/s | ours:before-utf8-fix | ours:baseline | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 31.2 | 31.2 ~ | 510 | 499 | 462 | 474 | 269 | 36.3 ~ | 61.7 | 61.9 ~ | 61.9 | 94.9 | 26.6 |
| records | 54.0 ! | 53.4 | 315 r ! | 320 t ~ ! | 226 r ! | 227 r ! | 190 r ! | 67.0 r ! | 145 r ! | 144 r ! | 128 t ! | 73.3 r ! | 53.0 ! |
| documents_100k | 46.6 | 46.8 | 422 r | 450 t | 197 r | 199 r | 168 r | 70.3 r | 177 r | 177 r | 161 t | 28.5 r | 46.1 |
| size_1KB | 53.4 | 53.4 | 792 r | 823 t | 303 r | 277 r | 211 r | 84.5 r | 177 r | 175 r | 152 t | 73.1 r | 52.0 |
| size_100KB | 56.5 | 56.8 | 337 r | 347 t ~ | 242 r | 241 r | 199 r | 78.9 r | 167 r | 167 r | 147 t | 89.3 r | 55.3 |
| size_10MB | 54.0 | 53.9 | 320 r | 332 t | 222 r | 226 r | 187 r | 66.2 r | 137 r | 138 r | 127 t | 70.3 r | 53.0 |
| twitter | 118 | 121 | 744 | 730 t | 426 | 478 | 285 | 141 | 319 | 311 | 294 t | 155 ~ | 114 |
| citm_catalog | 187 | 184 | 1044 | 1013 t | 1022 | 1053 | 772 | 229 | 605 | 618 | 519 t | 217 | 182 |

| `update` | ours : core | exact : ours | rounding : ours | text : ours |
| --- | --: | --: | --: | --: |
| object_flat | 1.18 | 16.3 yyjson |  |  |
| records | 1.01 | 0.993 lean-core | 5.90 yyjson | 5.99 yyjson-raw |
| documents_100k | 1.02 | 0.984 lean-core | 9.01 yyjson | 9.61 yyjson-raw |
| size_1KB | 1.03 | 0.974 lean-core | 14.8 yyjson | 15.4 yyjson-raw |
| size_100KB | 1.03 | 0.975 lean-core | 5.94 yyjson | 6.12 yyjson-raw |
| size_10MB | 1.02 | 0.983 lean-core | 5.93 yyjson | 6.15 yyjson-raw |
| twitter | 1.06 | 6.14 yyjson |  | 6.03 yyjson-raw |
| citm_catalog | 1.01 | 5.72 rapidjson-length |  | 5.50 yyjson-raw |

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
| size_1KB | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_100KB | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| size_10MB | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  | 1.00 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |  | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |  | 0.29 |
| canada | 1.00 | 1.00 | 0.93 | 0.93 | 0.93 | 1.00 | 0.91 | 0.91 | 0.93 | 0.93 | 0.92 | 0.93 | 1.00 | 0.93 |  | 1.00 |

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
| size_1KB | 1.24 | 1.24 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 1.57 | 1.57 | 1.57 | 1.97 |  | 1.24 |
| size_100KB | 1.23 | 1.23 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.95 | 1.55 | 1.55 | 1.55 | 1.95 |  | 1.23 |
| size_10MB | 1.23 | 1.23 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.94 | 1.55 | 1.55 | 1.55 | 1.94 |  | 1.23 |
| twitter | 0.87 | 0.87 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.22 | 1.00 | 1.00 | 1.00 | 1.22 |  | 0.87 |
| citm_catalog | 0.37 | 0.37 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 0.67 | 0.67 | 0.67 | 1.00 |  | 0.37 |
| canada | 1.20 | 1.20 | 3.60 | 3.60 | 3.60 | 3.67 | 3.59 | 3.59 | 3.60 | 3.60 | 2.30 | 2.32 | 2.39 | 3.60 |  | 1.20 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 4.19 | 1.72 | 1.13 | 1.00 | 1.01 | 1.02 | 1.02 | 1.05 | 1.12 | 0.978 | 0.985 | 1.01 | 1.92 | 1.93 | 4.19 |
| strings_escapes | 3.15 | 3.15 | 1.26 | 0.932 | 1.09 | 1.14 | 0.940 | 0.940 | 0.940 | 1.04 | 0.850 | 0.883 | 0.852 | 1.92 | 1.93 | 3.15 |
| strings_unicode_escapes | 3.14 | 3.14 | 0.551 | 0.565 | 1.10 | 1.14 | 0.448 | 0.479 | 0.446 | 0.596 | 0.485 | 0.485 | 0.485 | 1.69 | 1.68 | 3.14 |
| strings_non_ascii | 4.19 | 4.20 | 1.29 | 1.13 | 1.05 | 1.09 | 1.10 | 1.13 | 1.11 | 1.23 | 1.10 | 1.10 | 1.10 | 3.38 | 3.39 | 4.19 |
| whitespace | 5.24 | 5.24 | 0.545 | 0.590 | 1.38 | 1.38 | 0.776 | 0.807 | 0.778 | 0.772 | 0.768 | 0.768 | 0.899 | 1.16 | 1.16 | 4.20 |
| small_containers | 22.0 | 22.0 | 10.0 | 10.0 | 7.42 | 7.45 | 8.92 | 8.95 | 8.92 | 26.0 | 47.7 | 47.4 | 52.6 | 22.5 | 22.5 | 22.0 |
| array_flat | 6.29 | 6.29 | 3.33 | 4.44 | 5.06 | 3.99 | 6.03 | 6.08 | 6.03 | 8.48 | 6.79 | 6.73 | 6.32 | 2.50 | 2.50 | 6.29 |
| object_flat | 10.5 | 10.5 | 3.72 | 4.40 | 3.57 | 3.57 | 3.26 | 3.26 | 3.23 | 8.07 | 7.66 | 7.62 | 7.62 | 8.64 | 8.68 | 10.5 |
| records | 11.5 | 11.5 | 6.05 | 4.27 | 3.34 | 3.38 | 2.58 | 2.58 | 2.58 | 8.92 | 10.4 | 10.4 | 11.0 | 6.84 | 7.74 | 11.5 |
| nested_100 | 25.2 | 25.2 | 10.4 | 10.4 | 7.09 | 7.13 | 6.10 | 6.13 | 6.10 | 28.0 | 102 | 102 | 102 | 37.0 | 37.0 | 25.2 |
| integers | 10.5 | 10.5 | 5.49 | 5.50 | 5.00 | 4.03 | 5.96 | 5.96 | 6.00 | 6.33 | 6.79 | 6.61 | 12.7 | 8.40 | 8.40 | 10.5 |
| decimals_17 | 7.94 | 7.94 | 1.75 | 1.74 | 2.60 | 1.89 | 1.68 | 1.71 | 1.68 | 1.66 | 1.64 | 1.64 | 4.09 | 3.04 | 8.07 | 7.94 |
| exponents | 12.3 | 12.3 | 3.17 | 3.18 | 3.62 | 3.58 | 3.20 | 3.22 | 3.21 | 3.23 | 3.32 | 3.51 | 6.62 | 4.93 | 14.5 | 12.3 |
| integers_20_to_40 | 6.31 | 6.31 |  | 1.78 | 1.61 | 1.60 | 1.10 | 1.10 | 1.10 | 1.07 | 1.03 | 1.03 | 2.98 | 2.82 | 2.80 | 6.31 |
| decimals_1000 | 2.57 | 2.57 | 0.158 | 0.160 | 1.04 | 1.01 | 0.0942 | 0.102 | 0.0860 | 0.106 | 0.0962 | 0.100 | 1.06 | 1.02 | 1.52 | 2.57 |
| size_10MB | 10.5 | 10.5 | 3.90 | 3.98 | 3.47 | 3.38 | 2.57 | 2.57 | 2.58 | 9.05 | 10.4 | 10.4 | 11.1 | 6.90 | 7.84 | 10.5 |
| twitter | 3.35 | 3.35 | 1.91 | 1.88 | 1.93 | 1.91 | 0.992 | 1.10 | 0.992 | 3.35 | 4.11 | 4.11 | 4.22 | 4.90 | 4.91 | 3.35 |
| citm_catalog | 3.65 | 3.65 | 2.10 | 2.17 | 1.65 | 1.68 | 0.583 | 0.583 | 0.586 | 2.32 | 4.96 | 4.96 | 5.19 | 3.97 | 3.93 | 3.65 |
| canada | 9.93 | 9.93 | 2.04 | 2.05 | 2.45 | 2.97 | 1.29 | 1.32 | 1.30 | 2.54 | 4.50 | 4.47 | 6.83 | 5.09 | 9.90 | 9.93 |

### The first call of `read` in a process, in times of a later one

|  | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.16 | 1.10 | 3.30 | 3.56 | 2.00 | 1.86 | 1.21 | 1.06 | 1.06 | 1.06 | 1.27 | 1.20 | 1.07 | 1.17 | 1.17 | 1.11 |
| strings_escapes | 1.02 | 1.01 | 1.11 | 1.20 | 1.08 | 1.08 | 1.28 | 1.02 | 1.02 | 1.06 | 0.921 | 1.04 | 1.03 | 1.15 | 1.10 | 1.01 |
| strings_unicode_escapes | 1.01 | 1.01 | 1.19 | 1.14 | 1.34 | 1.27 | 1.10 | 1.02 | 1.02 | 1.04 | 1.10 | 1.02 | 1.06 | 1.23 | 1.21 | 1.01 |
| strings_non_ascii | 1.10 | 1.12 | 2.32 | 2.36 | 1.60 | 1.62 | 1.20 | 1.10 | 1.01 | 1.06 | 1.34 | 1.28 | 1.33 | 1.42 | 1.37 | 1.09 |
| whitespace | 1.16 | 1.15 | 1.40 | 1.52 | 1.13 | 1.15 | 1.37 | 1.47 | 1.38 | 1.03 | 1.23 | 1.26 | 1.22 | 1.43 | 1.42 | 1.13 |
| small_containers | 1.05 | 1.05 | 1.35 | 1.44 | 1.54 | 1.49 | 1.07 | 1.10 | 1.11 | 1.02 | 1.46 | 1.48 | 0.984 | 1.04 | 1.04 | 1.08 |
| array_flat | 1.06 | 1.05 | 1.33 | 1.40 | 1.78 | 1.81 | 1.53 | 1.51 | 1.61 | 1.08 | 1.45 | 1.46 | 1.41 | 1.26 | 1.33 | 1.07 |
| object_flat | 1.04 | 1.05 | 2.72 | 3.11 | 2.44 | 2.33 | 1.65 | 1.60 | 1.32 | 0.912 | 0.958 | 0.993 | 0.971 | 1.08 | 1.05 | 0.999 |
| records | 1.06 | 1.07 | 2.26 | 2.10 | 1.83 | 1.81 | 1.06 | 1.04 | 1.05 | 1.04 | 0.901 | 0.886 | 0.901 | 1.11 | 1.13 | 1.07 |
| nested_100 | 1.10 | 1.09 | 1.95 | 1.99 | 2.32 | 2.24 | 1.02 | 1.02 | 1.03 | 1.39 | 1.26 | 1.25 | 1.81 | 1.04 | 1.02 | 1.09 |
| integers | 1.08 | 1.08 | 1.39 | 1.38 | 1.69 | 1.80 | 1.51 | 1.57 | 1.50 | 1.02 | 1.43 | 1.40 | 0.975 | 1.17 | 1.15 | 1.08 |
| decimals_17 | 1.03 | 1.03 | 1.38 | 1.36 | 1.63 | 1.69 | 1.43 | 1.41 | 1.17 | 1.02 | 1.31 | 1.21 | 1.01 | 1.12 | 1.08 | 1.03 |
| exponents | 1.06 | 1.07 | 1.27 | 1.27 | 1.36 | 1.50 | 1.44 | 1.54 | 1.28 | 1.03 | 1.31 | 1.23 | 1.17 | 1.07 | 1.06 | 1.07 |
| integers_20_to_40 | 1.01 | 1.02 | 5.78 | 1.34 | 1.43 | 1.55 | 1.30 | 1.25 | 1.04 | 1.02 | 1.28 | 1.09 | 1.09 | 1.18 | 1.15 | 1.01 |
| decimals_1000 | 1.02 | 1.02 | 1.03 | 1.02 | 1.93 | 2.22 | 1.02 | 1.43 | 1.04 | 1.00 | 1.08 | 1.04 | 1.01 | 1.33 | 1.14 | 1.02 |
| documents_100k | 1.07 | 1.07 | 0.998 | 1.00 | 1.00 | 0.996 | 1.00 | 0.995 | 0.997 | 1.01 | 1.00 | 0.997 | 1.01 | 1.01 | 1.00 | 1.06 |
| size_1KB | 2.09 | 2.23 | 32.6 | 31.7 | 13.1 | 17.3 | 8.42 | 7.90 | 5.18 | 2.63 | 3.58 | 4.16 | 3.27 | 3.21 | 3.21 | 2.47 |
| size_100KB | 1.09 | 1.05 | 2.77 | 3.61 | 3.46 | 3.29 | 1.40 | 1.26 | 1.21 | 1.19 | 1.37 | 1.43 | 1.33 | 1.35 | 1.35 | 1.06 |
| size_10MB | 1.05 | 1.06 | 1.63 | 1.63 | 1.48 | 1.42 | 1.01 | 1.01 | 1.01 | 0.961 | 0.973 | 0.983 | 0.953 | 1.03 | 1.03 | 1.05 |
| twitter | 1.11 | 1.11 | 3.05 | 3.26 | 1.45 | 1.46 | 1.13 | 1.18 | 1.07 | 1.15 | 1.19 | 1.19 | 1.11 | 1.22 | 1.24 | 1.10 |
| citm_catalog | 1.09 | 1.11 | 2.56 | 2.62 | 1.19 | 1.16 | 1.13 | 1.09 | 1.08 | 1.14 | 1.79 | 1.75 | 1.72 | 1.18 | 1.20 | 1.12 |
| canada | 1.05 | 1.06 | 1.48 | 1.46 | 1.61 | 1.88 | 1.07 | 1.07 | 1.03 | 1.06 | 1.08 | 1.08 | 1.25 | 1.16 | 1.16 | 1.05 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 187 µs | 5.26 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| ours:baseline | 186 µs | 5.47 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| simdjson | 2.13 µs (rejected) | 10.2 µs (rejected) | 91.8 µs (rejected) | 922 µs (rejected) |  | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 1.09 µs | 10.6 µs | 106 µs | 1.10 ms | 1.0 |  |
| yyjson | 1.44 µs (rejected) | 3.82 µs (rejected) | 28.6 µs (rejected) | 286 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 244 ns | 2.20 µs | 22.4 µs | 240 µs |  |  |
| rapidjson | 2.06 µs (rejected) | 9.63 µs (rejected) | 84.9 µs (rejected) | 837 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-length | 2.25 µs (rejected) | 9.79 µs (rejected) | 85.0 µs (rejected) | 838 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 2.78 µs (rejected) | 16.0 µs (rejected) | 148 µs (rejected) | 1.47 ms (rejected) | 1.0 | Number too big to be stored in double. |
| nlohmann | 10.5 µs (rejected) | 56.8 µs (rejected) | 647 µs (rejected) | 6.98 ms (rejected) | 1.0 | [json.exception.out_of_range.406] number overflow parsing '7603459163426240944748084899161103082751236268824423901602793286533274287892874355149439990; [json.exception.out_of_range.406] number overflow parsing '5967660851991830358935857634719998238467371259940202478977360608348346955637607107312626290 |
| serde | 291 ns (rejected) | 2.66 µs (rejected) | 26.4 µs (rejected) | 265 µs (rejected) |  | number out of range at line 1 column 1000; number out of range at line 1 column 10000 |
| serde-roundtrip | 571 ns (rejected) | 6.45 µs (rejected) | 53.1 µs (rejected) | 513 µs (rejected) |  | number out of range at line 1 column 1000; number out of range at line 1 column 10000 |
| serde-exact | 1.39 µs | 13.0 µs | 138 µs | 1.61 ms | 1.1 |  |
| python | 5.08 µs | 12.1 µs (rejected) | 108 µs (rejected) | 1.37 ms (rejected) | 1.1 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| python-exact | 5.77 µs | 13.3 µs (rejected) | 107 µs (rejected) | 1.39 ms (rejected) | 1.1 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 190 µs | 5.43 ms | 356 ms | timeout | 1.8 | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 359 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |
| ours:baseline | 345 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |
| simdjson | input rejected | input rejected | input rejected | input rejected |  | input: BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 33.2 ns | 145 ns | 18.9 µs | 421 µs |  |  |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 18.5 ns | 69.6 ns | 1.63 µs | 28.7 µs |  |  |
| rapidjson | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-length | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '760345916342624094474808489916110308275123626882442390160279328653327428789287435514; input: [json.exception.out_of_range.406] number overflow parsing '596766085199183035893585763471999823846737125994020247897736060834834695563760710731 |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 1000; input: number out of range at line 1 column 10000 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 1000; input: number out of range at line 1 column 10000 |
| serde-exact | 39.3 ns | 82.5 ns | 1.55 µs | 29.6 µs |  |  |
| python | 8.10 µs | input rejected | input rejected | input rejected |  | input: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the limit; input: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the limit |
| lean-core | 349 µs | 19.7 ms | 1.85 s | timeout | 2.0 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 188 µs | 5.29 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| ours:baseline | 189 µs | 5.34 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| simdjson | 691 ns | 6.19 µs | 62.0 µs | 633 µs |  |  |
| simdjson-bigint | 690 ns | 6.18 µs | 61.9 µs | 634 µs |  |  |
| yyjson | 284 ns | 2.67 µs | 27.0 µs | 284 µs |  |  |
| yyjson-raw | 179 ns | 1.53 µs | 16.3 µs | 183 µs |  |  |
| rapidjson | 264 ns | 1.97 µs | 18.7 µs | 192 µs |  |  |
| rapidjson-length | 313 ns | 2.60 µs | 24.6 µs | 274 µs |  |  |
| rapidjson-strict | 625 ns | 4.56 µs | 48.5 µs | 486 µs |  |  |
| nlohmann | 4.08 µs | 38.3 µs | 469 µs | 5.17 ms | 1.0 |  |
| serde | 368 ns | 3.43 µs | 40.8 µs | 384 µs |  |  |
| serde-roundtrip | 809 ns | 4.46 µs | 52.6 µs | 483 µs |  |  |
| serde-exact | 1.36 µs | 12.7 µs | 137 µs | 1.63 ms | 1.1 |  |
| python | 2.02 µs | 8.36 µs | 82.5 µs | 1.09 ms |  |  |
| python-exact | 4.72 µs | 32.0 µs | 332 µs | 3.73 ms | 1.1 |  |
| lean-core | 192 µs | 5.42 ms | 356 ms | timeout | 1.8 | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 488 µs | 28.4 ms | timeout |  | 1.8 | stopped after 10 s |
| ours:baseline | 479 µs | 28.2 ms | timeout |  | 1.8 | stopped after 10 s |
| simdjson | 23.4 ns | 23.4 ns | 22.7 ns | 22.8 ns |  |  |
| simdjson-bigint | 23.4 ns | 23.7 ns | 22.8 ns | 22.6 ns |  |  |
| yyjson | 21.4 ns | 30.0 ns | 21.6 ns | 21.3 ns |  |  |
| yyjson-raw | 18.5 ns | 69.5 ns | 1.63 µs | 30.1 µs |  |  |
| rapidjson | 43.0 ns | 43.1 ns | 43.2 ns | 43.7 ns |  |  |
| rapidjson-length | 42.9 ns | 42.5 ns | 43.0 ns | 42.2 ns |  |  |
| rapidjson-strict | 41.4 ns | 42.5 ns | 43.1 ns | 43.4 ns |  |  |
| nlohmann | 62.7 ns | 63.2 ns | 65.5 ns | 63.5 ns |  |  |
| serde | 25.0 ns | 24.9 ns | 22.1 ns | 22.0 ns |  |  |
| serde-roundtrip | 26.8 ns | 26.8 ns | 24.5 ns | 26.7 ns |  |  |
| serde-exact | 36.6 ns | 82.8 ns | 1.55 µs | 30.2 µs |  |  |
| python | 1.29 µs | 1.30 µs | 1.33 µs | 1.30 µs |  |  |
| lean-core | 483 µs | 28.4 ms | timeout |  | 1.8 | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 395 ns | 2.65 µs | 300 ns (rejected) | 322 ns (rejected) | 371 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| ours:baseline | 402 ns | 2.65 µs | 319 ns (rejected) | 318 ns (rejected) | 369 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| simdjson | 28.3 ns | 1.22 µs (rejected) | 1.21 µs (rejected) | 1.22 µs (rejected) | 1.23 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 27.5 ns | 1.22 µs (rejected) | 1.21 µs (rejected) | 1.22 µs (rejected) | 1.23 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 28.3 ns | 1.15 µs (rejected) | 1.16 µs (rejected) | 1.16 µs (rejected) | 1.16 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 25.9 ns | 27.5 ns | 26.8 ns | 28.4 ns | 29.9 ns |  |  |
| rapidjson | 53.3 ns | 1.26 µs (rejected) | 1.25 µs (rejected) | 1.26 µs (rejected) | 1.26 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-length | 55.0 ns | 1.42 µs (rejected) | 1.42 µs (rejected) | 1.43 µs (rejected) | 1.43 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 76.3 ns | 1.28 µs (rejected) | 1.27 µs (rejected) | 1.27 µs (rejected) | 1.28 µs (rejected) |  | Number too big to be stored in double. |
| nlohmann | 144 ns | 4.77 µs (rejected) | 4.78 µs (rejected) | 4.82 µs (rejected) | 4.97 µs (rejected) |  | [json.exception.out_of_range.406] number overflow parsing '1e4000'; [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 17.4 ns | 26.6 ns (rejected) | 26.7 ns (rejected) | 29.6 ns (rejected) | 29.8 ns (rejected) |  | number out of range at line 1 column 6; number out of range at line 1 column 8 |
| serde-roundtrip | 23.6 ns | 28.5 ns (rejected) | 30.8 ns (rejected) | 31.2 ns (rejected) | 29.1 ns (rejected) |  | number out of range at line 1 column 6; number out of range at line 1 column 8 |
| serde-exact | 44.9 ns | 48.0 ns | 47.5 ns | 50.2 ns | 92.1 ns |  |  |
| python | 899 ns | 777 ns | 778 ns | 801 ns | 790 ns |  |  |
| python-exact | 1.55 µs | 1.56 µs | 1.57 µs | 1.58 µs | 2.99 µs (rejected) |  | InvalidOperation: [<class 'decimal.InvalidOperation'>] |
| lean-core | 400 ns | 2.64 µs | 222 µs | 332 ns (rejected) | 376 ns (rejected) |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 69.6 µs | 3.72 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:baseline | 69.4 µs | 3.72 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| simdjson | 17.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 17.4 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| yyjson | 17.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 10.6 ns | 10.5 ns | 10.6 ns | 10.6 ns | 10.6 ns |  |  |
| rapidjson | 26.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-length | 27.0 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | 27.0 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | 39.8 ns | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '1e4000'; input: [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 19.7 ns | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 6; input: number out of range at line 1 column 8 |
| serde-roundtrip | 26.2 ns | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 6; input: number out of range at line 1 column 8 |
| serde-exact | 19.6 ns | 19.7 ns | 19.3 ns | 19.6 ns | 19.4 ns |  |  |
| python | 1.27 µs | 1.04 µs | 1.02 µs | 1.03 µs | 1.05 µs |  |  |
| lean-core | 70.3 µs | 3.77 ms | 1.80 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 178 ns | 182 ns | 198 ns | 207 ns | 256 ns |  |  |
| ours:baseline | 178 ns | 182 ns | 197 ns | 207 ns | 251 ns |  |  |
| simdjson | 26.8 ns | 26.0 ns | 28.8 ns | 28.4 ns | 33.5 ns |  |  |
| simdjson-bigint | 28.8 ns | 26.3 ns | 27.2 ns | 27.7 ns | 35.9 ns |  |  |
| yyjson | 27.8 ns | 26.3 ns | 27.0 ns | 29.1 ns | 30.8 ns |  |  |
| yyjson-raw | 27.8 ns | 27.8 ns | 27.7 ns | 32.6 ns | 29.5 ns |  |  |
| rapidjson | 65.6 ns | 54.2 ns | 55.6 ns | 57.5 ns | 60.5 ns |  |  |
| rapidjson-length | 54.3 ns | 55.8 ns | 54.8 ns | 58.5 ns | 62.8 ns |  |  |
| rapidjson-strict | 72.4 ns | 73.7 ns | 71.6 ns | 71.7 ns | 75.7 ns |  |  |
| nlohmann | 186 ns | 108 ns | 119 ns | 128 ns | 211 ns |  |  |
| serde | 17.6 ns | 52.2 ns | 52.2 ns | 53.1 ns | 22.1 ns |  |  |
| serde-roundtrip | 35.1 ns | 20.1 ns | 20.9 ns | 21.5 ns | 23.0 ns |  |  |
| serde-exact | 56.1 ns | 45.9 ns | 50.2 ns | 50.5 ns | 95.2 ns |  |  |
| python | 1.11 µs | 783 ns | 784 ns | 791 ns | 786 ns |  |  |
| python-exact | 1.55 µs | 1.60 µs | 1.73 µs | 1.61 µs | 1.68 µs |  |  |
| lean-core | 187 ns | 190 ns | 201 ns | 210 ns | 260 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 331 ns | 331 ns | 332 ns | 333 ns | 548 ns |  |  |
| ours:baseline | 326 ns | 326 ns | 331 ns | 338 ns | 539 ns |  |  |
| simdjson | 17.8 ns | 10.4 ns | 10.0 ns | 10.5 ns | 10.0 ns |  |  |
| simdjson-bigint | 17.6 ns | 10.0 ns | 10.2 ns | 9.90 ns | 9.80 ns |  |  |
| yyjson | 17.6 ns | 10.8 ns | 10.9 ns | 10.9 ns | 11.1 ns |  |  |
| yyjson-raw | 10.6 ns | 10.6 ns | 10.5 ns | 10.6 ns | 10.6 ns |  |  |
| rapidjson | 27.3 ns | 20.3 ns | 20.4 ns | 20.5 ns | 20.5 ns |  |  |
| rapidjson-length | 27.2 ns | 20.4 ns | 20.8 ns | 22.0 ns | 20.7 ns |  |  |
| rapidjson-strict | 27.4 ns | 21.3 ns | 20.5 ns | 20.6 ns | 21.7 ns |  |  |
| nlohmann | 40.3 ns | 29.0 ns | 28.8 ns | 33.4 ns | 28.9 ns |  |  |
| serde | 19.6 ns | 16.4 ns | 16.1 ns | 16.4 ns | 16.0 ns |  |  |
| serde-roundtrip | 26.4 ns | 16.4 ns | 16.1 ns | 16.3 ns | 16.4 ns |  |  |
| serde-exact | 19.3 ns | 20.3 ns | 19.6 ns | 19.5 ns | 19.8 ns |  |  |
| python | 1.33 µs | 1.04 µs | 1.04 µs | 1.05 µs | 1.05 µs |  |  |
| lean-core | 328 ns | 329 ns | 331 ns | 331 ns | 541 ns |  |  |

### `flat_array`, `read`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 39.0 µs | 412 µs | 4.12 ms | 44.5 ms | 1.0 |  |
| ours:baseline | 39.2 µs | 418 µs | 4.12 ms | 45.1 ms | 1.0 |  |
| simdjson | 3.70 µs | 36.6 µs | 366 µs | 3.77 ms | 1.0 |  |
| simdjson-bigint | 3.75 µs | 36.7 µs | 367 µs | 3.76 ms | 1.0 |  |
| yyjson | 2.81 µs | 41.3 µs | 275 µs | 2.84 ms | 1.0 |  |
| yyjson-raw | 3.09 µs | 43.6 µs | 303 µs | 3.13 ms | 1.0 |  |
| rapidjson | 4.69 µs | 83.0 µs | 478 µs | 4.81 ms | 1.0 |  |
| rapidjson-length | 4.70 µs | 83.6 µs | 478 µs | 4.84 ms | 1.0 |  |
| rapidjson-strict | 6.92 µs | 110 µs | 684 µs | 7.36 ms | 1.0 |  |
| nlohmann | 24.1 µs | 300 µs | 3.23 ms | 31.4 ms | 1.0 |  |
| serde | 12.6 µs | 127 µs | 1.27 ms | 17.5 ms | 1.1 |  |
| serde-roundtrip | 13.1 µs | 131 µs | 1.33 ms | 18.2 ms | 1.1 |  |
| serde-exact | 28.5 µs | 450 µs | 4.48 ms | 38.9 ms | 0.9 |  |
| python | 23.1 µs | 212 µs | 2.13 ms | 23.2 ms | 1.0 |  |
| python-exact | 23.8 µs | 216 µs | 2.13 ms | 23.3 ms | 1.0 |  |
| lean-core | 37.7 µs | 402 µs | 4.02 ms | 42.8 ms | 1.0 |  |

### `flat_array`, `write`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 42.8 µs | 432 µs | 4.38 ms | 75.9 ms | 1.2 |  |
| ours:baseline | 43.3 µs | 417 µs | 4.31 ms | 75.8 ms | 1.2 |  |
| simdjson | 2.92 µs | 28.1 µs | 341 µs | 3.48 ms | 1.0 |  |
| simdjson-bigint | 2.85 µs | 27.3 µs | 339 µs | 3.50 ms | 1.0 |  |
| yyjson | 1.82 µs | 16.7 µs | 169 µs | 1.71 ms | 1.0 |  |
| yyjson-raw | 1.89 µs | 18.0 µs | 179 µs | 1.82 ms | 1.0 |  |
| rapidjson | 4.11 µs | 38.4 µs | 382 µs | 3.84 ms | 1.0 |  |
| rapidjson-length | 4.13 µs | 38.6 µs | 381 µs | 4.22 ms | 1.0 |  |
| rapidjson-strict | 4.05 µs | 38.7 µs | 380 µs | 3.83 ms | 1.0 |  |
| nlohmann | 4.77 µs | 45.1 µs | 452 µs | 4.64 ms | 1.0 |  |
| serde | 4.52 µs | 39.7 µs | 411 µs | 4.22 ms | 1.0 |  |
| serde-roundtrip | 4.60 µs | 42.2 µs | 439 µs | 4.43 ms | 1.0 |  |
| serde-exact | 3.87 µs | 35.3 µs | 343 µs | 3.62 ms | 1.0 |  |
| python | 16.8 µs | 149 µs | 1.53 ms | 15.2 ms | 1.0 |  |
| lean-core | 41.5 µs | 419 µs | 4.30 ms | 75.8 ms | 1.2 |  |

### `flat_array`, `write-indented`: one array of N numbers, side by side

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 170 µs | 1.76 ms | crash |  | 1.0 | stack overflow |
| ours:baseline | 171 µs | 1.77 ms | crash |  | 1.0 | stack overflow |
| simdjson | 4.56 µs | 47.5 µs | 787 µs | 7.11 ms | 1.0 |  |
| simdjson-bigint | 4.63 µs | 47.4 µs | 783 µs | 7.24 ms | 1.0 |  |
| yyjson | 2.34 µs | 23.1 µs | 232 µs | 2.37 ms | 1.0 |  |
| yyjson-raw | 2.34 µs | 23.1 µs | 234 µs | 2.37 ms | 1.0 |  |
| rapidjson | 6.27 µs | 54.7 µs | 540 µs | 5.52 ms | 1.0 |  |
| rapidjson-length | 6.08 µs | 60.0 µs | 549 µs | 5.50 ms | 1.0 |  |
| rapidjson-strict | 7.64 µs | 55.0 µs | 539 µs | 5.45 ms | 1.0 |  |
| nlohmann | 9.05 µs | 106 µs | 881 µs | 8.87 ms | 1.0 |  |
| serde | 8.28 µs | 77.9 µs | 728 µs | 7.49 ms | 1.0 |  |
| serde-roundtrip | 7.15 µs | 65.2 µs | 647 µs | 6.77 ms | 1.0 |  |
| serde-exact | 6.03 µs | 57.2 µs | 560 µs | 5.98 ms | 1.0 |  |
| python | 18.4 µs | 151 µs | 1.76 ms | 16.6 ms | 1.0 |  |
| lean-core | 174 µs | 1.79 ms | crash |  | 1.0 | stack overflow |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 34.7 µs | 434 µs | crash |  |  | stack overflow |
| ours:baseline | 34.8 µs | 445 µs | crash |  |  | stack overflow |
| simdjson | 3.46 µs | 13.8 µs (rejected) | 117 µs (rejected) | 1.31 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 3.48 µs | 13.9 µs (rejected) | 117 µs (rejected) | 1.28 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 2.41 µs | 37.1 µs | 295 µs | 4.55 ms | 1.2 |  |
| yyjson-raw | 2.42 µs | 37.3 µs | 304 µs | 4.60 ms | 1.2 |  |
| rapidjson | 13.8 µs | 175 µs | 1.85 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 15.1 µs | 202 µs | 2.13 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 14.0 µs | 176 µs | 1.86 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 53.5 µs | 531 µs | 5.50 ms | 76.6 ms | 1.1 |  |
| serde | 3.17 µs (rejected) | 2.92 µs (rejected) | 3.14 µs (rejected) | 3.23 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 3.03 µs (rejected) | 2.85 µs (rejected) | 3.18 µs (rejected) | 4.63 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 3.10 µs (rejected) | 2.88 µs (rejected) | 3.11 µs (rejected) | 3.27 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 40.8 µs | 575 µs | 2.02 ms (rejected) | 2.45 ms (rejected) | 0.1 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| python-exact | 40.6 µs | 586 µs | 2.18 ms (rejected) | 4.05 ms (rejected) | 0.3 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 35.5 µs | 459 µs | 512 µs (rejected) | 2.20 ms (rejected) | 0.6 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 43.9 µs | 487 µs | crash |  |  | stack overflow |
| ours:baseline | 41.6 µs | 493 µs | crash |  |  | stack overflow |
| simdjson | 2.59 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 2.59 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 1.77 µs | 17.5 µs | 175 µs | 2.26 ms | 1.1 |  |
| yyjson-raw | 1.77 µs | 17.5 µs | 175 µs | 2.30 ms | 1.1 |  |
| rapidjson | 11.3 µs | 121 µs | 1.51 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 11.3 µs | 123 µs | 1.52 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 11.3 µs | 120 µs | 1.52 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 13.6 µs | 160 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 54.5 µs | 648 µs | input rejected | input rejected |  | input: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| lean-core | 42.3 µs | 477 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 385 µs | 2.71 ms | crash |  | 0.8 | stack overflow |
| ours:baseline | 381 µs | 2.73 ms | crash |  | 0.9 | stack overflow |
| simdjson | 1.57 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 1.57 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 225 µs | 68.1 ms | memory |  | 2.5 | the limit of 4 GB, most likely |
| yyjson-raw | 226 µs | 66.8 ms | memory |  | 2.5 | the limit of 4 GB, most likely |
| rapidjson | 106 µs | 57.4 ms | memory |  | 2.7 | the limit of 4 GB, most likely |
| rapidjson-length | 108 µs | 60.2 ms | memory |  | 2.7 | the limit of 4 GB, most likely |
| rapidjson-strict | 107 µs | 54.6 ms | memory |  | 2.7 | the limit of 4 GB, most likely |
| nlohmann | 1.99 ms | 121 ms | memory |  | 1.8 | std::bad_alloc |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 2.55 ms | 250 ms | input rejected | input rejected | 2.0 | input: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string; input: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 377 µs | 2.66 ms | input rejected | input rejected | 0.8 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 68.1 µs | 760 µs | crash |  |  | stack overflow |
| ours:baseline | 82.4 µs | 751 µs | crash |  |  | stack overflow |
| simdjson | 5.93 µs | 35.0 µs (rejected) | 195 µs (rejected) | 2.07 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 6.03 µs | 22.5 µs (rejected) | 209 µs (rejected) | 2.01 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 4.86 µs | 92.7 µs | 518 µs | 10.8 ms | 1.3 |  |
| yyjson-raw | 4.91 µs | 151 µs | 570 µs | 10.3 ms | 1.3 |  |
| rapidjson | 22.3 µs | 223 µs | 2.37 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 24.1 µs | 235 µs | 2.56 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 24.9 µs | 258 µs | 2.41 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 85.5 µs | 770 µs | 8.84 ms | 91.9 ms | 1.0 |  |
| serde | 5.91 µs (rejected) | 5.67 µs (rejected) | 5.77 µs (rejected) | 5.88 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | 5.69 µs (rejected) | 5.59 µs (rejected) | 5.64 µs (rejected) | 5.59 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-exact | 6.10 µs (rejected) | 6.03 µs (rejected) | 5.85 µs (rejected) | 5.74 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| python | 61.3 µs | 913 µs | 3.03 ms (rejected) | 6.96 ms (rejected) | 0.4 | RecursionError: Stack overflow (used 8152 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| python-exact | 93.6 µs | 868 µs | 5.30 ms (rejected) | 3.85 ms (rejected) | -0.1 | RecursionError: Stack overflow (used 8152 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| lean-core | 73.5 µs | 750 µs | 1.12 ms (rejected) | 6.55 ms (rejected) | 0.8 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 62.6 µs | 735 µs | crash |  |  | stack overflow |
| ours:baseline | 61.5 µs | 703 µs | crash |  |  | stack overflow |
| simdjson | 6.86 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 6.70 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 3.26 µs | 33.8 µs | 331 µs | 5.41 ms | 1.2 |  |
| yyjson-raw | 3.32 µs | 33.1 µs | 651 µs | 5.86 ms | 1.0 |  |
| rapidjson | 15.2 µs | 156 µs | 2.63 ms | crash | 1.2 | SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 16.1 µs | 184 µs | 2.62 ms | crash | 1.2 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 18.1 µs | 162 µs | 2.32 ms | crash | 1.2 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 18.8 µs | 212 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| serde-roundtrip | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| python | 82.2 µs | 868 µs | input rejected | input rejected |  | input: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string |
| lean-core | 81.6 µs | 693 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 84.2 µs | 856 µs | 8.55 ms | 84.4 ms | 1.0 |  |
| ours:baseline | 86.6 µs | 851 µs | 8.62 ms | 85.7 ms | 1.0 |  |
| simdjson | 5.90 µs | 58.9 µs | 613 µs | 6.23 ms | 1.0 |  |
| simdjson-bigint | 5.92 µs | 60.5 µs | 614 µs | 6.25 ms | 1.0 |  |
| yyjson | 3.88 µs | 82.9 µs | 420 µs | 7.86 ms | 1.3 |  |
| yyjson-raw | 4.51 µs | 89.1 µs | 484 µs | 8.59 ms | 1.2 |  |
| rapidjson | 15.0 µs | 146 µs | 1.54 ms | 19.8 ms | 1.1 |  |
| rapidjson-length | 15.3 µs | 145 µs | 1.53 ms | 19.3 ms | 1.1 |  |
| rapidjson-strict | 16.4 µs | 161 µs | 1.61 ms | 21.8 ms | 1.1 |  |
| nlohmann | 40.4 µs | 422 µs | 4.25 ms | 41.4 ms | 1.0 |  |
| serde | 24.3 µs | 244 µs | 2.48 ms | 24.5 ms | 1.0 |  |
| serde-roundtrip | 25.3 µs | 362 µs | 2.52 ms | 25.1 ms | 1.0 |  |
| serde-exact | 40.3 µs | 404 µs | 4.06 ms | 40.9 ms | 1.0 |  |
| python | 35.4 µs | 345 µs | 3.44 ms | 34.5 ms | 1.0 |  |
| python-exact | 37.7 µs | 347 µs | 3.45 ms | 34.7 ms | 1.0 |  |
| lean-core | 5.52 µs (rejected) | 51.7 µs (rejected) | 516 µs (rejected) | 5.31 ms (rejected) | 1.0 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 787 µs | 8.28 ms | 95.6 ms | 1.2 |  |
| ours:baseline | 787 µs | 8.33 ms | 95.7 ms | 1.2 |  |
| simdjson | 18.4 µs | 180 µs | 2.29 ms | 1.2 |  |
| simdjson-bigint | 18.4 µs | 183 µs | 2.25 ms | 1.2 |  |
| yyjson | 40.3 µs | 472 µs | 4.92 ms | 1.1 |  |
| yyjson-raw | 41.0 µs | 482 µs | 5.17 ms | 1.1 |  |
| rapidjson | 70.5 µs | 742 µs | 7.22 ms | 1.1 |  |
| rapidjson-length | 185 µs | 1.98 ms | 18.9 ms | 1.1 |  |
| rapidjson-strict | 422 µs | 4.94 ms | 46.7 ms | 1.1 |  |
| nlohmann | 717 µs | 8.27 ms | 89.7 ms | 1.1 |  |
| serde | 167 µs | 2.14 ms | 26.4 ms | 1.2 |  |
| serde-roundtrip | 169 µs | 2.15 ms | 26.7 ms | 1.2 |  |
| serde-exact | 206 µs | 2.47 ms | 29.2 ms | 1.2 |  |
| python | 205 µs | 2.24 ms | 27.5 ms | 1.2 |  |
| python-exact | 207 µs | 2.25 ms | 27.6 ms | 1.2 |  |
| lean-core | 868 µs | 9.27 ms | 106 ms | 1.2 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 3.46 µs (rejected) | 30.4 µs (rejected) | 300 µs (rejected) | 3.09 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:baseline | 3.49 µs (rejected) | 30.3 µs (rejected) | 300 µs (rejected) | 3.15 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| simdjson | 1.26 µs (rejected) | 1.73 µs (rejected) | 6.46 µs (rejected) | 52.8 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| simdjson-bigint | 1.24 µs (rejected) | 1.73 µs (rejected) | 6.42 µs (rejected) | 52.7 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 1.38 µs (rejected) | 3.35 µs (rejected) | 23.6 µs (rejected) | 239 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 1.38 µs (rejected) | 3.34 µs (rejected) | 23.6 µs (rejected) | 241 µs (rejected) |  | unexpected end of data |
| rapidjson | 1.46 µs (rejected) | 1.98 µs (rejected) | 7.24 µs (rejected) | 62.3 µs (rejected) |  | Missing a closing quotation mark in string. |
| rapidjson-length | 2.35 µs (rejected) | 8.82 µs (rejected) | 71.8 µs (rejected) | 703 µs (rejected) |  | Missing a closing quotation mark in string. |
| rapidjson-strict | 3.59 µs (rejected) | 24.7 µs (rejected) | 239 µs (rejected) | 2.18 ms (rejected) | 1.0 | Missing a closing quotation mark in string. |
| nlohmann | 9.17 µs (rejected) | 48.2 µs (rejected) | 530 µs (rejected) | 6.07 ms (rejected) | 1.1 | [json.exception.parse_error.101] parse error at line 1, column 1002: syntax error while parsing value - invalid string: missing closing quote; last re; [json.exception.parse_error.101] parse error at line 1, column 10002: syntax error while parsing value - invalid string: missing closing quote; last r |
| serde | 108 ns (rejected) | 786 ns (rejected) | 7.59 µs (rejected) | 76.2 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| serde-roundtrip | 106 ns (rejected) | 786 ns (rejected) | 7.66 µs (rejected) | 78.4 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| serde-exact | 110 ns (rejected) | 790 ns (rejected) | 7.47 µs (rejected) | 77.2 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| python | 2.90 µs (rejected) | 8.09 µs (rejected) | 58.6 µs (rejected) | 595 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| python-exact | 3.96 µs (rejected) | 8.90 µs (rejected) | 60.1 µs (rejected) | 580 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 3.49 µs (rejected) | 30.3 µs (rejected) | 300 µs (rejected) | 3.09 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 26.8 µs (rejected) | 321 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:baseline | 26.7 µs (rejected) | 316 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| simdjson | 1.76 µs (rejected) | 6.97 µs (rejected) | 58.6 µs (rejected) | 574 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 1.76 µs (rejected) | 6.99 µs (rejected) | 58.4 µs (rejected) | 573 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 2.33 µs (rejected) | 11.0 µs (rejected) | 136 µs (rejected) | 1.42 ms (rejected) | 1.0 | unexpected end of data |
| yyjson-raw | 2.29 µs (rejected) | 11.1 µs (rejected) | 136 µs (rejected) | 1.42 ms (rejected) | 1.0 | unexpected end of data |
| rapidjson | 9.68 µs (rejected) | 85.3 µs (rejected) | 1.05 ms (rejected) | crash |  | Invalid value.; SIGSEGV (stack overflow, most likely) |
| rapidjson-length | 10.7 µs (rejected) | 102 µs (rejected) | 1.30 ms (rejected) | crash | 1.1 | Invalid value.; SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 9.71 µs (rejected) | 85.1 µs (rejected) | 1.05 ms (rejected) | crash |  | Invalid value.; SIGSEGV (stack overflow, most likely) |
| nlohmann | 57.0 µs (rejected) | 507 µs (rejected) | 5.15 ms (rejected) | 49.5 ms (rejected) | 1.0 | [json.exception.parse_error.101] parse error at line 1, column 1001: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 10001: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 2.87 µs (rejected) | 2.92 µs (rejected) | 2.90 µs (rejected) | 3.12 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-roundtrip | 2.87 µs (rejected) | 2.85 µs (rejected) | 2.87 µs (rejected) | 3.08 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.90 µs (rejected) | 3.07 µs (rejected) | 2.91 µs (rejected) | 3.13 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 24.7 µs (rejected) | 254 µs (rejected) | 2.20 ms (rejected) | 2.30 ms (rejected) | 0.0 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| python-exact | 26.5 µs (rejected) | 263 µs (rejected) | 2.23 ms (rejected) | 2.28 ms (rejected) | 0.0 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| lean-core | 28.1 µs (rejected) | 340 µs (rejected) | 422 µs (rejected) | 1.23 ms (rejected) | 0.5 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 40.3 µs (rejected) | 416 µs (rejected) | 4.42 ms (rejected) | 44.3 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:baseline | 40.1 µs (rejected) | 419 µs (rejected) | 4.18 ms (rejected) | 44.9 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| simdjson | 2.35 µs (rejected) | 12.8 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 1.0 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 2.34 µs (rejected) | 12.7 µs (rejected) | 142 µs (rejected) | 1.15 ms (rejected) | 0.9 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 3.99 µs (rejected) | 43.7 µs (rejected) | 277 µs (rejected) | 2.86 ms (rejected) | 1.0 | unexpected end of data |
| yyjson-raw | 4.29 µs (rejected) | 46.2 µs (rejected) | 304 µs (rejected) | 3.17 ms (rejected) | 1.0 | unexpected end of data |
| rapidjson | 5.90 µs (rejected) | 52.6 µs (rejected) | 422 µs (rejected) | 4.28 ms (rejected) | 1.0 | Invalid value. |
| rapidjson-length | 6.05 µs (rejected) | 52.5 µs (rejected) | 421 µs (rejected) | 4.25 ms (rejected) | 1.0 | Invalid value. |
| rapidjson-strict | 8.87 µs (rejected) | 79.2 µs (rejected) | 651 µs (rejected) | 6.35 ms (rejected) | 1.0 | Invalid value. |
| nlohmann | 30.5 µs (rejected) | 314 µs (rejected) | 3.26 ms (rejected) | 30.9 ms (rejected) | 1.0 | [json.exception.parse_error.101] parse error at line 1, column 2002: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 20002: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 12.6 µs (rejected) | 127 µs (rejected) | 1.28 ms (rejected) | 17.7 ms (rejected) | 1.1 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| serde-roundtrip | 13.1 µs (rejected) | 132 µs (rejected) | 1.41 ms (rejected) | 18.2 ms (rejected) | 1.1 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| serde-exact | 28.8 µs (rejected) | 335 µs (rejected) | 3.50 ms (rejected) | 39.1 ms (rejected) | 1.0 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| python | 25.2 µs (rejected) | 220 µs (rejected) | 2.20 ms (rejected) | 23.5 ms (rejected) | 1.0 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| python-exact | 25.9 µs (rejected) | 226 µs (rejected) | 3.09 ms (rejected) | 23.6 ms (rejected) | 0.9 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| lean-core | 38.0 µs (rejected) | 391 µs (rejected) | 4.00 ms (rejected) | 42.8 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
