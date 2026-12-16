# Benchmark results: rough-2026-12-16 (rough run, for orientation only)

Started 2026-12-16T15:19:34+01:00, finished 2026-12-16T15:40:59+01:00. Suite at commit `6bfe5e65a6bfd56a`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 6 GB and 10 s.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* g++ (Debian 14.2.0-19) 14.2.0; gcc (Debian 14.2.0-19) 14.2.0; rustc 1.100.1 (20ddd0171 2026-11-25).
* Results compared with Python's reading of the input: 1168 equal, 45 with rounded numbers, 0 wrong.
  * rapidjson, numbers rounded: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed)
  * serde, numbers rounded: decimals_17 (read), decimals_17 (write), decimals_17 (write-indented), exponents (read), exponents (write), exponents (write-indented), integers_20_to_40 (read), integers_20_to_40 (write), integers_20_to_40 (write-indented), decimals_1000 (read), decimals_1000 (write), decimals_1000 (write-indented), canada (read), canada (read-typed), canada (write), canada (write-indented), canada (write-typed)
  * yyjson, numbers rounded: integers_20_to_40 (write), integers_20_to_40 (write-indented)
  * rapidjson-strict, numbers rounded: integers_20_to_40 (write), integers_20_to_40 (write-indented)
  * nlohmann, numbers rounded: integers_20_to_40 (write), integers_20_to_40 (write-indented)
  * serde-exact, numbers rounded: canada (read-typed), canada (write-typed)
  * ours:before-utf8-fix, numbers rounded: canada (write-typed)
  * ours:baseline, numbers rounded: canada (write-typed)
  * lean-core, numbers rounded: canada (write-typed)
* Difference between rounds, relative to the median: 1.5% typically; more than 10 % for 75 of 1323 results.
* Processes measured: 5300; during 0 of them the processor was throttled, during 10 the sibling thread was busy.
* Other programs kept 0.0 processors busy (median; at most 7.9).
* Frequency while measuring: 808 to 4800 MHz, median 4794. Temperature: 40 to 81 °C.

## Libraries

| library | version | commit | built with |
| --- | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | lake build (release: -O3, no -march) |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| simdjson-bigint | 5.4.1 | `e1aec421bd` | g++ -O3 -DNDEBUG -march=native -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | g++ -O3 -DNDEBUG -march=native |
| yyjson-raw | 0.13.0 | `6447536015` | g++ -O3 -DNDEBUG -march=native |
| rapidjson | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| rapidjson-strict | master | `297637bc0a` | g++ -O3 -DNDEBUG -march=native -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ -O3 -DNDEBUG -march=native |
| serde | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| serde-exact | 1.0.157 |  | cargo build --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| python | 3.14.8 |  | prebuilt |
| python-exact | 3.14.8 |  | prebuilt |
| lean-core | leanprover/lean4:v4.37.0 |  | lake build (release: -O3, no -march) |

## Speed

In MB (10^6 bytes) of *input text* per second, for writing tasks too, so that all libraries are compared on the same work. More is better. `ours : core` above 1 means that our library (the last step) is faster than Lean's; `best : ours` is how many times faster the fastest reference is. An empty place: the library has no such function. `~`: the rounds differ by more than 10 %. Disturbed rounds are left out where there are others.

### `validate`: check that the text is JSON, building nothing

| MB/s | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 1412 | 477 | 318 | 13877 | 13769 |
| strings_escapes | 498 | 351 | 177 | 745 | 766 |
| strings_unicode_escapes | 430 | 425 | 262 | 2491 | 2498 |
| strings_non_ascii | 1365 | 486 | 345 | 11078 | 11257 |
| whitespace | 2568 | 2548 | 513 | 1592 | 1650 |
| small_containers | 291 | 276 | 126 | 352 | 352 |
| array_flat | 490 | 470 | 233 ~ | 724 | 730 |
| object_flat | 1063 | 451 | 291 | 2021 | 2049 |
| records | 706 | 452 | 222 | 1194 | 1171 |
| nested_100 | 339 | 326 | 226 | 778 | 789 |
| integers | 515 | 428 | 149 | 643 | 647 |
| decimals_17 | 912 | 358 | 135 | 1454 | 1474 |
| exponents | 659 | 332 | 64.7 | 865 | 864 |
| integers_20_to_40 | 942 | 377 | 154 | 1652 | 1677 |
| decimals_1000 | 3714 | 1154 | 233 | 4504 | 4489 |
| documents_100k | 635 | 432 | 164 ~ | 1072 | 1068 |
| size_1KB | 927 | 464 | 208 | 1624 | 1551 |
| size_100KB | 732 | 462 | 218 | 1285 | 1281 |
| size_10MB | 704 | 454 | 219 | 1186 | 1188 |
| twitter | 1350 | 624 | 330 | 3071 | 3033 |
| citm_catalog | 2873 | 1749 | 409 | 2294 | 2341 |
| canada | 1129 | 401 | 135 | 1892 | 1815 |

### `read`: read into a generic tree, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | python-exact | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 315 | 11787 | 11772 | 4061 | 4077 | 1017 | 404 | 311 | 3385 | 3397 | 1624 | 1612 ~ | 316 | 0.995 | 37.4 |
| strings_escapes | 131 | 131 | 919 | 919 | 317 | 318 | 440 | 316 | 174 | 263 | 263 | 187 | 189 | 131 | 1.00 | 7.00 |
| strings_unicode_escapes | 104 | 105 | 1279 | 1293 | 1007 | 1011 | 411 | 413 | 255 | 441 | 435 | 638 | 643 | 99.8 | 1.05 | 12.3 |
| strings_non_ascii | 259 | 261 | 6384 | 6335 | 2327 | 2384 | 953 | 440 | 320 ~ | 1374 | 1350 | 730 | 737 | 264 | 0.988 | 24.5 |
| whitespace | 336 | 336 | 4465 | 4448 | 1414 | 1411 | 2367 | 2256 | 428 ~ | 1264 | 975 | 1101 | 1112 | 347 | 0.968 | 13.3 |
| small_containers | 53.6 | 53.4 | 362 | 359 | 401 | 377 | 180 | 181 | 41.3 | 64.8 | 35.0 | 37.5 | 37.0 | 52.9 | 1.01 | 7.50 |
| array_flat | 113 | 113 | 723 | 725 | 929 | 933 | 424 | 416 | 156 | 379 | 387 | 463 | 464 | 117 | 0.967 | 8.23 |
| object_flat | 42.9 | 42.4 | 3355 | 3346 | 2575 | 2574 | 866 ~ | 393 | 43.0 | 64.9 | 66.4 ~ | 131 | 131 | 33.0 | 1.28 | 79.1 |
| records | 96.5 | 95.9 | 1642 | 1639 | 1269 | 1261 | 455 | 326 | 96.6 | 135 | 120 | 142 | 119 | 91.5 | 1.05 | 17.1 |
| nested_100 | 65.1 | 65.6 | 815 | 820 | 971 | 959 | 169 | 165 | 48.7 | 30.1 | 41.8 | 26.2 | 26.3 | 62.0 | 1.06 | 14.8 |
| integers | 96.5 | 98.1 | 630 | 623 | 777 | 1052 | 467 | 372 | 108 | 349 | 99.5 | 122 | 126 ~ | 96.3 ~ | 1.02 | 10.7 |
| decimals_17 | 42.7 | 43.1 | 1587 | 1584 | 1412 | 1659 | 901 | 356 | 120 | 730 | 189 | 127 | 89.9 | 43.1 | 1.00 | 38.5 |
| exponents | 36.1 | 36.0 | 624 | 627 | 657 | 1032 | 617 | 312 | 59.1 | 461 | 179 | 55.0 | 49.4 | 36.1 | 0.997 | 28.6 |
| integers_20_to_40 | 17.5 | 17.6 | rejected | 876 | 1045 | 1439 | 918 | 363 | 144 | 1035 | 205 | 293 | 300 ~ | 17.6 | 1.00 | 81.7 |
| decimals_1000 | 5.36 | 5.24 | 1517 | 1513 | 3757 | 5082 | 3082 ~ | 1180 | 235 | 3177 | 566 | 924 | 304 | 5.46 | 0.959 | 970 |
| documents_100k | 89.0 | 88.0 | 1507 | 1494 | 1162 | 1158 | 395 | 303 | 103 | 277 | 238 | 77.7 | 48.0 | 85.7 | 1.03 | 17.1 |
| size_1KB | 97.4 | 96.1 | 2103 | 2159 | 2294 | 2331 | 668 | 388 | 110 | 288 | 248 | 169 | 135 | 91.1 | 1.05 | 24.3 |
| size_100KB | 102 | 97.9 | 1910 | 1910 | 2050 | 1969 | 484 | 333 | 101 | 206 | 180 | 187 | 143 | 96.3 | 1.02 | 20.9 |
| size_10MB | 90.4 | 89.6 | 1604 | 1602 | 1260 | 1256 | 417 | 308 | 83.0 | 136 | 121 | 119 | 99.6 | 86.7 | 1.03 | 17.9 |
| twitter | 167 | 165 | 5178 | 5207 | 1769 | 1769 | 868 | 482 | 193 | 335 | 318 | 213 | 212 | 156 | 1.06 | 31.5 |
| citm_catalog | 269 | 264 | 5423 | 5431 | 1821 | 1786 | 1804 | 1256 | 266 | 680 | 599 | 287 | 296 | 275 | 0.961 | 20.5 |
| canada | 44.3 | 44.4 ~ | 1577 | 1578 | 1468 | 1707 | 791 | 342 | 105 | 331 | 175 | 118 | 85.0 | 44.0 | 1.01 | 38.4 |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 82.9 | 81.2 | 759 | 759 | 453 | 299 | 243 | 78.3 | 386 | 382 | 84.2 | 77.8 | 1.04 | 9.35 |
| documents_100k | 74.7 | 73.7 | 1109 | 1109 | 734 | 297 | 240 ~ | 89.5 | 463 | 475 | 57.7 | 71.8 | 1.03 | 15.0 |
| size_1KB | 80.4 | 78.9 | 1287 | 1291 | 1151 | 422 | 296 | 95.2 | 545 | 543 | 103 | 77.3 | 1.02 | 16.4 |
| size_100KB | 85.3 | 84.3 | 816 | 818 | 494 | 341 | 257 | 87.6 | 352 | 349 | 109 | 81.1 | 1.04 | 9.71 |
| size_10MB | 77.8 | 77.0 | 745 | 748 | 445 | 300 | 238 | 70.6 | 325 | 322 | 68.8 | 73.0 | 1.05 | 9.72 |
| canada | 15.2 | 15.2 | 1391 | 1390 | 1376 | 918 | 370 | 103 | 937 | 915 |  | 15.2 | 0.996 | 91.8 |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | python-exact | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 42.6 | 42.8 | 4748 | 4827 | 2157 | 2183 | 814 | 388 | 42.9 | 64.1 | 64.3 | 129 | 131 | 32.7 | 1.31 | 113 |
| records | 95.0 | 95.9 | 4095 | 4106 | 1240 | 1231 | 453 | 324 | 96.5 | 200 | 173 | 142 | 118 | 91.8 | 1.04 | 42.8 |
| documents_100k | 85.0 | 85.2 | 2393 | 2352 | 1003 | 1011 | 352 | 278 | 95.4 | 223 | 202 | 63.2 ~ | 41.0 | 82.8 | 1.03 | 28.1 |
| size_1KB | 95.9 | 95.1 | 5367 ~ | 5298 ~ | 2155 ~ | 2203 ~ | 650 | 380 | 111 | 276 | 237 | 158 | 129 | 93.3 | 1.02 | 56.4 |
| size_100KB | 102 | 100 | 7250 | 7258 | 2024 | 1965 | 484 | 332 | 101 | 206 | 181 | 187 | 141 | 96.6 | 1.04 | 72.5 |
| size_10MB | 90.5 | 89.7 | 5968 | 5940 | 1262 | 1253 | 418 | 310 | 83.6 | 172 | 148 | 119 | 101 | 86.8 | 1.03 | 66.5 |
| twitter | 166 | 162 | 8319 | 8338 | 1772 | 1767 | 872 | 486 | 190 | 336 | 318 | 213 | 214 ~ | 157 | 1.04 | 51.5 |
| citm_catalog | 269 | 268 | 8820 | 9047 | 1829 | 1793 | 1794 | 1280 | 272 | 694 | 581 | 295 | 296 | 276 | 0.970 | 33.8 |

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 970 | 969 | 1976 | 2077 | 29750 | 29838 | 12255 | 12904 | 295 | 4431 | 4455 | 403 | 956 | 1.01 | 30.8 |
| strings_escapes | 190 | 194 | 443 | 475 ~ | 544 | 544 | 486 | 473 | 215 | 502 | 550 | 212 | 188 | 1.04 | 2.83 |
| strings_unicode_escapes | 762 | 2093 | 5216 | 5119 | 1299 | 1308 | 15343 ~ | 18612 ~ | 732 | 9547 | 9290 | 1421 | 2106 | 0.994 | 8.89 |
| strings_non_ascii | 400 | 851 | 1683 ~ | 1696 ~ | 25625 | 25939 | 8309 | 8729 ~ | 490 | 4104 | 4054 | 798 | 878 | 0.968 | 30.5 |
| whitespace | 896 | 889 | 4314 | 4339 | 8901 | 8340 | 5169 | 5122 | 4204 | 5685 | 5860 | 2861 | 875 | 1.02 | 10.0 |
| small_containers | 51.0 | 52.9 | 309 | 308 | 581 | 562 | 275 | 277 | 247 | 246 | 253 | 76.9 | 53.6 | 0.988 | 11.0 |
| array_flat | 70.8 ~ | 71.2 ~ | 514 | 511 | 1739 | 1719 | 586 | 586 | 498 | 768 | 768 | 372 | 69.9 ~ | 1.02 | 24.4 |
| object_flat | 152 | 141 ~ | 1199 | 1203 ~ | 4721 | 4754 | 1250 | 1212 | 251 | 1071 | 972 | 352 | 146 ~ | 0.969 | 33.6 |
| records | 134 | 132 | 772 ~ | 768 | 1576 | 2095 | 535 ~ | 528 | 284 | 872 | 887 | 171 | 131 | 1.01 | 15.9 |
| nested_100 | 73.2 | 73.5 | 696 | 683 | 1518 | 1498 | 330 | 316 | 217 | 179 | 171 | 59.0 | 74.0 | 0.994 | 20.6 |
| integers | 55.5 | 56.6 | 736 | 738 | 2691 | 2349 | 677 | 660 | 451 | 649 | 1379 | 225 | 56.1 | 1.01 | 47.5 |
| decimals_17 | 72.1 | 73.1 | 731 | 732 | 1142 | 11632 ~ | 360 | 358 | 344 | 1499 | 5849 | 81.9 | 73.5 | 0.995 | 159 |
| exponents | timeout | timeout | 476 | 479 | 527 | 5441 | 197 | 228 | 196 | 580 | 3188 | 34.1 | timeout |  |  |
| integers_20_to_40 | 7.56 | 7.60 | rejected | 1488 | 1668 | 6777 | 472 | 471 | 496 | 2571 | 5528 | 568 | 7.65 | 0.994 | 892 |
| decimals_1000 | 2.03 | 2.03 | 64364 | 63807 | 81436 | 30917 | 24284 | 24298 | 23376 | 66475 | 30174 | 4446 | 2.08 | 0.976 | 40078 |
| documents_100k | 111 | 110 | 651 | 653 | 1314 | 1613 | 511 | 513 | 285 | 787 ~ | 784 | 57.6 | 109 | 1.01 | 14.7 |
| size_1KB | 127 | 127 | 1373 | 1360 | 2654 | 3057 | 499 ~ | 588 ~ | 396 | 1051 | 1087 | 137 | 127 | 1.00 | 24.1 |
| size_100KB | 134 | 133 | 1217 | 1216 | 2064 | 2638 | 559 ~ | 478 ~ | 341 | 969 | 987 | 179 | 133 | 1.01 | 19.8 |
| size_10MB | 130 | 127 | 732 | 730 | 1554 | 2059 | 503 | 527 | 315 | 793 | 802 | 168 | 128 | 0.996 | 16.2 |
| twitter | 442 | 452 | 1903 | 1895 | 7774 | 7910 | 1218 | 1156 | 626 | 2773 | 2234 | 507 | 454 | 0.996 | 17.5 |
| citm_catalog | 610 | 621 | 3957 | 3967 | 12253 | 13554 | 2503 ~ | 2626 ~ | 1466 | 5060 | 4650 | 815 | 630 | 0.987 | 21.8 |
| canada | 75.1 | 75.6 | 826 | 822 | 1329 | 7335 | 427 | 425 | 340 | 1080 | 2575 | 79.7 | 75.8 | 0.998 | 97.0 |

### `write-indented`: write a tree with indentation

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 486 | 488 | 2001 | 2015 ~ | 29592 | 29305 | 11427 ~ | 14365 ~ | 295 | 4433 | 4401 | 411 | 487 | 1.00 | 60.6 |
| strings_escapes | 145 | 143 | 447 | 450 | 549 | 550 | 485 | 484 | 214 | 501 | 548 | 208 | 138 | 1.04 | 3.84 |
| strings_unicode_escapes | 400 | 664 | 5052 | 5039 | 1278 | 1293 | 16467 ~ | 15440 ~ | 721 | 9271 | 9123 | 1371 | 649 | 1.02 | 24.8 |
| strings_non_ascii | 249 | 392 | 2030 ~ | 2071 | 25114 | 25107 | 9062 ~ | 7343 ~ | 487 | 4057 | 3991 | 805 | 378 | 1.04 | 64.1 |
| whitespace | 228 | 230 | 3188 | 3185 | 8021 | 7427 | 3569 | 3585 | 2444 | 4479 | 4733 | 2945 | 223 | 1.03 | 34.9 |
| small_containers | 7.14 | 7.31 | 181 ~ | 185 | 473 | 459 | 215 | 212 | 133 | 181 | 180 | 70.1 | 7.19 | 1.02 | 64.7 |
| array_flat | 27.7 | 27.9 | 388 | 389 | 1434 | 1440 | 413 | 414 | 348 | 598 | 609 | 358 | 27.1 | 1.03 | 51.6 |
| object_flat | 26.7 | 26.6 | 893 | 884 ~ | 3856 | 3857 | 962 ~ | 966 | 242 | 948 | 858 | 357 | 25.8 | 1.03 | 145 |
| records | 17.6 | 17.5 | 523 | 525 | 1364 | 1755 | 466 | 502 ~ | 249 | 637 | 635 | 167 | 17.4 | 1.01 | 100 |
| nested_100 | 2.89 | 2.87 | 20.8 | 20.8 | 52.9 | 52.1 | 54.4 | 54.7 | 28.3 | 17.1 | 17.5 | 20.1 | 2.73 | 1.05 | 19.1 |
| integers | 23.1 | 23.2 | 500 | 509 | 2052 | 1929 | 527 | 529 | 333 | 527 | 899 | 234 | 23.5 | 0.989 | 88.4 |
| decimals_17 | 46.3 | 46.3 | 623 | 641 ~ | 1088 | 9048 | 351 | 350 | 289 | 1282 | 3605 | 80.2 | 46.2 | 1.00 | 195 |
| exponents | timeout | timeout | 402 | 402 | 503 | 4429 | 191 | 221 | 175 | 504 | 1843 | 33.5 | timeout |  |  |
| integers_20_to_40 | 7.29 | 7.32 | rejected | 1120 ~ | 1599 | 6060 | 465 | 466 | 448 | 2128 | 3989 | 478 | 7.42 | 0.988 | 827 |
| decimals_1000 | 2.03 | 2.03 | 54913 | 55361 | 73514 | 30903 | 22857 | 22674 | 20789 | 59201 | 29100 | 4464 | 2.08 | 0.975 | 36228 |
| documents_100k | 18.0 | 17.9 | 540 | 545 | 1179 | 1412 | 456 | 452 | 253 | 636 | 627 | 51.3 | 17.6 | 1.02 | 78.8 |
| size_1KB | 17.1 | 16.9 | 834 | 813 ~ | 2063 | 2281 | 519 | 433 ~ | 317 | 778 | 722 | 132 | 16.6 | 1.02 | 135 |
| size_100KB | 18.0 | 17.9 | 551 | 549 | 1525 | 1985 | 495 | 479 | 256 | 670 | 668 | 157 | 17.7 | 1.01 | 111 |
| size_10MB | 17.4 | 17.5 | 593 | 603 | 1094 | 1357 | 475 | 468 | 249 | 602 | 609 | 156 | 17.2 | 1.02 | 77.7 |
| twitter | 52.3 | 53.0 | 1026 | 1028 | 5250 | 5280 | 1276 ~ | 1263 ~ | 494 | 1721 | 1509 | 355 | 52.0 | 1.02 | 99.6 |
| citm_catalog | 72.5 | 72.1 | 1400 | 1398 | 7158 | 7111 | 2410 | 2483 | 859 | 1737 | 1771 ~ | 462 ~ | 70.7 | 1.02 | 99.2 |
| canada | 30.8 | 30.9 ~ | 444 | 457 ~ | 1056 | 2860 | 391 | 389 | 226 | 497 | 636 | 71.4 | 30.3 | 1.02 | 92.5 |

### `write-typed`: write a value of a given type

| MB/s | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 67.9 | 67.4 | 1062 | 1063 ~ | 576 | 672 | 659 | 110 | 1178 | 1090 | 130 | 68.3 | 0.987 | 17.5 |
| documents_100k | 61.5 | 61.3 | 1428 | 1429 | 826 | 615 | 605 | 144 ~ | 1102 | 1016 | 53.5 | 61.9 | 0.991 | 23.3 |
| size_1KB | 65.0 | 65.5 | 2713 | 2721 | 1450 | 722 ~ | 542 ~ | 155 | 1525 | 1285 | 118 | 65.5 | 1.000 | 41.5 |
| size_100KB | 68.9 | 69.3 | 1637 | 1628 | 705 | 686 ~ | 580 ~ | 129 | 1263 | 1158 | 147 | 69.8 | 0.992 | 23.6 |
| size_10MB | 64.2 | 64.7 | 900 ~ | 903 | 603 | 656 | 626 | 98.6 | 1138 | 1074 | 120 | 64.5 | 1.00 | 17.6 |
| canada | 42.7 | 42.8 | 1300 | 1296 | 1042 | 457 | 455 | 236 | 1424 | 1429 |  | 43.1 | 0.994 | 33.4 |

### `update`: read, replace one string at a known place, write

| MB/s | ours:before-utf8-fix | ours:baseline | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | lean-core | ours : core | best : ours |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| object_flat | 34.3 | 34.3 | 550 | 544 | 484 | 294 | 38.5 | 64.2 | 64.1 | 99.5 | 27.8 | 1.23 | 16.1 |
| records | 56.5 | 55.4 ~ | 320 ~ | 339 | 231 | 191 | 70.7 ~ | 160 ~ | 142 | 75.6 | 54.8 | 1.01 | 6.12 |
| documents_100k | 47.3 | 47.0 | 436 | 469 | 204 | 170 | 71.1 | 178 | 165 | 28.3 | 46.3 | 1.01 | 10.00 |
| size_1KB | 54.0 | 53.7 | 791 | 823 | 271 | 218 | 84.8 | 175 | 156 | 73.3 | 53.0 | 1.01 | 15.3 |
| size_100KB | 57.0 | 56.5 | 336 | 350 | 241 | 196 | 78.3 | 169 | 151 | 90.0 | 55.6 | 1.02 | 6.19 |
| size_10MB | 54.6 | 53.8 | 319 | 336 | 221 | 184 | 65.8 | 140 | 130 | 69.8 | 53.1 | 1.01 | 6.25 |
| twitter | 119 | 120 | 734 | 731 | 487 | 336 | 141 | 317 | 298 | 147 | 114 | 1.05 | 6.11 |
| citm_catalog | 180 | 182 | 1044 | 1001 | 1025 | 829 | 225 | 628 | 524 | 213 | 188 ~ | 0.968 | 5.73 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:before-utf8-fix | ours:baseline | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-strict | nlohmann | serde | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 4.19 | 1.28 | 1.23 | 0.972 | 1.00 | 1.06 | 1.05 | 1.11 | 1.01 | 0.978 | 1.94 | 1.94 | 4.19 |
| strings_escapes | 3.15 | 3.15 | 0.977 | 1.76 | 1.05 | 1.09 | 0.973 | 0.938 | 1.04 | 0.850 | 0.848 | 1.94 | 1.94 | 3.15 |
| strings_unicode_escapes | 3.14 | 3.14 | 0.569 | 0.581 | 1.09 | 1.09 | 0.481 | 0.481 | 0.594 | 0.452 | 0.485 | 1.66 | 1.73 | 3.14 |
| strings_non_ascii | 4.19 | 4.19 | 1.18 | 1.21 | 1.06 | 1.09 | 1.14 | 1.14 | 1.23 | 1.10 | 1.10 | 3.41 | 3.45 | 4.19 |
| whitespace | 5.24 | 5.24 | 1.52 | 1.51 | 1.42 | 1.42 | 0.809 | 0.809 | 0.762 | 0.770 | 0.899 | 1.20 | 1.21 | 4.19 |
| small_containers | 22.0 | 22.0 | 10.4 | 10.4 | 7.42 | 7.39 | 8.98 | 8.96 | 26.1 | 48.0 | 52.5 | 22.6 | 22.6 | 22.0 |
| array_flat | 6.29 | 6.29 | 4.43 | 3.54 | 4.93 | 4.96 | 6.06 | 6.10 | 8.34 | 6.81 | 6.33 | 2.52 | 2.48 | 6.29 |
| object_flat | 10.5 | 10.5 | 3.70 | 3.70 | 3.57 | 3.60 | 3.29 | 3.29 | 8.07 | 7.62 | 7.62 | 8.66 | 8.69 | 10.5 |
| records | 11.5 | 11.5 | 6.04 | 6.05 | 3.27 | 3.62 | 2.61 | 2.61 | 8.92 | 10.3 | 11.0 | 6.89 | 7.84 | 11.5 |
| nested_100 | 25.2 | 25.2 | 10.4 | 10.4 | 7.06 | 7.06 | 6.16 | 6.13 | 28.0 | 102 | 102 | 37.0 | 37.0 | 25.2 |
| integers | 10.5 | 10.5 | 5.51 | 5.51 | 4.93 | 4.96 | 6.00 | 5.99 | 6.49 | 6.29 | 12.3 | 8.42 | 8.45 | 10.5 |
| decimals_17 | 7.94 | 7.94 | 1.79 | 2.27 | 2.57 | 1.82 | 1.71 | 1.71 | 1.69 | 1.64 | 4.16 | 3.09 | 8.09 | 7.94 |
| exponents | 12.3 | 12.3 | 3.20 | 3.35 | 3.58 | 3.06 | 3.19 | 3.24 | 3.38 | 4.11 | 6.93 | 5.01 | 14.6 | 12.3 |
| integers_20_to_40 | 6.31 | 6.31 |  | 3.20 | 1.54 | 1.58 | 1.13 | 1.14 | 1.09 | 1.10 | 2.95 | 2.81 | 2.88 | 6.31 |
| decimals_1000 | 2.57 | 2.57 | 0.160 | 0.180 | 1.01 | 1.01 | 0.0901 | 0.0757 | 0.102 | 0.0983 | 1.10 | 0.958 | 1.53 | 2.57 |
| size_10MB | 10.5 | 10.5 | 3.90 | 3.91 | 3.46 | 3.37 | 2.57 | 2.57 | 8.98 | 10.4 | 11.1 | 6.91 | 7.86 | 10.5 |
| twitter | 3.35 | 3.35 | 1.90 | 1.95 | 1.73 | 1.72 | 1.09 | 1.10 | 3.38 | 4.01 | 4.12 | 5.25 | 5.16 | 3.35 |
| citm_catalog | 3.65 | 3.65 | 2.13 | 2.19 | 1.57 | 1.61 | 0.624 | 0.619 | 2.32 | 4.93 | 5.19 | 3.93 | 4.04 | 3.65 |
| canada | 9.93 | 9.93 | 3.01 | 3.00 | 2.50 | 2.42 | 1.34 | 1.34 | 2.55 | 4.50 | 6.77 | 5.11 | 9.93 | 9.93 |

## Adversarial inputs

Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic.

### `integer_digits`, `read`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 185 µs | 5.35 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| ours:baseline | 186 µs | 5.31 ms | 355 ms | timeout | 1.8 | stopped after 10 s |
| simdjson | 2.10 µs (rejected) | 10.2 µs (rejected) | 91.6 µs (rejected) | 920 µs (rejected) |  | BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 1.08 µs | 10.5 µs | 106 µs | 1.10 ms | 1.0 |  |
| yyjson | 1.44 µs (rejected) | 3.83 µs (rejected) | 28.3 µs (rejected) | 290 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 244 ns | 2.19 µs | 22.4 µs | 238 µs |  |  |
| rapidjson | 2.26 µs (rejected) | 9.79 µs (rejected) | 85.0 µs (rejected) | 839 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 3.00 µs (rejected) | 16.4 µs (rejected) | 148 µs (rejected) | 1.50 ms (rejected) | 1.0 | Number too big to be stored in double. |
| nlohmann | 10.5 µs (rejected) | 56.1 µs (rejected) | 646 µs (rejected) | 7.15 ms (rejected) | 1.0 | [json.exception.out_of_range.406] number overflow parsing '7603459163426240944748084899161103082751236268824423901602793286533274287892874355149439990; [json.exception.out_of_range.406] number overflow parsing '5967660851991830358935857634719998238467371259940202478977360608348346955637607107312626290 |
| serde | 286 ns (rejected) | 2.63 µs (rejected) | 25.2 µs (rejected) | 259 µs (rejected) |  | number out of range at line 1 column 1000; number out of range at line 1 column 10000 |
| serde-exact | 1.44 µs | 12.8 µs | 139 µs | 1.61 ms | 1.1 |  |
| python | 4.97 µs | 12.1 µs (rejected) | 105 µs (rejected) | 1.40 ms (rejected) | 1.1 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| python-exact | 5.79 µs | 13.2 µs (rejected) | 107 µs (rejected) | 1.36 ms (rejected) | 1.1 | ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the li; ValueError: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the l |
| lean-core | 184 µs | 5.27 ms | 355 ms | timeout | 1.8 | stopped after 10 s |

### `integer_digits`, `write`: an integer of N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 348 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |
| ours:baseline | 372 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |
| simdjson | input rejected | input rejected | input rejected | input rejected |  | input: BIGINT_ERROR: Big integer value that cannot be represented using 64 bits |
| simdjson-bigint | 35.2 ns | 143 ns | 19.0 µs | 425 µs |  |  |
| yyjson | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 17.3 ns | 68.9 ns | 1.63 µs | 29.7 µs |  |  |
| rapidjson | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '760345916342624094474808489916110308275123626882442390160279328653327428789287435514; input: [json.exception.out_of_range.406] number overflow parsing '596766085199183035893585763471999823846737125994020247897736060834834695563760710731 |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 1000; input: number out of range at line 1 column 10000 |
| serde-exact | 36.5 ns | 82.6 ns | 1.55 µs | 29.4 µs |  |  |
| python | 8.10 µs | input rejected | input rejected | input rejected |  | input: Exceeds the limit (4300 digits) for integer string conversion: value has 10000 digits; use sys.set_int_max_str_digits() to increase the limit; input: Exceeds the limit (4300 digits) for integer string conversion: value has 100000 digits; use sys.set_int_max_str_digits() to increase the limit |
| lean-core | 343 µs | 19.6 ms | 1.82 s | timeout | 2.0 | stopped after 10 s |

### `fraction_digits`, `read`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 188 µs | 5.41 ms | 357 ms | timeout | 1.8 | stopped after 10 s |
| ours:baseline | 194 µs | 5.48 ms | 358 ms | timeout | 1.8 | stopped after 10 s |
| simdjson | 706 ns | 6.19 µs | 63.4 µs | 633 µs |  |  |
| simdjson-bigint | 704 ns | 6.21 µs | 66.2 µs | 638 µs |  |  |
| yyjson | 283 ns | 2.71 µs | 29.0 µs | 290 µs |  |  |
| yyjson-raw | 242 ns | 1.55 µs | 17.7 µs | 179 µs |  |  |
| rapidjson | 313 ns | 2.62 µs | 26.9 µs | 261 µs |  |  |
| rapidjson-strict | 1.07 µs | 8.49 µs | 79.7 µs | 785 µs |  |  |
| nlohmann | 4.12 µs | 38.2 µs | 491 µs | 5.17 ms | 1.0 |  |
| serde | 314 ns | 2.85 µs | 29.4 µs | 280 µs |  |  |
| serde-exact | 1.37 µs | 12.7 µs | 144 µs | 1.61 ms | 1.0 |  |
| python | 1.96 µs | 8.39 µs | 74.7 µs | 1.10 ms |  |  |
| python-exact | 4.71 µs | 33.1 µs | 341 µs | 3.73 ms | 1.0 |  |
| lean-core | 186 µs | 5.32 ms | 358 ms | timeout | 1.8 | stopped after 10 s |

### `fraction_digits`, `write`: 0. and N digits

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 492 µs | 28.3 ms | timeout |  | 1.8 | stopped after 10 s |
| ours:baseline | 493 µs | 28.2 ms | timeout |  | 1.8 | stopped after 10 s |
| simdjson | 23.3 ns | 24.0 ns | 22.8 ns | 22.7 ns |  |  |
| simdjson-bigint | 23.2 ns | 23.9 ns | 23.1 ns | 22.6 ns |  |  |
| yyjson | 20.8 ns | 20.8 ns | 20.8 ns | 20.5 ns |  |  |
| yyjson-raw | 17.4 ns | 68.8 ns | 1.63 µs | 29.8 µs |  |  |
| rapidjson | 43.0 ns | 42.9 ns | 45.9 ns | 43.7 ns |  |  |
| rapidjson-strict | 42.3 ns | 45.1 ns | 44.3 ns | 44.4 ns |  |  |
| nlohmann | 62.3 ns | 63.6 ns | 65.6 ns | 69.9 ns |  |  |
| serde | 24.4 ns | 25.6 ns | 22.2 ns | 21.8 ns |  |  |
| serde-exact | 36.2 ns | 82.9 ns | 1.55 µs | 29.6 µs |  |  |
| python | 1.29 µs | 1.28 µs | 1.30 µs | 1.31 µs |  |  |
| lean-core | 478 µs | 28.2 ms | timeout |  | 1.8 | stopped after 10 s |

### `exponent`, `read`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 396 ns | 2.62 µs | 306 ns (rejected) | 321 ns (rejected) | 374 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| ours:baseline | 395 ns | 2.63 µs | 298 ns (rejected) | 310 ns (rejected) | 363 ns (rejected) |  | offset 8: exp too large; offset 10: exp too large |
| simdjson | 26.3 ns | 1.20 µs (rejected) | 1.21 µs (rejected) | 1.20 µs (rejected) | 1.21 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 27.7 ns | 1.22 µs (rejected) | 1.21 µs (rejected) | 1.21 µs (rejected) | 1.23 µs (rejected) |  | NUMBER_ERROR: Problem while parsing a number |
| yyjson | 28.1 ns | 1.17 µs (rejected) | 1.16 µs (rejected) | 1.16 µs (rejected) | 1.17 µs (rejected) |  | number is infinity when parsed as double |
| yyjson-raw | 27.3 ns | 26.2 ns | 26.4 ns | 26.5 ns | 28.2 ns |  |  |
| rapidjson | 60.6 ns | 1.44 µs (rejected) | 1.44 µs (rejected) | 1.43 µs (rejected) | 1.45 µs (rejected) |  | Number too big to be stored in double. |
| rapidjson-strict | 75.9 ns | 1.46 µs (rejected) | 1.46 µs (rejected) | 1.45 µs (rejected) | 1.45 µs (rejected) |  | Number too big to be stored in double. |
| nlohmann | 138 ns | 4.79 µs (rejected) | 4.79 µs (rejected) | 4.87 µs (rejected) | 4.97 µs (rejected) |  | [json.exception.out_of_range.406] number overflow parsing '1e4000'; [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 17.4 ns | 26.3 ns (rejected) | 26.7 ns (rejected) | 28.1 ns (rejected) | 28.4 ns (rejected) |  | number out of range at line 1 column 6; number out of range at line 1 column 8 |
| serde-exact | 45.1 ns | 45.8 ns | 48.1 ns | 49.1 ns | 121 ns |  |  |
| python | 911 ns | 781 ns | 774 ns | 772 ns | 790 ns |  |  |
| python-exact | 1.55 µs | 1.54 µs | 1.53 µs | 1.58 µs | crash |  | Traceback (most recent call last): |
| lean-core | 390 ns | 2.63 µs | 221 µs | 329 ns (rejected) | 375 ns (rejected) |  | offset 10: exponent too large; offset 21: exponent too large |

### `exponent`, `write`: 1eN

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 71.2 µs | 3.74 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| ours:baseline | 69.5 µs | 3.75 ms | input rejected | input rejected | input rejected |  | input: offset 8: exp too large; input: offset 10: exp too large |
| simdjson | 17.4 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| simdjson-bigint | 17.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: NUMBER_ERROR: Problem while parsing a number |
| yyjson | 17.2 ns | input rejected | input rejected | input rejected | input rejected |  | input: number is infinity when parsed as double |
| yyjson-raw | 10.5 ns | 10.6 ns | 10.7 ns | 10.6 ns | 10.8 ns |  |  |
| rapidjson | 27.2 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| rapidjson-strict | 26.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: Number too big to be stored in double. |
| nlohmann | 40.6 ns | input rejected | input rejected | input rejected | input rejected |  | input: [json.exception.out_of_range.406] number overflow parsing '1e4000'; input: [json.exception.out_of_range.406] number overflow parsing '1e100000' |
| serde | 19.5 ns | input rejected | input rejected | input rejected | input rejected |  | input: number out of range at line 1 column 6; input: number out of range at line 1 column 8 |
| serde-exact | 19.6 ns | 19.4 ns | 19.3 ns | 19.2 ns | 19.5 ns |  |  |
| python | 1.28 µs | 1.03 µs | 1.02 µs | 1.03 µs | 1.05 µs |  |  |
| lean-core | 69.7 µs | 3.72 ms | 1.80 s | input rejected | input rejected |  | input: offset 10: exponent too large; input: offset 21: exponent too large |

### `exponent_negative`, `read`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 177 ns | 182 ns | 189 ns | 204 ns | 251 ns |  |  |
| ours:baseline | 178 ns | 181 ns | 190 ns | 202 ns | 254 ns |  |  |
| simdjson | 24.3 ns | 24.7 ns | 26.2 ns | 27.6 ns | 33.6 ns |  |  |
| simdjson-bigint | 26.1 ns | 24.3 ns | 27.1 ns | 26.7 ns | 35.1 ns |  |  |
| yyjson | 27.7 ns | 26.1 ns | 28.5 ns | 27.6 ns | 32.8 ns |  |  |
| yyjson-raw | 27.3 ns | 26.2 ns | 26.5 ns | 28.0 ns | 29.5 ns |  |  |
| rapidjson | 58.7 ns | 60.0 ns | 62.4 ns | 63.0 ns | 66.2 ns |  |  |
| rapidjson-strict | 75.8 ns | 71.6 ns | 74.9 ns | 73.1 ns | 78.8 ns |  |  |
| nlohmann | 187 ns | 99.9 ns | 114 ns | 120 ns | 191 ns |  |  |
| serde | 18.3 ns | 51.4 ns | 51.9 ns | 52.8 ns | 21.5 ns |  |  |
| serde-exact | 45.7 ns | 46.6 ns | 48.4 ns | 51.1 ns | 100 ns |  |  |
| python | 953 ns | 771 ns | 771 ns | 785 ns | 782 ns |  |  |
| python-exact | 1.57 µs | 1.54 µs | 1.61 µs | 1.60 µs | 1.65 µs |  |  |
| lean-core | 173 ns | 175 ns | 188 ns | 200 ns | 246 ns |  |  |

### `exponent_negative`, `write`: 1e-N

| N = | 300 | 4,000 | 100,000 | 10,000,000 | 1e+18 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 336 ns | 332 ns | 331 ns | 332 ns | 546 ns |  |  |
| ours:baseline | 340 ns | 330 ns | 335 ns | 336 ns | 544 ns |  |  |
| simdjson | 17.3 ns | 10.0 ns | 10.4 ns | 9.90 ns | 10.5 ns |  |  |
| simdjson-bigint | 17.4 ns | 10.1 ns | 10.2 ns | 10.1 ns | 10.1 ns |  |  |
| yyjson | 17.4 ns | 10.8 ns | 10.8 ns | 10.8 ns | 10.8 ns |  |  |
| yyjson-raw | 11.2 ns | 10.5 ns | 10.7 ns | 10.6 ns | 10.4 ns |  |  |
| rapidjson | 27.3 ns | 20.8 ns | 21.4 ns | 20.7 ns | 20.4 ns |  |  |
| rapidjson-strict | 27.1 ns | 21.9 ns | 20.4 ns | 20.8 ns | 20.9 ns |  |  |
| nlohmann | 42.1 ns | 29.0 ns | 28.9 ns | 28.9 ns | 28.9 ns |  |  |
| serde | 19.6 ns | 16.2 ns | 16.1 ns | 16.2 ns | 16.1 ns |  |  |
| serde-exact | 19.6 ns | 19.6 ns | 19.7 ns | 19.5 ns | 19.2 ns |  |  |
| python | 1.31 µs | 1.05 µs | 1.07 µs | 1.05 µs | 1.06 µs |  |  |
| lean-core | 334 ns | 330 ns | 332 ns | 329 ns | 550 ns |  |  |

### `nested_arrays`, `read`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 21.5 µs | 289 µs | crash |  |  | stack overflow |
| ours:baseline | 21.2 µs | 262 µs | crash |  |  | stack overflow |
| simdjson | 3.53 µs | 14.7 µs (rejected) | 122 µs (rejected) | 1.15 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 3.56 µs | 14.8 µs (rejected) | 125 µs (rejected) | 1.15 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 2.42 µs | 39.6 µs | 269 µs | 3.74 ms | 1.1 |  |
| yyjson-raw | 2.43 µs | 37.5 µs | 302 µs | 3.80 ms | 1.1 |  |
| rapidjson | 9.34 µs | 136 µs | 1.32 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 9.21 µs | 138 µs | 1.45 ms | crash | 1.0 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 54.3 µs | 543 µs | 5.52 ms | 53.6 ms | 1.0 |  |
| serde | 2.21 µs (rejected) | 1.97 µs (rejected) | 2.92 µs (rejected) | 2.89 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.35 µs (rejected) | 2.14 µs (rejected) | 3.09 µs (rejected) | 3.12 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 22.8 µs | 424 µs | 1.95 ms (rejected) | 2.27 ms (rejected) | 0.1 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| python-exact | 23.7 µs | 426 µs | 1.96 ms (rejected) | 2.27 ms (rejected) | 0.1 | RecursionError: Stack overflow (used 8152 kB) while decoding a JSON array from a unicode string; RecursionError: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 22.2 µs | 342 µs | 508 µs (rejected) | 2.08 ms (rejected) | 0.6 | offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 45.6 µs | 489 µs | crash |  |  | stack overflow |
| ours:baseline | 46.3 µs | 495 µs | crash |  |  | stack overflow |
| simdjson | 2.32 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 2.32 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 1.77 µs | 17.5 µs | 175 µs | 1.97 ms | 1.1 |  |
| yyjson-raw | 1.78 µs | 17.9 µs | 177 µs | 1.93 ms | 1.0 |  |
| rapidjson | 5.55 µs | 66.0 µs | 1.61 ms | crash |  | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 5.65 µs | 63.6 µs | 1.62 ms | crash |  | SIGSEGV (stack overflow, most likely) |
| nlohmann | 6.67 µs | 96.6 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 44.1 µs | 528 µs | input rejected | input rejected |  | input: Stack overflow (used 8156 kB) while decoding a JSON array from a unicode string |
| lean-core | 45.7 µs | 497 µs | input rejected | input rejected |  | input: offset 10000: nesting deeper than 10000 levels |

### `nested_arrays`, `write-indented`: N arrays in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 339 µs | 2.56 ms | crash |  | 0.9 | stack overflow |
| ours:baseline | 330 µs | 2.55 ms | crash |  | 0.9 | stack overflow |
| simdjson | 1.57 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 1.59 ms | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 226 µs | 67.7 ms | 1.04 s (rejected) | 866 ms (rejected) | -0.1 | yyjson cannot write this value |
| yyjson-raw | 226 µs | 66.4 ms | 1.03 s (rejected) | 862 ms (rejected) | -0.1 | yyjson cannot write this value |
| rapidjson | 106 µs | 55.8 ms | crash |  | 2.7 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 107 µs | 55.1 ms | crash |  | 2.7 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 1.82 ms | 121 ms | memory |  | 1.8 | std::bad_alloc |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 128 |
| python | 2.57 ms | 259 ms | input rejected | input rejected | 2.0 | input: Stack overflow (used 8160 kB) while decoding a JSON array from a unicode string |
| lean-core | 341 µs | 2.56 ms | input rejected | input rejected | 0.9 | input: offset 10000: nesting deeper than 10000 levels |

### `nested_objects`, `read`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 65.3 µs | 748 µs | crash |  |  | stack overflow |
| ours:baseline | 65.8 µs | 710 µs | crash |  |  | stack overflow |
| simdjson | 5.64 µs | 23.3 µs (rejected) | 192 µs (rejected) | 1.89 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 5.74 µs | 22.7 µs (rejected) | 192 µs (rejected) | 1.91 ms (rejected) | 1.0 | DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 4.62 µs | 91.6 µs | 568 µs | 9.76 ms | 1.2 |  |
| yyjson-raw | 4.60 µs | 91.0 µs | 566 µs | 10.2 ms | 1.3 |  |
| rapidjson | 22.5 µs | 232 µs | 2.70 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 23.2 µs | 248 µs | 2.90 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 71.3 µs | 803 µs | 8.96 ms | 85.7 ms | 1.0 |  |
| serde | 5.47 µs (rejected) | 5.50 µs (rejected) | 5.51 µs (rejected) | 5.56 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| serde-exact | 5.59 µs (rejected) | 5.48 µs (rejected) | 5.71 µs (rejected) | 5.67 µs (rejected) |  | recursion limit exceeded at line 1 column 636 |
| python | 60.2 µs | 900 µs | 2.86 ms (rejected) | 3.87 ms (rejected) | 0.1 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string |
| python-exact | 61.3 µs | 902 µs | 2.98 ms (rejected) | 4.49 ms (rejected) | 0.2 | RecursionError: Stack overflow (used 8156 kB) while decoding a JSON object from a unicode string; RecursionError: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string |
| lean-core | 71.1 µs | 803 µs | 1.09 ms (rejected) | 11.0 ms (rejected) | 1.0 | offset 50000: nesting deeper than 10000 levels |

### `nested_objects`, `write`: N objects in each other

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 63.0 µs | 708 µs | crash |  |  | stack overflow |
| ours:baseline | 62.7 µs | 735 µs | crash |  |  | stack overflow |
| simdjson | 6.54 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| simdjson-bigint | 6.71 µs | input rejected | input rejected | input rejected |  | input: DEPTH_ERROR: The JSON document was too deep (too many nested objects and arrays) |
| yyjson | 3.25 µs | 32.2 µs | 321 µs | 5.65 ms | 1.2 |  |
| yyjson-raw | 3.26 µs | 32.2 µs | 322 µs | 5.55 ms | 1.2 |  |
| rapidjson | 15.6 µs | 160 µs | 1.94 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 14.6 µs | 165 µs | 1.92 ms | crash | 1.1 | SIGSEGV (stack overflow, most likely) |
| nlohmann | 19.6 µs | 221 µs | crash |  |  | SIGSEGV (stack overflow, most likely) |
| serde | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| serde-exact | input rejected | input rejected | input rejected | input rejected |  | input: recursion limit exceeded at line 1 column 636 |
| python | 82.1 µs | 865 µs | input rejected | input rejected |  | input: Stack overflow (used 8160 kB) while decoding a JSON object from a unicode string |
| lean-core | 63.9 µs | 694 µs | input rejected | input rejected |  | input: offset 50000: nesting deeper than 10000 levels |

### `same_name`, `read`: one object, N times the same name

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 82.9 µs | 820 µs | 8.20 ms | 80.3 ms | 1.0 |  |
| ours:baseline | 84.4 µs | 840 µs | 8.33 ms | 84.2 ms | 1.0 |  |
| simdjson | 5.93 µs | 59.4 µs | 655 µs | 6.26 ms | 1.0 |  |
| simdjson-bigint | 6.01 µs | 59.0 µs | 660 µs | 6.28 ms | 1.0 |  |
| yyjson | 3.88 µs | 82.8 µs | 420 µs | 8.24 ms | 1.3 |  |
| yyjson-raw | 4.55 µs | 89.2 µs | 475 µs | 8.81 ms | 1.3 |  |
| rapidjson | 14.7 µs | 144 µs | 1.46 ms | 20.0 ms | 1.1 |  |
| rapidjson-strict | 14.8 µs | 144 µs | 1.55 ms | 20.0 ms | 1.1 |  |
| nlohmann | 39.3 µs | 429 µs | 4.13 ms | 38.6 ms | 1.0 |  |
| serde | 24.5 µs | 243 µs | 2.43 ms | 24.2 ms | 1.0 |  |
| serde-exact | 39.9 µs | 402 µs | 4.06 ms | 40.2 ms | 1.0 |  |
| python | 35.2 µs | 367 µs | 3.43 ms | 35.8 ms | 1.0 |  |
| python-exact | 36.2 µs | 348 µs | 3.45 ms | 35.0 ms | 1.0 |  |
| lean-core | 5.55 µs (rejected) | 51.7 µs (rejected) | 516 µs (rejected) | 5.26 ms (rejected) | 1.0 | offset 10: duplicate object key  a  |

### `colliding_names`, `read`: one object, N names with the same hash in Lean

| N = | 1,024 | 8,192 | 65,536 | growth | notes |
| --- | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 776 µs | 8.25 ms | 94.6 ms | 1.2 |  |
| ours:baseline | 776 µs | 8.24 ms | 94.3 ms | 1.2 |  |
| simdjson | 18.0 µs | 179 µs | 2.32 ms | 1.2 |  |
| simdjson-bigint | 18.3 µs | 183 µs | 2.36 ms | 1.2 |  |
| yyjson | 40.4 µs | 468 µs | 4.85 ms | 1.1 |  |
| yyjson-raw | 41.0 µs | 486 µs | 5.12 ms | 1.1 |  |
| rapidjson | 183 µs | 2.00 ms | 18.8 ms | 1.1 |  |
| rapidjson-strict | 424 µs | 4.48 ms | 43.6 ms | 1.1 |  |
| nlohmann | 716 µs | 8.14 ms | 89.9 ms | 1.2 |  |
| serde | 166 µs | 2.09 ms | 26.1 ms | 1.2 |  |
| serde-exact | 195 µs | 2.43 ms | 28.0 ms | 1.2 |  |
| python | 205 µs | 2.25 ms | 27.5 ms | 1.2 |  |
| python-exact | 205 µs | 2.24 ms | 27.4 ms | 1.2 |  |
| lean-core | 870 µs | 9.20 ms | 106 ms | 1.2 |  |

### `unclosed_string`, `read`: a string of N characters without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 3.46 µs (rejected) | 30.3 µs (rejected) | 301 µs (rejected) | 3.08 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| ours:baseline | 3.47 µs (rejected) | 30.3 µs (rejected) | 300 µs (rejected) | 3.11 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |
| simdjson | 1.25 µs (rejected) | 1.72 µs (rejected) | 6.38 µs (rejected) | 52.8 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| simdjson-bigint | 1.24 µs (rejected) | 1.71 µs (rejected) | 6.38 µs (rejected) | 52.9 µs (rejected) |  | UNCLOSED_STRING: A string is opened, but never closed. |
| yyjson | 1.40 µs (rejected) | 3.35 µs (rejected) | 23.5 µs (rejected) | 240 µs (rejected) |  | unexpected end of data |
| yyjson-raw | 1.38 µs (rejected) | 3.34 µs (rejected) | 23.6 µs (rejected) | 240 µs (rejected) |  | unexpected end of data |
| rapidjson | 2.42 µs (rejected) | 9.11 µs (rejected) | 72.7 µs (rejected) | 705 µs (rejected) |  | Missing a closing quotation mark in string. |
| rapidjson-strict | 3.66 µs (rejected) | 21.8 µs (rejected) | 202 µs (rejected) | 2.22 ms (rejected) | 1.0 | Missing a closing quotation mark in string. |
| nlohmann | 9.15 µs (rejected) | 48.1 µs (rejected) | 528 µs (rejected) | 6.05 ms (rejected) | 1.1 | [json.exception.parse_error.101] parse error at line 1, column 1002: syntax error while parsing value - invalid string: missing closing quote; last re; [json.exception.parse_error.101] parse error at line 1, column 10002: syntax error while parsing value - invalid string: missing closing quote; last r |
| serde | 102 ns (rejected) | 753 ns (rejected) | 7.28 µs (rejected) | 74.9 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| serde-exact | 101 ns (rejected) | 748 ns (rejected) | 7.31 µs (rejected) | 74.7 µs (rejected) |  | EOF while parsing a string at line 1 column 1001; EOF while parsing a string at line 1 column 10001 |
| python | 3.13 µs (rejected) | 7.91 µs (rejected) | 58.8 µs (rejected) | 585 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| python-exact | 4.54 µs (rejected) | 9.18 µs (rejected) | 60.3 µs (rejected) | 581 µs (rejected) |  | JSONDecodeError: Unterminated string starting at: line 1 column 1 (char 0) |
| lean-core | 3.46 µs (rejected) | 30.3 µs (rejected) | 300 µs (rejected) | 3.08 ms (rejected) | 1.0 | offset 1001: unexpected end of input; offset 10001: unexpected end of input |

### `unclosed_arrays`, `read`: N times [

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 26.9 µs (rejected) | 322 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| ours:baseline | 27.0 µs (rejected) | 320 µs (rejected) | crash |  |  | offset 1000: unexpected end of input; offset 10000: unexpected end of input |
| simdjson | 1.74 µs (rejected) | 6.96 µs (rejected) | 58.4 µs (rejected) | 576 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 1.75 µs (rejected) | 6.95 µs (rejected) | 58.4 µs (rejected) | 574 µs (rejected) |  | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 2.30 µs (rejected) | 10.9 µs (rejected) | 135 µs (rejected) | 1.41 ms (rejected) | 1.0 | unexpected end of data |
| yyjson-raw | 2.29 µs (rejected) | 11.0 µs (rejected) | 135 µs (rejected) | 1.43 ms (rejected) | 1.0 | unexpected end of data |
| rapidjson | 10.9 µs (rejected) | 101 µs (rejected) | 1.30 ms (rejected) | crash | 1.1 | Invalid value.; SIGSEGV (stack overflow, most likely) |
| rapidjson-strict | 10.7 µs (rejected) | 101 µs (rejected) | 1.31 ms (rejected) | crash | 1.1 | Invalid value.; SIGSEGV (stack overflow, most likely) |
| nlohmann | 58.5 µs (rejected) | 522 µs (rejected) | 5.19 ms (rejected) | 49.9 ms (rejected) | 1.0 | [json.exception.parse_error.101] parse error at line 1, column 1001: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 10001: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 2.81 µs (rejected) | 2.80 µs (rejected) | 2.81 µs (rejected) | 2.93 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| serde-exact | 2.92 µs (rejected) | 2.89 µs (rejected) | 2.87 µs (rejected) | 3.10 µs (rejected) |  | recursion limit exceeded at line 1 column 128 |
| python | 25.4 µs (rejected) | 258 µs (rejected) | 2.01 ms (rejected) | 2.07 ms (rejected) | 0.0 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| python-exact | 25.8 µs (rejected) | 257 µs (rejected) | 1.96 ms (rejected) | 2.10 ms (rejected) | 0.0 | JSONDecodeError: Expecting value: line 1 column 1001 (char 1000); JSONDecodeError: Expecting value: line 1 column 10001 (char 10000) |
| lean-core | 27.6 µs (rejected) | 338 µs (rejected) | 418 µs (rejected) | 1.22 ms (rejected) | 0.5 | offset 1000: unexpected end of input; offset 10000: unexpected end of input |

### `unclosed_list`, `read`: an array of N numbers without its end

| N = | 1,000 | 10,000 | 100,000 | 1,000,000 | growth | notes |
| --- | --: | --: | --: | --: | --: | --: |
| ours:before-utf8-fix | 38.1 µs (rejected) | 403 µs (rejected) | 4.05 ms (rejected) | 43.9 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| ours:baseline | 38.0 µs (rejected) | 393 µs (rejected) | 4.01 ms (rejected) | 42.8 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
| simdjson | 2.34 µs (rejected) | 12.7 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 1.0 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| simdjson-bigint | 2.34 µs (rejected) | 12.6 µs (rejected) | 116 µs (rejected) | 1.15 ms (rejected) | 1.0 | TAPE_ERROR: The JSON document has an improper structure: missing or superfluous commas, braces, missing keys, etc.  This is a fatal and unrecoverable  |
| yyjson | 4.00 µs (rejected) | 42.9 µs (rejected) | 278 µs (rejected) | 3.13 ms (rejected) | 1.1 | unexpected end of data |
| yyjson-raw | 4.30 µs (rejected) | 45.7 µs (rejected) | 304 µs (rejected) | 3.17 ms (rejected) | 1.0 | unexpected end of data |
| rapidjson | 6.12 µs (rejected) | 52.7 µs (rejected) | 424 µs (rejected) | 4.25 ms (rejected) | 1.0 | Invalid value. |
| rapidjson-strict | 9.13 µs (rejected) | 82.6 µs (rejected) | 649 µs (rejected) | 6.85 ms (rejected) | 1.0 | Invalid value. |
| nlohmann | 30.2 µs (rejected) | 311 µs (rejected) | 3.24 ms (rejected) | 31.4 ms (rejected) | 1.0 | [json.exception.parse_error.101] parse error at line 1, column 2002: syntax error while parsing value - unexpected end of input; expected '[', '{', or; [json.exception.parse_error.101] parse error at line 1, column 20002: syntax error while parsing value - unexpected end of input; expected '[', '{', o |
| serde | 12.7 µs (rejected) | 127 µs (rejected) | 1.28 ms (rejected) | 18.0 ms (rejected) | 1.1 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| serde-exact | 28.6 µs (rejected) | 328 µs (rejected) | 3.52 ms (rejected) | 39.2 ms (rejected) | 1.0 | EOF while parsing a value at line 1 column 2001; EOF while parsing a value at line 1 column 20001 |
| python | 27.1 µs (rejected) | 232 µs (rejected) | 2.14 ms (rejected) | 24.2 ms (rejected) | 1.1 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| python-exact | 26.0 µs (rejected) | 220 µs (rejected) | 2.21 ms (rejected) | 23.5 ms (rejected) | 1.0 | JSONDecodeError: Expecting value: line 1 column 2002 (char 2001); JSONDecodeError: Expecting value: line 1 column 20002 (char 20001) |
| lean-core | 35.6 µs (rejected) | 371 µs (rejected) | 3.77 ms (rejected) | 40.9 ms (rejected) | 1.0 | offset 2001: unexpected end of input; offset 20001: unexpected end of input |
