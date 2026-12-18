# Benchmark results: speed-2026-12-18-steps (rough run, for orientation only)

Started 2026-12-18T20:29:29+01:00, finished 2026-12-18T21:02:43+01:00. Suite at commit `04bafab98b703e38`.

Measured by:

```
bench/bench.py run --name speed-2026-12-18-steps-a --rounds 5 --cpu 2 --libraries 'ours:typed-objects-*' 'ours:string-blocks-*' 'ours:names-length-*' 'ours:long-numbers-*' 'ours:digit-pairs-*' 'ours:direct-*' 'ours:flat-numbers-*' 'ours:checked-once-*' 'ours:small-texts-*' 'ours:name-hashes-*' 'ours:typed-checked-*' lean-core serde yyjson simdjson python --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed
bench/bench.py run --name speed-2026-12-18-steps-b --rounds 5 --cpu 2 --libraries 'ours:typed-objects-*' 'ours:string-blocks-*' 'ours:names-length-*' 'ours:long-numbers-*' 'ours:digit-pairs-*' 'ours:direct-*' 'ours:flat-numbers-*' 'ours:checked-once-*' 'ours:small-texts-*' 'ours:name-hashes-*' 'ours:typed-checked-*' lean-core serde yyjson simdjson python --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 10 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 305 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 1242 texts equal; 2006 texts and trees equal after rounding to the nearest; 34 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 4 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), products (read), products (read-typed), products (write), products (write-typed), events (read), events (read-typed), events (write), events (write-typed), canada (read), canada (read-typed), canada (write), canada (write-typed)
  * lean-core, WRONG: products (write-typed), events (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.6% typically; more than 5 % for 20 of 1643 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 12 of 2214 (python: 12).
* Processes measured: 17572; 42 disturbed, also when repeated (waited: 35, slow clock: 19, sibling busy: 2).
* Other programs kept 0.0 processors busy (median; at most 1.1).
* Frequency while measuring: 3158 to 4800 MHz, median 4796. Temperature: 39 to 79 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:typed-objects-tree | leanprover/lean4:v4.37.0 | `9ef4678de9` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:typed-objects-document | leanprover/lean4:v4.37.0 | `9ef4678de9` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:string-blocks-tree | leanprover/lean4:v4.37.0 | `ef5dcfc1b4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:string-blocks-document | leanprover/lean4:v4.37.0 | `ef5dcfc1b4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:names-length-tree | leanprover/lean4:v4.37.0 | `e2f6d76e5d` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:names-length-document | leanprover/lean4:v4.37.0 | `e2f6d76e5d` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-numbers-tree | leanprover/lean4:v4.37.0 | `48ca17ca0a` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-numbers-document | leanprover/lean4:v4.37.0 | `48ca17ca0a` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:digit-pairs-tree | leanprover/lean4:v4.37.0 | `8f3d5d47ac` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:digit-pairs-document | leanprover/lean4:v4.37.0 | `8f3d5d47ac` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-tree | leanprover/lean4:v4.37.0 | `a71dccba83` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-document | leanprover/lean4:v4.37.0 | `a71dccba83` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:flat-numbers-tree | leanprover/lean4:v4.37.0 | `7caeeccbc5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:flat-numbers-document | leanprover/lean4:v4.37.0 | `7caeeccbc5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:checked-once-tree | leanprover/lean4:v4.37.0 | `d82a0b2101` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:checked-once-document | leanprover/lean4:v4.37.0 | `d82a0b2101` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:small-texts-tree | leanprover/lean4:v4.37.0 | `539c56d50e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:small-texts-document | leanprover/lean4:v4.37.0 | `539c56d50e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:name-hashes-tree | leanprover/lean4:v4.37.0 | `c09bbe8691` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:name-hashes-document | leanprover/lean4:v4.37.0 | `c09bbe8691` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:typed-checked-tree | leanprover/lean4:v4.37.0 | `9641e2e6d4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:typed-checked-document | leanprover/lean4:v4.37.0 | `9641e2e6d4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| serde | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| python | 3.14.8 |  |  | prebuilt |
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

### `read`: read into a generic tree, and free it

| MB/s | ours:typed-objects-tree | ours:typed-objects-document | ours:string-blocks-tree | ours:string-blocks-document | ours:names-length-tree | ours:names-length-document | ours:long-numbers-tree | ours:long-numbers-document | ours:digit-pairs-tree | ours:digit-pairs-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:checked-once-tree | ours:checked-once-document | ours:small-texts-tree | ours:small-texts-document | ours:name-hashes-tree | ours:name-hashes-document | ours:typed-checked-tree | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2970 | 20729 | 2989 | 21536 | 2980 | 21024 | 2985 | 20894 | 2994 | 20897 | 3162 | 20777 | 3165 | 21237 | 3332 | 21260 | 3331 | 20805 | 3328 | 20542 | 3332 | 21232 | 11857 | 4069 | 7183 | 1624 | 317 |
| strings_escapes | 157 | 577 | 158 | 581 | 158 | 583 | 157 | 585 | 157 | 583 | 157 | 581 | 157 | 582 | 156 | 582 | 157 | 582 | 157 | 584 | 157 | 582 | 925 | 320 | 276 | 190 | 132 |
| strings_unicode_escapes | 209 | 1313 | 208 | 1312 | 208 | 1311 | 208 | 1310 | 209 | 1313 | 210 | 1312 | 210 | 1311 | 210 | 1312 | 209 | 1312 | 210 | 1313 | 211 | 1312 | 1288 | 1010 | 447 | 636 | 103 |
| strings_non_ascii | 437 | 1096 | 476 | 1349 | 472 | 1333 | 473 | 1358 | 471 | 1351 | 476 | 1344 | 477 | 1344 | 835 | 1351 | 835 | 1352 | 835 | 1347 | 833 | 1334 | 6422 | 2383 | 1377 | 863 | 263 |
| texts_lines | 498 | 3285 | 498 | 3315 | 498 | 3298 | 498 | 3302 | 498 | 3312 | 501 | 3306 | 502 | 3319 | 502 | 3327 | 500 | 3316 | 502 | 3316 | 502 | 3314 | 3595 | 1901 | 2130 | 730 | 274 |
| texts_french | 345 | 1537 | 347 | 1555 | 346 | 1557 | 347 | 1560 | 349 | 1557 | 351 | 1562 | 350 | 1560 | 653 | 1556 | 652 | 1557 | 652 | 1555 | 651 | 1555 | 6501 | 1237 | 924 | 666 | 197 |
| texts_short | 338 | 1652 | 353 | 1703 | 351 | 1701 | 353 | 1698 | 351 | 1694 | 414 | 1701 | 416 | 1700 | 437 | 1695 | 434 | 1699 | 433 | 1709 | 431 | 1701 | 3253 | 1622 | 459 | 470 p | 195 |
| whitespace | 1316 | 2079 t | 1322 | 2092 t | 1323 | 2096 t | 1322 | 2076 t | 1319 | 2094 t | 1857 | 2090 t | 1854 | 2097 t | 1831 | 2087 t | 1874 | 2089 t | 1822 | 2093 t | 1865 | 2094 t | 4520 | 2326 | 1285 | 1112 | 350 |
| small_containers | 68.4 | 220 t | 68.4 | 224 t | 69.1 | 224 t | 68.7 | 225 t | 68.8 | 224 t | 110 | 225 t | 114 | 225 t | 111 | 224 t | 111 | 225 t | 110 | 224 t | 112 | 224 t | 359 | 417 | 68.4 | 38.9 p | 53.5 |
| array_flat | 252 | 547 | 252 | 548 | 252 | 548 | 252 | 549 | 252 | 549 | 442 | 548 | 450 | 548 | 443 | 548 | 454 | 549 | 444 | 548 | 455 | 548 | 731 | 939 | 390 | 464 | 116 |
| object_flat | 53.8 | 1131 | 54.8 | 1486 | 54.8 | 1485 | 54.7 | 1454 | 54.9 | 1485 | 56.1 | 1491 | 56.1 | 1482 | 56.6 | 1449 | 200 | 1484 | 198 | 1487 | 199 | 1470 | 3376 | 2586 | 65.8 | 163 p | 33.2 |
| records | 192 | 742 t | 200 | 841 t | 201 | 844 t | 199 | 833 t | 200 | 842 t | 271 | 840 t | 278 | 840 t | 284 | 841 t | 285 | 844 t | 278 ~ | 840 t | 283 | 841 t | 1647 r | 1276 r | 193 r | 143 r p | 92.3 |
| nested_100 | 71.5 | 286 t | 72.0 | 302 t | 72.2 | 302 t | 72.4 | 293 t | 71.7 | 303 t | 104 | 303 t | 106 | 302 t | 105 | 299 t | 104 | 303 t | 104 | 302 t | 105 | 303 t | 822 | 972 ~ | 46.2 | 26.6 p | 62.0 |
| integers | 150 | 533 t | 150 | 542 t | 150 | 541 t | 149 | 540 t | 150 | 540 t | 175 | 542 t | 205 | 541 t | 211 | 537 t | 209 | 541 t | 209 | 541 t | 209 | 539 t | 633 | 782 | 356 | 123 p | 100 |
| decimals_17 | 391 | 1347 t | 390 | 1373 t | 388 | 1372 t | 391 | 1371 t | 389 | 1367 t | 456 | 1358 t | 550 | 1364 t | 551 | 1353 t | 539 | 1364 t | 553 | 1362 t | 539 | 1358 t | 1593 r | 1418 r | 740 R | 126 r | 42.8 |
| exponents | 202 | 618 t | 201 | 608 t | 200 | 614 t | 201 | 605 t | 201 | 606 t | 240 | 608 t | 264 | 610 t | 263 | 607 t | 264 | 611 t | 265 | 610 t | 265 | 602 t | 629 r | 657 r | 476 R | 55.3 r | 37.0 |
| orders | 207 | 926 t | 214 | 1060 t | 214 | 1062 t | 212 | 1059 t | 213 | 1062 t | 248 | 1056 t | 249 | 1058 t | 268 | 1053 t | 268 | 1060 t | 263 | 1059 t | 269 | 1057 t | 1856 r | 1303 r | 206 r | 141 r p | 104 |
| products | 229 | 1075 t | 239 | 1312 t | 238 | 1316 t | 238 | 1317 t | 239 | 1312 t | 293 | 1306 t | 299 | 1306 t | 316 | 1299 t | 341 | 1307 t | 334 | 1304 t | 341 | 1309 t | 1988 r | 1477 r | 210 R | 159 r | 80.4 |
| events | 244 | 1139 t | 253 | 1287 t | 253 | 1288 t | 251 | 1283 t | 251 | 1291 t | 320 | 1288 t | 325 | 1283 t | 345 | 1277 t | 345 | 1288 t | 340 | 1283 t | 344 | 1289 t | 2213 r | 1675 r | 248 R | 153 r p | 106 |
| documents_100k | 122 | 485 t | 127 | 530 t | 125 | 525 t | 126 | 528 t | 126 | 523 t | 150 | 528 t | 149 | 532 t | 155 | 528 t | 156 | 540 t | 154 | 533 t | 155 | 529 t | 1504 r | 1162 r | 270 r | 77.0 r | 89.9 |
| size_1KB | 177 | 653 t | 187 | 775 t | 185 | 770 t | 185 | 770 t | 185 | 770 t | 246 | 775 t | 250 | 764 t | 256 | 766 t | 268 | 785 t | 253 | 774 t | 269 | 774 t | 2161 r ~ | 2291 r | 278 r | 172 r | 94.7 |
| size_100KB | 200 | 719 t | 208 | 820 t | 207 | 821 t | 206 | 815 t | 208 | 822 t | 284 | 820 t | 291 | 816 t | 297 | 817 t | 298 | 822 t | 292 | 818 t | 299 | 818 t | 1929 r | 2046 r | 199 r | 189 r ~ | 96.5 |
| size_10MB | 176 | 728 t | 183 | 826 t | 185 | 828 t | 182 | 823 t | 183 | 829 t | 249 | 823 t | 256 | 822 t | 261 | 823 t | 262 | 830 t | 257 | 825 t | 260 | 828 t | 1609 r | 1266 r | 173 r | 119 r p | 86.9 |
| twitter | 365 | 1535 t | 377 | 1828 t | 376 | 1826 t | 377 | 1823 t | 377 | 1832 t | 520 | 1824 t | 524 | 1832 t | 570 | 1826 t | 609 | 1827 t | 595 | 1832 t | 608 | 1827 t | 5227 | 3715 | 334 | 248 | 155 |
| citm_catalog | 727 | 2255 t | 748 | 2413 t | 753 | 2418 t | 745 | 2392 t | 746 | 2418 t | 1095 | 2406 t | 1158 | 2398 t | 1152 | 2412 t | 1149 | 2407 t | 1125 | 2412 t ~ | 1159 | 2401 t | 5441 | 3769 | 673 | 302 | 273 |
| canada | 325 | 1410 t | 332 | 1460 t | 331 | 1469 t | 332 | 1443 t | 334 | 1470 t | 403 | 1470 t | 463 | 1468 t | 455 | 1452 t | 449 | 1472 t | 462 | 1474 t | 458 | 1462 t | 1586 r | 1465 r | 466 R | 118 r | 43.7 |
| twitterescaped | 254 | 1098 t | 257 | 1131 t | 256 | 1125 t | 255 | 1131 t | 255 | 1127 t | 313 | 1121 t | 315 | 1128 t | 319 | 1130 t | 336 | 1125 t | 331 | 1124 t | 335 | 1127 t | 3447 | 2633 ~ | 294 | 355 | 109 |
| gsoc-2018 | 575 | 4548 | 582 | 4890 | 582 | 4892 | 580 | 4904 | 574 | 4909 | 603 | 4868 | 604 | 4905 | 618 | 4887 | 639 | 4891 | 634 | 4900 | 637 | 4895 | 6400 | 3072 | 1162 | 711 | 255 |
| poet | 404 | 1156 | 462 | 1723 | 463 | 1725 | 458 | 1724 | 460 | 1724 | 505 | 1723 | 508 | 1723 | 875 | 1721 | 873 | 1725 | 859 | 1720 | 878 | 1721 | 5067 | 4416 | 714 | 512 p | 263 |
| lottie | 135 | 477 t | 138 | 513 t | 138 | 512 t | 137 | 510 t | 138 | 512 t | 188 | 511 t | 195 | 511 t | 193 | 510 t | 194 | 512 t | 191 | 512 t | 194 | 510 t | 1041 r | 1250 r | 131 r | 105 r | 63.3 |
| github_events | 446 | 2142 t | 456 | 2332 t | 458 | 2323 t | 453 ~ | 2323 t | 455 | 2324 t | 520 | 2337 t | 516 | 2335 t | 561 | 2325 t | 591 | 2327 t | 579 | 2326 t | 584 | 2331 t | 6192 | 3983 | 413 | 422 | 185 |

| `read` | typed-objects-document (t) : typed-objects-tree | string-blocks-tree : typed-objects-tree | string-blocks-document (t) : typed-objects-tree | names-length-tree : typed-objects-tree | names-length-document (t) : typed-objects-tree | long-numbers-tree : typed-objects-tree | long-numbers-document (t) : typed-objects-tree | digit-pairs-tree : typed-objects-tree | digit-pairs-document (t) : typed-objects-tree | direct-tree : typed-objects-tree | direct-document (t) : typed-objects-tree | flat-numbers-tree : typed-objects-tree | flat-numbers-document (t) : typed-objects-tree | checked-once-tree : typed-objects-tree | checked-once-document (t) : typed-objects-tree | small-texts-tree : typed-objects-tree | small-texts-document (t) : typed-objects-tree | name-hashes-tree : typed-objects-tree | name-hashes-document (t) : typed-objects-tree | typed-checked-tree : typed-objects-tree | typed-checked-document (t) : typed-objects-tree | typed-checked-document (t) : core | exact : typed-checked-document (t) | rounding : typed-checked-document (t) | text : typed-checked-document (t) |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 6.98 | 1.01 | 7.25 | 1.00 | 7.08 | 1.00 | 7.03 | 1.01 | 7.04 | 1.06 | 7.00 | 1.07 | 7.15 | 1.12 | 7.16 | 1.12 | 7.00 | 1.12 | 6.92 | 1.12 | 7.15 | 66.9 | 0.558 simdjson |  |  |
| strings_escapes | 3.67 | 1.00 | 3.70 | 1.00 | 3.71 | 0.998 | 3.72 | 1.00 | 3.71 | 0.996 | 3.70 | 0.998 | 3.70 | 0.994 | 3.70 | 1.000 | 3.71 | 0.996 | 3.72 | 0.999 | 3.70 | 4.40 | 1.59 simdjson |  |  |
| strings_unicode_escapes | 6.29 | 0.998 | 6.28 | 0.997 | 6.28 | 0.998 | 6.27 | 0.999 | 6.28 | 1.00 | 6.28 | 1.01 | 6.28 | 1.01 | 6.28 | 1.00 | 6.28 | 1.01 | 6.28 | 1.01 | 6.28 | 12.8 | 0.982 simdjson |  |  |
| strings_non_ascii | 2.51 | 1.09 | 3.08 | 1.08 | 3.05 | 1.08 | 3.10 | 1.08 | 3.09 | 1.09 | 3.07 | 1.09 | 3.07 | 1.91 | 3.09 | 1.91 | 3.09 | 1.91 | 3.08 | 1.90 | 3.05 | 5.06 | 4.82 simdjson |  |  |
| texts_lines | 6.60 | 1.00 | 6.66 | 1.00 | 6.62 | 1.00 | 6.63 | 1.00 | 6.65 | 1.01 | 6.64 | 1.01 | 6.67 | 1.01 | 6.68 | 1.00 | 6.66 | 1.01 | 6.66 | 1.01 | 6.66 | 12.1 | 1.08 simdjson |  |  |
| texts_french | 4.46 | 1.01 | 4.51 | 1.00 | 4.52 | 1.01 | 4.53 | 1.01 | 4.52 | 1.02 | 4.53 | 1.01 | 4.52 | 1.89 | 4.51 | 1.89 | 4.51 | 1.89 | 4.51 | 1.89 | 4.51 | 7.91 | 4.18 simdjson |  |  |
| texts_short | 4.89 | 1.04 | 5.04 | 1.04 | 5.04 | 1.05 | 5.03 | 1.04 | 5.02 | 1.23 | 5.04 | 1.23 | 5.04 | 1.29 | 5.02 | 1.29 | 5.03 | 1.28 | 5.06 | 1.28 | 5.04 | 8.73 | 1.91 simdjson |  |  |
| whitespace | 1.58 | 1.00 | 1.59 | 1.01 | 1.59 | 1.00 | 1.58 | 1.00 | 1.59 | 1.41 | 1.59 | 1.41 | 1.59 | 1.39 | 1.59 | 1.42 | 1.59 | 1.38 | 1.59 | 1.42 | 1.59 | 5.99 | 2.16 simdjson |  |  |
| small_containers | 3.21 | 1.00 | 3.28 | 1.01 | 3.28 | 1.00 | 3.28 | 1.00 | 3.28 | 1.61 | 3.29 | 1.67 | 3.29 | 1.62 | 3.28 | 1.62 | 3.28 | 1.61 | 3.28 | 1.64 | 3.27 | 4.19 | 1.86 yyjson |  |  |
| array_flat | 2.17 | 0.999 | 2.17 | 1.00 | 2.17 | 1.000 | 2.18 | 1.000 | 2.17 | 1.75 | 2.17 | 1.79 | 2.17 | 1.76 | 2.17 | 1.80 | 2.18 | 1.76 | 2.17 | 1.80 | 2.17 | 4.74 | 1.71 yyjson |  |  |
| object_flat | 21.0 | 1.02 | 27.6 | 1.02 | 27.6 | 1.02 | 27.0 | 1.02 | 27.6 | 1.04 | 27.7 | 1.04 | 27.5 | 1.05 | 26.9 | 3.72 | 27.6 | 3.68 | 27.6 | 3.70 | 27.3 | 44.3 | 2.30 simdjson |  |  |
| records | 3.86 | 1.04 | 4.38 | 1.05 | 4.40 | 1.04 | 4.34 | 1.04 | 4.39 | 1.41 | 4.37 | 1.45 | 4.38 | 1.48 | 4.38 | 1.48 | 4.40 | 1.45 | 4.38 | 1.48 | 4.38 | 9.11 | 0.110 lean-core | 1.96 simdjson |  |
| nested_100 | 4.00 | 1.01 | 4.22 | 1.01 | 4.22 | 1.01 | 4.10 | 1.00 | 4.24 | 1.45 | 4.23 | 1.48 | 4.22 | 1.47 | 4.18 | 1.46 | 4.23 | 1.46 | 4.23 | 1.47 | 4.23 | 4.88 | 3.21 yyjson |  |  |
| integers | 3.55 | 1.00 | 3.61 | 1.00 | 3.60 | 0.993 | 3.59 | 0.997 | 3.59 | 1.17 | 3.61 | 1.36 | 3.60 | 1.41 | 3.58 | 1.39 | 3.60 | 1.39 | 3.60 | 1.39 | 3.59 | 5.38 | 1.45 yyjson |  |  |
| decimals_17 | 3.44 | 0.997 | 3.51 | 0.991 | 3.51 | 0.998 | 3.50 | 0.995 | 3.49 | 1.16 | 3.47 | 1.40 | 3.48 | 1.41 | 3.46 | 1.38 | 3.49 | 1.41 | 3.48 | 1.38 | 3.47 | 31.8 | 0.0315 lean-core | 1.17 simdjson |  |
| exponents | 3.06 | 0.995 | 3.01 | 0.991 | 3.04 | 0.994 | 3.00 | 0.994 | 3.00 | 1.19 | 3.01 | 1.31 | 3.02 | 1.30 | 3.00 | 1.31 | 3.02 | 1.31 | 3.02 | 1.31 | 2.98 | 16.2 | 0.0615 lean-core | 1.09 yyjson |  |
| orders | 4.47 | 1.03 | 5.12 | 1.03 | 5.13 | 1.02 | 5.11 | 1.03 | 5.12 | 1.20 | 5.10 | 1.20 | 5.11 | 1.29 | 5.08 | 1.29 | 5.12 | 1.27 | 5.11 | 1.30 | 5.10 | 10.2 | 0.0983 lean-core | 1.75 simdjson |  |
| products | 4.70 | 1.04 | 5.74 | 1.04 | 5.76 | 1.04 | 5.76 | 1.05 | 5.74 | 1.28 | 5.72 | 1.31 | 5.71 | 1.38 | 5.68 | 1.49 | 5.72 | 1.46 | 5.71 | 1.49 | 5.73 | 16.3 | 0.0614 lean-core | 1.52 simdjson |  |
| events | 4.68 | 1.04 | 5.29 | 1.04 | 5.29 | 1.03 | 5.27 | 1.03 | 5.30 | 1.31 | 5.29 | 1.34 | 5.27 | 1.42 | 5.25 | 1.42 | 5.29 | 1.39 | 5.27 | 1.41 | 5.29 | 12.2 | 0.0822 lean-core | 1.72 simdjson |  |
| documents_100k | 3.97 | 1.04 | 4.34 | 1.02 | 4.30 | 1.04 | 4.32 | 1.03 | 4.28 | 1.23 | 4.32 | 1.22 | 4.36 | 1.27 | 4.32 | 1.28 | 4.42 | 1.26 | 4.37 | 1.27 | 4.33 | 5.88 | 0.170 lean-core | 2.84 simdjson |  |
| size_1KB | 3.69 | 1.05 | 4.37 | 1.05 | 4.35 | 1.05 | 4.35 | 1.04 | 4.34 | 1.39 | 4.37 | 1.41 | 4.31 | 1.44 | 4.33 | 1.51 | 4.43 | 1.43 | 4.37 | 1.52 | 4.37 | 8.18 | 0.122 lean-core | 2.96 yyjson |  |
| size_100KB | 3.60 | 1.04 | 4.10 | 1.04 | 4.11 | 1.03 | 4.07 | 1.04 | 4.11 | 1.42 | 4.10 | 1.46 | 4.08 | 1.49 | 4.09 | 1.49 | 4.11 | 1.46 | 4.09 | 1.50 | 4.09 | 8.48 | 0.118 lean-core | 2.50 yyjson |  |
| size_10MB | 4.14 | 1.04 | 4.70 | 1.05 | 4.71 | 1.04 | 4.68 | 1.04 | 4.72 | 1.42 | 4.69 | 1.46 | 4.68 | 1.49 | 4.68 | 1.49 | 4.72 | 1.46 | 4.70 | 1.48 | 4.71 | 9.53 | 0.105 lean-core | 1.94 simdjson |  |
| twitter | 4.21 | 1.03 | 5.01 | 1.03 | 5.00 | 1.03 | 4.99 | 1.03 | 5.02 | 1.43 | 5.00 | 1.43 | 5.02 | 1.56 | 5.00 | 1.67 | 5.00 | 1.63 | 5.02 | 1.66 | 5.00 | 11.8 | 2.86 simdjson |  |  |
| citm_catalog | 3.10 | 1.03 | 3.32 | 1.04 | 3.33 | 1.03 | 3.29 | 1.03 | 3.33 | 1.51 | 3.31 | 1.59 | 3.30 | 1.58 | 3.32 | 1.58 | 3.31 | 1.55 | 3.32 | 1.59 | 3.30 | 8.79 | 2.27 simdjson |  |  |
| canada | 4.34 | 1.02 | 4.49 | 1.02 | 4.52 | 1.02 | 4.44 | 1.03 | 4.52 | 1.24 | 4.52 | 1.42 | 4.52 | 1.40 | 4.47 | 1.38 | 4.53 | 1.42 | 4.53 | 1.41 | 4.50 | 33.5 | 0.0299 lean-core | 1.08 simdjson |  |
| twitterescaped | 4.33 | 1.01 | 4.46 | 1.01 | 4.43 | 1.01 | 4.46 | 1.01 | 4.44 | 1.23 | 4.42 | 1.24 | 4.44 | 1.26 | 4.45 | 1.32 | 4.43 | 1.31 | 4.43 | 1.32 | 4.44 | 10.3 | 3.06 simdjson |  |  |
| gsoc-2018 | 7.92 | 1.01 | 8.51 | 1.01 | 8.51 | 1.01 | 8.54 | 0.998 | 8.54 | 1.05 | 8.47 | 1.05 | 8.54 | 1.08 | 8.51 | 1.11 | 8.51 | 1.10 | 8.53 | 1.11 | 8.52 | 19.2 | 1.31 simdjson |  |  |
| poet | 2.86 | 1.14 | 4.27 | 1.15 | 4.27 | 1.13 | 4.27 | 1.14 | 4.27 | 1.25 | 4.27 | 1.26 | 4.27 | 2.17 | 4.26 | 2.16 | 4.27 | 2.13 | 4.26 | 2.17 | 4.26 | 6.55 | 2.94 simdjson |  |  |
| lottie | 3.55 | 1.02 | 3.81 | 1.03 | 3.81 | 1.02 | 3.79 | 1.03 | 3.81 | 1.40 | 3.80 | 1.45 | 3.80 | 1.43 | 3.79 | 1.44 | 3.81 | 1.42 | 3.80 | 1.45 | 3.79 | 8.07 | 0.124 lean-core | 2.45 yyjson |  |
| github_events | 4.80 | 1.02 | 5.23 | 1.03 | 5.21 | 1.02 | 5.21 | 1.02 | 5.21 | 1.17 | 5.24 | 1.16 | 5.23 | 1.26 | 5.21 | 1.33 | 5.21 | 1.30 | 5.21 | 1.31 | 5.23 | 12.6 | 2.66 simdjson |  |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:typed-objects-document | ours:string-blocks-document | ours:names-length-document | ours:long-numbers-document | ours:digit-pairs-document | ours:direct-document | ours:flat-numbers-document | ours:checked-once-document | ours:small-texts-document | ours:name-hashes-document | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 370 | 371 | 370 | 368 | 370 | 370 | 371 | 371 | 370 | 370 | 381 | 674 | 600 | 478 |  | 182 |
| records | 215 | 222 | 226 | 225 | 224 | 226 | 223 | 224 | 225 | 225 | 227 | 758 | 653 | 379 | 85.3 p | 79.2 |
| orders | 227 | 235 | 239 | 238 | 238 | 237 | 237 | 238 | 238 | 238 | 254 | 732 | 680 | 401 |  | 88.6 |
| products | 253 | 263 | 276 | 275 | 274 | 272 | 275 | 275 | 275 | 274 | 293 | 895 | 785 | 470 |  | 62.0 |
| events | 294 | 304 | 307 | 304 | 307 | 303 | 304 | 304 | 305 | 307 | 324 | 881 | 796 | 532 |  | 84.4 |
| documents_100k | 168 | 175 | 178 | 178 | 178 | 180 | 178 | 177 | 174 | 178 | 182 | 1106 | 711 | 469 | 57.4 | 75.2 |
| size_1KB | 205 | 217 | 221 | 220 | 219 | 220 | 218 | 218 | 220 | 221 | 223 | 1288 | 1098 | 540 | 105 | 78.1 |
| size_100KB | 217 | 226 | 229 | 228 | 227 | 229 | 225 | 226 | 228 | 228 | 229 | 911 | 788 | 383 | 110 | 80.6 |
| size_10MB | 204 | 211 | 215 | 214 | 213 | 215 | 211 | 213 | 213 | 213 | 215 | 745 | 637 | 374 | 70.0 p | 74.5 |
| canada | 340 | 344 | 344 | 342 | 344 | 346 | 343 | 344 | 342 | 345 | 343 | 1474 | 1372 | 1007 |  | 15.3 |

| `read-typed` | string-blocks-document : typed-objects-document | names-length-document : typed-objects-document | long-numbers-document : typed-objects-document | digit-pairs-document : typed-objects-document | direct-document : typed-objects-document | flat-numbers-document : typed-objects-document | checked-once-document : typed-objects-document | small-texts-document : typed-objects-document | name-hashes-document : typed-objects-document | typed-checked-document : typed-objects-document | typed-checked-document : core | fastest : typed-checked-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1.00 | 1.00 | 0.996 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.03 | 2.10 | 1.77 simdjson |
| records | 1.03 | 1.05 | 1.04 | 1.04 | 1.05 | 1.03 | 1.04 | 1.04 | 1.04 | 1.05 | 2.87 | 3.34 simdjson |
| orders | 1.04 | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 | 1.12 | 2.87 | 2.88 simdjson |
| products | 1.04 | 1.09 | 1.09 | 1.09 | 1.08 | 1.09 | 1.09 | 1.09 | 1.08 | 1.16 | 4.71 | 3.06 simdjson |
| events | 1.03 | 1.04 | 1.03 | 1.05 | 1.03 | 1.03 | 1.03 | 1.04 | 1.04 | 1.10 | 3.83 | 2.72 simdjson |
| documents_100k | 1.04 | 1.06 | 1.06 | 1.06 | 1.07 | 1.06 | 1.05 | 1.04 | 1.06 | 1.08 | 2.42 | 6.09 simdjson |
| size_1KB | 1.06 | 1.08 | 1.07 | 1.07 | 1.07 | 1.06 | 1.06 | 1.07 | 1.08 | 1.09 | 2.86 | 5.77 simdjson |
| size_100KB | 1.04 | 1.06 | 1.05 | 1.05 | 1.06 | 1.04 | 1.04 | 1.05 | 1.05 | 1.06 | 2.84 | 3.97 simdjson |
| size_10MB | 1.03 | 1.05 | 1.05 | 1.04 | 1.05 | 1.04 | 1.04 | 1.04 | 1.05 | 1.06 | 2.89 | 3.46 simdjson |
| canada | 1.01 | 1.01 | 1.01 | 1.01 | 1.02 | 1.01 | 1.01 | 1.01 | 1.02 | 1.01 | 22.4 | 4.30 simdjson |

### `write`: write a tree compactly

| MB/s | ours:typed-objects-tree | ours:string-blocks-tree | ours:names-length-tree | ours:long-numbers-tree | ours:digit-pairs-tree | ours:direct-tree | ours:flat-numbers-tree | ours:checked-once-tree | ours:small-texts-tree | ours:name-hashes-tree | ours:typed-checked-tree | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 10810 | 10948 | 10907 | 10915 | 10919 | 10803 | 10978 | 10928 | 10816 | 10869 | 10977 | 8896 | 29651 | 4445 | 458 | 965 |
| strings_escapes | 239 | 239 | 239 | 237 | 240 | 249 | 240 | 252 | 249 | 239 | 239 | 558 | 545 | 534 | 222 | 187 |
| strings_unicode_escapes | 18041 | 17942 | 18006 | 18046 | 18056 | 17682 | 18001 | 17728 | 17706 | 17955 | 18009 | 25592 | 1314 | 9413 | 1401 | 2099 |
| strings_non_ascii | 6737 | 6699 | 6737 | 6684 | 6705 | 6847 | 6772 | 6822 | 6842 | 6766 | 6732 | 8326 | 26027 | 4070 | 819 | 879 |
| texts_lines | 451 | 452 | 452 | 451 | 452 | 469 | 461 | 468 | 471 | 452 | 461 | 2081 ~ | 2119 | 1729 ~ | 403 | 275 |
| texts_french | 7591 | 7727 | 7760 | 7725 | 7689 | 7815 | 7824 | 7749 | 7811 | 7693 | 7704 | 8375 | 26618 | 4083 | 354 | 892 |
| texts_short | 1146 | 1148 | 1150 | 1133 | 1162 | 1114 | 1146 | 1117 | 1124 | 1155 | 1144 | 1788 | 2301 | 1333 | 441 | 323 |
| whitespace | 3834 | 3834 | 3782 | 3806 | 3900 | 3860 | 3904 | 3796 | 3842 | 3810 | 3909 | 4827 | 8900 | 5697 | 2900 | 850 |
| small_containers | 201 | 201 | 200 | 202 | 200 | 196 | 199 | 199 | 193 | 198 | 199 | 351 | 598 | 262 | 83.1 | 54.0 |
| array_flat | 463 | 466 | 469 | 484 | 482 | 487 | 490 | 488 | 485 | 469 | 491 | 628 | 1743 | 787 | 401 | 104 ~ |
| object_flat | 1151 | 1152 | 1149 | 1192 | 1190 | 1159 | 1172 | 1134 | 1131 | 1146 | 1171 | 2354 | 4740 | 1029 | 354 | 164 |
| records | 599 | 597 | 599 | 604 | 615 | 617 | 628 | 621 | 619 | 617 | 625 | 1105 r | 1574 r | 863 r | 181 r | 131 |
| nested_100 | 202 | 201 | 202 | 202 | 204 | 199 | 201 | 199 | 198 | 199 | 201 | 982 ~ | 1518 | 182 | 61.0 | 73.3 |
| integers | 306 | 304 | 304 | 300 | 339 | 336 | 365 | 360 | 358 | 360 | 364 | 1060 | 2722 | 664 | 251 ~ | 57.1 |
| decimals_17 | 402 ~ | 401 ~ | 401 | 400 ~ | 496 | 528 | 531 | 538 | 549 | 525 | 539 | 1000 r | 1141 r | 1496 R | 83.0 r | 73.6 |
| exponents | 172 ~ | 175 | 184 | 183 | 185 | 187 | 188 | 182 | 184 | 184 | 189 | 592 r | 526 r | 580 R | 34.3 r | 0.593 |
| orders | 734 | 737 | 735 | 734 | 747 | 735 | 752 | 739 | 744 | 753 | 755 | 1378 r | 1791 r | 1015 r | 190 r | 172 |
| products | 750 | 754 | 756 | 752 | 794 | 783 | 790 | 781 | 797 | 788 | 790 | 1402 r | 1883 r | 1101 R | 194 r | 159 |
| events | 820 | 834 | 843 | 831 | 915 | 887 | 892 | 874 | 893 | 885 | 891 | 1825 r | 2739 r | 1040 R | 225 r | 216 |
| documents_100k | 482 | 484 | 492 | 496 | 497 | 493 | 506 | 501 | 496 | 498 | 492 | 655 r | 1316 r | 780 r | 57.7 r | 115 |
| size_1KB | 707 | 699 | 715 | 735 | 748 | 720 | 734 | 713 | 713 | 725 | 737 | 1462 r ~ | 2598 r | 1057 r | 141 r | 128 |
| size_100KB | 629 | 635 | 635 | 630 | 636 | 644 | 664 | 655 | 655 | 654 | 664 | 1269 r | 2069 r | 940 r | 181 r | 133 |
| size_10MB | 588 | 588 | 589 | 593 | 601 | 603 | 609 | 600 | 602 | 601 | 609 | 1007 r | 1564 r | 792 r | 178 r | 129 |
| twitter | 1680 | 1685 | 1695 | 1713 | 1713 | 1699 | 1744 | 1701 | 1733 | 1713 | 1738 | 4724 | 7762 | 2258 | 521 | 456 |
| citm_catalog | 2481 | 2494 | 2487 | 2483 | 2672 | 2681 | 2692 | 2686 | 2686 | 2669 | 2674 | 6401 | 12399 | 4630 | 811 | 626 |
| canada | 420 | 427 | 429 ~ | 425 | 557 | 552 | 559 | 551 | 562 | 558 | 562 | 1160 r | 1329 r | 1101 R ~ | 79.9 r | 76.5 |
| twitterescaped | 1493 | 1492 | 1499 | 1511 | 1518 | 1508 | 1550 | 1510 | 1529 | 1521 | 1541 | 4153 | 5300 | 2010 | 452 | 407 |
| gsoc-2018 | 1382 | 1380 | 1398 | 1402 | 1399 | 1396 | 1392 | 1387 | 1399 | 1396 | 1387 | 5801 | 4787 | 2891 | 390 | 347 |
| poet | 3896 | 3923 | 3921 | 3922 | 3940 | 3929 | 3975 | 3870 | 3865 | 3957 | 3965 | 5049 | 12707 | 2827 | 720 | 628 |
| lottie | 439 | 439 | 441 | 437 | 462 | 465 | 472 | 465 | 461 | 465 | 475 | 857 r | 1281 r | 648 r | 93.6 r | 71.8 |
| github_events | 1788 | 1784 | 1792 | 1795 | 1816 | 1821 | 1819 | 1819 | 1802 | 1793 | 1793 | 5315 | 8740 | 2216 | 477 | 471 |

| `write` | string-blocks-tree : typed-objects-tree | names-length-tree : typed-objects-tree | long-numbers-tree : typed-objects-tree | digit-pairs-tree : typed-objects-tree | direct-tree : typed-objects-tree | flat-numbers-tree : typed-objects-tree | checked-once-tree : typed-objects-tree | small-texts-tree : typed-objects-tree | name-hashes-tree : typed-objects-tree | typed-checked-tree : typed-objects-tree | typed-checked-tree : core | exact : typed-checked-tree | rounding : typed-checked-tree | text : typed-checked-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.01 | 1.01 | 1.01 | 1.01 | 0.999 | 1.02 | 1.01 | 1.00 | 1.01 | 1.02 | 11.4 | 2.70 yyjson |  |  |
| strings_escapes | 1.000 | 1.000 | 0.991 | 1.00 | 1.04 | 1.00 | 1.05 | 1.04 | 0.997 | 0.999 | 1.28 | 2.33 simdjson |  |  |
| strings_unicode_escapes | 0.995 | 0.998 | 1.00 | 1.00 | 0.980 | 0.998 | 0.983 | 0.981 | 0.995 | 0.998 | 8.58 | 1.42 simdjson |  |  |
| strings_non_ascii | 0.994 | 1.00 | 0.992 | 0.995 | 1.02 | 1.01 | 1.01 | 1.02 | 1.00 | 0.999 | 7.66 | 3.87 yyjson |  |  |
| texts_lines | 1.00 | 1.00 | 1.00 | 1.00 | 1.04 | 1.02 | 1.04 | 1.05 | 1.00 | 1.02 | 1.68 | 4.60 yyjson |  |  |
| texts_french | 1.02 | 1.02 | 1.02 | 1.01 | 1.03 | 1.03 | 1.02 | 1.03 | 1.01 | 1.01 | 8.64 | 3.45 yyjson |  |  |
| texts_short | 1.00 | 1.00 | 0.988 | 1.01 | 0.972 | 0.999 | 0.974 | 0.981 | 1.01 | 0.998 | 3.54 | 2.01 yyjson |  |  |
| whitespace | 1.00 | 0.987 | 0.993 | 1.02 | 1.01 | 1.02 | 0.990 | 1.00 | 0.994 | 1.02 | 4.60 | 2.28 yyjson |  |  |
| small_containers | 0.999 | 0.996 | 1.01 | 0.996 | 0.976 | 0.989 | 0.989 | 0.961 | 0.984 | 0.990 | 3.68 | 3.00 yyjson |  |  |
| array_flat | 1.01 | 1.01 | 1.05 | 1.04 | 1.05 | 1.06 | 1.05 | 1.05 | 1.01 | 1.06 | 4.70 | 3.55 yyjson |  |  |
| object_flat | 1.00 | 0.998 | 1.04 | 1.03 | 1.01 | 1.02 | 0.985 | 0.983 | 0.996 | 1.02 | 7.15 | 4.05 yyjson |  |  |
| records | 0.997 | 1.00 | 1.01 | 1.03 | 1.03 | 1.05 | 1.04 | 1.03 | 1.03 | 1.04 | 4.77 | 0.210 lean-core | 2.52 yyjson |  |
| nested_100 | 0.998 | 1.00 | 1.00 | 1.01 | 0.986 | 0.996 | 0.987 | 0.982 | 0.988 | 0.996 | 2.74 | 7.56 yyjson |  |  |
| integers | 0.992 | 0.992 | 0.979 | 1.11 | 1.10 | 1.19 | 1.18 | 1.17 | 1.18 | 1.19 | 6.37 | 7.49 yyjson |  |  |
| decimals_17 | 0.995 | 0.997 | 0.993 | 1.23 | 1.31 | 1.32 | 1.34 | 1.36 | 1.30 | 1.34 | 7.32 | 0.137 lean-core | 2.77 serde |  |
| exponents | 1.02 | 1.07 | 1.06 | 1.07 | 1.09 | 1.09 | 1.06 | 1.07 | 1.06 | 1.10 | 319 | 0.00313 lean-core | 3.13 simdjson |  |
| orders | 1.00 | 1.00 | 1.00 | 1.02 | 1.00 | 1.02 | 1.01 | 1.01 | 1.03 | 1.03 | 4.39 | 0.228 lean-core | 2.37 yyjson |  |
| products | 1.01 | 1.01 | 1.00 | 1.06 | 1.04 | 1.05 | 1.04 | 1.06 | 1.05 | 1.05 | 4.97 | 0.201 lean-core | 2.38 yyjson |  |
| events | 1.02 | 1.03 | 1.01 | 1.12 | 1.08 | 1.09 | 1.06 | 1.09 | 1.08 | 1.09 | 4.12 | 0.243 lean-core | 3.07 yyjson |  |
| documents_100k | 1.00 | 1.02 | 1.03 | 1.03 | 1.02 | 1.05 | 1.04 | 1.03 | 1.03 | 1.02 | 4.28 | 0.234 lean-core | 2.68 yyjson |  |
| size_1KB | 0.989 | 1.01 | 1.04 | 1.06 | 1.02 | 1.04 | 1.01 | 1.01 | 1.03 | 1.04 | 5.75 | 0.174 lean-core | 3.53 yyjson |  |
| size_100KB | 1.01 | 1.01 | 1.00 | 1.01 | 1.02 | 1.06 | 1.04 | 1.04 | 1.04 | 1.06 | 5.00 | 0.200 lean-core | 3.12 yyjson |  |
| size_10MB | 1.00 | 1.00 | 1.01 | 1.02 | 1.03 | 1.04 | 1.02 | 1.02 | 1.02 | 1.04 | 4.74 | 0.211 lean-core | 2.57 yyjson |  |
| twitter | 1.00 | 1.01 | 1.02 | 1.02 | 1.01 | 1.04 | 1.01 | 1.03 | 1.02 | 1.03 | 3.81 | 4.47 yyjson |  |  |
| citm_catalog | 1.01 | 1.00 | 1.00 | 1.08 | 1.08 | 1.09 | 1.08 | 1.08 | 1.08 | 1.08 | 4.27 | 4.64 yyjson |  |  |
| canada | 1.02 | 1.02 | 1.01 | 1.33 | 1.31 | 1.33 | 1.31 | 1.34 | 1.33 | 1.34 | 7.35 | 0.136 lean-core | 2.36 yyjson |  |
| twitterescaped | 0.999 | 1.00 | 1.01 | 1.02 | 1.01 | 1.04 | 1.01 | 1.02 | 1.02 | 1.03 | 3.79 | 3.44 yyjson |  |  |
| gsoc-2018 | 0.999 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.00 | 1.01 | 1.01 | 1.00 | 4.00 | 4.18 simdjson |  |  |
| poet | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.02 | 0.993 | 0.992 | 1.02 | 1.02 | 6.31 | 3.20 yyjson |  |  |
| lottie | 1.00 | 1.00 | 0.996 | 1.05 | 1.06 | 1.08 | 1.06 | 1.05 | 1.06 | 1.08 | 6.62 | 0.151 lean-core | 2.70 yyjson |  |
| github_events | 0.998 | 1.00 | 1.00 | 1.02 | 1.02 | 1.02 | 1.02 | 1.01 | 1.00 | 1.00 | 3.80 | 4.88 yyjson |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:typed-objects-document | ours:string-blocks-document | ours:names-length-document | ours:long-numbers-document | ours:digit-pairs-document | ours:direct-document | ours:flat-numbers-document | ours:checked-once-document | ours:small-texts-document | ours:name-hashes-document | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1294 | 1301 | 1309 | 1302 | 1311 | 1302 | 1292 | 1280 | 1293 | 1309 | 1299 | 2728 | 1310 | 1428 |  | 291 |
| records | 880 | 879 | 885 | 877 | 899 | 904 | 903 | 909 | 910 | 907 | 878 | 2102 | 990 | 1035 ~ | 138 | 68.3 |
| orders | 1013 | 1018 | 1022 | 1015 | 1043 | 1035 | 1032 | 1024 | 1034 | 1050 | 1029 | 2526 | 1153 | 1249 |  | 89.1 |
| products | 917 | 927 | 921 | 894 | 947 | 960 | 938 | 932 | 935 | 958 | 952 | 2310 | 1285 | 1256 |  | 77.9 |
| events | 1198 | 1209 | 1205 | 1180 | 1307 | 1307 | 1297 | 1285 | 1296 | 1292 | 1294 | 3317 | 1517 | 1433 |  | 126 |
| documents_100k | 645 | 646 | 669 | 653 | 667 | 682 | 672 | 680 | 681 | 686 | 665 | 1510 | 816 | 993 | 53.6 | 62.7 |
| size_1KB | 1113 | 1121 | 1149 | 1155 | 1140 | 1161 | 1132 | 1129 | 1146 | 1158 | 1138 | 3191 | 1401 | 1209 | 119 | 65.0 |
| size_100KB | 982 | 974 | 978 | 981 | 989 | 1006 | 994 | 999 | 1004 | 1006 | 973 | 3154 | 1166 | 1102 | 144 | 69.0 |
| size_10MB | 829 | 824 | 831 | 828 | 835 | 844 | 842 | 847 | 848 | 847 | 831 | 1709 | 890 | 1039 | 126 | 64.2 |
| canada | 451 | 441 | 449 | 445 | 508 | 510 | 502 | 503 | 506 | 502 | 506 | 1301 | 1097 | 1421 |  | 43.5 |

| `write-typed` | string-blocks-document : typed-objects-document | names-length-document : typed-objects-document | long-numbers-document : typed-objects-document | digit-pairs-document : typed-objects-document | direct-document : typed-objects-document | flat-numbers-document : typed-objects-document | checked-once-document : typed-objects-document | small-texts-document : typed-objects-document | name-hashes-document : typed-objects-document | typed-checked-document : typed-objects-document | typed-checked-document : core | fastest : typed-checked-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 0.998 | 0.989 | 0.999 | 1.01 | 1.00 | 4.47 | 2.10 simdjson |
| records | 0.999 | 1.01 | 0.996 | 1.02 | 1.03 | 1.03 | 1.03 | 1.03 | 1.03 | 0.998 | 12.9 | 2.39 simdjson |
| orders | 1.00 | 1.01 | 1.00 | 1.03 | 1.02 | 1.02 | 1.01 | 1.02 | 1.04 | 1.02 | 11.6 | 2.45 simdjson |
| products | 1.01 | 1.00 | 0.975 | 1.03 | 1.05 | 1.02 | 1.02 | 1.02 | 1.04 | 1.04 | 12.2 | 2.43 simdjson |
| events | 1.01 | 1.01 | 0.984 | 1.09 | 1.09 | 1.08 | 1.07 | 1.08 | 1.08 | 1.08 | 10.3 | 2.56 simdjson |
| documents_100k | 1.00 | 1.04 | 1.01 | 1.03 | 1.06 | 1.04 | 1.05 | 1.06 | 1.06 | 1.03 | 10.6 | 2.27 simdjson |
| size_1KB | 1.01 | 1.03 | 1.04 | 1.02 | 1.04 | 1.02 | 1.01 | 1.03 | 1.04 | 1.02 | 17.5 | 2.80 simdjson |
| size_100KB | 0.991 | 0.996 | 0.999 | 1.01 | 1.02 | 1.01 | 1.02 | 1.02 | 1.02 | 0.991 | 14.1 | 3.24 simdjson |
| size_10MB | 0.995 | 1.00 | 0.999 | 1.01 | 1.02 | 1.02 | 1.02 | 1.02 | 1.02 | 1.00 | 12.9 | 2.06 simdjson |
| canada | 0.978 | 0.994 | 0.986 | 1.13 | 1.13 | 1.11 | 1.12 | 1.12 | 1.11 | 1.12 | 11.6 | 2.81 serde |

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
| orders | 16,012 | 0 | 13,206 |
| products | 20,174 | 0 | 21,877 |
| events | 15,579 | 0 | 5,571 |
| documents_100k | 103,973 | 0 | 96,027 |
| size_1KB | 11 | 0 | 11 |
| size_100KB | 1,027 | 0 | 951 |
| size_10MB | 101,870 | 0 | 93,590 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |
| twitterescaped | 2,108 | 0 | 1 |
| lottie | 18,809 | 0 | 7,260 |
| github_events | 149 | 0 | 0 |

### Length of the output of `write`, for each byte of input

|  | ours:typed-objects-tree | ours:typed-objects-document | ours:string-blocks-tree | ours:string-blocks-document | ours:names-length-tree | ours:names-length-document | ours:long-numbers-tree | ours:long-numbers-document | ours:digit-pairs-tree | ours:digit-pairs-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:checked-once-tree | ours:checked-once-document | ours:small-texts-tree | ours:small-texts-document | ours:name-hashes-tree | ours:name-hashes-document | ours:typed-checked-tree | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| strings_escapes | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 | 0.98 | 0.98 | 0.98 | 1.27 |
| strings_unicode_escapes | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 |
| strings_non_ascii | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_lines | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_french | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_short | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| whitespace | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 |
| small_containers | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| array_flat | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| object_flat | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| nested_100 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.96 | 0.96 | 0.96 | 0.96 | 1.00 |
| exponents | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.04 | 1.01 | 1.37 | 1.05 | 8.49 |
| orders | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| products | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| events | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| documents_100k | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 |
| size_1KB | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| size_100KB | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| size_10MB | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| twitter | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.93 | 0.93 | 0.92 | 0.93 | 1.00 |
| twitterescaped | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 |
| gsoc-2018 | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| poet | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 |
| lottie | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| github_events | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:typed-objects-tree | ours:typed-objects-document | ours:string-blocks-tree | ours:string-blocks-document | ours:names-length-tree | ours:names-length-document | ours:long-numbers-tree | ours:long-numbers-document | ours:digit-pairs-tree | ours:digit-pairs-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:checked-once-tree | ours:checked-once-document | ours:small-texts-tree | ours:small-texts-document | ours:name-hashes-tree | ours:name-hashes-document | ours:typed-checked-tree | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.15 | 1.08 | 2.16 | 1.09 | 2.16 | 1.10 | 2.13 | 1.10 | 2.15 | 1.12 | 0.0328 | 1.08 | 0.0328 | 1.08 | 0.0328 | 1.11 | 0.0328 | 1.11 | 0.0328 | 1.11 | 0.0328 | 1.11 | 1.16 | 1.11 | 1.09 | 2.03 | 4.22 |
| strings_escapes | 2.16 | 1.11 | 2.14 | 1.09 | 2.14 | 1.11 | 2.17 | 1.09 | 2.13 | 1.10 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.11 | 1.08 | 1.08 | 1.08 | 1.10 | 1.08 | 1.10 | 1.18 | 1.13 | 0.961 | 2.01 | 3.16 |
| strings_unicode_escapes | 2.16 | 1.08 | 2.15 | 1.11 | 2.16 | 1.10 | 2.13 | 1.11 | 2.14 | 1.10 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.10 | 1.08 | 1.10 | 1.08 | 1.08 | 1.08 | 1.08 | 0.586 | 1.13 | 0.549 | 1.73 | 3.18 |
| strings_non_ascii | 2.16 | 1.08 | 2.15 | 1.10 | 2.16 | 1.08 | 2.15 | 1.09 | 2.15 | 1.12 | 1.08 | 1.08 | 1.08 | 1.12 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.37 | 1.12 | 1.16 | 4.61 | 3.18 |
| texts_lines | 2.13 | 1.08 | 2.13 | 1.09 | 2.16 | 1.10 | 2.14 | 1.11 | 2.15 | 1.11 | 1.08 | 1.10 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.11 | 1.08 | 1.08 | 1.15 | 1.12 | 1.09 | 2.07 | 3.18 |
| texts_french | 2.16 | 1.10 | 2.14 | 1.10 | 2.15 | 1.08 | 2.16 | 1.11 | 2.16 | 1.10 | 1.08 | 1.11 | 1.08 | 1.10 | 1.08 | 1.10 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.39 | 1.13 | 1.14 | 1.97 | 4.23 |
| texts_short | 4.26 | 1.10 | 4.24 | 1.12 | 4.25 | 1.09 | 4.26 | 1.12 | 4.25 | 1.11 | 3.18 | 1.12 | 3.18 | 1.11 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.10 | 3.18 | 1.10 | 3.02 | 1.95 | 4.10 | 4.13 | 6.32 |
| whitespace | 4.26 | 1.08 | 4.26 | 1.09 | 4.26 | 1.10 | 4.26 | 1.09 | 4.24 | 1.12 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 1.01 | 1.46 | 0.809 | 1.27 | 4.23 |
| small_containers | 15.8 | 3.18 | 15.8 | 3.20 | 15.8 | 3.21 | 15.8 | 3.19 | 15.8 | 3.20 | 8.42 | 3.19 | 8.42 | 3.19 | 8.42 | 3.18 | 8.42 | 3.19 | 8.42 | 3.18 | 8.42 | 3.18 | 10.8 | 8.51 | 48.1 | 22.5 | 22.1 |
| array_flat | 9.51 | 1.11 | 9.47 | 1.08 | 9.49 | 1.09 | 9.50 | 1.10 | 9.48 | 1.09 | 6.32 | 1.08 | 6.33 | 1.08 | 6.32 | 1.08 | 6.33 | 1.10 | 6.33 | 1.10 | 6.33 | 1.10 | 4.47 | 5.15 | 7.14 | 2.59 | 6.32 |
| object_flat | 10.6 | 0.0659 | 10.6 | 0.0577 | 10.6 | 0.0680 | 10.6 | 0.0577 | 10.6 | 0.0577 | 8.47 | 0.0330 | 8.47 | 0.0340 | 8.47 | 0.0340 | 7.42 | 0.0505 | 7.42 | 0.0340 | 7.41 | 0.0659 | 4.30 | 3.23 | 7.69 | 9.30 | 10.6 |
| records | 8.44 | 1.08 | 8.46 | 1.11 | 8.46 | 1.09 | 8.43 | 1.09 | 8.46 | 1.10 | 6.33 | 1.11 | 6.33 | 1.11 | 6.33 | 1.10 | 6.33 | 1.08 | 6.32 | 1.08 | 6.33 | 1.08 | 5.27 | 3.45 | 10.5 | 6.85 | 11.6 |
| nested_100 | 20.0 | 3.18 | 20.0 | 3.18 | 20.0 | 3.20 | 20.0 | 3.21 | 20.0 | 3.19 | 14.7 | 3.21 | 14.7 | 3.18 | 14.7 | 3.19 | 14.7 | 3.20 | 14.7 | 3.18 | 14.7 | 3.18 | 10.3 | 8.23 | 102 | 37.0 | 25.2 |
| integers | 13.7 | 1.08 | 13.7 | 1.10 | 13.7 | 1.11 | 13.7 | 1.11 | 13.7 | 1.11 | 10.5 | 1.08 | 7.37 | 1.10 | 7.37 | 1.08 | 7.37 | 1.08 | 7.37 | 1.08 | 7.37 | 1.10 | 6.23 | 5.12 | 7.09 | 8.42 | 10.5 |
| decimals_17 | 4.23 | 1.10 | 4.23 | 1.10 | 4.26 | 1.10 | 4.26 | 1.09 | 4.26 | 1.11 | 3.18 | 1.10 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 3.18 | 1.08 | 2.10 | 2.42 | 1.79 | 3.07 | 7.97 |
| exponents | 7.39 | 0.0655 | 7.41 | 0.0707 | 7.41 | 0.0655 | 7.41 | 0.0676 | 7.41 | 0.0676 | 5.28 | 0.0655 | 4.23 | 0.0655 | 4.23 | 0.0328 | 4.23 | 0.0502 | 4.23 | 0.0655 | 4.23 | 0.0328 | 3.71 | 3.52 | 4.31 | 4.95 | 12.3 |
| orders | 6.34 | 1.10 | 6.33 | 1.10 | 6.34 | 1.11 | 6.34 | 1.11 | 6.33 | 1.09 | 3.18 | 1.10 | 3.18 | 1.10 | 3.18 | 1.08 | 3.18 | 1.10 | 3.18 | 1.10 | 3.18 | 1.08 | 4.43 | 3.31 | 8.64 | 5.97 | 9.47 |
| products | 4.26 | 0.0328 | 4.25 | 0.0543 | 4.24 | 0.0655 | 4.25 | 0.0573 | 4.26 | 0.0338 | 3.18 | 0.0655 | 3.18 | 0.0328 | 3.18 | 0.0328 | 3.18 | 0.0328 | 3.18 | 0.0502 | 3.18 | 0.0491 | 4.07 | 3.36 | 7.18 | 4.57 | 8.59 |
| events | 5.29 | 0.0655 | 5.31 | 0.0553 | 5.29 | 0.0573 | 5.29 | 0.0676 | 5.30 | 0.0655 | 5.28 | 0.0348 | 3.18 | 0.0655 | 3.18 | 0.0328 | 3.18 | 0.0328 | 3.18 | 0.0328 | 3.18 | 0.0502 | 3.90 | 2.98 | 10.5 | 6.33 | 9.69 |
| size_10MB | 5.88 | 1.26 | 5.88 | 1.27 | 5.88 | 1.27 | 5.88 | 1.27 | 5.88 | 1.27 | 4.41 | 1.27 | 3.99 | 1.27 | 3.99 | 1.27 | 3.99 | 1.27 | 3.99 | 1.27 | 3.99 | 1.27 | 3.81 | 3.44 | 10.5 | 6.90 | 10.5 |
| twitter | 6.85 | 3.48 | 6.78 | 3.50 | 6.77 | 3.46 | 6.79 | 3.47 | 6.78 | 3.45 | 0.104 | 3.43 | 0.104 | 3.48 | 0.104 | 3.48 | 3.42 | 3.48 | 3.42 | 3.42 | 3.42 | 3.42 | 1.91 | 2.11 | 4.25 | 5.31 | 3.41 |
| citm_catalog | 2.47 | 2.50 | 2.49 | 2.49 | 2.47 | 2.51 | 2.48 | 2.51 | 2.51 | 2.51 | 1.25 | 2.47 | 1.25 | 2.50 | 1.25 | 2.47 | 1.25 | 2.50 | 1.25 | 2.47 | 1.25 | 2.47 | 2.33 | 1.72 | 5.04 | 4.03 | 3.68 |
| canada | 8.43 | 0.961 | 8.42 | 0.973 | 8.43 | 0.992 | 8.45 | 0.983 | 8.43 | 0.973 | 5.62 | 0.990 | 4.69 | 0.962 | 4.69 | 0.990 | 4.69 | 0.963 | 4.69 | 0.962 | 4.69 | 0.961 | 2.99 | 2.64 | 4.65 | 5.13 | 10.9 |
| twitterescaped | 7.69 | 0.178 | 7.61 | 0.138 | 7.60 | 0.117 | 7.58 | 0.153 | 7.57 | 0.157 | 3.85 | 0.117 | 0.117 | 0.120 | 0.117 | 0.233 | 3.85 | 0.117 | 3.85 | 0.117 | 3.85 | 0.117 | 2.17 | 2.13 | 4.79 | 2.92 | 3.87 |
| gsoc-2018 | 3.18 | 1.28 | 3.18 | 1.28 | 3.19 | 1.29 | 3.18 | 1.30 | 3.18 | 1.30 | 1.91 | 1.30 | 1.91 | 1.30 | 1.91 | 1.28 | 1.91 | 1.28 | 1.91 | 1.28 | 1.91 | 1.28 | 1.79 | 1.25 | 1.96 | 2.57 | 3.17 |
| poet | 3.01 | 1.21 | 3.01 | 1.23 | 3.01 | 1.23 | 3.02 | 1.22 | 3.01 | 1.21 | 2.41 | 1.21 | 2.41 | 1.23 | 2.41 | 1.21 | 2.41 | 1.22 | 2.41 | 1.21 | 2.41 | 1.21 | 1.91 | 1.36 | 3.02 | 3.63 | 4.20 |

### The first call of `read` in a process, in times of a later one

|  | ours:typed-objects-tree | ours:typed-objects-document | ours:string-blocks-tree | ours:string-blocks-document | ours:names-length-tree | ours:names-length-document | ours:long-numbers-tree | ours:long-numbers-document | ours:digit-pairs-tree | ours:digit-pairs-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:checked-once-tree | ours:checked-once-document | ours:small-texts-tree | ours:small-texts-document | ours:name-hashes-tree | ours:name-hashes-document | ours:typed-checked-tree | ours:typed-checked-document | simdjson | yyjson | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.71 | 3.18 | 1.69 | 3.34 | 1.71 | 3.19 | 1.70 | 3.21 | 1.73 | 3.19 | 1.05 | 3.15 | 1.04 | 3.27 | 1.08 | 3.26 | 1.05 | 3.17 | 1.05 | 3.18 | 1.05 | 3.26 | 3.43 | 1.94 | 2.43 | 1.84 | 1.10 |
| strings_escapes | 1.04 | 1.07 | 1.04 | 1.06 | 1.04 | 1.07 | 1.04 | 1.07 | 1.04 | 1.06 | 1.03 | 1.07 | 1.03 | 1.06 | 1.03 | 1.07 | 1.03 | 1.07 | 1.03 | 1.06 | 1.03 | 1.07 | 1.19 | 1.08 | 1.05 | 1.11 | 1.03 |
| strings_unicode_escapes | 1.05 | 1.12 | 1.06 | 1.12 | 1.05 | 1.12 | 1.05 | 1.13 | 1.05 | 1.13 | 1.04 | 1.12 | 1.04 | 1.13 | 1.04 | 1.15 | 1.03 | 1.13 | 1.04 | 1.13 | 1.03 | 1.13 | 1.17 | 1.25 | 1.06 | 1.31 | 1.03 |
| strings_non_ascii | 1.10 | 1.14 | 1.13 | 1.14 | 1.12 | 1.14 | 1.12 | 1.17 | 1.12 | 1.16 | 1.07 | 1.13 | 1.07 | 1.13 | 1.10 | 1.14 | 1.11 | 1.16 | 1.10 | 1.14 | 1.10 | 1.14 | 2.39 | 1.55 | 1.32 | 1.65 | 1.07 |
| texts_lines | 1.11 | 1.34 | 1.11 | 1.35 | 1.11 | 1.34 | 1.11 | 1.34 | 1.11 | 1.34 | 1.06 | 1.35 | 1.07 | 1.35 | 1.06 | 1.36 | 1.07 | 1.37 | 1.07 | 1.34 | 1.07 | 1.35 | 1.81 | 1.43 | 1.44 | 1.36 | 1.07 |
| texts_french | 1.08 | 1.17 | 1.08 | 1.17 | 1.08 | 1.18 | 1.08 | 1.18 | 1.09 | 1.18 | 1.06 | 1.18 | 1.05 | 1.18 | 1.09 | 1.18 | 1.08 | 1.17 | 1.08 | 1.17 | 1.09 | 1.17 | 2.22 | 1.31 | 1.25 | 1.34 | 1.10 |
| texts_short | 1.16 | 1.17 | 1.16 | 1.18 | 1.16 | 1.18 | 1.16 | 1.16 | 1.17 | 1.17 | 1.15 | 1.16 | 1.15 | 1.18 | 1.15 | 1.16 | 1.15 | 1.18 | 1.14 | 1.18 | 1.14 | 1.18 | 2.26 | 1.55 | 1.33 | 1.30 | 1.12 |
| whitespace | 1.53 | 1.21 | 1.54 | 1.21 | 1.55 | 1.21 | 1.55 | 1.21 | 1.54 | 1.23 | 1.56 | 1.21 | 1.55 | 1.22 | 1.54 | 1.21 | 1.56 | 1.21 | 1.54 | 1.24 | 1.57 | 1.21 | 1.62 | 1.77 | 1.21 | 1.39 | 1.13 |
| small_containers | 1.12 | 1.08 | 1.11 | 1.08 | 1.12 | 1.08 | 1.12 | 1.08 | 1.13 | 1.08 | 1.10 | 1.08 | 1.11 | 1.08 | 1.10 | 1.08 | 1.10 | 1.08 | 1.10 | 1.08 | 1.10 | 1.08 | 1.41 | 1.43 | 1.62 | 1.05 | 1.06 |
| array_flat | 1.24 | 1.07 | 1.23 | 1.07 | 1.24 | 1.07 | 1.24 | 1.06 | 1.24 | 1.06 | 1.27 | 1.07 | 1.27 | 1.07 | 1.27 | 1.07 | 1.28 | 1.07 | 1.28 | 1.07 | 1.28 | 1.07 | 1.33 | 1.65 | 1.40 | 1.28 | 1.09 |
| object_flat | 1.06 | 1.04 | 1.07 | 1.06 | 1.07 | 1.07 | 1.06 | 1.04 | 1.07 | 1.06 | 1.06 | 1.08 | 1.06 | 1.07 | 1.06 | 1.07 | 1.18 | 1.06 | 1.18 | 1.06 | 1.18 | 1.05 | 2.74 | 2.15 | 1.01 | 1.31 | 1.03 |
| records | 1.17 | 1.09 | 1.19 | 1.10 | 1.19 | 1.10 | 1.19 | 1.09 | 1.18 | 1.09 | 1.19 | 1.10 | 1.19 | 1.09 | 1.20 | 1.10 | 1.20 | 1.10 | 1.19 | 1.10 | 1.20 | 1.10 | 2.11 | 1.59 | 1.49 | 1.17 | 1.10 |
| nested_100 | 1.09 | 1.10 | 1.09 | 1.10 | 1.09 | 1.10 | 1.09 | 1.10 | 1.09 | 1.11 | 1.12 | 1.10 | 1.12 | 1.11 | 1.12 | 1.09 | 1.12 | 1.11 | 1.13 | 1.10 | 1.13 | 1.11 | 1.89 | 1.94 | 1.88 | 1.02 | 1.09 |
| integers | 1.21 | 1.06 | 1.20 | 1.06 | 1.20 | 1.06 | 1.20 | 1.06 | 1.20 | 1.06 | 1.18 | 1.06 | 1.18 | 1.06 | 1.18 | 1.06 | 1.17 | 1.06 | 1.17 | 1.06 | 1.17 | 1.06 | 1.41 | 1.54 | 1.40 | 1.14 | 1.09 |
| decimals_17 | 1.18 | 1.16 | 1.17 | 1.15 | 1.17 | 1.16 | 1.17 | 1.15 | 1.17 | 1.14 | 1.16 | 1.14 | 1.18 | 1.14 | 1.18 | 1.14 | 1.19 | 1.14 | 1.19 | 1.14 | 1.18 | 1.14 | 1.44 | 1.54 | 1.29 | 1.10 | 1.02 |
| exponents | 1.16 | 1.02 | 1.16 | 0.998 | 1.16 | 1.02 | 1.16 | 1.01 | 1.16 | 0.998 | 1.13 | 1.01 | 1.12 | 1.00 | 1.12 | 1.01 | 1.11 | 1.01 | 1.12 | 1.01 | 1.12 | 1.01 | 1.27 | 1.31 | 1.38 | 1.07 | 1.07 |
| orders | 1.14 | 1.11 | 1.14 | 1.13 | 1.15 | 1.13 | 1.15 | 1.13 | 1.15 | 1.13 | 1.10 | 1.13 | 1.10 | 1.13 | 1.10 | 1.12 | 1.10 | 1.13 | 1.10 | 1.14 | 1.10 | 1.12 | 2.06 | 1.64 | 1.47 | 1.16 | 1.10 |
| products | 1.10 | 1.03 | 1.11 | 1.03 | 1.11 | 1.05 | 1.12 | 1.02 | 1.11 | 1.04 | 1.11 | 1.04 | 1.11 | 1.03 | 1.12 | 1.03 | 1.13 | 1.03 | 1.12 | 1.03 | 1.13 | 1.03 | 2.10 | 1.70 | 1.40 | 1.19 | 1.07 |
| events | 1.14 | 1.02 | 1.14 | 1.02 | 1.15 | 1.03 | 1.14 | 1.03 | 1.14 | 1.02 | 1.19 | 1.01 | 1.12 | 1.03 | 1.13 | 1.02 | 1.13 | 1.02 | 1.13 | 1.02 | 1.13 | 1.02 | 2.20 | 1.72 | 1.64 | 1.19 | 1.11 |
| documents_100k | 1.02 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.00 | 1.01 | 1.00 | 1.01 | 1.000 | 1.01 | 1.00 | 1.01 | 1.00 | 1.00 | 1.01 | 1.01 | 1.00 | 1.00 | 1.00 |
| size_1KB | 3.71 | 5.17 | 3.79 | 7.12 | 3.60 | 6.04 | 3.56 | 6.16 | 3.64 | 6.11 | 4.11 | 6.40 | 4.13 | 6.38 | 4.52 | 6.69 | 4.15 | 6.32 | 4.17 | 6.72 | 4.15 | 6.70 | 31.8 | 20.0 | 4.62 | 2.77 | 2.35 |
| size_100KB | 1.49 | 1.07 | 1.49 | 1.09 | 1.49 | 1.08 | 1.49 | 1.09 | 1.50 | 1.08 | 1.12 | 1.09 | 1.11 | 1.09 | 1.13 | 1.10 | 1.13 | 1.09 | 1.13 | 1.08 | 1.13 | 1.09 | 2.70 | 3.07 | 1.44 | 1.34 | 1.06 |
| size_10MB | 1.08 | 1.10 | 1.08 | 1.11 | 1.08 | 1.11 | 1.08 | 1.11 | 1.08 | 1.11 | 1.07 | 1.10 | 1.07 | 1.10 | 1.07 | 1.10 | 1.07 | 1.11 | 1.07 | 1.11 | 1.07 | 1.11 | 1.66 | 1.43 | 1.44 | 1.03 | 1.05 |
| twitter | 1.26 | 1.56 | 1.26 | 1.69 | 1.26 | 1.68 | 1.26 | 1.68 | 1.26 | 1.69 | 1.11 | 1.71 | 1.09 | 1.70 | 1.12 | 1.69 | 1.32 | 1.72 | 1.33 | 1.67 | 1.33 | 1.69 | 3.15 | 2.87 | 1.18 | 1.32 | 1.09 |
| citm_catalog | 1.12 | 1.27 | 1.13 | 1.30 | 1.14 | 1.29 | 1.13 | 1.30 | 1.13 | 1.30 | 1.07 | 1.29 | 1.06 | 1.28 | 1.07 | 1.30 | 1.06 | 1.29 | 1.07 | 1.29 | 1.06 | 1.29 | 2.78 | 2.28 | 1.81 | 1.21 | 1.11 |
| canada | 1.28 | 1.16 | 1.29 | 1.15 | 1.28 | 1.17 | 1.28 | 1.17 | 1.28 | 1.17 | 1.23 | 1.16 | 1.23 | 1.18 | 1.21 | 1.18 | 1.22 | 1.16 | 1.21 | 1.17 | 1.22 | 1.17 | 1.60 | 1.60 | 1.48 | 1.16 | 1.05 |
| twitterescaped | 1.23 | 1.08 | 1.24 | 1.08 | 1.24 | 1.07 | 1.22 | 1.09 | 1.23 | 1.07 | 1.20 | 1.06 | 1.09 | 1.07 | 1.09 | 1.07 | 1.23 | 1.07 | 1.23 | 1.06 | 1.23 | 1.08 | 2.61 | 2.31 | 1.17 | 1.29 | 1.08 |
| gsoc-2018 | 1.19 | 1.58 | 1.20 | 1.67 | 1.18 | 1.64 | 1.19 | 1.66 | 1.18 | 1.65 | 1.13 | 1.64 | 1.13 | 1.65 | 1.14 | 1.64 | 1.14 | 1.63 | 1.14 | 1.64 | 1.15 | 1.65 | 2.61 | 1.61 | 1.43 | 1.39 | 1.09 |
| poet | 1.13 | 1.14 | 1.15 | 1.21 | 1.14 | 1.21 | 1.15 | 1.22 | 1.14 | 1.21 | 1.13 | 1.21 | 1.13 | 1.20 | 1.23 | 1.19 | 1.22 | 1.21 | 1.22 | 1.21 | 1.23 | 1.21 | 2.26 | 1.91 | 1.52 | 1.30 | 1.12 |
| lottie | 1.15 | 1.04 | 1.16 | 1.05 | 1.15 | 1.04 | 1.15 | 1.04 | 1.16 | 1.05 | 1.22 | 1.05 | 1.23 | 1.05 | 1.22 | 1.05 | 1.23 | 1.05 | 1.24 | 1.04 | 1.23 | 1.04 | 2.34 | 2.53 | 1.59 | 1.28 | 1.13 |
| github_events | 1.50 | 1.69 | 1.54 | 1.86 | 1.52 | 1.80 | 1.50 | 1.80 | 1.60 | 1.79 | 1.63 | 1.81 | 1.56 | 1.81 | 1.69 | 1.84 | 1.64 | 1.77 | 1.64 | 1.79 | 1.61 | 1.81 | 4.95 | 3.86 | 1.35 | 1.66 | 1.18 |
