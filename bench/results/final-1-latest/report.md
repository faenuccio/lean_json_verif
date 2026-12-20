# Benchmark results: final-1-latest (final run)

Started 2026-12-20T14:27:46+01:00, finished 2026-12-20T15:45:08+01:00. Suite at commit `e018732a4d11c148`.

Measured by:

```
bench/bench.py run --final --name final-1-latest --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries ours:c-routines-tree ours:c-routines-document ours:c-routines-lean-tree ours:c-routines-lean-document lean-core serde yyjson simdjson python rapidjson nlohmann
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 259 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 323 texts equal; 420 texts and trees equal after rounding to the nearest; 29 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 2 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), products (read), products (read-typed), products (write), products (write-typed), events (read), events (read-typed), events (write), events (write-typed), canada (read), canada (read-typed), canada (write), canada (write-typed)
  * rapidjson, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), products (read), products (write), events (read), events (write), canada (read), canada (read-typed), canada (write), canada (write-typed)
  * lean-core, WRONG: products (write-typed), events (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 7 of 774 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 5 of 902 (python: 5).
* Processes measured: 3998; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.5).
* Frequency while measuring: 2071 to 2100 MHz, median 2100. Temperature: 22 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:c-routines-tree | leanprover/lean4:v4.37.0 | `147f3b6daf` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:c-routines-document | leanprover/lean4:v4.37.0 | `147f3b6daf` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:c-routines-lean-tree | leanprover/lean4:v4.37.0 | `147f3b6daf` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:c-routines-lean-document | leanprover/lean4:v4.37.0 | `147f3b6daf` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| rapidjson | master | `297637bc0a` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DRAPIDJSON_SSE42 |
| nlohmann | 3.12.0 | `55f93686c0` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread |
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

`node, cold first call` and `jackson, cold first call`: Node and the JVM compile code while it runs, and their result is that of warm
calls; this column is the first call of each process, before any warm-up (the start of the process is not in it), the median over the
processes. It is context only, and not used elsewhere.

### `read`: read into a generic tree, and free it

| MB/s | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 3364 | 9008 | 1461 | 9122 | 5165 | 1779 | 4988 | 136 | 3143 | 712 | 138 |
| strings_escapes | 66.1 | 255 | 66.3 | 255 | 404 | 140 | 199 | 75.7 | 121 | 81.8 | 57.6 |
| strings_unicode_escapes | 89.3 | 576 | 89.3 | 575 | 564 | 440 | 179 | 114 | 196 | 282 | 44.8 |
| strings_non_ascii | 386 | 591 ~ | 366 | 589 | 2791 | 1039 | 4115 | 130 | 603 | 376 | 116 |
| texts_lines | 276 | 1456 | 276 | 1454 | 1583 | 825 | 776 | 129 | 932 | 319 | 120 |
| texts_french | 419 | 683 | 285 | 683 | 2807 | 540 | 3974 | 123 | 405 | 290 | 86.3 |
| texts_short | 272 | 747 | 191 | 744 | 1438 | 709 | 395 | 81.4 | 201 | 207 p | 84.9 |
| whitespace | 827 | 917 t | 828 | 918 t | 1982 | 1021 | 771 | 208 ~ | 566 | 488 | 153 |
| small_containers | 49.4 | 98.8 t | 49.9 | 98.7 t | 159 | 184 | 108 | 20.5 | 35.1 | 19.1 p | 24.7 |
| array_flat | 192 | 241 | 195 | 241 | 320 | 410 | 236 | 80.4 | 175 | 204 | 50.6 |
| object_flat | 131 | 655 | 87.7 | 657 | 1478 | 1121 | 360 | 18.9 | 28.5 | 72.7 | 14.5 |
| records | 148 | 370 t | 125 | 370 t | 724 r | 553 r | 239 r | 43.2 r | 87.3 r | 67.9 r | 41.4 |
| nested_100 | 48.3 | 132 t | 48.9 | 132 t | 364 | 423 | 97.9 | 24.5 | 24.9 | 13.7 p | 29.1 |
| integers | 95.5 | 238 t | 94.4 | 232 t | 279 | 342 | 198 | 52.6 | 160 | 56.3 p | 44.1 |
| decimals_17 | 245 | 596 t | 229 | 595 t | 698 r | 622 r | 402 R | 55.9 r | 323 R | 56.6 r | 18.7 |
| exponents | 116 | 268 t | 116 | 262 t | 275 r | 289 r | 267 R | 27.2 r | 210 R | 24.8 r | 16.3 |
| orders | 134 | 464 t | 117 | 460 t | 811 r | 577 r | 260 r | 48.5 r | 91.6 r | 65.8 r | 45.9 |
| products | 173 | 571 t | 149 | 570 t | 871 r | 635 r | 284 R | 48.0 r | 92.1 R | 70.3 r | 35.5 |
| events | 180 | 563 t | 152 | 559 t | 970 r | 726 r | 322 R | 53.4 r | 114 R | 71.1 r | 46.4 |
| documents_100k | 87.6 | 231 t | 68.3 | 232 t | 657 r | 513 r | 161 r | 44.5 r | 116 r | 33.9 r | 39.3 |
| size_1KB | 141 | 341 t ~ | 118 | 338 t | 946 r | 1006 r | 294 r | 49.2 r | 108 r | 75.7 r | 41.2 |
| size_100KB | 154 | 359 t | 130 | 360 t | 844 r | 908 r | 252 r | 45.1 r | 86.6 r | 83.9 r | 42.1 |
| size_10MB | 143 | 368 t | 121 | 367 t | 717 r | 566 r | 237 r | 41.2 r | 84.7 r | 58.1 r p | 40.2 |
| twitter | 299 | 796 t | 275 | 798 t | 2314 | 1632 | 390 | 80.5 | 146 | 109 | 67.9 |
| citm_catalog | 532 | 1051 t | 522 | 1053 t | 2400 | 1644 | 978 | 116 | 309 | 142 | 120 |
| canada | 208 | 647 t | 198 | 644 t | 695 r | 643 r | 461 R | 46.0 r | 205 R | 53.1 r | 19.2 |
| twitterescaped | 152 | 490 t | 143 | 494 t | 1524 | 1158 | 295 | 72.8 | 128 | 156 | 47.8 |
| gsoc-2018 | 408 | 2139 | 368 | 2145 | 2802 | 1339 | 1088 | 114 | 509 | 316 | 113 |
| poet | 398 | 755 | 383 | 753 | 2234 | 1926 | 1297 | 121 | 315 | 225 | 116 |
| lottie | 91.8 | 224 t | 86.4 | 224 t | 459 r | 552 r | 196 r | 31.1 r | 56.8 r | 45.6 r | 27.7 |
| github_events | 351 | 1022 t | 269 | 1016 t | 2711 | 1747 | 629 | 81.4 | 181 | 186 | 80.8 |

| `read` | c-routines-document (t) : c-routines-tree | c-routines-lean-tree : c-routines-tree | c-routines-lean-document (t) : c-routines-tree | c-routines-lean-document (t) : core | exact : c-routines-lean-document (t) | rounding : c-routines-lean-document (t) | text : c-routines-lean-document (t) |
| --- | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.68 | 0.434 | 2.71 | 65.9 | 0.566 simdjson |  |  |
| strings_escapes | 3.85 | 1.00 | 3.85 | 4.42 | 1.59 simdjson |  |  |
| strings_unicode_escapes | 6.45 | 1.000 | 6.44 | 12.8 | 0.982 simdjson |  |  |
| strings_non_ascii | 1.53 | 0.950 | 1.53 | 5.09 | 6.99 rapidjson |  |  |
| texts_lines | 5.27 | 0.999 | 5.26 | 12.1 | 1.09 simdjson |  |  |
| texts_french | 1.63 | 0.680 | 1.63 | 7.92 | 5.82 rapidjson |  |  |
| texts_short | 2.74 | 0.701 | 2.73 | 8.77 | 1.93 simdjson |  |  |
| whitespace | 1.11 | 1.00 | 1.11 | 6.00 | 2.16 simdjson |  |  |
| small_containers | 2.00 | 1.01 | 2.00 | 3.99 | 1.86 yyjson |  |  |
| array_flat | 1.25 | 1.01 | 1.25 | 4.77 | 1.70 yyjson |  |  |
| object_flat | 4.99 | 0.668 | 5.01 | 45.2 | 2.25 simdjson |  |  |
| records | 2.50 | 0.845 | 2.49 | 8.94 | 0.112 lean-core | 1.96 simdjson |  |
| nested_100 | 2.73 | 1.01 | 2.74 | 4.55 | 3.20 yyjson |  |  |
| integers | 2.49 | 0.988 | 2.43 | 5.27 | 1.47 yyjson |  |  |
| decimals_17 | 2.43 | 0.934 | 2.42 | 31.7 | 0.0315 lean-core | 1.17 simdjson |  |
| exponents | 2.30 | 0.999 | 2.25 | 16.0 | 0.0623 lean-core | 1.10 yyjson |  |
| orders | 3.46 | 0.874 | 3.43 | 10.0 | 0.0998 lean-core | 1.76 simdjson |  |
| products | 3.30 | 0.863 | 3.30 | 16.0 | 0.0623 lean-core | 1.53 simdjson |  |
| events | 3.13 | 0.844 | 3.11 | 12.1 | 0.0829 lean-core | 1.74 simdjson |  |
| documents_100k | 2.64 | 0.780 | 2.64 | 5.89 | 0.170 lean-core | 2.84 simdjson |  |
| size_1KB | 2.41 | 0.832 | 2.39 | 8.19 | 0.122 lean-core | 2.98 yyjson |  |
| size_100KB | 2.34 | 0.849 | 2.34 | 8.54 | 0.117 lean-core | 2.52 yyjson |  |
| size_10MB | 2.57 | 0.845 | 2.57 | 9.14 | 0.109 lean-core | 1.95 simdjson |  |
| twitter | 2.66 | 0.917 | 2.67 | 11.8 | 2.90 simdjson |  |  |
| citm_catalog | 1.98 | 0.981 | 1.98 | 8.81 | 2.28 simdjson |  |  |
| canada | 3.11 | 0.951 | 3.10 | 33.5 | 0.0298 lean-core | 1.08 simdjson |  |
| twitterescaped | 3.24 | 0.943 | 3.26 | 10.3 | 3.09 simdjson |  |  |
| gsoc-2018 | 5.25 | 0.904 | 5.26 | 19.0 | 1.31 simdjson |  |  |
| poet | 1.90 | 0.961 | 1.89 | 6.49 | 2.97 simdjson |  |  |
| lottie | 2.44 | 0.941 | 2.44 | 8.09 | 0.124 lean-core | 2.47 yyjson |  |
| github_events | 2.91 | 0.767 | 2.89 | 12.6 | 2.67 simdjson |  |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:c-routines-document | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 314 | 208 | 296 | 263 |  |  | 210 |  | 79.2 |
| records | 203 | 169 | 333 | 287 | 150 | 37.2 | 167 | 38.2 | 35.0 |
| orders | 123 | 111 | 321 | 301 |  |  | 175 |  | 38.9 |
| products | 142 | 127 | 392 | 342 |  |  | 206 |  | 27.3 |
| events | 162 | 141 | 386 | 348 |  |  | 232 |  | 37.0 |
| documents_100k | 153 | 139 | 485 | 313 | 120 | 38.8 | 205 | 25.0 | 32.8 |
| size_1KB | 240 | 184 | 567 | 487 | 186 | 41.9 | 237 | 46.0 | 34.3 |
| size_100KB | 212 | 176 | 400 | 346 | 156 | 38.5 | 167 | 47.7 | 35.3 |
| size_10MB | 200 | 166 | 341 | 294 | 149 | 35.6 ~ | 167 | 34.4 | 34.1 |
| canada | 197 | 194 | 648 | 600 | 444 | 45.5 | 439 |  | 6.70 |

| `read-typed` | c-routines-lean-document : c-routines-document | c-routines-lean-document : core | fastest : c-routines-lean-document |
| --- | --: | --: | --: |
| texts_short | 0.663 | 2.63 | 1.42 simdjson |
| records | 0.833 | 4.82 | 1.97 simdjson |
| orders | 0.903 | 2.86 | 2.89 simdjson |
| products | 0.897 | 4.65 | 3.08 simdjson |
| events | 0.870 | 3.80 | 2.74 simdjson |
| documents_100k | 0.909 | 4.22 | 3.50 simdjson |
| size_1KB | 0.767 | 5.38 | 3.08 simdjson |
| size_100KB | 0.832 | 4.99 | 2.27 simdjson |
| size_10MB | 0.830 | 4.87 | 2.05 simdjson |
| canada | 0.982 | 28.9 | 3.34 simdjson |

### `write`: write a tree compactly

| MB/s | ours:c-routines-tree | ours:c-routines-lean-tree | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 5070 | 4722 | 3887 | 12890 | 5903 | 155 | 1916 | 200 | 422 |
| strings_escapes | 110 | 105 | 243 | 240 | 213 | 105 | 236 | 97.9 | 82.5 |
| strings_unicode_escapes | 7740 | 7855 | 11164 | 570 | 8249 | 371 | 4209 | 622 | 919 |
| strings_non_ascii | 3036 | 2952 | 3668 | 11444 | 4091 | 273 | 1807 | 359 | 385 |
| texts_lines | 207 | 199 | 911 | 931 | 788 | 152 | 804 | 177 | 121 |
| texts_french | 3528 | 3320 | 3662 | 11646 | 4108 | 144 | 1795 | 155 | 391 |
| texts_short | 498 | 503 | 787 | 1016 | 466 | 239 | 590 | 193 | 147 |
| whitespace | 1703 | 1661 | 2107 | 3914 | 2166 | 1948 | 2508 | 1268 | 376 |
| small_containers | 88.5 | 87.8 | 155 | 266 | 131 | 113 | 142 | 36.8 | 23.9 |
| array_flat | 213 | 204 | 274 | 755 ~ | 249 | 222 | 349 | 177 | 45.5 |
| object_flat | 501 | 515 | 1031 | 2079 | 481 | 141 | 470 | 155 | 73.4 |
| records | 271 | 269 | 484 r | 690 r | 240 r | 163 r | 393 r | 79.6 r | 58.0 |
| nested_100 | 95.3 | 94.4 | 434 | 672 | 146 | 119 | 106 | 27.3 | 32.6 |
| integers | 160 | 160 | 466 | 1194 | 285 | 205 | 294 | 110 | 25.0 |
| decimals_17 | 450 | 275 | 438 r | 501 r | 156 R | 172 r | 652 R | 36.6 r | 32.4 |
| exponents | 82.4 | 84.8 | 259 r | 231 r | 86.6 R | 94.8 r | 253 R | 15.0 r | 0.259 |
| orders | 330 | 330 | 607 r | 788 r | 259 r | 159 r | 461 r | 83.6 r | 76.9 |
| products | 369 | 357 | 617 r | 827 r | 278 R | 161 r | 488 R | 84.9 r | 70.8 |
| events | 444 | 410 | 804 r | 1205 r | 298 R | 197 r | 492 R | 98.8 r | 95.4 |
| documents_100k | 221 | 217 | 337 r | 609 r | 226 r | 126 r | 371 r | 25.4 r | 50.6 |
| size_1KB | 313 | 314 | 641 r | 1143 r | 245 r | 173 r | 464 r | 61.2 r | 55.7 |
| size_100KB | 289 | 286 | 556 r | 913 r | 238 r | 166 r | 414 r | 78.6 r | 58.3 |
| size_10MB | 271 | 268 | 453 r | 694 r | 235 r | 162 r | 382 r | 78.9 r | 57.7 |
| twitter | 770 | 755 | 2064 | 3413 | 550 | 328 | 987 | 228 | 200 |
| citm_catalog | 1322 | 1240 | 2874 | 5443 | 1192 | 826 | 2016 | 358 | 269 |
| canada | 428 | 282 | 509 r | 582 r | 187 R | 188 r | 491 R | 35.1 r | 33.6 |
| twitterescaped | 682 | 670 | 1846 | 2317 | 491 | 293 | 879 | 198 | 177 |
| gsoc-2018 | 613 | 610 | 2550 | 2100 | 1342 | 172 | 1271 | 172 | 154 |
| poet | 1734 | 1737 | 2244 | 5608 | 1373 | 374 | 1254 | 318 | 277 |
| lottie | 209 | 206 | 379 r | 560 r | 160 r | 151 r | 283 r | 41.2 r | 31.3 |
| github_events | 808 | 788 | 2332 | 3848 | 636 | 299 | 974 | 208 | 206 |

| `write` | c-routines-lean-tree : c-routines-tree | c-routines-lean-tree : core | exact : c-routines-lean-tree | rounding : c-routines-lean-tree | text : c-routines-lean-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.931 | 11.2 | 2.73 yyjson |  |  |
| strings_escapes | 0.947 | 1.27 | 2.32 simdjson |  |  |
| strings_unicode_escapes | 1.01 | 8.55 | 1.42 simdjson |  |  |
| strings_non_ascii | 0.972 | 7.66 | 3.88 yyjson |  |  |
| texts_lines | 0.960 | 1.64 | 4.69 yyjson |  |  |
| texts_french | 0.941 | 8.49 | 3.51 yyjson |  |  |
| texts_short | 1.01 | 3.44 | 2.02 yyjson |  |  |
| whitespace | 0.975 | 4.41 | 2.36 yyjson |  |  |
| small_containers | 0.992 | 3.67 | 3.03 yyjson |  |  |
| array_flat | 0.954 | 4.48 | 3.71 yyjson |  |  |
| object_flat | 1.03 | 7.01 | 4.04 yyjson |  |  |
| records | 0.993 | 4.64 | 0.215 lean-core | 2.56 yyjson |  |
| nested_100 | 0.990 | 2.90 | 7.11 yyjson |  |  |
| integers | 1.00 | 6.40 | 7.48 yyjson |  |  |
| decimals_17 | 0.611 | 8.48 | 0.118 lean-core | 2.37 serde |  |
| exponents | 1.03 | 327 | 0.00306 lean-core | 3.05 simdjson |  |
| orders | 1.000 | 4.29 | 0.233 lean-core | 2.39 yyjson |  |
| products | 0.969 | 5.05 | 0.198 lean-core | 2.31 yyjson |  |
| events | 0.924 | 4.30 | 0.233 lean-core | 2.94 yyjson |  |
| documents_100k | 0.980 | 4.29 | 0.233 lean-core | 2.81 yyjson |  |
| size_1KB | 1.00 | 5.63 | 0.178 lean-core | 3.64 yyjson |  |
| size_100KB | 0.987 | 4.90 | 0.204 lean-core | 3.20 yyjson |  |
| size_10MB | 0.989 | 4.64 | 0.215 lean-core | 2.59 yyjson |  |
| twitter | 0.980 | 3.78 | 4.52 yyjson |  |  |
| citm_catalog | 0.938 | 4.61 | 4.39 yyjson |  |  |
| canada | 0.659 | 8.39 | 0.119 lean-core | 2.06 yyjson |  |
| twitterescaped | 0.982 | 3.78 | 3.46 yyjson |  |  |
| gsoc-2018 | 0.995 | 3.96 | 4.18 simdjson |  |  |
| poet | 1.00 | 6.26 | 3.23 yyjson |  |  |
| lottie | 0.987 | 6.58 | 0.152 lean-core | 2.72 yyjson |  |
| github_events | 0.976 | 3.82 | 4.88 yyjson |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:c-routines-document | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 571 | 579 | 1196 | 574 |  |  | 638 |  | 127 |
| records | 384 | 381 | 921 | 437 | 271 | 54.6 | 455 ~ | 60.3 | 30.4 |
| orders | 446 | 443 | 1105 | 504 |  |  | 549 |  | 39.3 |
| products | 462 | 433 | 1003 | 561 |  |  | 552 |  | 34.4 |
| events | 679 | 617 | 1453 | 663 |  |  | 630 |  | 55.8 |
| documents_100k | 291 | 286 | 670 | 357 | 263 | 63.8 | 440 | 23.5 | 27.7 |
| size_1KB | 494 | 491 | 1397 | 613 | 272 | 67.5 | 532 ~ | 51.7 | 28.6 |
| size_100KB | 424 | 421 | 1396 | 513 | 273 | 57.6 | 485 | 63.4 | 30.3 |
| size_10MB | 374 | 370 | 792 | 441 | 262 | 50.9 | 459 | 58.8 | 29.3 |
| canada | 345 | 246 | 570 | 481 | 200 | 117 | 623 |  | 19.0 |

| `write-typed` | c-routines-lean-document : c-routines-document | c-routines-lean-document : core | fastest : c-routines-lean-document |
| --- | --: | --: | --: |
| texts_short | 1.01 | 4.58 | 2.07 simdjson |
| records | 0.992 | 12.5 | 2.42 simdjson |
| orders | 0.991 | 11.3 | 2.50 simdjson |
| products | 0.937 | 12.6 | 2.32 simdjson |
| events | 0.909 | 11.1 | 2.35 simdjson |
| documents_100k | 0.983 | 10.3 | 2.34 simdjson |
| size_1KB | 0.994 | 17.2 | 2.85 simdjson |
| size_100KB | 0.994 | 13.9 | 3.32 simdjson |
| size_10MB | 0.990 | 12.6 | 2.14 simdjson |
| canada | 0.714 | 13.0 | 2.53 serde |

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

|  | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| strings_escapes | 0.98 |  | 0.98 |  | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 1.27 |
| strings_unicode_escapes | 0.40 |  | 0.40 |  | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 |
| strings_non_ascii | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_lines | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_french | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_short | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| whitespace | 0.09 |  | 0.09 |  | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 |
| small_containers | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| array_flat | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| object_flat | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| nested_100 | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 |  | 1.00 |  | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 1.00 |
| exponents | 1.06 |  | 1.06 |  | 1.04 | 1.01 | 1.33 | 1.05 | 1.37 | 1.05 | 8.49 |
| orders | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| products | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| events | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| documents_100k | 0.99 |  | 0.99 |  | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 |
| size_1KB | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| size_100KB | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| size_10MB | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| twitter | 0.74 |  | 0.74 |  | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 |  | 0.29 |  | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 |  | 1.00 |  | 0.93 | 0.93 | 0.91 | 0.93 | 0.92 | 0.93 | 1.00 |
| twitterescaped | 0.83 |  | 0.83 |  | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 |
| gsoc-2018 | 0.92 |  | 0.92 |  | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| poet | 0.94 |  | 0.94 |  | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 |
| lottie | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| github_events | 0.82 |  | 0.82 |  | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.08 | 1.11 | 1.08 | 1.12 | 1.12 | 1.11 | 1.12 | 1.11 | 1.12 | 2.03 | 4.22 |
| strings_escapes | 1.08 | 1.12 | 1.08 | 1.11 | 1.24 | 1.17 | 0.999 | 1.05 | 0.961 | 1.96 | 3.18 |
| strings_unicode_escapes | 1.08 | 1.12 | 1.08 | 1.12 | 0.573 | 1.12 | 0.573 | 0.598 | 0.541 | 1.73 | 3.18 |
| strings_non_ascii | 1.08 | 1.11 | 1.08 | 1.11 | 2.53 | 1.13 | 1.16 | 1.24 | 1.18 | 4.81 | 3.19 |
| texts_lines | 1.08 | 1.11 | 1.08 | 1.11 | 1.79 | 1.12 | 1.09 | 1.14 | 1.09 | 2.08 | 3.18 |
| texts_french | 1.08 | 1.12 | 1.08 | 1.11 | 1.64 | 1.13 | 1.16 | 1.23 | 1.14 | 1.97 | 4.23 |
| texts_short | 3.18 | 1.11 | 3.18 | 1.12 | 2.86 | 2.35 | 2.31 | 4.49 | 4.15 | 4.10 | 6.33 |
| whitespace | 3.18 | 1.12 | 3.18 | 1.11 | 1.52 | 1.46 | 0.793 | 0.952 | 0.825 | 1.27 | 4.23 |
| small_containers | 8.42 | 3.21 | 8.42 | 3.21 | 10.9 | 8.48 | 10.0 | 26.6 | 48.2 | 22.5 | 22.0 |
| array_flat | 6.33 | 1.11 | 6.32 | 1.11 | 4.35 | 5.93 | 6.82 | 8.01 | 7.12 | 2.59 | 6.34 |
| object_flat | 7.42 | 1.12 | 7.42 | 1.12 | 4.56 | 3.26 | 3.26 | 8.10 | 7.72 | 9.34 | 10.6 |
| records | 6.32 | 1.11 | 6.33 | 1.11 | 5.04 | 3.46 | 2.75 | 9.00 | 10.5 | 6.87 | 11.6 |
| nested_100 | 14.7 | 3.21 | 14.7 | 3.21 | 10.4 | 8.21 | 6.21 | 28.0 | 102 | 37.0 | 25.2 |
| integers | 7.37 | 1.11 | 7.37 | 1.11 | 5.61 | 5.85 | 6.55 | 7.87 | 7.28 | 8.42 | 10.5 |
| decimals_17 | 3.18 | 1.12 | 3.18 | 1.11 | 2.24 | 2.92 | 1.72 | 1.94 | 1.78 | 3.07 | 7.97 |
| exponents | 4.23 | 1.11 | 4.23 | 1.11 | 3.17 | 2.83 | 3.23 | 3.89 | 4.33 | 4.98 | 12.3 |
| orders | 3.18 | 1.11 | 3.18 | 1.11 | 4.31 | 3.61 | 2.07 | 7.05 | 8.62 | 5.98 | 9.47 |
| products | 3.18 | 1.11 | 3.18 | 1.11 | 4.44 | 3.48 | 1.88 | 5.96 | 7.17 | 4.57 | 8.59 |
| events | 5.28 | 1.11 | 5.28 | 1.11 | 4.07 | 3.29 | 2.07 | 6.58 | 10.4 | 6.33 | 9.67 |
| size_10MB | 3.99 | 1.27 | 3.99 | 1.27 | 3.81 | 3.38 | 2.68 | 9.08 | 10.5 | 6.91 | 10.5 |
| twitter | 3.42 | 3.53 | 3.42 | 3.53 | 1.90 | 2.01 | 1.33 | 3.41 | 4.40 | 5.34 | 3.37 |
| citm_catalog | 0.0379 | 1.29 | 0.0379 | 1.29 | 1.15 | 1.71 | 0.678 | 2.31 | 5.04 | 4.06 | 3.69 |
| canada | 4.69 | 0.990 | 4.69 | 0.990 | 2.87 | 2.75 | 1.41 | 2.62 | 4.62 | 5.14 | 10.9 |
| twitterescaped | 3.85 | 3.96 | 3.85 | 3.96 | 2.18 | 2.13 | 1.61 | 3.82 | 4.68 | 2.91 | 3.87 |
| gsoc-2018 | 1.91 | 1.30 | 1.91 | 1.30 | 1.54 | 1.69 | 1.14 | 1.79 | 1.95 | 2.57 | 3.17 |
| poet | 3.60 | 1.83 | 3.60 | 1.83 | 2.16 | 1.69 | 1.30 | 2.33 | 3.00 | 3.64 | 4.20 |

### The first call of `read` in a process, in times of a later one

|  | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.55 | 2.45 | 1.23 | 2.47 | 3.19 | 1.84 | 3.33 | 1.06 | 2.26 | 1.67 | 1.06 |
| strings_escapes | 1.02 | 1.04 | 1.02 | 1.04 | 1.15 | 1.07 | 1.09 | 1.04 | 1.05 | 1.07 | 1.02 |
| strings_unicode_escapes | 1.02 | 1.09 | 1.02 | 1.09 | 1.14 | 1.21 | 1.04 | 1.03 | 1.05 | 1.27 | 1.01 |
| strings_non_ascii | 1.07 | 1.10 | 1.07 | 1.08 | 2.16 | 1.50 | 3.19 | 1.05 | 1.29 | 1.52 | 1.04 |
| texts_lines | 1.06 | 1.25 | 1.06 | 1.24 | 1.60 | 1.38 | 1.40 | 1.04 | 1.39 | 1.30 | 1.05 |
| texts_french | 1.08 | 1.13 | 1.06 | 1.13 | 1.97 | 1.26 | 3.10 | 1.07 | 1.20 | 1.26 | 1.04 |
| texts_short | 1.13 | 1.12 | 1.09 | 1.12 | 2.11 | 1.48 | 1.43 | 1.17 | 1.27 | 1.21 | 1.06 |
| whitespace | 1.37 | 1.16 | 1.38 | 1.15 | 1.59 | 1.67 | 1.28 | 1.08 | 1.18 | 1.31 | 1.08 |
| small_containers | 1.06 | 1.05 | 1.06 | 1.05 | 1.31 | 1.36 | 1.36 | 1.22 | 1.65 | 1.05 | 1.06 |
| array_flat | 1.17 | 1.04 | 1.17 | 1.04 | 1.30 | 1.52 | 1.51 | 1.17 | 1.38 | 1.25 | 1.04 |
| object_flat | 1.14 | 1.17 | 1.09 | 1.13 | 2.82 | 1.92 | 1.53 | 0.988 | 0.970 | 1.23 | 1.02 |
| records | 1.15 | 1.06 | 1.13 | 1.06 | 1.84 | 1.49 | 1.31 | 1.21 | 1.45 | 1.20 | 1.06 |
| nested_100 | 1.10 | 1.06 | 1.10 | 1.06 | 1.68 | 1.70 | 1.26 | 1.37 | 2.09 | 1.03 | 1.08 |
| integers | 1.09 | 1.04 | 1.10 | 1.03 | 1.28 | 1.43 | 1.38 | 1.11 | 1.30 | 1.12 | 1.05 |
| decimals_17 | 1.11 | 1.10 | 1.11 | 1.09 | 1.40 | 1.61 | 1.30 | 1.06 | 1.25 | 1.10 | 1.01 |
| exponents | 1.07 | 1.03 | 1.06 | 1.02 | 1.19 | 1.27 | 1.30 | 1.04 | 1.33 | 1.06 | 1.06 |
| orders | 1.07 | 1.09 | 1.07 | 1.08 | 1.97 | 1.62 | 1.27 | 1.21 | 1.40 | 1.17 | 1.06 |
| products | 1.09 | 1.11 | 1.08 | 1.10 | 1.86 | 1.57 | 1.26 | 1.18 | 1.32 | 1.15 | 1.05 |
| events | 1.15 | 1.10 | 1.13 | 1.10 | 2.05 | 1.56 | 1.32 | 1.19 | 1.59 | 1.20 | 1.07 |
| documents_100k | 1.00 | 1.00 | 1.00 | 1.00 | 0.999 | 1.01 | 1.000 | 1.00 | 0.991 | 0.999 | 1.00 |
| size_1KB | 4.07 | 6.05 | 3.65 | 6.16 | 28.4 | 19.3 | 5.64 | 2.54 | 3.75 | 2.74 | 2.08 |
| size_100KB | 1.10 | 1.08 | 1.11 | 1.08 | 2.62 | 3.04 | 1.52 | 1.23 | 1.38 | 1.33 | 1.05 |
| size_10MB | 1.07 | 1.07 | 1.06 | 1.07 | 1.46 | 1.27 | 1.29 | 1.20 | 1.44 | 1.03 | 1.04 |
| twitter | 1.25 | 1.45 | 1.25 | 1.47 | 2.95 | 2.73 | 1.31 | 1.09 | 1.13 | 1.27 | 1.06 |
| citm_catalog | 1.05 | 1.20 | 1.04 | 1.20 | 2.11 | 2.13 | 1.39 | 1.06 | 1.77 | 1.23 | 1.07 |
| canada | 1.14 | 1.12 | 1.14 | 1.12 | 1.44 | 1.54 | 1.30 | 1.06 | 1.41 | 1.15 | 1.03 |
| twitterescaped | 1.16 | 1.32 | 1.15 | 1.31 | 2.49 | 2.20 | 1.27 | 1.08 | 1.12 | 1.24 | 1.06 |
| gsoc-2018 | 1.13 | 1.45 | 1.12 | 1.44 | 2.31 | 1.48 | 1.59 | 1.10 | 1.36 | 1.30 | 1.06 |
| poet | 1.18 | 1.14 | 1.18 | 1.14 | 1.93 | 1.75 | 1.75 | 1.15 | 1.42 | 1.23 | 1.08 |
| lottie | 1.17 | 1.04 | 1.16 | 1.04 | 2.27 | 2.45 | 1.43 | 1.19 | 1.50 | 1.20 | 1.08 |
| github_events | 1.79 | 1.74 | 1.52 | 1.65 | 4.70 | 3.75 | 2.33 | 1.14 | 1.33 | 1.65 | 1.14 |

### Instructions for each byte of text

|  | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 3.09 | 1.33 | 9.96 | 1.33 | 1.78 | 4.02 | 1.63 | 77.9 | 3.07 | 13.3 | 100 |
| strings_plain, write | 1.27 |  | 1.27 |  | 0.565 | 0.340 | 1.27 | 36.8 | 8.15 | 37.2 | 16.6 |
| strings_escapes, read | 64.0 | 15.4 | 64.0 | 15.4 | 6.62 | 8.39 | 17.5 | 74.0 | 26.9 | 47.8 | 117 |
| strings_escapes, write | 50.4 |  | 50.4 |  | 10.2 | 10.5 | 17.9 | 30.0 | 14.7 | 28.7 | 63.9 |
| strings_unicode_escapes, read | 69.1 | 24.7 | 69.1 | 24.7 | 7.11 | 11.1 | 25.4 | 59.1 | 26.5 | 29.9 | 170 |
| strings_unicode_escapes, write | 0.859 |  | 0.859 |  | 0.388 | 3.50 | 1.04 | 11.9 | 3.40 | 9.68 | 7.72 |
| strings_non_ascii, read | 22.5 | 15.6 | 23.2 | 15.6 | 2.94 | 5.54 | 2.15 | 73.2 | 13.5 | 22.3 | 79.0 |
| strings_non_ascii, write | 1.67 |  | 1.67 |  | 0.750 | 0.430 | 1.90 | 31.1 | 8.27 | 28.2 | 17.7 |
| texts_lines, read | 27.4 | 3.80 | 27.4 | 3.80 | 2.56 | 4.03 | 6.71 | 77.6 | 6.62 | 20.9 | 103 |
| texts_lines, write | 52.5 |  | 52.5 |  | 2.64 | 4.75 | 6.23 | 35.9 | 9.16 | 36.2 | 57.0 |
| texts_french, read | 13.1 | 6.20 | 15.2 | 6.20 | 2.91 | 5.88 | 2.12 | 78.8 | 8.98 | 19.6 | 99.1 |
| texts_french, write | 1.65 |  | 1.65 |  | 0.741 | 0.427 | 1.76 | 36.3 | 8.26 | 42.8 | 17.7 |
| texts_short, read | 24.8 | 11.6 | 39.7 | 11.6 | 4.08 | 5.37 | 15.9 | 112 | 32.8 | 31.6 | 123 |
| texts_short, read-typed |  | 17.9 |  | 32.8 | 17.7 | 20.5 |  |  | 30.9 |  | 128 |
| texts_short, write | 11.0 |  | 11.0 |  | 5.78 | 2.74 | 13.5 | 39.9 | 11.2 | 53.3 | 51.8 |
| texts_short, write-typed |  | 9.82 |  | 9.82 | 3.31 | 7.41 |  |  | 10.1 |  | 56.4 |
| whitespace, read | 6.86 | 6.35 | 6.86 | 6.35 | 2.71 | 3.30 | 4.00 | 34.3 | 14.2 | 15.9 | 66.7 |
| whitespace, write | 3.18 |  | 3.18 |  | 1.44 | 0.780 | 2.51 | 2.94 | 1.48 | 6.55 | 18.3 |
| small_containers, read | 136 | 72.1 | 135 | 72.1 | 30.2 | 24.2 | 50.5 | 338 | 180 | 268 | 289 |
| small_containers, write | 77.2 |  | 77.2 |  | 29.0 | 18.5 | 44.9 | 55.5 | 31.5 | 240 | 326 |
| array_flat, read | 27.2 | 23.2 | 26.6 | 23.2 | 9.75 | 7.25 | 16.5 | 86.3 | 32.8 | 35.7 | 180 |
| array_flat, write | 21.6 |  | 21.6 |  | 10.3 | 5.38 | 19.7 | 24.5 | 9.82 | 39.7 | 146 |
| object_flat, read | 68.6 | 15.4 | 96.7 | 15.4 | 7.16 | 5.82 | 28.2 | 164 | 121 | 76.7 | 331 |
| object_flat, write | 22.1 |  | 22.1 |  | 10.9 | 5.61 | 22.6 | 45.1 | 15.8 | 83.3 | 77.7 |
| records, read | 57.2 | 23.2 | 65.4 | 23.2 | 10.9 | 9.03 | 31.0 | 173 | 93.1 | 115 | 197 |
| records, read-typed |  | 36.9 |  | 45.2 | 18.7 | 20.4 | 46.1 | 196 | 48.5 | 214 | 229 |
| records, write | 30.0 |  | 30.0 |  | 15.6 | 9.23 | 25.9 | 46.8 | 18.1 | 115 | 127 |
| records, write-typed |  | 18.0 |  | 18.0 | 6.33 | 14.5 | 21.3 | 131 | 15.9 | 146 | 226 |
| nested_100, read | 199 | 80.6 | 198 | 80.6 | 27.3 | 22.0 | 54.9 | 381 | 256 | 260 | 242 |
| nested_100, write | 67.7 |  | 67.7 |  | 26.0 | 19.5 | 38.1 | 53.7 | 28.6 | 322 | 272 |
| integers, read | 87.3 | 28.9 | 87.5 | 28.9 | 21.7 | 16.6 | 29.7 | 158 | 48.4 | 182 | 223 |
| integers, write | 48.8 |  | 48.8 |  | 19.3 | 10.7 | 25.7 | 34.4 | 20.5 | 94.4 | 232 |
| decimals_17, read | 39.9 | 12.3 | 40.1 | 12.3 | 14.0 | 13.6 | 20.5 | 153 | 28.0 | 156 | 449 |
| decimals_17, write | 19.9 |  | 35.7 |  | 13.0 | 13.7 | 33.8 | 37.9 | 11.7 | 258 | 229 |
| exponents, read | 64.2 | 22.7 | 64.8 | 22.7 | 25.2 | 23.3 | 22.9 | 242 | 43.5 | 315 | 464 |
| exponents, write | 95.1 |  | 95.2 |  | 24.2 | 22.2 | 47.6 | 52.7 | 21.1 | 546 | 34296 |
| orders, read | 52.7 | 18.0 | 60.1 | 18.0 | 8.75 | 7.41 | 26.3 | 150 | 75.0 | 114 | 174 |
| orders, read-typed |  | 64.2 |  | 71.1 | 17.4 | 16.9 |  |  | 37.7 |  | 202 |
| orders, write | 23.6 |  | 23.8 |  | 11.9 | 7.31 | 22.3 | 44.6 | 15.9 | 112 | 96.4 |
| orders, write-typed |  | 14.2 |  | 14.4 | 5.76 | 11.2 |  |  | 13.4 |  | 173 |
| products, read | 45.7 | 15.7 | 52.0 | 15.7 | 8.82 | 7.65 | 25.3 | 153 | 76.1 | 100 | 219 |
| products, read-typed |  | 58.2 |  | 64.5 | 17.3 | 16.3 |  |  | 35.4 |  | 279 |
| products, write | 22.7 |  | 24.1 |  | 11.9 | 7.80 | 22.9 | 44.3 | 15.6 | 110 | 102 |
| products, write-typed |  | 14.9 |  | 16.3 | 6.45 | 11.1 |  |  | 14.0 |  | 205 |
| events, read | 45.0 | 16.3 | 52.2 | 16.3 | 8.10 | 7.23 | 23.9 | 143 | 64.4 | 108 | 177 |
| events, read-typed |  | 53.0 |  | 60.0 | 16.9 | 17.3 |  |  | 32.1 |  | 217 |
| events, write | 19.6 |  | 21.3 |  | 9.81 | 5.95 | 19.2 | 40.6 | 13.9 | 104 | 80.1 |
| events, write-typed |  | 10.5 |  | 12.2 | 4.53 | 9.91 |  |  | 12.0 |  | 126 |
| documents_100k, read | 83.5 | 31.9 | 107 | 31.9 | 13.3 | 12.8 | 48.8 | 163 | 69.4 | 240 | 198 |
| documents_100k, read-typed |  | 43.4 |  | 51.6 | 16.3 | 20.5 | 60.7 | 181 | 39.3 | 323 | 228 |
| documents_100k, write | 35.9 |  | 35.9 |  | 20.5 | 11.4 | 31.8 | 57.9 | 19.2 | 311 | 137 |
| documents_100k, write-typed |  | 23.4 |  | 23.4 | 12.0 | 21.3 | 27.3 | 113 | 17.1 | 335 | 234 |
| size_1KB, read | 63.1 | 25.9 | 72.4 | 25.9 | 11.5 | 10.5 | 33.3 | 157 | 77.8 | 122 | 200 |
| size_1KB, read-typed |  | 38.5 |  | 46.6 | 17.0 | 19.9 | 46.8 | 178 | 43.2 | 207 | 234 |
| size_1KB, write | 32.3 |  | 32.3 |  | 17.9 | 10.2 | 29.2 | 50.5 | 20.0 | 147 | 134 |
| size_1KB, write-typed |  | 19.2 |  | 19.2 | 7.65 | 17.1 | 24.3 | 116 | 17.7 | 174 | 239 |
| size_100KB, read | 56.4 | 23.5 | 64.5 | 23.5 | 10.9 | 9.05 | 31.4 | 174 | 94.6 | 107 | 197 |
| size_100KB, read-typed |  | 36.9 |  | 45.3 | 18.6 | 20.6 | 46.8 | 197 | 49.2 | 195 | 230 |
| size_100KB, write | 30.2 |  | 30.2 |  | 15.8 | 9.32 | 26.3 | 47.4 | 18.3 | 118 | 129 |
| size_100KB, write-typed |  | 18.0 |  | 18.0 | 6.40 | 14.7 | 21.6 | 133 | 16.1 | 143 | 229 |
| size_10MB, read | 57.5 | 23.3 | 65.7 | 23.3 | 10.9 | 9.03 | 31.1 | 173 | 93.6 | 118 | 197 |
| size_10MB, read-typed |  | 37.0 |  | 45.5 | 18.6 | 20.5 | 46.4 | 196 | 48.7 | 230 | 229 |
| size_10MB, write | 30.1 |  | 30.1 |  | 15.6 | 9.23 | 26.0 | 46.9 | 18.1 | 118 | 128 |
| size_10MB, write-typed |  | 18.0 |  | 18.0 | 6.38 | 14.5 | 21.4 | 132 | 15.9 | 149 | 227 |
| twitter, read | 30.1 | 13.9 | 32.7 | 13.9 | 4.36 | 4.54 | 13.8 | 88.8 | 37.6 | 58.4 | 124 |
| twitter, write | 12.6 |  | 12.7 |  | 4.63 | 3.12 | 10.4 | 27.4 | 8.58 | 49.9 | 39.7 |
| citm_catalog, read | 20.0 | 10.7 | 20.4 | 10.7 | 4.34 | 5.05 | 10.2 | 64.1 | 29.2 | 56.0 | 85.3 |
| citm_catalog, write | 8.25 |  | 8.96 |  | 3.42 | 2.22 | 6.27 | 11.1 | 4.38 | 31.1 | 29.8 |
| canada, read | 50.5 | 15.7 | 50.8 | 15.7 | 15.2 | 14.4 | 23.0 | 187 | 45.1 | 168 | 439 |
| canada, read-typed |  | 51.8 |  | 51.8 | 14.3 | 15.6 | 23.5 | 190 | 25.5 |  | 1254 |
| canada, write | 25.2 |  | 40.6 |  | 13.8 | 14.3 | 33.6 | 38.5 | 12.5 | 256 | 230 |
| canada, write-typed |  | 22.3 |  | 35.6 | 10.7 | 15.8 | 29.0 | 69.7 | 9.82 |  | 392 |
| twitterescaped, read | 51.2 | 19.4 | 53.8 | 19.4 | 6.67 | 7.77 | 22.2 | 102 | 47.6 | 53.1 | 169 |
| twitterescaped, write | 14.1 |  | 14.2 |  | 5.20 | 4.57 | 11.7 | 30.8 | 9.63 | 57.0 | 44.6 |
| gsoc-2018, read | 23.1 | 4.57 | 25.9 | 4.57 | 2.47 | 3.66 | 5.89 | 82.9 | 13.3 | 23.2 | 105 |
| gsoc-2018, write | 15.3 |  | 15.3 |  | 2.05 | 3.06 | 4.32 | 34.4 | 8.44 | 49.8 | 46.9 |
| poet, read | 25.5 | 16.0 | 27.8 | 16.0 | 3.82 | 4.19 | 6.62 | 79.1 | 24.0 | 34.9 | 84.7 |
| poet, write | 4.71 |  | 4.71 |  | 2.42 | 1.28 | 5.01 | 30.1 | 8.91 | 35.3 | 26.6 |
| lottie, read | 94.2 | 40.7 | 98.3 | 40.7 | 20.6 | 15.8 | 40.0 | 236 | 135 | 177 | 276 |
| lottie, write | 48.2 |  | 48.5 |  | 24.0 | 17.1 | 37.7 | 55.7 | 27.0 | 207 | 238 |
| github_events, read | 25.3 | 10.6 | 32.3 | 10.6 | 3.84 | 4.29 | 12.7 | 94.6 | 30.8 | 39.8 | 119 |
| github_events, write | 13.0 |  | 13.1 |  | 4.46 | 2.67 | 9.25 | 31.8 | 9.21 | 52.9 | 38.6 |

### Cycles for each byte of text

|  | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 0.621 | 0.232 | 1.44 | 0.233 | 0.407 | 1.18 | 0.439 | 15.4 | 0.664 | 2.96 | 15.2 |
| strings_plain, write | 0.417 |  | 0.455 |  | 0.544 | 0.164 | 0.363 | 13.7 | 1.16 | 10.3 | 4.94 |
| strings_escapes, read | 31.7 | 8.17 | 31.8 | 8.12 | 5.14 | 14.8 | 10.4 | 27.8 | 17.3 | 25.2 | 36.7 |
| strings_escapes, write | 18.8 |  | 20.4 |  | 8.79 | 8.73 | 9.80 | 19.9 | 8.84 | 21.4 | 25.4 |
| strings_unicode_escapes, read | 23.2 | 3.63 | 23.3 | 3.64 | 3.69 | 4.67 | 11.7 | 18.5 | 10.7 | 7.72 | 46.2 |
| strings_unicode_escapes, write | 0.271 |  | 0.263 |  | 0.188 | 3.77 | 0.236 | 5.59 | 0.502 | 3.42 | 2.26 |
| strings_non_ascii, read | 5.44 | 3.56 | 5.99 | 3.58 | 0.749 | 2.01 | 0.489 | 16.5 | 3.50 | 5.54 | 18.3 |
| strings_non_ascii, write | 0.694 |  | 0.712 |  | 0.574 | 0.184 | 0.391 | 7.63 | 1.16 | 5.89 | 5.43 |
| texts_lines, read | 7.53 | 1.44 | 7.55 | 1.44 | 1.33 | 2.52 | 2.68 | 16.4 | 2.25 | 6.70 | 17.8 |
| texts_lines, write | 10.0 |  | 10.5 |  | 2.29 | 2.24 | 2.77 | 13.7 | 2.71 | 11.7 | 17.2 |
| texts_french, read | 5.01 | 3.07 | 7.35 | 3.05 | 0.748 | 3.85 | 0.529 | 16.7 | 5.16 | 7.20 | 24.8 |
| texts_french, write | 0.600 |  | 0.627 |  | 0.572 | 0.180 | 0.553 | 14.3 | 1.19 | 13.6 | 5.29 |
| texts_short, read | 7.76 | 2.81 | 11.0 | 2.49 | 1.47 | 2.96 | 5.22 | 25.9 | 10.4 | 8.37 | 25.1 |
| texts_short, read-typed |  | 6.65 |  | 10.1 | 6.98 | 8.02 |  |  | 9.93 |  | 26.7 |
| texts_short, write | 4.22 |  | 4.15 |  | 2.63 | 2.02 | 4.88 | 8.78 | 3.54 | 10.8 | 14.1 |
| texts_short, write-typed |  | 3.70 |  | 3.50 | 1.77 | 3.61 |  |  | 3.28 |  | 16.5 |
| whitespace, read | 2.52 | 2.31 | 2.54 | 2.30 | 1.06 | 2.01 | 2.70 | 7.68 | 3.67 | 4.27 | 13.7 |
| whitespace, write | 1.22 |  | 1.25 |  | 0.971 | 0.542 | 0.937 | 1.08 | 0.839 | 1.62 | 5.72 |
| small_containers, read | 42.4 | 21.3 | 42.1 | 21.0 | 13.1 | 11.3 | 19.3 | 103 | 59.3 | 91.7 | 84.5 |
| small_containers, write | 23.4 |  | 24.3 |  | 13.4 | 7.83 | 15.6 | 18.4 | 14.8 | 55.6 | 85.9 |
| array_flat, read | 10.8 | 8.63 | 10.6 | 8.69 | 6.54 | 5.08 | 8.93 | 22.5 | 12.0 | 10.1 | 41.1 |
| array_flat, write | 9.75 |  | 10.1 |  | 7.58 | 2.72 | 8.39 | 9.32 | 6.02 | 11.7 | 68.6 |
| object_flat, read | 16.0 | 3.11 | 23.9 | 3.16 | 1.40 | 1.87 | 5.86 | 107 | 75.2 | 27.2 | 145 |
| object_flat, write | 4.21 |  | 4.06 |  | 2.02 | 1.00 | 4.47 | 15.0 | 4.44 | 14.1 | 27.1 |
| records, read | 16.4 | 5.64 | 16.8 | 5.67 | 2.90 | 3.79 | 8.85 | 48.4 | 23.8 | 29.8 | 50.3 |
| records, read-typed |  | 10.3 |  | 12.4 | 6.35 | 7.22 | 13.9 | 55.1 | 12.5 | 53.1 | 59.7 |
| records, write | 7.67 |  | 7.74 |  | 4.35 | 3.04 | 9.74 | 12.7 | 5.28 | 26.6 | 36.2 |
| records, write-typed |  | 5.49 |  | 5.52 | 2.27 | 4.75 | 5.80 | 38.3 | 4.58 | 35.3 | 70.3 |
| nested_100, read | 43.3 | 15.9 | 42.3 | 16.0 | 5.71 | 4.93 | 21.4 | 86.3 | 88.0 | 126 | 71.9 |
| nested_100, write | 21.9 |  | 22.1 |  | 4.80 | 3.06 | 14.5 | 13.7 | 19.6 | 75.4 | 67.6 |
| integers, read | 21.9 | 8.79 | 22.2 | 9.05 | 7.33 | 6.06 | 10.5 | 40.1 | 13.2 | 35.1 | 47.3 |
| integers, write | 13.2 |  | 13.1 |  | 4.47 | 1.75 | 7.22 | 10.1 | 7.17 | 19.3 | 102 |
| decimals_17, read | 8.63 | 3.52 | 9.16 | 3.52 | 3.00 | 3.36 | 5.22 | 38.1 | 6.54 | 37.6 | 112 |
| decimals_17, write | 4.68 |  | 7.61 |  | 4.72 | 4.19 | 13.5 | 12.1 | 3.24 | 56.3 | 66.2 |
| exponents, read | 18.0 | 7.87 | 18.0 | 8.02 | 7.63 | 7.16 | 7.80 | 76.4 | 10.1 | 86.0 | 127 |
| exponents, write | 25.2 |  | 24.6 |  | 8.05 | 9.05 | 24.2 | 22.1 | 8.33 | 136 | 8264 |
| orders, read | 15.6 | 4.47 | 17.9 | 4.59 | 2.57 | 3.59 | 8.04 | 42.8 | 22.9 | 31.8 | 45.0 |
| orders, read-typed |  | 17.1 |  | 18.8 | 6.46 | 6.94 |  |  | 11.9 |  | 53.4 |
| orders, write | 6.33 |  | 6.27 |  | 3.44 | 2.63 | 8.13 | 13.3 | 4.59 | 24.8 | 27.3 |
| orders, write-typed |  | 4.71 |  | 4.72 | 1.99 | 4.14 |  |  | 3.79 |  | 52.5 |
| products, read | 13.3 | 3.69 | 14.2 | 3.62 | 2.42 | 3.26 | 7.39 | 43.6 | 22.9 | 30.1 | 58.7 |
| products, read-typed |  | 15.5 |  | 16.6 | 5.32 | 6.16 |  |  | 10.1 |  | 74.1 |
| products, write | 5.74 |  | 5.82 |  | 3.14 | 2.52 | 6.25 | 13.1 | 4.26 | 24.8 | 31.9 |
| products, write-typed |  | 4.52 |  | 4.83 | 2.13 | 3.70 |  |  | 3.82 |  | 60.8 |
| events, read | 11.6 | 3.70 | 13.8 | 3.75 | 2.17 | 2.83 | 6.35 | 39.2 | 18.5 | 29.0 | 49.0 |
| events, read-typed |  | 13.0 |  | 14.9 | 5.39 | 6.14 |  |  | 8.99 |  | 55.6 |
| events, write | 4.70 |  | 5.03 |  | 2.60 | 1.76 | 7.89 | 10.9 | 4.25 | 21.3 | 21.8 |
| events, write-typed |  | 3.07 |  | 3.44 | 1.43 | 3.09 |  |  | 3.35 |  | 37.5 |
| documents_100k, read | 24.0 | 8.98 | 30.0 | 9.13 | 3.17 | 4.12 | 13.4 | 101 | 17.7 | 63.9 | 53.3 |
| documents_100k, read-typed |  | 13.1 |  | 14.9 | 4.45 | 6.72 | 17.3 | 53.4 | 10.3 | 82.1 | 64.2 |
| documents_100k, write | 9.58 |  | 9.77 |  | 6.19 | 3.44 | 9.30 | 16.8 | 5.76 | 82.2 | 41.3 |
| documents_100k, write-typed |  | 7.14 |  | 7.22 | 3.10 | 5.83 | 8.00 | 32.4 | 4.70 | 91.6 | 75.4 |
| size_1KB, read | 14.5 | 6.30 | 17.8 | 6.21 | 2.18 | 2.07 | 7.04 | 43.3 | 16.9 | 28.2 | 52.5 |
| size_1KB, read-typed |  | 8.79 |  | 11.5 | 3.68 | 5.00 | 11.2 | 49.7 | 9.16 | 46.3 | 61.4 |
| size_1KB, write | 6.87 |  | 6.53 |  | 3.31 | 1.85 | 7.83 | 12.0 | 4.57 | 35.4 | 36.7 |
| size_1KB, write-typed |  | 4.12 |  | 4.16 | 1.50 | 3.42 | 8.88 | 30.9 | 3.90 | 40.6 | 71.7 |
| size_100KB, read | 13.6 | 5.89 | 16.1 | 5.83 | 2.47 | 2.34 | 8.33 | 46.6 | 24.2 | 25.5 | 49.8 |
| size_100KB, read-typed |  | 9.94 |  | 12.0 | 5.19 | 6.04 | 13.3 | 55.0 | 12.4 | 42.8 | 58.8 |
| size_100KB, write | 7.12 |  | 7.38 |  | 3.78 | 2.31 | 8.21 | 12.6 | 5.00 | 26.6 | 35.7 |
| size_100KB, write-typed |  | 4.73 |  | 4.94 | 1.55 | 4.06 | 8.12 | 36.2 | 4.27 | 32.6 | 69.3 |
| size_10MB, read | 14.6 | 5.71 | 16.8 | 5.75 | 2.91 | 3.65 | 8.81 | 52.9 | 25.0 | 31.8 | 53.0 |
| size_10MB, read-typed |  | 10.5 |  | 12.6 | 6.21 | 7.21 | 13.9 | 58.6 | 12.5 | 64.4 | 61.0 |
| size_10MB, write | 7.93 |  | 7.68 |  | 4.70 | 3.01 | 9.18 | 12.6 | 5.57 | 27.0 | 36.0 |
| size_10MB, write-typed |  | 5.64 |  | 5.62 | 2.63 | 4.79 | 7.63 | 40.7 | 4.59 | 38.4 | 69.9 |
| twitter, read | 7.02 | 2.64 | 7.88 | 2.62 | 0.899 | 1.28 | 5.34 | 25.0 | 14.2 | 19.1 | 30.7 |
| twitter, write | 2.71 |  | 2.77 |  | 1.01 | 0.621 | 3.89 | 6.62 | 2.33 | 9.27 | 10.5 |
| citm_catalog, read | 3.98 | 1.99 | 4.02 | 1.99 | 0.872 | 1.25 | 2.16 | 17.3 | 6.72 | 14.7 | 17.4 |
| citm_catalog, write | 1.60 |  | 1.66 |  | 0.723 | 0.380 | 1.82 | 2.64 | 1.03 | 5.84 | 7.63 |
| canada, read | 10.0 | 3.24 | 10.6 | 3.25 | 3.02 | 3.25 | 4.57 | 44.7 | 10.1 | 39.4 | 109 |
| canada, read-typed |  | 10.6 |  | 10.7 | 3.25 | 3.45 | 4.68 | 46.4 | 4.71 |  | 312 |
| canada, write | 4.83 |  | 7.44 |  | 4.08 | 3.60 | 11.2 | 11.2 | 4.32 | 59.5 | 61.7 |
| canada, write-typed |  | 6.06 |  | 8.50 | 3.66 | 4.35 | 10.4 | 17.8 | 3.35 |  | 112 |
| twitterescaped, read | 13.8 | 4.31 | 14.7 | 4.51 | 1.37 | 1.81 | 7.10 | 27.9 | 16.0 | 13.4 | 43.4 |
| twitterescaped, write | 3.07 |  | 3.10 |  | 1.10 | 0.912 | 4.61 | 7.13 | 2.35 | 10.9 | 11.7 |
| gsoc-2018, read | 5.15 | 0.976 | 5.70 | 0.974 | 0.746 | 1.57 | 1.89 | 18.5 | 4.11 | 6.40 | 21.3 |
| gsoc-2018, write | 3.41 |  | 3.44 |  | 0.834 | 0.986 | 1.46 | 12.2 | 1.63 | 12.2 | 13.7 |
| poet, read | 4.62 | 2.77 | 5.46 | 2.77 | 0.947 | 1.09 | 1.62 | 16.9 | 6.63 | 9.01 | 18.2 |
| poet, write | 1.21 |  | 1.20 |  | 0.938 | 0.375 | 1.80 | 5.47 | 1.67 | 6.42 | 7.11 |
| lottie, read | 22.9 | 9.27 | 24.3 | 9.39 | 4.56 | 3.81 | 10.7 | 67.7 | 36.5 | 44.6 | 75.6 |
| lottie, write | 10.2 |  | 10.1 |  | 5.55 | 3.71 | 13.2 | 13.9 | 7.42 | 51.0 | 66.8 |
| github_events, read | 6.00 | 2.06 | 8.10 | 2.05 | 0.778 | 1.20 | 3.36 | 25.3 | 11.5 | 11.0 | 25.9 |
| github_events, write | 2.58 |  | 2.66 |  | 0.915 | 0.548 | 3.77 | 6.97 | 2.14 | 10.1 | 10.5 |
