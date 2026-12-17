# Benchmark results: speed-2026-12-17 (rough run, for orientation only)

Started 2026-12-17T20:03:04+01:00, finished 2026-12-17T20:28:18+01:00. Suite at commit `f383cf191e427a0b`.

Measured by:

```
bench/bench.py run --replace --name t1 --points strings_plain strings_escapes strings_unicode_escapes strings_non_ascii --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t2 --points texts_lines texts_french texts_short whitespace --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t3 --points small_containers array_flat object_flat --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t4 --points records nested_100 integers --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t5 --points decimals_17 exponents canada --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t6 --points size_1KB size_100KB documents_100k --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t7 --points size_10MB --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t8 --points twitter citm_catalog twitterescaped gsoc-2018 --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name t9 --points poet lottie github_events --tasks read write --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-tree' lean-core serde yyjson simdjson
bench/bench.py run --replace --name d1 --points records canada size_1KB size_100KB --tasks read-typed write-typed --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-document' lean-core serde yyjson simdjson
bench/bench.py run --replace --name d2 --points size_10MB documents_100k --tasks read-typed write-typed --rounds 5 --libraries ours:before-utf8-fix ours:baseline 'ours:*-document' lean-core serde yyjson simdjson
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 5 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 156 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 752 texts equal; 801 texts and trees equal after rounding to the nearest; 11 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), canada (read), canada (write), canada (read-typed), canada (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
  * ours:before-utf8-fix, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.8% typically; more than 5 % for 17 of 1564 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 1564.
* Processes measured: 7820; 20 disturbed, also when repeated (slow clock: 11, sibling busy: 6, waited: 6).
* Other programs kept 0.1 processors busy (median; at most 1.9).
* Frequency while measuring: 2360 to 4800 MHz, median 4795. Temperature: 48 to 81 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release) | lake build (release: -O3, no -march) |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:renamed-tree | leanprover/lean4:v4.37.0 | `d9cacd17a5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:renamed-document | leanprover/lean4:v4.37.0 | `d9cacd17a5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:powers-tree | leanprover/lean4:v4.37.0 | `9aa4b083c3` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:powers-document | leanprover/lean4:v4.37.0 | `9aa4b083c3` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:small-values-tree | leanprover/lean4:v4.37.0 | `92ca5be181` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:small-values-document | leanprover/lean4:v4.37.0 | `92ca5be181` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:errors-tree | leanprover/lean4:v4.37.0 | `3e9ac6a33c` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:errors-document | leanprover/lean4:v4.37.0 | `3e9ac6a33c` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:writer-tree | leanprover/lean4:v4.37.0 | `bca59baff1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:writer-document | leanprover/lean4:v4.37.0 | `bca59baff1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fields-tree | leanprover/lean4:v4.37.0 | `cf5224e86e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fields-document | leanprover/lean4:v4.37.0 | `cf5224e86e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:lines-tree | leanprover/lean4:v4.37.0 | `c267416ca4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:lines-document | leanprover/lean4:v4.37.0 | `c267416ca4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:half-index-tree | leanprover/lean4:v4.37.0 | `9d112f69f2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:half-index-document | leanprover/lean4:v4.37.0 | `9d112f69f2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:pieces-tree | leanprover/lean4:v4.37.0 | `8753321c77` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:pieces-document | leanprover/lean4:v4.37.0 | `8753321c77` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:floats-tree | leanprover/lean4:v4.37.0 | `841a57e614` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:floats-document | leanprover/lean4:v4.37.0 | `841a57e614` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:repeated-tree | leanprover/lean4:v4.37.0 | `b9786e2154` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:repeated-document | leanprover/lean4:v4.37.0 | `b9786e2154` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:ascii-tree | leanprover/lean4:v4.37.0 | `fafd05a983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:ascii-document | leanprover/lean4:v4.37.0 | `fafd05a983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-strings-tree | leanprover/lean4:v4.37.0 | `8c0d9d141f` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-strings-document | leanprover/lean4:v4.37.0 | `8c0d9d141f` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-integers-tree | leanprover/lean4:v4.37.0 | `85580ef80e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:long-integers-document | leanprover/lean4:v4.37.0 | `85580ef80e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:few-escapes-tree | leanprover/lean4:v4.37.0 | `e781724f11` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:few-escapes-document | leanprover/lean4:v4.37.0 | `e781724f11` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:strings-tree | leanprover/lean4:v4.37.0 | `b22bebed22` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:strings-document | leanprover/lean4:v4.37.0 | `b22bebed22` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| serde | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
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

| MB/s | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:renamed-tree | ours:powers-tree | ours:small-values-tree | ours:errors-tree | ours:writer-tree | ours:fields-tree | ours:lines-tree | ours:half-index-tree | ours:pieces-tree | ours:floats-tree | ours:repeated-tree | ours:ascii-tree | ours:long-strings-tree | ours:long-integers-tree | ours:few-escapes-tree | ours:strings-tree | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 315 | 315 | 730 | 702 | 728 | 723 | 706 | 728 | 727 | 727 | 689 | 714 | 710 | 690 | 1380 | 1376 | 1388 | 1390 | 2640 | 11749 | 4053 | 7390 | 316 |
| strings_escapes | 132 | 132 | 134 | 134 | 134 | 133 | 133 | 134 | 133 | 134 | 136 | 136 | 136 | 137 | 147 | 146 | 146 | 146 | 148 | 915 | 319 | 271 | 132 |
| strings_unicode_escapes | 101 | 103 | 206 | 207 | 206 | 206 | 206 | 205 | 207 | 206 | 205 | 207 | 207 | 205 | 205 | 203 | 203 | 205 | 206 | 1289 | 1000 | 442 | 101 |
| strings_non_ascii | 263 | 263 | 420 | 415 | 421 | 420 | 428 | 424 | 428 | 427 | 420 | 417 | 411 | 426 | 404 | 411 | 408 | 409 | 431 | 6303 | 2389 | 1299 | 261 |
| texts_lines | 272 | 273 | 331 | 330 | 332 | 331 | 330 | 334 | 331 | 334 | 332 | 332 | 333 | 334 | 413 | 416 | 416 | 411 | 441 | 3582 | 1910 | 2098 | 273 |
| texts_french | 196 | 194 | 315 | 317 | 313 | 315 | 308 | 312 | 309 | 315 | 320 | 322 | 314 | 313 | 311 | 308 | 315 | 309 | 312 | 6441 | 1240 | 888 | 196 |
| texts_short | 182 | 185 | 219 | 222 | 225 | 222 | 226 | 221 | 224 | 222 | 226 | 225 | 235 | 224 | 296 | 297 | 294 | 295 | 302 | 3240 | 1623 | 459 | 192 |
| whitespace | 343 | 341 | 784 | 788 | 792 | 901 | 925 | 928 | 928 | 912 | 943 | 945 | 943 | 940 | 939 | 938 | 938 | 940 | 926 | 4488 | 2299 ~ | 1268 | 347 |
| small_containers | 54.1 | 53.5 | 52.1 | 52.0 | 52.7 | 61.8 | 62.0 | 62.6 | 61.9 | 62.0 | 64.2 | 65.9 | 65.3 | 63.9 | 65.2 | 64.8 | 64.2 | 65.3 | 64.3 | 358 | 414 | 65.9 | 52.7 |
| array_flat | 118 | 118 | 195 | 195 | 197 | 192 | 202 | 199 | 198 | 199 | 223 | 223 | 221 | 219 | 222 | 220 | 223 | 223 | 220 | 727 | 939 | 391 | 114 |
| object_flat | 42.1 | 42.0 | 49.3 | 50.2 | 49.4 | 49.3 | 49.7 | 49.6 | 49.6 | 49.8 | 50.2 | 50.4 | 50.6 | 50.7 | 51.1 | 51.0 | 52.1 | 51.5 | 51.6 | 3354 | 2582 | 58.1 | 32.2 |
| records | 95.9 | 90.6 | 156 | 155 | 157 | 153 | 160 | 158 | 155 | 153 | 162 | 161 | 161 | 159 | 169 ~ | 168 | 169 | 169 | 166 | 1640 r | 1277 r | 189 r | 88.5 |
| nested_100 | 65.0 | 64.9 | 63.1 | 62.4 | 64.0 | 63.6 | 64.4 | 65.2 | 64.0 | 64.7 | 66.6 | 67.8 | 68.2 | 67.0 | 67.6 | 67.0 | 67.5 | 67.9 | 65.3 | 823 | 974 | 47.7 | 61.3 |
| integers | 98.5 | 96.9 | 132 | 131 | 135 | 132 | 141 | 137 | 138 | 139 | 142 | 145 | 145 | 142 | 144 | 145 ~ | 144 | 143 | 144 | 631 | 782 | 350 | 97.9 |
| decimals_17 | 42.6 | 42.4 | 312 | 313 | 312 | 310 | 333 | 326 | 330 | 331 | 357 | 360 | 362 | 355 | 362 | 363 | 351 | 350 | 358 | 1594 r | 1418 r | 720 R | 43.2 |
| exponents | 36.0 | 35.8 | 180 | 183 | 181 | 186 | 197 | 195 | 194 | 194 | 201 | 200 | 195 | 195 | 201 | 201 | 193 | 196 | 199 | 626 r | 654 r | 458 R | 36.3 |
| documents_100k | 93.9 | 94.2 | 108 | 107 | 111 ~ | 110 | 110 | 109 | 110 | 110 | 110 | 111 | 111 | 111 | 115 | 114 | 116 | 117 | 116 | 1492 r | 1163 r | 266 r | 90.4 |
| size_1KB | 98.5 | 97.4 | 148 | 147 | 150 | 154 | 155 | 155 | 155 | 154 | 158 | 157 | 157 | 157 | 164 | 162 | 162 | 164 | 161 | 2154 r | 2290 r | 288 r | 94.3 |
| size_100KB | 101 | 99.8 | 161 | 160 | 161 | 162 | 164 | 165 | 163 | 163 | 168 | 168 | 167 | 168 | 177 | 177 | 176 | 177 | 178 | 1932 r | 2062 r | 197 r | 96.1 |
| size_10MB | 90.0 | 89.1 | 147 | 146 | 148 | 147 | 149 | 149 | 147 | 146 | 152 | 153 | 153 | 152 | 158 | 159 | 159 | 158 | 160 | 1607 r | 1264 r | 172 r | 86.3 |
| twitter | 165 | 166 | 277 | 277 | 277 | 279 | 283 | 282 | 282 | 280 | 303 | 301 | 302 | 303 | 318 | 316 | 317 | 316 | 324 | 5253 | 3697 | 328 | 155 |
| citm_catalog | 264 | 264 | 561 | 561 | 571 | 565 | 582 | 578 | 573 | 577 | 568 | 572 | 574 | 565 | 563 | 564 | 565 | 563 | 573 | 5397 | 3775 | 661 | 275 |
| canada | 44.0 | 43.8 | 277 | 275 | 279 | 272 | 283 | 285 | 285 | 285 | 290 | 291 | 297 | 291 | 293 | 293 | 289 | 291 | 296 | 1572 r | 1456 r | 459 R | 43.7 |
| twitterescaped | 115 | 115 | 199 | 199 | 198 | 202 | 203 | 203 | 202 | 202 | 224 | 223 | 225 | 225 | 232 | 234 | 234 | 235 | 236 | 3450 | 2673 | 290 | 109 |
| gsoc-2018 | 260 | 260 | 394 | 394 | 393 | 394 | 398 | 397 | 397 | 396 | 394 | 399 | 399 | 397 | 477 | 477 | 475 | 473 | 534 | 6451 | 3073 | 1147 | 254 |
| poet | 263 | 260 | 348 | 348 | 349 | 346 | 345 | 347 | 348 | 346 | 370 | 372 | 371 | 371 | 380 | 379 | 382 | 381 | 392 | 5062 | 4426 | 702 | 260 |
| lottie | 66.5 | 65.6 | 107 | 107 | 109 | 115 | 118 | 118 | 118 | 117 | 123 | 124 | 123 | 123 | 125 | 125 | 125 | 126 | 125 | 1049 r | 1254 r | 130 r | 63.1 |
| github_events | 191 | 190 | 294 | 289 | 293 | 294 | 300 | 301 | 294 | 296 | 309 | 311 | 314 | 314 | 370 | 369 | 370 | 370 | 383 | 6213 | 3979 | 407 | 184 |

| `read` | baseline : before-utf8-fix | new-tree : before-utf8-fix | renamed-tree : before-utf8-fix | powers-tree : before-utf8-fix | small-values-tree : before-utf8-fix | errors-tree : before-utf8-fix | writer-tree : before-utf8-fix | fields-tree : before-utf8-fix | lines-tree : before-utf8-fix | half-index-tree : before-utf8-fix | pieces-tree : before-utf8-fix | floats-tree : before-utf8-fix | repeated-tree : before-utf8-fix | ascii-tree : before-utf8-fix | long-strings-tree : before-utf8-fix | long-integers-tree : before-utf8-fix | few-escapes-tree : before-utf8-fix | strings-tree : before-utf8-fix | strings-tree : core | exact : strings-tree | rounding : strings-tree | text : strings-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.999 | 2.32 | 2.23 | 2.31 | 2.30 | 2.24 | 2.31 | 2.31 | 2.31 | 2.19 | 2.27 | 2.25 | 2.19 | 4.38 | 4.37 | 4.41 | 4.41 | 8.38 | 8.36 | 4.45 simdjson |  |  |
| strings_escapes | 0.999 | 1.02 | 1.02 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.03 | 1.03 | 1.03 | 1.04 | 1.11 | 1.11 | 1.10 | 1.11 | 1.12 | 1.13 | 6.18 simdjson |  |  |
| strings_unicode_escapes | 1.02 | 2.04 | 2.05 | 2.04 | 2.04 | 2.04 | 2.03 | 2.05 | 2.04 | 2.03 | 2.04 | 2.05 | 2.03 | 2.03 | 2.01 | 2.01 | 2.03 | 2.03 | 2.03 | 6.27 simdjson |  |  |
| strings_non_ascii | 1.00 | 1.60 | 1.58 | 1.60 | 1.60 | 1.63 | 1.61 | 1.63 | 1.63 | 1.60 | 1.59 | 1.57 | 1.62 | 1.54 | 1.57 | 1.55 | 1.56 | 1.64 | 1.65 | 14.6 simdjson |  |  |
| texts_lines | 1.00 | 1.22 | 1.21 | 1.22 | 1.22 | 1.21 | 1.23 | 1.22 | 1.23 | 1.22 | 1.22 | 1.22 | 1.23 | 1.52 | 1.53 | 1.53 | 1.51 | 1.62 | 1.62 | 8.12 simdjson |  |  |
| texts_french | 0.993 | 1.61 | 1.62 | 1.60 | 1.61 | 1.57 | 1.59 | 1.58 | 1.61 | 1.63 | 1.64 | 1.60 | 1.60 | 1.59 | 1.57 | 1.61 | 1.58 | 1.59 | 1.59 | 20.7 simdjson |  |  |
| texts_short | 1.02 | 1.21 | 1.22 | 1.23 | 1.22 | 1.24 | 1.22 | 1.23 | 1.22 | 1.24 | 1.24 | 1.29 | 1.23 | 1.63 | 1.64 | 1.62 | 1.62 | 1.66 | 1.57 | 10.7 simdjson |  |  |
| whitespace | 0.995 | 2.28 | 2.29 | 2.31 | 2.62 | 2.69 | 2.70 | 2.70 | 2.66 | 2.75 | 2.75 | 2.75 | 2.74 | 2.73 | 2.73 | 2.73 | 2.74 | 2.70 | 2.67 | 4.85 simdjson |  |  |
| small_containers | 0.988 | 0.963 | 0.961 | 0.973 | 1.14 | 1.15 | 1.16 | 1.14 | 1.14 | 1.19 | 1.22 | 1.21 | 1.18 | 1.20 | 1.20 | 1.19 | 1.21 | 1.19 | 1.22 | 6.43 yyjson |  |  |
| array_flat | 1.00 | 1.66 | 1.65 | 1.68 | 1.63 | 1.71 | 1.69 | 1.68 | 1.69 | 1.90 | 1.89 | 1.87 | 1.86 | 1.88 | 1.87 | 1.89 | 1.89 | 1.86 | 1.93 | 4.28 yyjson |  |  |
| object_flat | 0.998 | 1.17 | 1.19 | 1.17 | 1.17 | 1.18 | 1.18 | 1.18 | 1.18 | 1.19 | 1.20 | 1.20 | 1.20 | 1.21 | 1.21 | 1.24 | 1.22 | 1.23 | 1.60 | 65.0 simdjson |  |  |
| records | 0.945 | 1.63 | 1.61 | 1.64 | 1.59 | 1.67 | 1.65 | 1.61 | 1.60 | 1.69 | 1.68 | 1.68 | 1.66 | 1.77 | 1.75 | 1.76 | 1.76 | 1.73 | 1.88 | 0.533 lean-core | 9.88 simdjson |  |
| nested_100 | 0.998 | 0.970 | 0.959 | 0.985 | 0.977 | 0.991 | 1.00 | 0.985 | 0.995 | 1.02 | 1.04 | 1.05 | 1.03 | 1.04 | 1.03 | 1.04 | 1.04 | 1.00 | 1.07 | 14.9 yyjson |  |  |
| integers | 0.983 | 1.34 | 1.32 | 1.37 | 1.34 | 1.43 | 1.39 | 1.41 | 1.41 | 1.44 | 1.48 | 1.47 | 1.44 | 1.46 | 1.48 | 1.46 | 1.45 | 1.47 | 1.47 | 5.42 yyjson |  |  |
| decimals_17 | 0.996 | 7.32 | 7.34 | 7.33 | 7.28 | 7.81 | 7.65 | 7.75 | 7.77 | 8.37 | 8.45 | 8.51 | 8.34 | 8.49 | 8.52 | 8.23 | 8.22 | 8.40 | 8.29 | 0.121 lean-core | 4.45 simdjson |  |
| exponents | 0.994 | 4.99 | 5.09 | 5.02 | 5.17 | 5.47 | 5.41 | 5.39 | 5.38 | 5.57 | 5.56 | 5.42 | 5.42 | 5.57 | 5.59 | 5.35 | 5.45 | 5.53 | 5.50 | 0.182 lean-core | 3.28 yyjson |  |
| documents_100k | 1.00 | 1.15 | 1.14 | 1.18 | 1.17 | 1.17 | 1.16 | 1.17 | 1.17 | 1.18 | 1.18 | 1.18 | 1.18 | 1.22 | 1.22 | 1.23 | 1.24 | 1.24 | 1.29 | 0.777 lean-core | 12.8 simdjson |  |
| size_1KB | 0.989 | 1.50 | 1.49 | 1.52 | 1.56 | 1.57 | 1.58 | 1.57 | 1.56 | 1.60 | 1.60 | 1.59 | 1.59 | 1.66 | 1.65 | 1.65 | 1.66 | 1.64 | 1.71 | 0.585 lean-core | 14.2 yyjson |  |
| size_100KB | 0.987 | 1.59 | 1.58 | 1.59 | 1.61 | 1.62 | 1.63 | 1.62 | 1.61 | 1.66 | 1.66 | 1.66 | 1.66 | 1.75 | 1.75 | 1.74 | 1.75 | 1.76 | 1.86 | 0.539 lean-core | 11.6 yyjson |  |
| size_10MB | 0.990 | 1.64 | 1.62 | 1.64 | 1.63 | 1.65 | 1.66 | 1.64 | 1.62 | 1.68 | 1.70 | 1.69 | 1.69 | 1.76 | 1.76 | 1.77 | 1.75 | 1.77 | 1.85 | 0.540 lean-core | 10.1 simdjson |  |
| twitter | 1.01 | 1.68 | 1.67 | 1.68 | 1.69 | 1.71 | 1.71 | 1.71 | 1.70 | 1.83 | 1.82 | 1.83 | 1.84 | 1.92 | 1.91 | 1.92 | 1.92 | 1.96 | 2.09 | 16.2 simdjson |  |  |
| citm_catalog | 1.00 | 2.12 | 2.13 | 2.16 | 2.14 | 2.20 | 2.19 | 2.17 | 2.19 | 2.15 | 2.17 | 2.18 | 2.14 | 2.14 | 2.14 | 2.14 | 2.13 | 2.17 | 2.09 | 9.42 simdjson |  |  |
| canada | 0.996 | 6.29 | 6.24 | 6.35 | 6.18 | 6.43 | 6.48 | 6.47 | 6.49 | 6.58 | 6.61 | 6.75 | 6.62 | 6.66 | 6.65 | 6.57 | 6.62 | 6.73 | 6.77 | 0.148 lean-core | 5.31 simdjson |  |
| twitterescaped | 1.01 | 1.74 | 1.74 | 1.73 | 1.76 | 1.78 | 1.77 | 1.77 | 1.77 | 1.96 | 1.95 | 1.97 | 1.96 | 2.03 | 2.04 | 2.04 | 2.05 | 2.06 | 2.16 | 14.6 simdjson |  |  |
| gsoc-2018 | 1.00 | 1.52 | 1.52 | 1.51 | 1.52 | 1.53 | 1.53 | 1.53 | 1.52 | 1.52 | 1.54 | 1.53 | 1.53 | 1.84 | 1.83 | 1.83 | 1.82 | 2.05 | 2.10 | 12.1 simdjson |  |  |
| poet | 0.987 | 1.32 | 1.32 | 1.32 | 1.31 | 1.31 | 1.32 | 1.32 | 1.32 | 1.41 | 1.41 | 1.41 | 1.41 | 1.44 | 1.44 | 1.45 | 1.45 | 1.49 | 1.51 | 12.9 simdjson |  |  |
| lottie | 0.987 | 1.62 | 1.60 | 1.65 | 1.73 | 1.78 | 1.78 | 1.77 | 1.76 | 1.85 | 1.86 | 1.85 | 1.85 | 1.88 | 1.88 | 1.89 | 1.90 | 1.88 | 1.98 | 0.505 lean-core | 10.0 yyjson |  |
| github_events | 0.995 | 1.54 | 1.51 | 1.53 | 1.53 | 1.57 | 1.57 | 1.54 | 1.55 | 1.61 | 1.62 | 1.64 | 1.64 | 1.93 | 1.93 | 1.94 | 1.94 | 2.00 | 2.09 | 16.2 simdjson |  |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-utf8-fix | ours:baseline | ours:new-document | ours:renamed-document | ours:powers-document | ours:small-values-document | ours:errors-document | ours:writer-document | ours:fields-document | ours:lines-document | ours:half-index-document | ours:pieces-document | ours:floats-document | ours:repeated-document | ours:ascii-document | ours:long-strings-document | ours:long-integers-document | ours:few-escapes-document | ours:strings-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 81.0 | 80.3 | 137 | 137 | 147 | 148 | 149 | 151 | 154 | 154 | 160 | 160 | 160 | 157 | 164 | 162 | 164 | 163 | 166 | 758 | 654 | 373 | 77.1 |
| documents_100k | 77.9 | 78.6 | 122 | 121 | 131 | 131 | 130 | 130 | 134 | 136 | 139 | 137 | 138 | 137 | 145 | 142 | 143 | 140 | 142 | 1095 | 733 | 468 | 75.6 |
| size_1KB | 81.2 | 80.7 | 140 | 137 | 150 | 149 | 150 | 151 | 157 | 160 | 160 | 160 | 160 | 160 | 166 | 167 | 168 | 167 | 166 | 1303 | 1163 | 547 | 78.5 |
| size_100KB | 84.7 | 84.0 | 140 | 137 | 149 | 148 | 151 | 151 | 158 | 159 | 163 | 160 | 162 | 161 | 167 | 167 ~ | 169 | 168 | 168 | 912 | 790 | 386 | 80.8 |
| size_10MB | 77.1 | 76.1 | 132 | 130 | 142 | 141 | 141 | 144 | 150 | 149 | 154 | 151 | 152 | 151 | 157 | 156 | 159 | 158 | 160 | 744 | 632 | 369 | 73.6 |
| canada | 15.3 | 15.2 | 58.8 | 60.4 | 64.1 | 64.5 | 65.1 | 63.9 | 65.1 | 64.8 | 65.1 | 65.4 | 270 | 272 | 271 | 271 | 265 | 264 | 272 | 1488 | 1362 | 978 | 15.1 |

| `read-typed` | baseline : before-utf8-fix | new-document : before-utf8-fix | renamed-document : before-utf8-fix | powers-document : before-utf8-fix | small-values-document : before-utf8-fix | errors-document : before-utf8-fix | writer-document : before-utf8-fix | fields-document : before-utf8-fix | lines-document : before-utf8-fix | half-index-document : before-utf8-fix | pieces-document : before-utf8-fix | floats-document : before-utf8-fix | repeated-document : before-utf8-fix | ascii-document : before-utf8-fix | long-strings-document : before-utf8-fix | long-integers-document : before-utf8-fix | few-escapes-document : before-utf8-fix | strings-document : before-utf8-fix | strings-document : core | fastest : strings-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 0.992 | 1.69 | 1.69 | 1.81 | 1.82 | 1.84 | 1.86 | 1.90 | 1.91 | 1.97 | 1.97 | 1.98 | 1.94 | 2.03 | 2.00 | 2.02 | 2.02 | 2.05 | 2.15 | 4.57 simdjson |
| documents_100k | 1.01 | 1.57 | 1.55 | 1.68 | 1.69 | 1.67 | 1.67 | 1.72 | 1.75 | 1.78 | 1.75 | 1.77 | 1.76 | 1.86 | 1.83 | 1.84 | 1.80 | 1.82 | 1.87 | 7.73 simdjson |
| size_1KB | 0.993 | 1.72 | 1.69 | 1.85 | 1.83 | 1.85 | 1.85 | 1.93 | 1.97 | 1.97 | 1.97 | 1.97 | 1.97 | 2.05 | 2.05 | 2.07 | 2.06 | 2.04 | 2.11 | 7.87 simdjson |
| size_100KB | 0.991 | 1.65 | 1.62 | 1.76 | 1.74 | 1.78 | 1.78 | 1.87 | 1.88 | 1.92 | 1.89 | 1.91 | 1.90 | 1.97 | 1.98 | 2.00 | 1.98 | 1.98 | 2.07 | 5.44 simdjson |
| size_10MB | 0.987 | 1.72 | 1.68 | 1.84 | 1.83 | 1.83 | 1.87 | 1.95 | 1.93 | 1.99 | 1.96 | 1.97 | 1.96 | 2.04 | 2.02 | 2.07 | 2.06 | 2.07 | 2.17 | 4.66 simdjson |
| canada | 0.990 | 3.84 | 3.94 | 4.18 | 4.21 | 4.25 | 4.17 | 4.25 | 4.23 | 4.25 | 4.27 | 17.7 | 17.7 | 17.7 | 17.7 | 17.3 | 17.3 | 17.7 | 17.9 | 5.48 simdjson |

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:renamed-tree | ours:powers-tree | ours:small-values-tree | ours:errors-tree | ours:writer-tree | ours:fields-tree | ours:lines-tree | ours:half-index-tree | ours:pieces-tree | ours:floats-tree | ours:repeated-tree | ours:ascii-tree | ours:long-strings-tree | ours:long-integers-tree | ours:few-escapes-tree | ours:strings-tree | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 963 | 971 | 840 | 913 | 916 | 867 | 926 | 939 | 939 | 839 | 839 | 841 | 837 | 838 | 834 | 10768 | 10801 | 10809 | 11000 | 8814 | 29511 | 4435 | 959 |
| strings_escapes | 185 | 185 | 251 | 249 | 254 | 240 | 254 | 255 | 256 | 243 | 242 | 242 | 250 | 252 | 243 | 252 | 253 | 250 | 250 | 574 | 545 | 502 | 187 |
| strings_unicode_escapes | 758 | 2102 | 2014 | 2162 | 2198 | 2028 | 2187 | 2239 | 2255 | 2044 | 2045 | 2041 | 2038 | 2035 | 2089 | 17910 | 17874 | 17707 | 17711 | 25343 | 1305 | 9470 | 2094 |
| strings_non_ascii | 430 | 876 | 803 | 832 | 882 | 817 | 882 | 891 | 897 | 807 | 810 | 807 | 808 | 809 | 834 | 6722 | 6761 | 6725 | 6747 | 8193 | 25583 | 4110 | 876 |
| texts_lines | 269 | 268 | 480 | 483 | 480 | 455 | 477 ~ | 481 | 485 | 457 | 457 | 460 | 479 | 483 | 461 | 486 | 483 | 467 | 460 | 2066 | 2113 | 1937 | 271 |
| texts_french | 266 | 899 | 813 | 831 | 892 | 832 | 892 | 901 | 896 | 822 | 823 | 821 | 819 | 821 | 833 | 7785 | 7821 | 7662 | 7742 | 8353 | 26569 | 4109 | 888 |
| texts_short | 312 | 314 | 562 | 559 | 550 | 547 | 552 | 641 | 649 | 629 | 629 | 628 | 632 | 633 | 622 | 1137 | 1136 | 1123 | 1117 | 1783 | 2293 | 1476 | 319 |
| whitespace | 942 | 938 | 2230 | 2229 | 2306 | 2253 | 2296 | 3836 | 3858 | 3900 | 3861 | 3882 | 3836 | 3856 | 3933 | 3847 | 3835 | 3884 | 3830 | 4832 | 8893 | 5932 | 845 |
| small_containers | 53.1 | 54.4 | 102 | 103 | 103 | 103 | 103 | 194 | 197 | 199 | 200 | 197 | 197 | 198 | 198 | 200 | 200 | 199 | 199 | 347 | 596 | 260 | 51.8 |
| array_flat | 122 ~ | 123 ~ | 302 | 296 | 310 | 304 | 308 | 484 | 481 | 489 | 477 | 489 | 484 | 484 | 491 | 486 | 482 | 484 | 483 | 624 | 1706 | 796 | 101 ~ |
| object_flat | 153 ~ | 140 ~ | 576 | 561 | 540 | 568 | 544 | 791 | 790 | 819 | 827 | 828 | 828 | 826 | 811 | 1193 | 1181 | 1130 | 1096 | 2310 | 4686 | 1018 | 134 ~ |
| records | 132 | 130 | 269 | 269 | 304 | 307 | 305 | 519 | 518 | 526 | 530 | 531 | 527 | 531 | 535 | 594 | 599 ~ | 594 | 592 | 1104 r | 1567 r | 873 r | 130 |
| nested_100 | 73.9 | 73.5 | 131 | 131 | 126 | 132 | 127 | 195 | 199 | 202 | 198 | 200 | 201 | 201 | 202 | 202 | 201 | 200 | 202 | 973 | 1521 | 181 | 71.5 |
| integers | 56.5 | 56.4 | 146 | 140 | 146 | 144 | 147 | 302 | 301 | 299 | 299 | 300 | 290 | 291 | 301 | 292 | 292 | 298 | 291 | 1059 | 2724 | 677 | 54.6 |
| decimals_17 | 72.9 | 73.1 | 105 | 106 | 304 | 301 | 298 | 353 | 371 ~ | 424 | 430 | 436 | 389 | 409 ~ | 429 | 393 | 387 | 376 | 379 | 999 r | 1139 r | 1498 R | 71.8 |
| exponents | 0.598 | 0.599 | 73.9 | 73.0 | 121 | 120 | 122 | 183 | 184 | 182 | 177 | 180 | 180 | 182 | 179 | 181 | 181 | 182 | 183 | 589 r | 526 r | 577 R | 0.596 |
| documents_100k | 116 | 116 | 253 | 250 | 280 | 287 | 281 | 433 | 436 | 440 | 447 | 437 | 446 | 445 | 445 | 488 | 491 | 491 | 483 | 649 r | 1309 r | 792 r | 115 |
| size_1KB | 128 | 129 | 277 | 277 | 311 | 325 | 316 | 561 | 572 | 611 | 614 | 615 | 619 | 624 | 619 | 723 | 739 | 704 | 693 | 1450 r | 2714 r | 1110 r | 128 |
| size_100KB | 135 | 134 | 276 | 275 | 312 | 320 | 313 | 534 | 541 | 546 | 549 | 546 | 555 | 552 | 552 | 633 | 623 | 642 | 624 | 1262 r | 2071 r | 979 r | 132 |
| size_10MB | 129 | 126 | 267 | 266 | 299 | 306 | 298 | 510 | 512 | 524 | 523 | 525 | 527 | 527 | 528 | 597 | 592 | 593 | 588 | 1003 r | 1567 r | 799 r | 128 |
| twitter | 447 | 457 | 763 | 761 | 716 | 755 | 735 | 958 | 949 | 996 | 1007 | 1001 | 1007 | 1009 | 1001 | 1704 | 1708 | 1712 | 1679 | 4666 | 7799 | 2830 ~ | 455 |
| citm_catalog | 623 | 636 | 1150 | 1161 | 1133 | 1152 | 1135 | 2128 | 2138 | 2186 | 2192 | 2197 | 2173 | 2179 | 2206 | 2529 | 2520 | 2493 | 2475 | 6433 | 11990 | 5044 | 622 |
| canada | 75.5 | 75.3 | 112 | 118 | 324 | 321 | 328 | 413 | 414 | 453 | 434 | 454 | 425 | 410 | 447 | 420 | 413 | 406 | 420 | 1161 r | 1325 r | 1098 R | 74.8 |
| twitterescaped | 398 | 407 | 682 | 678 | 636 | 674 | 653 | 847 | 849 | 879 | 891 | 884 | 894 | 894 | 889 | 1516 | 1512 | 1522 | 1498 | 4163 | 5290 | 2495 | 406 |
| gsoc-2018 | 333 | 338 | 590 | 587 | 577 | 592 | 583 | 608 | 614 | 612 | 608 | 613 | 603 | 606 | 612 | 811 | 805 | 1397 | 1390 | 5802 | 4768 | 3192 | 349 |
| poet | 530 | 634 | 767 | 769 | 756 | 807 | 754 | 903 | 905 | 909 | 912 | 907 | 849 | 853 | 912 | 3985 | 3920 | 3744 | 3807 | 5023 | 12728 | 3222 | 630 |
| lottie | 71.6 | 71.1 | 139 | 140 | 177 | 181 | 178 | 402 | 401 | 407 | 414 | 410 | 405 | 406 | 412 | 436 | 433 | 431 | 432 | 857 r | 1252 r ~ | 665 r | 71.5 |
| github_events | 469 | 465 | 718 | 718 | 692 | 707 | 699 | 868 | 875 | 866 | 872 | 868 | 860 | 867 | 874 | 1850 | 1844 | 1784 | 1796 | 5389 | 8729 | 2666 | 467 |

| `write` | baseline : before-utf8-fix | new-tree : before-utf8-fix | renamed-tree : before-utf8-fix | powers-tree : before-utf8-fix | small-values-tree : before-utf8-fix | errors-tree : before-utf8-fix | writer-tree : before-utf8-fix | fields-tree : before-utf8-fix | lines-tree : before-utf8-fix | half-index-tree : before-utf8-fix | pieces-tree : before-utf8-fix | floats-tree : before-utf8-fix | repeated-tree : before-utf8-fix | ascii-tree : before-utf8-fix | long-strings-tree : before-utf8-fix | long-integers-tree : before-utf8-fix | few-escapes-tree : before-utf8-fix | strings-tree : before-utf8-fix | strings-tree : core | exact : strings-tree | rounding : strings-tree | text : strings-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.01 | 0.872 | 0.948 | 0.951 | 0.900 | 0.962 | 0.975 | 0.975 | 0.871 | 0.871 | 0.873 | 0.869 | 0.870 | 0.866 | 11.2 | 11.2 | 11.2 | 11.4 | 11.5 | 2.68 yyjson |  |  |
| strings_escapes | 0.997 | 1.35 | 1.34 | 1.37 | 1.29 | 1.37 | 1.37 | 1.38 | 1.31 | 1.31 | 1.31 | 1.35 | 1.36 | 1.31 | 1.36 | 1.36 | 1.35 | 1.35 | 1.34 | 2.29 simdjson |  |  |
| strings_unicode_escapes | 2.77 | 2.66 | 2.85 | 2.90 | 2.68 | 2.89 | 2.95 | 2.98 | 2.70 | 2.70 | 2.69 | 2.69 | 2.69 | 2.76 | 23.6 | 23.6 | 23.4 | 23.4 | 8.46 | 1.43 simdjson |  |  |
| strings_non_ascii | 2.04 | 1.87 | 1.94 | 2.05 | 1.90 | 2.05 | 2.07 | 2.09 | 1.88 | 1.89 | 1.88 | 1.88 | 1.88 | 1.94 | 15.6 | 15.7 | 15.7 | 15.7 | 7.71 | 3.79 yyjson |  |  |
| texts_lines | 0.993 | 1.78 | 1.79 | 1.78 | 1.69 | 1.77 | 1.79 | 1.80 | 1.70 | 1.69 | 1.71 | 1.78 | 1.79 | 1.71 | 1.80 | 1.79 | 1.73 | 1.71 | 1.70 | 4.60 yyjson |  |  |
| texts_french | 3.39 | 3.06 | 3.13 | 3.36 | 3.13 | 3.36 | 3.39 | 3.37 | 3.10 | 3.10 | 3.09 | 3.08 | 3.09 | 3.14 | 29.3 | 29.4 | 28.9 | 29.2 | 8.72 | 3.43 yyjson |  |  |
| texts_short | 1.01 | 1.80 | 1.79 | 1.76 | 1.75 | 1.77 | 2.05 | 2.08 | 2.02 | 2.01 | 2.01 | 2.02 | 2.03 | 1.99 | 3.64 | 3.64 | 3.60 | 3.58 | 3.51 | 2.05 yyjson |  |  |
| whitespace | 0.996 | 2.37 | 2.37 | 2.45 | 2.39 | 2.44 | 4.07 | 4.10 | 4.14 | 4.10 | 4.12 | 4.07 | 4.09 | 4.17 | 4.08 | 4.07 | 4.12 | 4.07 | 4.53 | 2.32 yyjson |  |  |
| small_containers | 1.02 | 1.92 | 1.94 | 1.94 | 1.93 | 1.94 | 3.65 | 3.72 | 3.74 | 3.76 | 3.72 | 3.71 | 3.73 | 3.72 | 3.77 | 3.76 | 3.75 | 3.74 | 3.84 | 3.00 yyjson |  |  |
| array_flat | 1.01 | 2.48 | 2.43 | 2.55 | 2.49 | 2.53 | 3.97 | 3.95 | 4.01 | 3.91 | 4.01 | 3.97 | 3.97 | 4.03 | 3.99 | 3.96 | 3.98 | 3.96 | 4.76 | 3.53 yyjson |  |  |
| object_flat | 0.918 | 3.77 | 3.67 | 3.53 | 3.71 | 3.56 | 5.17 | 5.17 | 5.35 | 5.41 | 5.41 | 5.41 | 5.40 | 5.30 | 7.80 | 7.72 | 7.39 | 7.16 | 8.21 | 4.28 yyjson |  |  |
| records | 0.988 | 2.04 | 2.04 | 2.31 | 2.33 | 2.32 | 3.94 | 3.93 | 3.99 | 4.02 | 4.03 | 4.00 | 4.03 | 4.06 | 4.51 | 4.55 | 4.51 | 4.49 | 4.56 | 0.219 lean-core | 2.65 yyjson |  |
| nested_100 | 0.995 | 1.77 | 1.77 | 1.70 | 1.79 | 1.71 | 2.63 | 2.69 | 2.73 | 2.68 | 2.70 | 2.72 | 2.72 | 2.73 | 2.73 | 2.72 | 2.71 | 2.73 | 2.82 | 7.54 yyjson |  |  |
| integers | 0.999 | 2.59 | 2.47 | 2.58 | 2.55 | 2.61 | 5.35 | 5.32 | 5.29 | 5.30 | 5.30 | 5.14 | 5.15 | 5.34 | 5.16 | 5.16 | 5.28 | 5.14 | 5.32 | 9.37 yyjson |  |  |
| decimals_17 | 1.00 | 1.45 | 1.45 | 4.17 | 4.13 | 4.08 | 4.84 | 5.09 | 5.81 | 5.90 | 5.98 | 5.33 | 5.61 | 5.89 | 5.39 | 5.30 | 5.16 | 5.20 | 5.28 | 0.189 lean-core | 3.95 serde |  |
| exponents | 1.00 | 124 | 122 | 202 | 201 | 203 | 306 | 308 | 304 | 296 | 301 | 302 | 304 | 299 | 302 | 303 | 304 | 306 | 307 | 0.00326 lean-core | 3.22 simdjson |  |
| documents_100k | 1.00 | 2.18 | 2.15 | 2.41 | 2.47 | 2.41 | 3.73 | 3.75 | 3.78 | 3.85 | 3.76 | 3.84 | 3.83 | 3.82 | 4.20 | 4.22 | 4.22 | 4.15 | 4.20 | 0.238 lean-core | 2.71 yyjson |  |
| size_1KB | 1.01 | 2.16 | 2.16 | 2.42 | 2.53 | 2.46 | 4.37 | 4.45 | 4.75 | 4.78 | 4.78 | 4.82 | 4.86 | 4.82 | 5.63 | 5.75 | 5.48 | 5.39 | 5.39 | 0.185 lean-core | 3.92 yyjson |  |
| size_100KB | 0.991 | 2.05 | 2.04 | 2.31 | 2.37 | 2.32 | 3.96 | 4.01 | 4.05 | 4.07 | 4.05 | 4.11 | 4.10 | 4.09 | 4.69 | 4.62 | 4.76 | 4.62 | 4.72 | 0.212 lean-core | 3.32 yyjson |  |
| size_10MB | 0.977 | 2.06 | 2.05 | 2.31 | 2.36 | 2.30 | 3.94 | 3.96 | 4.05 | 4.04 | 4.06 | 4.07 | 4.07 | 4.08 | 4.61 | 4.58 | 4.58 | 4.54 | 4.60 | 0.217 lean-core | 2.67 yyjson |  |
| twitter | 1.02 | 1.71 | 1.70 | 1.60 | 1.69 | 1.65 | 2.14 | 2.12 | 2.23 | 2.25 | 2.24 | 2.25 | 2.26 | 2.24 | 3.81 | 3.82 | 3.83 | 3.76 | 3.69 | 4.64 yyjson |  |  |
| citm_catalog | 1.02 | 1.85 | 1.86 | 1.82 | 1.85 | 1.82 | 3.42 | 3.43 | 3.51 | 3.52 | 3.53 | 3.49 | 3.50 | 3.54 | 4.06 | 4.05 | 4.00 | 3.97 | 3.98 | 4.84 yyjson |  |  |
| canada | 0.996 | 1.48 | 1.56 | 4.29 | 4.25 | 4.34 | 5.46 | 5.48 | 6.00 | 5.75 | 6.01 | 5.63 | 5.42 | 5.91 | 5.56 | 5.46 | 5.37 | 5.56 | 5.61 | 0.178 lean-core | 3.15 yyjson |  |
| twitterescaped | 1.02 | 1.71 | 1.70 | 1.60 | 1.69 | 1.64 | 2.13 | 2.13 | 2.21 | 2.24 | 2.22 | 2.25 | 2.25 | 2.23 | 3.81 | 3.80 | 3.82 | 3.76 | 3.69 | 3.53 yyjson |  |  |
| gsoc-2018 | 1.01 | 1.77 | 1.76 | 1.73 | 1.78 | 1.75 | 1.83 | 1.84 | 1.84 | 1.83 | 1.84 | 1.81 | 1.82 | 1.84 | 2.44 | 2.42 | 4.19 | 4.17 | 3.99 | 4.17 simdjson |  |  |
| poet | 1.20 | 1.45 | 1.45 | 1.43 | 1.52 | 1.42 | 1.70 | 1.71 | 1.71 | 1.72 | 1.71 | 1.60 | 1.61 | 1.72 | 7.52 | 7.40 | 7.07 | 7.18 | 6.04 | 3.34 yyjson |  |  |
| lottie | 0.992 | 1.94 | 1.95 | 2.48 | 2.53 | 2.49 | 5.61 | 5.60 | 5.69 | 5.77 | 5.73 | 5.65 | 5.67 | 5.75 | 6.09 | 6.05 | 6.02 | 6.03 | 6.03 | 0.166 lean-core | 2.90 yyjson |  |
| github_events | 0.992 | 1.53 | 1.53 | 1.47 | 1.51 | 1.49 | 1.85 | 1.86 | 1.85 | 1.86 | 1.85 | 1.83 | 1.85 | 1.86 | 3.94 | 3.93 | 3.80 | 3.83 | 3.84 | 4.86 yyjson |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:before-utf8-fix | ours:baseline | ours:new-document | ours:renamed-document | ours:powers-document | ours:small-values-document | ours:errors-document | ours:writer-document | ours:fields-document | ours:lines-document | ours:half-index-document | ours:pieces-document | ours:floats-document | ours:repeated-document | ours:ascii-document | ours:long-strings-document | ours:long-integers-document | ours:few-escapes-document | ours:strings-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 67.3 | 67.1 | 43.2 | 43.0 | 275 | 284 | 276 | 370 | 364 | 366 | 376 | 353 | 355 | 360 | 362 | 394 | 394 | 394 | 397 | 1846 | 984 | 1151 | 67.1 |
| documents_100k | 63.0 | 63.6 | 42.4 | 42.4 | 243 | 245 | 240 | 316 | 314 | 318 | 318 | 308 | 307 | 308 | 307 | 334 | 327 | 328 | 334 | 1356 | 807 | 1107 | 62.7 |
| size_1KB | 65.4 | 65.8 | 42.7 | 43.0 | 305 | 316 | 305 | 410 | 408 | 409 | 417 | 395 | 399 | 406 | 403 | 437 | 431 | 436 | 438 | 2683 | 1384 | 1477 | 65.6 |
| size_100KB | 69.5 | 69.8 | 42.9 | 42.9 | 282 | 286 | 277 | 380 | 372 | 374 | 386 | 364 | 360 | 366 | 370 | 409 | 410 | 405 | 413 | 2587 | 1164 | 1249 | 69.2 |
| size_10MB | 64.0 | 64.4 | 42.9 | 42.9 | 265 | 273 | 264 | 355 | 349 | 354 | 364 | 340 | 340 | 346 | 345 | 378 | 378 | 380 | 380 | 1528 | 871 | 1132 | 63.6 |
| canada | 43.1 | 43.4 | 7.19 | 7.23 | 85.1 | 86.4 | 85.5 | 88.3 | 86.0 | 90.5 | 88.2 | 86.7 | 125 | 132 | 133 | 126 | 131 | 131 | 129 | 1297 | 1042 | 1425 | 42.3 |

| `write-typed` | baseline : before-utf8-fix | new-document : before-utf8-fix | renamed-document : before-utf8-fix | powers-document : before-utf8-fix | small-values-document : before-utf8-fix | errors-document : before-utf8-fix | writer-document : before-utf8-fix | fields-document : before-utf8-fix | lines-document : before-utf8-fix | half-index-document : before-utf8-fix | pieces-document : before-utf8-fix | floats-document : before-utf8-fix | repeated-document : before-utf8-fix | ascii-document : before-utf8-fix | long-strings-document : before-utf8-fix | long-integers-document : before-utf8-fix | few-escapes-document : before-utf8-fix | strings-document : before-utf8-fix | strings-document : core | fastest : strings-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 0.997 | 0.641 | 0.639 | 4.08 | 4.22 | 4.11 | 5.50 | 5.41 | 5.44 | 5.58 | 5.25 | 5.27 | 5.35 | 5.38 | 5.85 | 5.86 | 5.86 | 5.90 | 5.92 | 4.65 simdjson |
| documents_100k | 1.01 | 0.673 | 0.673 | 3.85 | 3.89 | 3.80 | 5.01 | 4.98 | 5.04 | 5.04 | 4.89 | 4.87 | 4.89 | 4.87 | 5.30 | 5.18 | 5.21 | 5.30 | 5.33 | 4.06 simdjson |
| size_1KB | 1.01 | 0.652 | 0.656 | 4.67 | 4.82 | 4.66 | 6.27 | 6.24 | 6.25 | 6.37 | 6.04 | 6.10 | 6.21 | 6.15 | 6.67 | 6.58 | 6.67 | 6.70 | 6.68 | 6.12 simdjson |
| size_100KB | 1.00 | 0.617 | 0.618 | 4.05 | 4.12 | 3.99 | 5.47 | 5.35 | 5.38 | 5.56 | 5.23 | 5.18 | 5.27 | 5.32 | 5.88 | 5.90 | 5.83 | 5.94 | 5.97 | 6.26 simdjson |
| size_10MB | 1.01 | 0.670 | 0.670 | 4.15 | 4.26 | 4.13 | 5.55 | 5.45 | 5.54 | 5.68 | 5.31 | 5.32 | 5.41 | 5.39 | 5.91 | 5.91 | 5.93 | 5.93 | 5.97 | 4.02 simdjson |
| canada | 1.01 | 0.167 | 0.168 | 1.97 | 2.01 | 1.99 | 2.05 | 2.00 | 2.10 | 2.05 | 2.01 | 2.91 | 3.06 | 3.08 | 2.93 | 3.04 | 3.05 | 3.00 | 3.06 | 11.0 serde |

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
| canada | 208 | 0 | 110,918 |
| documents_100k | 103,973 | 0 | 96,027 |
| size_1KB | 11 | 0 | 11 |
| size_100KB | 1,027 | 0 | 951 |
| size_10MB | 101,870 | 0 | 93,590 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| twitterescaped | 2,108 | 0 | 1 |
| lottie | 18,809 | 0 | 7,260 |
| github_events | 149 | 0 | 0 |

### Length of the output of `write`, for each byte of input

|  | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:new-document | ours:renamed-tree | ours:renamed-document | ours:powers-tree | ours:powers-document | ours:small-values-tree | ours:small-values-document | ours:errors-tree | ours:errors-document | ours:writer-tree | ours:writer-document | ours:fields-tree | ours:fields-document | ours:lines-tree | ours:lines-document | ours:half-index-tree | ours:half-index-document | ours:pieces-tree | ours:pieces-document | ours:floats-tree | ours:floats-document | ours:repeated-tree | ours:repeated-document | ours:ascii-tree | ours:ascii-document | ours:long-strings-tree | ours:long-strings-document | ours:long-integers-tree | ours:long-integers-document | ours:few-escapes-tree | ours:few-escapes-document | ours:strings-tree | ours:strings-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| strings_escapes | 1.27 | 1.27 | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 | 0.98 | 0.98 | 1.27 |
| strings_unicode_escapes | 0.40 | 0.40 | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 | 0.40 | 0.40 | 0.40 |
| strings_non_ascii | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_lines | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_french | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_short | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| whitespace | 0.09 | 0.09 | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 | 0.09 | 0.09 | 0.09 |
| small_containers | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| array_flat | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| object_flat | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| nested_100 | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.96 | 0.96 | 0.96 | 1.00 |
| exponents | 8.49 | 8.49 | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.04 | 1.01 | 1.37 | 8.49 |
| documents_100k | 0.99 | 0.99 | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 | 0.99 | 0.99 | 0.99 |
| size_1KB | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| size_100KB | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| size_10MB | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| twitter | 0.74 | 0.74 | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.93 | 0.93 | 0.92 | 1.00 |
| twitterescaped | 0.83 | 0.83 | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 | 0.83 | 0.83 | 0.83 |
| gsoc-2018 | 0.92 | 0.92 | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 | 0.92 | 0.92 | 0.92 |
| poet | 0.94 | 0.94 | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 | 0.94 | 0.94 | 0.94 |
| lottie | 1.00 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 |
| github_events | 0.82 | 0.82 | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 | 0.82 | 0.82 | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:renamed-tree | ours:powers-tree | ours:small-values-tree | ours:errors-tree | ours:writer-tree | ours:fields-tree | ours:lines-tree | ours:half-index-tree | ours:pieces-tree | ours:floats-tree | ours:repeated-tree | ours:ascii-tree | ours:long-strings-tree | ours:long-integers-tree | ours:few-escapes-tree | ours:strings-tree | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.19 | 4.19 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 2.13 | 3.18 | 2.13 | 2.13 | 2.13 | 2.13 | 1.58 | 1.11 | 1.09 | 4.19 |
| strings_escapes | 3.15 | 3.15 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 2.13 | 2.16 | 3.18 | 2.13 | 2.16 | 2.16 | 2.13 | 1.44 | 2.17 | 0.961 | 3.15 |
| strings_unicode_escapes | 3.15 | 3.14 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 2.13 | 2.13 | 3.18 | 2.13 | 2.13 | 2.13 | 2.13 | 1.57 | 1.15 | 0.528 | 3.14 |
| strings_non_ascii | 3.15 | 3.15 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.21 | 3.18 | 2.13 | 2.13 | 3.18 | 2.13 | 2.13 | 2.13 | 2.13 | 1.42 | 1.13 | 1.14 | 3.15 |
| texts_lines | 3.14 | 3.14 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.21 | 3.18 | 3.18 | 2.13 | 2.13 | 3.18 | 2.13 | 2.13 | 2.13 | 2.13 | 1.26 | 1.15 | 1.09 | 3.14 |
| texts_french | 4.19 | 4.19 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 2.13 | 2.16 | 3.18 | 2.13 | 2.13 | 2.13 | 2.13 | 1.38 | 1.13 | 1.14 | 4.19 |
| texts_short | 6.29 | 6.29 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 5.28 | 4.23 | 4.23 | 5.28 | 4.26 | 4.23 | 4.23 | 4.23 | 2.69 | 2.47 | 4.23 | 6.29 |
| whitespace | 5.24 | 5.24 | 4.23 | 4.23 | 4.23 | 5.28 | 5.28 | 5.28 | 5.28 | 5.31 | 5.28 | 5.28 | 4.23 | 4.23 | 5.28 | 4.23 | 4.23 | 4.23 | 4.23 | 1.56 | 1.46 | 0.793 | 4.19 |
| small_containers | 22.0 | 22.0 | 25.2 | 25.2 | 25.2 | 20.0 | 20.0 | 20.0 | 20.0 | 20.0 | 16.8 | 16.8 | 15.8 | 15.8 | 16.8 | 15.8 | 15.8 | 15.8 | 15.8 | 10.7 | 8.51 | 47.7 | 22.0 |
| array_flat | 6.29 | 6.29 | 10.5 | 10.5 | 10.5 | 12.6 | 12.6 | 12.6 | 12.6 | 12.6 | 10.5 | 10.5 | 9.50 | 9.47 | 10.5 | 9.47 | 9.47 | 9.50 | 9.47 | 3.92 | 6.01 | 7.23 | 6.29 |
| object_flat | 10.5 | 10.5 | 12.7 | 12.7 | 12.7 | 12.7 | 12.7 | 12.7 | 12.7 | 12.7 | 11.6 | 11.6 | 10.6 | 10.6 | 11.7 | 10.6 | 10.6 | 10.6 | 10.6 | 4.36 | 3.21 | 7.65 | 10.5 |
| records | 11.5 | 11.5 | 10.5 | 10.5 | 10.5 | 10.5 | 10.5 | 10.5 | 10.5 | 10.6 | 9.47 | 9.47 | 8.43 | 8.43 | 9.47 | 8.43 | 8.43 | 8.43 | 8.43 | 5.15 | 3.36 | 10.4 | 11.5 |
| nested_100 | 25.2 | 25.2 | 23.1 | 23.1 | 23.1 | 23.1 | 23.1 | 23.1 | 23.1 | 23.1 | 21.0 | 21.0 | 20.0 | 20.0 | 21.0 | 20.0 | 20.0 | 20.0 | 20.0 | 10.2 | 8.29 | 102 | 25.2 |
| integers | 10.5 | 10.5 | 16.8 | 16.8 | 16.8 | 16.8 | 16.8 | 16.8 | 16.8 | 16.8 | 14.7 | 14.7 | 13.7 | 13.7 | 14.7 | 13.7 | 13.7 | 13.7 | 13.7 | 5.83 | 5.13 | 7.06 | 10.5 |
| decimals_17 | 7.94 | 7.94 | 6.33 | 6.33 | 6.33 | 6.32 | 6.33 | 6.33 | 6.33 | 6.33 | 5.28 | 5.28 | 4.23 | 4.23 | 5.28 | 4.23 | 4.23 | 4.23 | 4.23 | 2.02 | 2.60 | 2.69 | 7.94 |
| exponents | 12.3 | 12.3 | 9.47 | 9.47 | 9.47 | 9.47 | 9.47 | 9.47 | 9.47 | 9.47 | 8.46 | 8.42 | 7.37 | 7.37 | 8.46 | 7.37 | 7.37 | 7.37 | 7.37 | 3.91 | 3.21 | 4.27 | 12.3 |
| size_10MB | 10.5 | 10.5 | 7.14 | 6.93 | 6.93 | 6.93 | 6.93 | 6.93 | 6.93 | 7.14 | 5.88 | 5.88 | 5.89 | 5.88 | 5.88 | 5.89 | 5.88 | 5.88 | 5.88 | 4.04 | 3.45 | 10.5 | 10.5 |
| twitter | 3.35 | 3.35 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.53 | 3.42 | 6.75 | 6.75 | 6.75 | 6.75 | 6.85 | 6.75 | 6.75 | 2.02 | 2.11 | 4.12 | 3.35 |
| citm_catalog | 3.65 | 3.65 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.47 | 2.51 | 2.47 | 2.47 | 2.51 | 2.47 | 2.47 | 2.47 | 2.39 | 1.74 | 4.97 | 3.65 |
| canada | 10.9 | 10.9 | 7.48 | 7.48 | 7.48 | 7.48 | 7.48 | 7.48 | 7.48 | 7.48 | 6.55 | 6.55 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 2.09 | 2.49 | 4.58 | 10.9 |
| twitterescaped | 3.76 | 3.76 | 3.85 | 3.85 | 3.85 | 3.85 | 3.85 | 3.85 | 3.85 | 3.85 | 3.96 | 3.85 | 7.58 | 7.57 | 7.69 | 7.58 | 7.57 | 7.57 | 7.57 | 2.18 | 2.13 | 4.62 | 3.76 |
| gsoc-2018 | 3.15 | 3.15 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.19 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 3.17 | 1.62 | 1.76 | 1.93 | 3.15 |
| poet | 4.18 | 4.18 | 3.60 | 3.60 | 3.60 | 3.60 | 3.60 | 3.60 | 3.60 | 3.60 | 3.01 | 3.01 | 3.00 | 3.01 | 3.01 | 3.02 | 3.01 | 3.01 | 3.02 | 1.96 | 1.37 | 2.99 | 4.18 |

### The first call of `read` in a process, in times of a later one

|  | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:new-document | ours:renamed-tree | ours:renamed-document | ours:powers-tree | ours:powers-document | ours:small-values-tree | ours:small-values-document | ours:errors-tree | ours:errors-document | ours:writer-tree | ours:writer-document | ours:fields-tree | ours:fields-document | ours:lines-tree | ours:lines-document | ours:half-index-tree | ours:half-index-document | ours:pieces-tree | ours:pieces-document | ours:floats-tree | ours:floats-document | ours:repeated-tree | ours:repeated-document | ours:ascii-tree | ours:ascii-document | ours:long-strings-tree | ours:long-strings-document | ours:long-integers-tree | ours:long-integers-document | ours:few-escapes-tree | ours:few-escapes-document | ours:strings-tree | ours:strings-document | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.11 | 1.11 | 1.10 |  | 1.11 |  | 1.10 |  | 1.13 |  | 1.10 |  | 1.09 |  | 1.11 |  | 1.11 |  | 1.09 |  | 1.11 |  | 1.18 |  | 1.16 |  | 1.30 |  | 1.32 |  | 1.34 |  | 1.34 |  | 1.63 |  | 3.26 | 1.91 | 2.53 | 1.10 |
| strings_escapes | 1.04 | 1.03 | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.03 |  | 1.04 |  | 1.03 |  | 1.02 |  | 1.05 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.17 | 1.11 | 1.07 | 1.03 |
| strings_unicode_escapes | 1.03 | 1.02 | 1.05 |  | 1.05 |  | 1.05 |  | 1.05 |  | 1.06 |  | 1.05 |  | 1.05 |  | 1.06 |  | 1.05 |  | 1.06 |  | 1.05 |  | 1.04 |  | 1.05 |  | 1.04 |  | 1.04 |  | 1.06 |  | 1.06 |  | 1.24 | 1.25 | 1.06 | 1.02 |
| strings_non_ascii | 1.07 | 1.06 | 1.11 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.07 |  | 1.08 |  | 1.10 |  | 1.05 |  | 1.10 |  | 1.08 |  | 1.09 |  | 1.09 |  | 2.26 | 1.57 | 1.33 | 1.06 |
| texts_lines | 1.06 | 1.06 | 1.08 |  | 1.06 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.08 |  | 1.07 |  | 1.08 |  | 1.07 |  | 1.07 |  | 1.08 |  | 1.07 |  | 1.07 |  | 1.09 |  | 1.08 |  | 1.11 |  | 1.10 |  | 1.69 | 1.46 | 1.45 | 1.07 |
| texts_french | 1.09 | 1.07 | 1.04 |  | 1.06 |  | 1.07 |  | 1.08 |  | 1.05 |  | 1.06 |  | 1.07 |  | 1.06 |  | 1.09 |  | 1.09 |  | 1.09 |  | 1.06 |  | 1.06 |  | 1.07 |  | 1.11 |  | 1.06 |  | 1.08 |  | 2.47 | 1.32 | 1.24 | 1.08 |
| texts_short | 1.12 | 1.12 | 1.07 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.09 |  | 1.08 |  | 1.09 |  | 1.11 |  | 1.11 |  | 1.12 |  | 1.09 |  | 1.15 |  | 1.13 |  | 1.13 |  | 1.15 |  | 1.14 |  | 2.32 | 1.58 | 1.33 | 1.12 |
| whitespace | 1.16 | 1.15 | 1.26 |  | 1.27 |  | 1.25 |  | 1.37 |  | 1.41 |  | 1.40 |  | 1.39 |  | 1.37 |  | 1.40 |  | 1.40 |  | 1.38 |  | 1.37 |  | 1.40 |  | 1.40 |  | 1.38 |  | 1.37 |  | 1.38 |  | 1.81 | 1.78 | 1.22 | 1.14 |
| small_containers | 1.05 | 1.06 | 1.09 |  | 1.10 |  | 1.10 |  | 1.11 |  | 1.12 |  | 1.12 |  | 1.13 |  | 1.12 |  | 1.09 |  | 1.11 |  | 1.11 |  | 1.11 |  | 1.12 |  | 1.10 |  | 1.10 |  | 1.11 |  | 1.10 |  | 1.41 | 1.48 | 1.62 | 1.06 |
| array_flat | 1.07 | 1.08 | 1.18 |  | 1.19 |  | 1.18 |  | 1.23 |  | 1.26 |  | 1.22 |  | 1.23 |  | 1.25 |  | 1.22 |  | 1.21 |  | 1.21 |  | 1.21 |  | 1.21 |  | 1.20 |  | 1.21 |  | 1.21 |  | 1.21 |  | 1.39 | 1.75 | 1.44 | 1.10 |
| object_flat | 1.04 | 1.05 | 1.06 |  | 1.08 |  | 1.05 |  | 1.04 |  | 1.06 |  | 1.05 |  | 1.06 |  | 1.07 |  | 1.05 |  | 1.05 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.04 |  | 1.06 |  | 1.05 |  | 1.06 |  | 3.28 | 2.15 | 0.998 | 1.03 |
| records | 1.09 | 1.08 | 1.16 |  | 1.15 |  | 1.15 |  | 1.14 |  | 1.16 |  | 1.15 |  | 1.14 |  | 1.16 |  | 1.14 |  | 1.15 |  | 1.15 |  | 1.13 |  | 1.15 |  | 1.14 |  | 1.16 |  | 1.14 |  | 1.15 |  | 2.16 | 1.70 | 1.50 | 1.09 |
| nested_100 | 1.10 | 1.08 | 1.10 |  | 1.09 |  | 1.10 |  | 1.10 |  | 1.11 |  | 1.10 |  | 1.09 |  | 1.11 |  | 1.08 |  | 1.10 |  | 1.09 |  | 1.09 |  | 1.10 |  | 1.09 |  | 1.09 |  | 1.10 |  | 1.08 |  | 1.90 | 2.01 | 1.92 | 1.08 |
| integers | 1.09 | 1.07 | 1.19 |  | 1.19 |  | 1.21 |  | 1.20 |  | 1.22 |  | 1.19 |  | 1.20 |  | 1.20 |  | 1.19 |  | 1.20 |  | 1.19 |  | 1.17 |  | 1.20 |  | 1.19 |  | 1.19 |  | 1.19 |  | 1.19 |  | 1.41 | 1.60 | 1.38 | 1.10 |
| decimals_17 | 1.02 | 1.02 | 1.15 |  | 1.15 |  | 1.15 |  | 1.15 |  | 1.15 |  | 1.17 |  | 1.17 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.19 |  | 1.16 |  | 1.18 |  | 1.18 |  | 1.16 |  | 1.17 |  | 1.17 |  | 1.51 | 1.59 | 1.35 | 1.04 |
| exponents | 1.06 | 1.05 | 1.15 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.18 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.17 |  | 1.15 |  | 1.15 |  | 1.16 |  | 1.16 |  | 1.15 |  | 1.15 |  | 1.30 | 1.32 | 1.34 | 1.08 |
| documents_100k | 1.00 | 1.000 | 1.01 |  | 1.00 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.00 | 1.000 | 1.00 | 1.00 |
| size_1KB | 2.08 | 1.96 | 3.28 |  | 3.29 |  | 3.25 |  | 3.17 |  | 3.37 |  | 3.57 |  | 3.43 |  | 3.33 |  | 3.47 |  | 3.51 |  | 3.40 |  | 3.53 |  | 3.39 |  | 3.38 |  | 3.48 |  | 3.69 |  | 3.40 |  | 35.1 | 20.1 | 3.93 | 2.15 |
| size_100KB | 1.09 | 1.05 | 1.70 |  | 1.70 |  | 1.71 |  | 1.71 |  | 1.71 |  | 1.70 |  | 1.72 |  | 1.71 |  | 1.73 |  | 1.73 |  | 1.41 |  | 1.40 |  | 1.85 |  | 1.43 |  | 1.45 |  | 1.44 |  | 1.43 |  | 2.66 | 3.11 | 1.40 | 1.06 |
| size_10MB | 1.05 | 1.05 | 1.08 |  | 1.08 |  | 1.09 |  | 1.08 |  | 1.08 |  | 1.09 |  | 1.08 |  | 1.08 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.06 |  | 1.07 |  | 1.06 |  | 1.07 |  | 1.65 | 1.44 | 1.44 | 1.05 |
| twitter | 1.09 | 1.09 | 1.05 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.05 |  | 1.04 |  | 1.05 |  | 1.03 |  | 1.11 |  | 1.12 |  | 1.21 |  | 1.21 |  | 1.22 |  | 1.22 |  | 1.23 |  | 1.21 |  | 1.21 |  | 3.24 | 2.91 | 1.17 | 1.10 |
| citm_catalog | 1.11 | 1.09 | 1.10 |  | 1.10 |  | 1.10 |  | 1.09 |  | 1.09 |  | 1.11 |  | 1.11 |  | 1.11 |  | 1.09 |  | 1.10 |  | 1.09 |  | 1.09 |  | 1.10 |  | 1.09 |  | 1.09 |  | 1.11 |  | 1.10 |  | 2.94 | 2.34 | 1.77 | 1.12 |
| canada | 1.06 | 1.05 | 1.20 |  | 1.22 |  | 1.20 |  | 1.21 |  | 1.22 |  | 1.22 |  | 1.22 |  | 1.23 |  | 1.19 |  | 1.20 |  | 1.25 |  | 1.25 |  | 1.25 |  | 1.25 |  | 1.26 |  | 1.26 |  | 1.25 |  | 1.52 | 1.60 | 1.49 | 1.06 |
| twitterescaped | 1.08 | 1.08 | 1.04 |  | 1.04 |  | 1.02 |  | 1.04 |  | 1.03 |  | 1.03 |  | 1.03 |  | 1.04 |  | 1.12 |  | 1.12 |  | 1.21 |  | 1.20 |  | 1.20 |  | 1.22 |  | 1.22 |  | 1.22 |  | 1.21 |  | 2.70 | 2.43 | 1.18 | 1.07 |
| gsoc-2018 | 1.09 | 1.10 | 1.13 |  | 1.13 |  | 1.14 |  | 1.13 |  | 1.14 |  | 1.13 |  | 1.15 |  | 1.13 |  | 1.12 |  | 1.13 |  | 1.14 |  | 1.12 |  | 1.15 |  | 1.17 |  | 1.16 |  | 1.15 |  | 1.18 |  | 2.19 | 1.74 | 1.38 | 1.09 |
| poet | 1.11 | 1.10 | 1.08 |  | 1.10 |  | 1.09 |  | 1.08 |  | 1.07 |  | 1.08 |  | 1.09 |  | 1.08 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.12 |  | 2.16 | 1.98 | 1.50 | 1.11 |
| lottie | 1.13 | 1.19 | 1.12 |  | 1.13 |  | 1.12 |  | 1.12 |  | 1.13 |  | 1.13 |  | 1.13 |  | 1.12 |  | 1.14 |  | 1.15 |  | 1.15 |  | 1.13 |  | 1.13 |  | 1.15 |  | 1.14 |  | 1.14 |  | 1.15 |  | 2.38 | 2.55 | 1.57 | 1.13 |
| github_events | 1.16 | 1.16 | 2.26 |  | 2.26 |  | 2.24 |  | 2.23 |  | 2.28 |  | 2.29 |  | 2.26 |  | 2.25 |  | 1.33 |  | 1.34 |  | 1.36 |  | 1.39 |  | 1.44 |  | 1.46 |  | 1.47 |  | 1.45 |  | 1.40 |  | 4.87 | 3.97 | 1.40 | 1.18 |
