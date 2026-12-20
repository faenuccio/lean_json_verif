# Benchmark results: final-2 (final run)

Started 2026-12-20T14:27:46+01:00, finished 2026-12-20T18:31:22+01:00. Suite at commit `e018732a4d11c148`.

Measured by:

```
bench/bench.py run --final --name final-1-latest --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries ours:c-routines-tree ours:c-routines-document ours:c-routines-lean-tree ours:c-routines-lean-document lean-core serde yyjson simdjson python rapidjson nlohmann
bench/bench.py run --final --name final-1-later --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries yojson node jackson
bench/bench.py run --final --name final-2-baseline --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries ours:baseline
bench/bench.py run --final --name final-2-new-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:new-tree
bench/bench.py run --final --name final-2-new-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:new-document
bench/bench.py run --final --name final-2-writer-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:writer-tree
bench/bench.py run --final --name final-2-writer-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:writer-document
bench/bench.py run --final --name final-2-half-index-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:half-index-tree
bench/bench.py run --final --name final-2-half-index-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:half-index-document
bench/bench.py run --final --name final-2-strings-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:strings-tree
bench/bench.py run --final --name final-2-strings-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:strings-document
bench/bench.py run --final --name final-2-index-16-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:index-16-tree
bench/bench.py run --final --name final-2-index-16-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:index-16-document
bench/bench.py run --final --name final-2-direct-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:direct-tree
bench/bench.py run --final --name final-2-direct-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:direct-document
bench/bench.py run --final --name final-2-flat-numbers-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:flat-numbers-tree
bench/bench.py run --final --name final-2-flat-numbers-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:flat-numbers-document
bench/bench.py run --final --name final-2-name-hashes-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:name-hashes-tree
bench/bench.py run --final --name final-2-name-hashes-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:name-hashes-document
bench/bench.py run --final --name final-2-direct-typed-2-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:direct-typed-2-tree
bench/bench.py run --final --name final-2-direct-typed-2-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:direct-typed-2-document
bench/bench.py run --final --name final-2-zmij-floats-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:zmij-floats-tree
bench/bench.py run --final --name final-2-zmij-floats-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:zmij-floats-document
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 259 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 850 texts equal; 1028 texts and trees equal after rounding to the nearest; 30 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 4 wrong.
  * serde, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), products (read), products (read-typed), products (write), products (write-typed), events (read), events (read-typed), events (write), events (write-typed), canada (read), canada (read-typed), canada (write), canada (write-typed)
  * rapidjson, rounded otherwise: decimals_17 (read), decimals_17 (write), exponents (read), exponents (write), products (read), products (write), events (read), events (write), canada (read), canada (read-typed), canada (write), canada (write-typed)
  * lean-core, WRONG: products (write-typed), events (write-typed)
  * lean-core, rounded otherwise: canada (write-typed)
  * yojson, DIGITS LOST, though it should keep them: twitter (write), twitterescaped (write)
  * ours:baseline, WRONG: products (write-typed), events (write-typed)
  * ours:baseline, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 34 of 1912 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 8 of 2050 (python: 5, jackson: 3).
* Processes measured: 9698; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.5).
* Frequency while measuring: 2071 to 2100 MHz, median 2100. Temperature: 21 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:baseline | leanprover/lean4:v4.37.0 | `d037843eb6` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:writer-tree | leanprover/lean4:v4.37.0 | `bca59baff1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:writer-document | leanprover/lean4:v4.37.0 | `bca59baff1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:half-index-tree | leanprover/lean4:v4.37.0 | `9d112f69f2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:half-index-document | leanprover/lean4:v4.37.0 | `9d112f69f2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:strings-tree | leanprover/lean4:v4.37.0 | `b22bebed22` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:strings-document | leanprover/lean4:v4.37.0 | `b22bebed22` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:index-16-tree | leanprover/lean4:v4.37.0 | `29fad5a917` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:index-16-document | leanprover/lean4:v4.37.0 | `29fad5a917` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-tree | leanprover/lean4:v4.37.0 | `a71dccba83` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-document | leanprover/lean4:v4.37.0 | `a71dccba83` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:flat-numbers-tree | leanprover/lean4:v4.37.0 | `7caeeccbc5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:flat-numbers-document | leanprover/lean4:v4.37.0 | `7caeeccbc5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:name-hashes-tree | leanprover/lean4:v4.37.0 | `c09bbe8691` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:name-hashes-document | leanprover/lean4:v4.37.0 | `c09bbe8691` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-typed-2-tree | leanprover/lean4:v4.37.0 | `bbc690032e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:direct-typed-2-document | leanprover/lean4:v4.37.0 | `bbc690032e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zmij-floats-tree | leanprover/lean4:v4.37.0 | `c13033afe2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zmij-floats-document | leanprover/lean4:v4.37.0 | `c13033afe2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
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
| yojson | yojson 3.0.0, ppx_deriving_yojson 3.10.0 |  | ocamlopt 5.3.0 with flambda | ocamlopt -O3; yojson built by opam with flambda; the C stub with the flags of ocamlopt |
| node | 26.15.1 |  | Node v26.15.1 | --expose-gc |
| jackson | 3.3.1 (jackson-core-3.3.1.jar, jackson-databind-3.3.1.jar, jackson-annotations-2.23.jar) |  | javac 25.0.5.1; OpenJDK Runtime Environment Temurin-25.0.5.1+2 (build 25.0.5.1+2-LTS) | javac --release 25; java -XX:CompressedClassSpaceSize=256m, otherwise its defaults |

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

| MB/s | ours:baseline | ours:new-tree | ours:writer-tree | ours:half-index-tree | ours:strings-tree | ours:index-16-tree | ours:direct-tree | ours:flat-numbers-tree | ours:name-hashes-tree | ours:direct-typed-2-tree | ours:zmij-floats-tree | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 138 | 318 | 321 | 301 | 1163 | 1306 | 1385 | 1386 | 1456 | 1458 | 1462 | 3364 | 9008 | 1461 | 9122 | 5165 | 1779 | 4988 | 136 | 3143 | 712 | 138 | 247 | 1302 | 426 | 1181 | 17.2 |
| strings_escapes | 57.5 | 59.8 | 60.1 | 58.6 | 65.4 | 68.6 | 68.5 | 68.7 | 68.5 | 68.4 | 68.5 | 66.1 | 255 | 66.3 | 255 | 404 | 140 | 199 | 75.7 | 121 | 81.8 | 57.6 | 55.0 | 90.1 | 77.5 | 123 | 12.9 |
| strings_unicode_escapes | 46.4 | 91.1 | 91.6 | 90.6 | 91.6 | 91.4 | 91.7 | 92.1 | 91.9 | 92.1 | 91.9 | 89.3 | 576 | 89.3 | 575 | 564 | 440 | 179 | 114 | 196 | 282 | 44.8 | 70.0 | 134 | 114 | 469 | 16.5 |
| strings_non_ascii | 115 | 186 | 181 | 186 | 190 | 189 | 208 | 208 | 366 | 366 | 365 | 386 | 591 ~ | 366 | 589 | 2791 | 1039 | 4115 | 130 | 603 | 376 | 116 | 221 | 432 | 211 | 296 | 12.3 |
| texts_lines | 120 | 143 | 143 | 143 | 187 | 218 | 219 | 220 | 220 | 219 | 219 | 276 | 1456 | 276 | 1454 | 1583 | 825 | 776 | 129 | 932 | 319 | 120 | 165 | 447 | 257 | 684 | 16.0 |
| texts_french | 85.8 | 138 | 140 | 140 | 133 | 152 | 154 | 153 | 286 | 285 | 285 | 419 | 683 | 285 | 683 | 2807 | 540 | 3974 | 123 | 405 | 290 | 86.3 | 220 | 485 | 279 | 432 | 15.0 |
| texts_short | 84.7 | 99.4 | 100 | 101 | 131 | 154 | 181 | 183 | 191 | 189 | 190 | 272 | 747 | 191 | 744 | 1438 | 709 | 395 | 81.4 | 201 | 207 p | 84.9 | 73.5 | 370 | 148 | 322 | 12.3 |
| whitespace | 150 | 335 | 385 | 414 | 417 | 578 | 813 | 815 | 799 | 833 | 834 | 827 | 917 t | 828 | 918 t | 1982 | 1021 | 771 | 208 ~ | 566 | 488 | 153 | 99.7 | 741 | 490 | 646 | 15.2 |
| small_containers | 25.1 | 25.6 | 28.7 | 29.5 | 29.6 | 30.6 | 48.8 | 50.1 | 48.6 | 49.9 | 50.0 | 49.4 | 98.8 t | 49.9 | 98.7 t | 159 | 184 | 108 | 20.5 | 35.1 | 19.1 p | 24.7 | 12.4 | 30.3 | 17.2 | 17.5 p | 5.88 |
| array_flat | 51.9 | 89.1 | 89.6 | 96.0 | 98.7 | 110 | 192 | 197 | 193 | 194 | 194 | 192 | 241 | 195 | 241 | 320 | 410 | 236 | 80.4 | 175 | 204 | 50.6 | 32.1 | 265 | 164 | 192 | 13.2 |
| object_flat | 18.5 | 22.3 | 22.5 | 22.4 | 23.3 | 23.7 | 24.4 | 24.4 | 86.8 | 86.4 | 86.9 | 131 | 655 | 87.7 | 657 | 1478 | 1121 | 360 | 18.9 | 28.5 | 72.7 | 14.5 | 47.9 | 93.8 ~ | 57.4 | 19.1 | 5.04 |
| records | 43.3 | 71.9 | 70.6 | 71.9 | 76.7 | 84.4 | 119 | 122 | 123 | 123 | 124 | 148 | 370 t | 125 | 370 t | 724 r | 553 r | 239 r | 43.2 r | 87.3 r | 67.9 r | 41.4 | 35.0 r | 153 r | 79.7 | 103 r ~ | 6.97 |
| nested_100 | 30.8 | 30.2 | 30.4 | 31.2 | 31.8 | 33.6 | 47.3 | 48.5 | 47.5 | 48.4 | 48.4 | 48.3 | 132 t | 48.9 | 132 t | 364 | 423 | 97.9 | 24.5 | 24.9 | 13.7 p | 29.1 | 15.2 | 31.7 | 20.2 | 14.6 p | 5.64 |
| integers | 43.0 | 63.0 | 60.1 | 64.7 | 65.1 | 66.5 | 77.2 | 89.9 | 92.0 | 93.0 | 93.0 | 95.5 | 238 t | 94.4 | 232 t | 279 | 342 | 198 | 52.6 | 160 | 56.3 p | 44.1 | 27.7 | 245 | 179 | 98.4 | 9.38 |
| decimals_17 | 18.8 | 152 | 147 | 160 | 158 | 171 | 199 | 241 | 242 | 228 | 231 | 245 | 596 t | 229 | 595 t | 698 r | 622 r | 402 R | 55.9 r | 323 R | 56.6 r | 18.7 | 37.9 r | 284 r | 218 | 191 r | 6.51 |
| exponents | 16.2 | 86.7 | 82.9 | 89.3 | 87.9 | 88.0 | 105 | 115 | 116 | 115 | 115 | 116 | 268 t | 116 | 262 t | 275 r | 289 r | 267 R | 27.2 r | 210 R | 24.8 r | 16.3 | 19.3 r | 155 r | 124 | 107 r | 6.41 |
| orders | 47.6 | 77.5 | 77.8 | 78.1 | 82.9 | 90.6 | 109 | 109 | 115 | 116 | 117 | 134 | 464 t | 117 | 460 t | 811 r | 577 r | 260 r | 48.5 r | 91.6 r | 65.8 r | 45.9 | 43.7 r | 141 r | 74.3 | 91.6 r ~ | 6.79 |
| products | 37.9 | 86.6 | 85.0 | 86.5 | 92.0 | 101 | 128 | 131 | 147 | 149 | 148 | 173 | 571 t | 149 | 570 t | 871 r | 635 r | 284 R | 48.0 r | 92.1 R | 70.3 r | 35.5 | 44.9 r | 182 r | 84.6 | 70.4 r ~ | 6.21 |
| events | 47.6 | 88.3 | 87.6 | 89.2 | 98.2 | 107 | 140 | 143 | 149 | 150 | 151 | 180 | 563 t | 152 | 559 t | 970 r | 726 r | 322 R | 53.4 r | 114 R | 71.1 r | 46.4 | 48.6 r | 160 r | 84.0 | 81.9 r ~ | 6.53 |
| documents_100k | 41.5 | 47.6 | 48.1 | 47.7 | 51.2 | 54.3 | 66.0 | 65.3 | 67.7 | 68.5 | 68.0 | 87.6 | 231 t | 68.3 | 232 t | 657 r | 513 r | 161 r | 44.5 r | 116 r | 33.9 r | 39.3 | 51.7 r | 98.0 r | 76.2 | 131 r | 10.8 |
| size_1KB | 42.9 | 66.2 | 67.4 | 68.4 | 71.8 | 77.3 | 107 | 110 | 111 | 117 | 116 | 141 | 341 t ~ | 118 | 338 t | 946 r | 1006 r | 294 r | 49.2 r | 108 r | 75.7 r | 41.2 | 51.1 r | 158 r | 11.4 | 72.7 r ~ | 0.0125 |
| size_100KB | 44.0 | 72.4 | 72.5 | 73.2 | 78.0 | 86.7 | 125 | 128 | 128 | 130 | 129 | 154 | 359 t | 130 | 360 t | 844 r | 908 r | 252 r | 45.1 r | 86.6 r | 83.9 r | 42.1 | 43.4 r | 155 r | 103 | 112 r ~ | 0.745 |
| size_10MB | 41.9 | 69.8 | 68.5 | 69.9 | 74.3 | 81.7 | 115 | 118 | 119 | 118 | 120 | 143 | 368 t | 121 | 367 t | 717 r | 566 r | 237 r | 41.2 r | 84.7 r | 58.1 r p | 40.2 | 33.6 r | 122 r | 82.9 | 51.7 r ~ p | 17.1 |
| twitter | 72.5 | 121 | 124 | 133 | 143 | 159 | 228 | 229 | 261 | 266 | 263 | 299 | 796 t | 275 | 798 t | 2314 | 1632 | 390 | 80.5 | 146 | 109 | 67.9 | 94.1 | 316 | 167 | 118 ~ | 3.67 |
| citm_catalog | 117 | 235 | 249 | 267 | 272 | 319 | 479 | 509 | 493 | 515 | 515 | 532 | 1051 t | 522 | 1053 t | 2400 | 1644 | 978 | 116 | 309 | 142 | 120 | 78.1 | 393 | 206 | 537 | 9.09 |
| canada | 19.4 | 131 | 124 | 130 | 130 | 145 | 177 | 203 | 203 | 198 | 195 | 208 | 647 t | 198 | 644 t | 695 r | 643 r | 461 R | 46.0 r | 205 R | 53.1 r | 19.2 | 34.3 r | 229 r | 109 | 123 r | 6.20 |
| twitterescaped | 51.5 | 87.9 | 88.5 | 97.5 | 104 | 111 | 137 | 138 | 145 | 147 | 145 | 152 | 490 t | 143 | 494 t | 1524 | 1158 | 295 | 72.8 | 128 | 156 | 47.8 | 73.6 | 255 | 170 | 110 ~ | 3.28 |
| gsoc-2018 | 113 | 170 | 169 | 170 | 229 | 252 | 264 | 264 | 279 | 278 | 277 | 408 | 2139 | 368 | 2145 | 2802 | 1339 | 1088 | 114 | 509 | 316 | 113 | 148 | 574 | 265 | 674 | 11.5 |
| poet | 117 | 154 | 154 | 163 | 173 | 179 | 221 | 222 | 375 | 377 | 378 | 398 | 755 | 383 | 753 | 2234 | 1926 | 1297 | 121 | 315 | 225 | 116 | 133 | 452 | 228 | 334 | 15.6 |
| lottie | 29.0 | 48.7 | 51.4 | 53.2 | 54.3 | 59.1 | 82.7 | 85.4 | 83.6 | 85.6 | 85.3 | 91.8 | 224 t | 86.4 | 224 t | 459 r | 552 r | 196 r | 31.1 r | 56.8 r | 45.6 r | 27.7 | 21.6 r | 92.8 r | 49.8 | 52.3 r ~ | 1.32 |
| github_events | 83.0 | 129 | 129 | 137 | 169 | 196 | 228 | 226 | 255 | 258 | 257 | 351 | 1022 t | 269 | 1016 t | 2711 | 1747 | 629 | 81.4 | 181 | 186 | 80.8 | 111 | 457 | 103 | 510 ~ | 0.688 |

| `read` | new-tree : baseline | writer-tree : baseline | half-index-tree : baseline | strings-tree : baseline | index-16-tree : baseline | direct-tree : baseline | flat-numbers-tree : baseline | name-hashes-tree : baseline | direct-typed-2-tree : baseline | zmij-floats-tree : baseline | c-routines-tree : baseline | c-routines-document (t) : baseline | c-routines-lean-tree : baseline | c-routines-lean-document (t) : baseline | c-routines-lean-document (t) : core | exact : c-routines-lean-document (t) | rounding : c-routines-lean-document (t) | text : c-routines-lean-document (t) |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.30 | 2.32 | 2.18 | 8.40 | 9.44 | 10.0 | 10.0 | 10.5 | 10.5 | 10.6 | 24.3 | 65.1 | 10.6 | 65.9 | 65.9 | 0.566 simdjson |  |  |
| strings_escapes | 1.04 | 1.04 | 1.02 | 1.14 | 1.19 | 1.19 | 1.19 | 1.19 | 1.19 | 1.19 | 1.15 | 4.43 | 1.15 | 4.43 | 4.42 | 1.59 simdjson |  |  |
| strings_unicode_escapes | 1.96 | 1.97 | 1.95 | 1.97 | 1.97 | 1.97 | 1.98 | 1.98 | 1.98 | 1.98 | 1.92 | 12.4 | 1.92 | 12.4 | 12.8 | 0.982 simdjson |  |  |
| strings_non_ascii | 1.62 | 1.58 | 1.62 | 1.66 | 1.65 | 1.82 | 1.82 | 3.19 | 3.19 | 3.18 | 3.36 | 5.15 | 3.19 | 5.13 | 5.09 | 6.99 rapidjson |  |  |
| texts_lines | 1.19 | 1.20 | 1.20 | 1.56 | 1.82 | 1.83 | 1.84 | 1.84 | 1.83 | 1.83 | 2.31 | 12.2 | 2.31 | 12.1 | 12.1 | 1.09 simdjson |  |  |
| texts_french | 1.61 | 1.63 | 1.64 | 1.55 | 1.77 | 1.79 | 1.79 | 3.33 | 3.32 | 3.32 | 4.88 | 7.96 | 3.32 | 7.96 | 7.92 | 5.82 rapidjson |  |  |
| texts_short | 1.17 | 1.19 | 1.19 | 1.55 | 1.82 | 2.14 | 2.16 | 2.25 | 2.23 | 2.25 | 3.21 | 8.82 | 2.25 | 8.79 | 8.77 | 1.93 simdjson |  |  |
| whitespace | 2.23 | 2.57 | 2.76 | 2.78 | 3.85 | 5.42 | 5.43 | 5.32 | 5.55 | 5.56 | 5.51 | 6.11 | 5.52 | 6.12 | 6.00 | 2.16 simdjson |  |  |
| small_containers | 1.02 | 1.15 | 1.18 | 1.18 | 1.22 | 1.95 | 2.00 | 1.94 | 1.99 | 1.99 | 1.97 | 3.94 | 1.99 | 3.94 | 3.99 | 1.86 yyjson |  |  |
| array_flat | 1.72 | 1.73 | 1.85 | 1.90 | 2.13 | 3.70 | 3.79 | 3.72 | 3.75 | 3.75 | 3.71 | 4.65 | 3.76 | 4.65 | 4.77 | 1.70 yyjson |  |  |
| object_flat | 1.20 | 1.21 | 1.21 | 1.26 | 1.28 | 1.32 | 1.32 | 4.68 | 4.66 | 4.69 | 7.08 | 35.3 | 4.73 | 35.5 | 45.2 | 2.25 simdjson |  |  |
| records | 1.66 | 1.63 | 1.66 | 1.77 | 1.95 | 2.75 | 2.82 | 2.84 | 2.83 | 2.87 | 3.42 | 8.55 | 2.89 | 8.54 | 8.94 | 0.112 lean-core | 1.96 simdjson |  |
| nested_100 | 0.979 | 0.986 | 1.01 | 1.03 | 1.09 | 1.53 | 1.57 | 1.54 | 1.57 | 1.57 | 1.57 | 4.28 | 1.59 | 4.29 | 4.55 | 3.20 yyjson |  |  |
| integers | 1.46 | 1.40 | 1.50 | 1.51 | 1.55 | 1.79 | 2.09 | 2.14 | 2.16 | 2.16 | 2.22 | 5.53 | 2.19 | 5.40 | 5.27 | 1.47 yyjson |  |  |
| decimals_17 | 8.07 | 7.83 | 8.52 | 8.42 | 9.10 | 10.6 | 12.8 | 12.9 | 12.1 | 12.3 | 13.0 | 31.7 | 12.2 | 31.6 | 31.7 | 0.0315 lean-core | 1.17 simdjson |  |
| exponents | 5.35 | 5.12 | 5.51 | 5.42 | 5.43 | 6.46 | 7.09 | 7.15 | 7.08 | 7.09 | 7.19 | 16.5 | 7.18 | 16.1 | 16.0 | 0.0623 lean-core | 1.10 yyjson |  |
| orders | 1.63 | 1.64 | 1.64 | 1.74 | 1.90 | 2.28 | 2.30 | 2.42 | 2.45 | 2.45 | 2.82 | 9.75 | 2.46 | 9.66 | 10.0 | 0.0998 lean-core | 1.76 simdjson |  |
| products | 2.29 | 2.24 | 2.28 | 2.43 | 2.66 | 3.38 | 3.46 | 3.87 | 3.93 | 3.90 | 4.56 | 15.1 | 3.94 | 15.0 | 16.0 | 0.0623 lean-core | 1.53 simdjson |  |
| events | 1.86 | 1.84 | 1.88 | 2.06 | 2.25 | 2.94 | 3.00 | 3.13 | 3.16 | 3.18 | 3.78 | 11.8 | 3.19 | 11.8 | 12.1 | 0.0829 lean-core | 1.74 simdjson |  |
| documents_100k | 1.15 | 1.16 | 1.15 | 1.23 | 1.31 | 1.59 | 1.57 | 1.63 | 1.65 | 1.64 | 2.11 | 5.57 | 1.65 | 5.58 | 5.89 | 0.170 lean-core | 2.84 simdjson |  |
| size_1KB | 1.54 | 1.57 | 1.59 | 1.67 | 1.80 | 2.50 | 2.57 | 2.59 | 2.72 | 2.71 | 3.29 | 7.94 | 2.74 | 7.87 | 8.19 | 0.122 lean-core | 2.98 yyjson |  |
| size_100KB | 1.64 | 1.65 | 1.66 | 1.77 | 1.97 | 2.83 | 2.90 | 2.91 | 2.94 | 2.93 | 3.49 | 8.16 | 2.96 | 8.17 | 8.54 | 0.117 lean-core | 2.52 yyjson |  |
| size_10MB | 1.66 | 1.63 | 1.67 | 1.77 | 1.95 | 2.74 | 2.82 | 2.83 | 2.83 | 2.86 | 3.41 | 8.78 | 2.88 | 8.76 | 9.14 | 0.109 lean-core | 1.95 simdjson |  |
| twitter | 1.67 | 1.71 | 1.84 | 1.97 | 2.20 | 3.15 | 3.17 | 3.59 | 3.67 | 3.63 | 4.13 | 11.0 | 3.79 | 11.0 | 11.8 | 2.90 simdjson |  |  |
| citm_catalog | 2.00 | 2.12 | 2.28 | 2.32 | 2.72 | 4.08 | 4.34 | 4.20 | 4.39 | 4.39 | 4.54 | 8.96 | 4.45 | 8.97 | 8.81 | 2.28 simdjson |  |  |
| canada | 6.76 | 6.37 | 6.70 | 6.70 | 7.46 | 9.11 | 10.5 | 10.4 | 10.2 | 10.0 | 10.7 | 33.3 | 10.2 | 33.1 | 33.5 | 0.0298 lean-core | 1.08 simdjson |  |
| twitterescaped | 1.71 | 1.72 | 1.89 | 2.02 | 2.16 | 2.66 | 2.68 | 2.82 | 2.85 | 2.82 | 2.94 | 9.52 | 2.77 | 9.58 | 10.3 | 3.09 simdjson |  |  |
| gsoc-2018 | 1.50 | 1.50 | 1.51 | 2.03 | 2.23 | 2.34 | 2.34 | 2.47 | 2.46 | 2.45 | 3.61 | 18.9 | 3.26 | 19.0 | 19.0 | 1.31 simdjson |  |  |
| poet | 1.32 | 1.32 | 1.40 | 1.49 | 1.53 | 1.90 | 1.90 | 3.22 | 3.23 | 3.24 | 3.41 | 6.47 | 3.28 | 6.46 | 6.49 | 2.97 simdjson |  |  |
| lottie | 1.68 | 1.77 | 1.83 | 1.87 | 2.04 | 2.85 | 2.94 | 2.88 | 2.95 | 2.94 | 3.17 | 7.73 | 2.98 | 7.71 | 8.09 | 0.124 lean-core | 2.47 yyjson |  |
| github_events | 1.55 | 1.56 | 1.65 | 2.03 | 2.36 | 2.74 | 2.73 | 3.07 | 3.11 | 3.10 | 4.23 | 12.3 | 3.25 | 12.2 | 12.6 | 2.67 simdjson |  |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:baseline | ours:new-document | ours:writer-document | ours:half-index-document | ours:strings-document | ours:index-16-document | ours:direct-document | ours:flat-numbers-document | ours:name-hashes-document | ours:direct-typed-2-document | ours:zmij-floats-document | ours:c-routines-document | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 78.7 | 101 | 103 | 102 | 135 | 161 | 162 | 162 | 163 | 209 | 209 | 314 | 208 | 296 | 263 |  |  | 210 |  | 79.2 | 61.5 |  |  | 337 | 16.0 |
| records | 36.6 | 62.8 | 65.4 | 71.2 | 75.6 | 82.8 | 99.6 | 97.7 | 98.9 | 169 | 169 | 203 | 169 | 333 | 287 | 150 | 37.2 | 167 | 38.2 | 35.0 | 30.7 | 130 | 55.4 | 81.7 ~ | 4.92 |
| orders | 40.3 | 70.8 | 74.7 | 76.4 | 82.6 | 88.9 | 104 | 104 | 104 | 112 | 111 | 123 | 111 | 321 | 301 |  |  | 175 |  | 38.9 | 37.5 |  |  | 111 ~ | 4.34 |
| products | 28.7 | 55.9 | 58.1 | 75.4 | 91.5 | 98.7 | 119 | 121 | 120 | 127 | 127 | 142 | 127 | 392 | 342 |  |  | 206 |  | 27.3 | 39.1 |  |  | 47.4 | 4.94 |
| events | 37.7 | 75.9 | 81.5 | 70.4 | 82.0 | 87.4 | 133 | 133 | 134 | 143 | 139 | 162 | 141 | 386 | 348 |  |  | 232 |  | 37.0 | 44.9 |  |  | 26.8 | 3.27 |
| documents_100k | 34.5 | 54.0 | 56.6 | 60.6 | 63.9 | 68.6 | 78.9 | 78.1 | 78.1 | 142 | 139 | 153 | 139 | 485 | 313 | 120 | 38.8 | 205 | 25.0 | 32.8 | 49.6 | 92.2 | 69.5 | 100 | 7.58 |
| size_1KB | 35.6 | 61.8 | 65.0 | 71.0 | 75.0 | 80.5 | 96.5 | 95.5 | 96.9 | 185 | 184 | 240 | 184 | 567 | 487 | 186 | 41.9 | 237 | 46.0 | 34.3 | 48.9 | 150 | 2.54 | 125 ~ | 0.0106 |
| size_100KB | 37.0 | 62.8 | 65.3 | 71.7 | 75.7 | 83.3 | 100 | 98.6 | 100.0 | 176 | 176 | 212 | 176 | 400 | 346 | 156 | 38.5 | 167 | 47.7 | 35.3 | 37.3 | 148 | 36.6 | 130 ~ | 0.498 |
| size_10MB | 35.6 | 61.8 | 64.2 | 70.1 | 74.3 | 81.1 | 97.5 | 95.7 | 96.8 | 166 | 166 | 200 | 166 | 341 | 294 | 149 | 35.6 ~ | 167 | 34.4 | 34.1 | 30.1 | 129 | 73.9 | 76.2 | 9.54 |
| canada | 6.69 | 26.7 | 28.5 | 28.0 | 120 | 132 | 151 | 150 | 151 | 198 | 193 | 197 | 194 | 648 | 600 | 444 | 45.5 | 439 |  | 6.70 | 31.6 |  |  | 170 ~ | 7.20 |

| `read-typed` | new-document : baseline | writer-document : baseline | half-index-document : baseline | strings-document : baseline | index-16-document : baseline | direct-document : baseline | flat-numbers-document : baseline | name-hashes-document : baseline | direct-typed-2-document : baseline | zmij-floats-document : baseline | c-routines-document : baseline | c-routines-lean-document : baseline | c-routines-lean-document : core | fastest : c-routines-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1.28 | 1.31 | 1.30 | 1.72 | 2.05 | 2.06 | 2.06 | 2.07 | 2.65 | 2.66 | 3.99 | 2.65 | 2.63 | 1.62 jackson |
| records | 1.72 | 1.79 | 1.95 | 2.06 | 2.26 | 2.72 | 2.67 | 2.70 | 4.61 | 4.61 | 5.53 | 4.61 | 4.82 | 1.97 simdjson |
| orders | 1.76 | 1.85 | 1.90 | 2.05 | 2.21 | 2.58 | 2.59 | 2.59 | 2.78 | 2.76 | 3.05 | 2.76 | 2.86 | 2.89 simdjson |
| products | 1.95 | 2.02 | 2.63 | 3.19 | 3.44 | 4.17 | 4.21 | 4.20 | 4.43 | 4.43 | 4.95 | 4.44 | 4.65 | 3.08 simdjson |
| events | 2.01 | 2.16 | 1.87 | 2.17 | 2.32 | 3.53 | 3.54 | 3.56 | 3.81 | 3.70 | 4.29 | 3.74 | 3.80 | 2.74 simdjson |
| documents_100k | 1.57 | 1.64 | 1.76 | 1.85 | 1.99 | 2.29 | 2.26 | 2.26 | 4.11 | 4.02 | 4.42 | 4.02 | 4.22 | 3.50 simdjson |
| size_1KB | 1.73 | 1.82 | 1.99 | 2.10 | 2.26 | 2.71 | 2.68 | 2.72 | 5.19 | 5.16 | 6.74 | 5.17 | 5.38 | 3.08 simdjson |
| size_100KB | 1.70 | 1.76 | 1.94 | 2.04 | 2.25 | 2.71 | 2.66 | 2.70 | 4.75 | 4.75 | 5.71 | 4.76 | 4.99 | 2.27 simdjson |
| size_10MB | 1.74 | 1.80 | 1.97 | 2.09 | 2.28 | 2.74 | 2.69 | 2.72 | 4.68 | 4.66 | 5.61 | 4.66 | 4.87 | 2.05 simdjson |
| canada | 4.00 | 4.25 | 4.19 | 18.0 | 19.7 | 22.6 | 22.4 | 22.6 | 29.5 | 28.9 | 29.5 | 28.9 | 28.9 | 3.34 simdjson |

### `write`: write a tree compactly

| MB/s | ours:baseline | ours:new-tree | ours:writer-tree | ours:half-index-tree | ours:strings-tree | ours:index-16-tree | ours:direct-tree | ours:flat-numbers-tree | ours:name-hashes-tree | ours:direct-typed-2-tree | ours:zmij-floats-tree | ours:c-routines-tree | ours:c-routines-lean-tree | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 425 | 399 | 368 | 370 | 4719 | 4725 | 4725 | 4784 | 4741 | 4779 | 4694 | 5070 | 4722 | 3887 | 12890 | 5903 | 155 | 1916 | 200 | 422 | 191 | 2837 | 645 | 876 | 31.8 |
| strings_escapes | 85.3 | 106 | 112 | 108 | 109 | 104 | 109 | 105 | 104 | 105 | 109 | 110 | 105 | 243 | 240 | 213 | 105 | 236 | 97.9 | 82.5 | 76.1 | 185 | 156 | 211 | 27.9 |
| strings_unicode_escapes | 919 | 885 | 896 | 901 | 7776 | 7895 | 7726 | 7877 | 7888 | 7878 | 7732 | 7740 | 7855 | 11164 | 570 | 8249 | 371 | 4209 | 622 | 919 | 934 | 417 | 351 | 569 ~ | 35.9 |
| strings_non_ascii | 387 | 352 | 355 | 357 | 2970 | 2939 | 2997 | 2961 | 2950 | 2940 | 2984 | 3036 | 2952 | 3668 | 11444 | 4091 | 273 | 1807 | 359 | 385 | 320 | 583 | 439 | 499 | 24.6 |
| texts_lines | 124 | 207 | 213 | 208 | 208 | 199 | 206 | 203 | 199 | 203 | 208 | 207 | 199 | 911 | 931 | 788 | 152 | 804 | 177 | 121 | 165 | 896 | 438 | 429 | 18.6 |
| texts_french | 393 | 363 | 360 | 362 | 3426 | 3357 | 3419 | 3387 | 3355 | 3346 | 3409 | 3528 | 3320 | 3662 | 11646 | 4108 | 144 | 1795 | 155 | 391 | 180 | 1211 | 541 | 361 | 19.5 |
| texts_short | 147 | 246 | 280 | 276 | 500 | 498 | 489 | 502 | 506 | 501 | 495 | 498 | 503 | 787 | 1016 | 466 | 239 | 590 | 193 | 147 | 205 | 561 | 262 | 353 | 24.3 |
| whitespace | 402 | 1024 | 1714 | 1706 | 1690 | 1711 | 1693 | 1705 | 1669 | 1703 | 1683 | 1703 | 1661 | 2107 | 3914 | 2166 | 1948 | 2508 | 1268 | 376 | 1257 | 2742 | 2064 | 1826 | 38.4 |
| small_containers | 23.8 | 46.7 | 88.3 | 88.2 | 87.9 | 88.7 | 87.3 | 88.0 | 87.7 | 88.4 | 86.1 | 88.5 | 87.8 | 155 | 266 | 131 | 113 | 142 | 36.8 | 23.9 | 75.3 | 92.0 | 87.5 | 109 | 10.3 |
| array_flat | 51.4 | 140 | 213 | 212 | 205 | 212 | 212 | 214 | 205 | 213 | 212 | 213 | 204 | 274 | 755 ~ | 249 | 222 | 349 | 177 | 45.5 | 147 | 328 | 244 | 223 | 31.0 |
| object_flat | 74.2 | 242 | 367 | 337 | 500 | 516 | 505 | 516 | 504 | 514 | 499 | 501 | 515 | 1031 | 2079 | 481 | 141 | 470 | 155 | 73.4 | 188 | 64.3 | 53.3 | 217 | 13.3 |
| records | 58.7 | 120 | 238 | 232 | 262 | 267 | 271 | 276 | 272 | 276 | 273 | 271 | 269 | 484 r | 690 r | 240 r | 163 r | 393 r | 79.6 r | 58.0 | 61.9 r | 340 r | 255 | 241 r | 11.1 |
| nested_100 | 32.9 | 59.2 | 95.2 | 94.2 | 93.8 | 94.8 | 94.6 | 95.2 | 94.2 | 95.1 | 94.2 | 95.3 | 94.4 | 434 | 672 | 146 | 119 | 106 | 27.3 | 32.6 | 62.9 | 79.0 | 75.0 | 30.0 ~ | 7.87 |
| integers | 24.8 | 66.3 | 129 | 134 | 133 | 135 | 149 | 161 | 159 | 160 | 159 | 160 | 160 | 466 | 1194 | 285 | 205 | 294 | 110 | 25.0 | 97.4 | 280 | 222 | 272 | 25.3 |
| decimals_17 | 32.3 | 47.5 | 181 | 180 | 161 | 178 | 230 | 233 | 232 | 232 | 236 | 450 | 275 | 438 r | 501 r | 156 R | 172 r | 652 R | 36.6 r | 32.4 | 14.7 r | 336 r | 260 | 147 r ~ | 12.1 |
| exponents | 0.260 | 32.4 | 78.5 | 81.1 | 79.6 | 79.9 | 82.2 | 82.9 | 80.7 | 85.6 | 79.9 | 82.4 | 84.8 | 259 r | 231 r | 86.6 R | 94.8 r | 253 R | 15.0 r | 0.259 | 7.25 r | 188 r | 161 | 91.5 r | 12.0 |
| orders | 77.2 | 150 | 258 | 249 | 320 | 323 | 324 | 331 | 330 | 332 | 327 | 330 | 330 | 607 r | 788 r | 259 r | 159 r | 461 r | 83.6 r | 76.9 | 73.4 r | 339 r | 203 | 211 r | 11.0 |
| products | 71.3 | 133 | 260 | 252 | 324 | 327 | 346 | 347 | 345 | 352 | 345 | 369 | 357 | 617 r | 827 r | 278 R | 161 r | 488 R | 84.9 r | 70.8 | 52.8 r | 458 r | 293 | 253 r | 10.8 |
| events | 95.8 | 166 | 271 | 262 | 360 | 356 | 397 | 398 | 396 | 402 | 391 | 444 | 410 | 804 r | 1205 r | 298 R | 197 r | 492 R | 98.8 r | 95.4 | 96.8 r | 370 r | 220 | 294 r ~ | 11.4 |
| documents_100k | 50.9 | 111 | 199 | 197 | 214 | 218 | 217 | 224 | 220 | 224 | 220 | 221 | 217 | 337 r | 609 r | 226 r | 126 r | 371 r | 25.4 r | 50.6 | 66.2 r | 207 r | 115 | 153 r | 12.5 |
| size_1KB | 56.3 | 122 | 276 | 265 | 307 | 316 | 316 | 322 | 321 | 326 | 314 | 313 | 314 | 641 r | 1143 r | 245 r | 173 r | 464 r | 61.2 r | 55.7 | 68.0 r | 402 r | 10.9 | 312 r ~ | 0.0477 |
| size_100KB | 59.1 | 121 | 242 | 241 | 278 | 277 | 281 | 291 | 287 | 295 | 288 | 289 | 286 | 556 r | 913 r | 238 r | 166 r | 414 r | 78.6 r | 58.3 | 62.4 r | 355 r | 205 | 275 r | 1.74 |
| size_10MB | 57.8 | 119 | 236 | 231 | 261 | 265 | 269 | 273 | 269 | 273 | 270 | 271 | 268 | 453 r | 694 r | 235 r | 162 r | 382 r | 78.9 r | 57.7 | 57.2 r | 340 r | 274 | 229 r | 23.3 |
| twitter | 200 | 323 | 445 | 427 | 750 | 743 | 748 | 768 | 753 | 770 | 751 | 770 | 755 | 2064 | 3413 | 550 | 328 | 987 | 228 | 200 | 271 | 749 | 290 | 649 | 9.60 |
| citm_catalog | 271 | 514 | 951 | 921 | 1072 | 1082 | 1175 | 1174 | 1168 ~ | 1175 | 1169 | 1322 | 1240 | 2874 | 5443 | 1192 | 826 | 2016 | 358 | 269 | 542 | 866 | 478 | 1072 | 16.0 |
| canada | 33.3 | 52.1 | 185 | 185 | 181 | 184 | 243 | 246 | 247 | 245 | 246 | 428 | 282 | 509 r | 582 r | 187 R | 188 r | 491 R | 35.1 r | 33.6 | 15.9 r | 283 r | 227 | 157 r | 12.1 |
| twitterescaped | 178 | 288 | 394 | 379 | 666 | 659 | 662 | 681 | 668 | 684 | 666 | 682 | 670 | 1846 | 2317 | 491 | 293 | 879 | 198 | 177 | 242 | 665 | 191 | 577 | 8.41 |
| gsoc-2018 | 154 | 256 | 266 | 265 | 614 | 610 | 612 | 610 | 611 | 610 | 608 | 613 | 610 | 2550 | 2100 | 1342 | 172 | 1271 | 172 | 154 | 186 | 389 | 240 | 607 | 18.2 |
| poet | 282 | 334 | 372 | 367 | 1696 | 1729 | 1719 | 1744 | 1717 | 1743 | 1704 | 1734 | 1737 | 2244 | 5608 | 1373 | 374 | 1254 | 318 | 277 | 319 | 933 | 575 | 575 | 28.0 |
| lottie | 31.3 | 62.1 | 180 | 178 | 189 | 192 | 204 | 208 | 205 | 208 | 203 | 209 | 206 | 379 r | 560 r | 160 r | 151 r | 283 r | 41.2 r | 31.3 | 31.3 r | 217 r | 155 | 152 r | 2.27 |
| github_events | 204 | 312 | 381 | 372 | 794 | 786 | 798 | 801 | 785 | 799 | 786 | 808 | 788 | 2332 | 3848 | 636 | 299 | 974 | 208 | 206 | 292 | 1273 | 287 | 551 ~ | 2.11 |

| `write` | new-tree : baseline | writer-tree : baseline | half-index-tree : baseline | strings-tree : baseline | index-16-tree : baseline | direct-tree : baseline | flat-numbers-tree : baseline | name-hashes-tree : baseline | direct-typed-2-tree : baseline | zmij-floats-tree : baseline | c-routines-tree : baseline | c-routines-lean-tree : baseline | c-routines-lean-tree : core | exact : c-routines-lean-tree | rounding : c-routines-lean-tree | text : c-routines-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.937 | 0.864 | 0.870 | 11.1 | 11.1 | 11.1 | 11.2 | 11.1 | 11.2 | 11.0 | 11.9 | 11.1 | 11.2 | 2.73 yyjson |  |  |
| strings_escapes | 1.24 | 1.32 | 1.26 | 1.27 | 1.22 | 1.28 | 1.23 | 1.22 | 1.23 | 1.28 | 1.30 | 1.23 | 1.27 | 2.32 simdjson |  |  |
| strings_unicode_escapes | 0.963 | 0.975 | 0.980 | 8.46 | 8.59 | 8.41 | 8.57 | 8.58 | 8.57 | 8.41 | 8.42 | 8.55 | 8.55 | 1.42 simdjson |  |  |
| strings_non_ascii | 0.911 | 0.916 | 0.923 | 7.68 | 7.59 | 7.75 | 7.65 | 7.62 | 7.60 | 7.71 | 7.85 | 7.63 | 7.66 | 3.88 yyjson |  |  |
| texts_lines | 1.67 | 1.71 | 1.68 | 1.67 | 1.61 | 1.66 | 1.63 | 1.60 | 1.64 | 1.68 | 1.67 | 1.60 | 1.64 | 4.69 yyjson |  |  |
| texts_french | 0.924 | 0.914 | 0.920 | 8.71 | 8.53 | 8.69 | 8.61 | 8.53 | 8.51 | 8.67 | 8.97 | 8.44 | 8.49 | 3.51 yyjson |  |  |
| texts_short | 1.67 | 1.91 | 1.88 | 3.41 | 3.39 | 3.33 | 3.42 | 3.45 | 3.42 | 3.38 | 3.39 | 3.43 | 3.44 | 2.02 yyjson |  |  |
| whitespace | 2.55 | 4.26 | 4.24 | 4.20 | 4.26 | 4.21 | 4.24 | 4.15 | 4.24 | 4.19 | 4.24 | 4.13 | 4.41 | 2.36 yyjson |  |  |
| small_containers | 1.97 | 3.72 | 3.71 | 3.70 | 3.73 | 3.67 | 3.70 | 3.69 | 3.72 | 3.62 | 3.72 | 3.69 | 3.67 | 3.03 yyjson |  |  |
| array_flat | 2.72 | 4.14 | 4.12 | 3.99 | 4.12 | 4.13 | 4.16 | 3.98 | 4.15 | 4.12 | 4.15 | 3.96 | 4.48 | 3.71 yyjson |  |  |
| object_flat | 3.26 | 4.95 | 4.53 | 6.74 | 6.95 | 6.81 | 6.95 | 6.79 | 6.92 | 6.72 | 6.75 | 6.94 | 7.01 | 4.04 yyjson |  |  |
| records | 2.05 | 4.05 | 3.96 | 4.46 | 4.55 | 4.61 | 4.70 | 4.63 | 4.71 | 4.64 | 4.62 | 4.59 | 4.64 | 0.215 lean-core | 2.56 yyjson |  |
| nested_100 | 1.80 | 2.90 | 2.87 | 2.85 | 2.89 | 2.88 | 2.90 | 2.87 | 2.90 | 2.87 | 2.90 | 2.87 | 2.90 | 7.11 yyjson |  |  |
| integers | 2.67 | 5.19 | 5.38 | 5.35 | 5.43 | 6.02 | 6.48 | 6.42 | 6.45 | 6.40 | 6.43 | 6.43 | 6.40 | 7.48 yyjson |  |  |
| decimals_17 | 1.47 | 5.60 | 5.59 | 5.00 | 5.53 | 7.11 | 7.23 | 7.18 | 7.19 | 7.31 | 14.0 | 8.52 | 8.48 | 0.118 lean-core | 2.37 serde |  |
| exponents | 125 | 302 | 312 | 306 | 308 | 317 | 319 | 311 | 330 | 308 | 317 | 326 | 327 | 0.00306 lean-core | 3.05 simdjson |  |
| orders | 1.94 | 3.34 | 3.22 | 4.14 | 4.18 | 4.20 | 4.29 | 4.27 | 4.30 | 4.23 | 4.27 | 4.27 | 4.29 | 0.233 lean-core | 2.39 yyjson |  |
| products | 1.86 | 3.65 | 3.54 | 4.55 | 4.59 | 4.86 | 4.87 | 4.85 | 4.94 | 4.84 | 5.17 | 5.01 | 5.05 | 0.198 lean-core | 2.31 yyjson |  |
| events | 1.73 | 2.83 | 2.74 | 3.75 | 3.72 | 4.14 | 4.16 | 4.13 | 4.20 | 4.09 | 4.63 | 4.28 | 4.30 | 0.233 lean-core | 2.94 yyjson |  |
| documents_100k | 2.19 | 3.92 | 3.87 | 4.21 | 4.29 | 4.27 | 4.40 | 4.32 | 4.39 | 4.32 | 4.35 | 4.26 | 4.29 | 0.233 lean-core | 2.81 yyjson |  |
| size_1KB | 2.17 | 4.91 | 4.72 | 5.45 | 5.62 | 5.61 | 5.73 | 5.70 | 5.79 | 5.58 | 5.56 | 5.58 | 5.63 | 0.178 lean-core | 3.64 yyjson |  |
| size_100KB | 2.05 | 4.10 | 4.07 | 4.70 | 4.68 | 4.76 | 4.92 | 4.85 | 4.99 | 4.87 | 4.89 | 4.83 | 4.90 | 0.204 lean-core | 3.20 yyjson |  |
| size_10MB | 2.07 | 4.09 | 3.99 | 4.52 | 4.59 | 4.65 | 4.72 | 4.65 | 4.71 | 4.67 | 4.69 | 4.63 | 4.64 | 0.215 lean-core | 2.59 yyjson |  |
| twitter | 1.62 | 2.22 | 2.13 | 3.75 | 3.71 | 3.74 | 3.84 | 3.76 | 3.85 | 3.76 | 3.85 | 3.77 | 3.78 | 4.52 yyjson |  |  |
| citm_catalog | 1.89 | 3.50 | 3.39 | 3.95 | 3.99 | 4.33 | 4.32 | 4.30 | 4.33 | 4.31 | 4.87 | 4.57 | 4.61 | 4.39 yyjson |  |  |
| canada | 1.57 | 5.56 | 5.55 | 5.42 | 5.52 | 7.30 | 7.39 | 7.40 | 7.36 | 7.39 | 12.9 | 8.47 | 8.39 | 0.119 lean-core | 2.06 yyjson |  |
| twitterescaped | 1.61 | 2.21 | 2.13 | 3.73 | 3.69 | 3.71 | 3.81 | 3.75 | 3.83 | 3.73 | 3.82 | 3.75 | 3.78 | 3.46 yyjson |  |  |
| gsoc-2018 | 1.66 | 1.72 | 1.72 | 3.99 | 3.96 | 3.97 | 3.96 | 3.96 | 3.96 | 3.95 | 3.98 | 3.96 | 3.96 | 4.18 simdjson |  |  |
| poet | 1.19 | 1.32 | 1.30 | 6.01 | 6.13 | 6.09 | 6.18 | 6.09 | 6.18 | 6.04 | 6.15 | 6.16 | 6.26 | 3.23 yyjson |  |  |
| lottie | 1.98 | 5.76 | 5.68 | 6.03 | 6.14 | 6.51 | 6.64 | 6.55 | 6.65 | 6.49 | 6.67 | 6.58 | 6.58 | 0.152 lean-core | 2.72 yyjson |  |
| github_events | 1.53 | 1.87 | 1.82 | 3.90 | 3.86 | 3.92 | 3.93 | 3.85 | 3.92 | 3.86 | 3.96 | 3.87 | 3.82 | 4.88 yyjson |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:baseline | ours:new-document | ours:writer-document | ours:half-index-document | ours:strings-document | ours:index-16-document | ours:direct-document | ours:flat-numbers-document | ours:name-hashes-document | ours:direct-typed-2-document | ours:zmij-floats-document | ours:c-routines-document | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 128 | 287 | 298 | 287 | 574 | 581 | 574 | 573 | 576 | 576 | 574 | 571 | 579 | 1196 | 574 |  |  | 638 |  | 127 | 113 |  |  | 360 | 26.2 |
| records | 30.7 | 18.9 | 162 | 163 | 178 | 179 | 394 | 393 | 396 | 386 | 390 | 384 | 381 | 921 | 437 | 271 | 54.6 | 455 ~ | 60.3 | 30.4 | 37.1 | 233 | 174 | 232 | 9.01 |
| orders | 39.8 | 26.8 | 191 | 191 | 219 | 219 | 453 | 452 | 459 | 443 | 441 | 446 | 443 | 1105 | 504 |  |  | 549 |  | 39.3 | 48.7 |  |  | 245 | 8.52 |
| products | 34.6 | 16.2 | 114 | 118 | 151 | 150 | 421 | 409 | 417 | 414 | 424 | 462 | 433 | 1003 | 561 |  |  | 552 |  | 34.4 | 40.4 |  |  | 244 | 9.15 |
| events | 56.0 | 55.4 | 213 | 214 | 331 | 339 | 568 | 565 | 567 | 562 | 563 | 679 | 617 | 1453 | 663 |  |  | 630 |  | 55.8 | 64.6 |  |  | 142 ~ | 8.20 |
| documents_100k | 27.8 | 18.6 | 137 | 139 | 148 | 152 | 300 | 295 | 299 | 295 | 295 | 291 | 286 | 670 | 357 | 263 | 63.8 | 440 | 23.5 | 27.7 | 63.9 | 125 | 84.3 | 153 | 13.1 |
| size_1KB | 28.9 | 18.8 | 181 | 179 | 195 | 195 ~ | 515 | 496 | 508 | 505 | 510 | 494 | 491 | 1397 | 613 | 272 | 67.5 | 532 ~ | 51.7 | 28.6 | 64.9 | 243 | 9.49 | 292 ~ | 0.0557 |
| size_100KB | 30.6 | 18.7 | 167 | 165 | 185 | 187 | 437 | 437 | 440 | 430 | 432 | 424 | 421 | 1396 | 513 | 273 | 57.6 | 485 | 63.4 | 30.3 | 44.6 | 233 | 144 | 247 | 1.41 |
| size_10MB | 30.0 | 18.7 | 160 | 160 | 175 | 176 | 381 | 381 | 382 | 375 | 377 | 374 | 370 | 792 | 441 | 262 | 50.9 | 459 | 58.8 | 29.3 | 37.2 | 223 | 188 | 219 | 20.6 |
| canada | 18.7 | 3.15 | 38.9 | 39.9 | 58.0 | 54.1 | 222 | 218 | 217 | 218 | 221 | 345 | 246 | 570 | 481 | 200 | 117 | 623 |  | 19.0 | 14.5 |  |  | 163 | 12.1 |

| `write-typed` | new-document : baseline | writer-document : baseline | half-index-document : baseline | strings-document : baseline | index-16-document : baseline | direct-document : baseline | flat-numbers-document : baseline | name-hashes-document : baseline | direct-typed-2-document : baseline | zmij-floats-document : baseline | c-routines-document : baseline | c-routines-lean-document : baseline | c-routines-lean-document : core | fastest : c-routines-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 2.25 | 2.33 | 2.25 | 4.49 | 4.55 | 4.49 | 4.48 | 4.51 | 4.51 | 4.49 | 4.47 | 4.53 | 4.58 | 2.07 simdjson |
| records | 0.615 | 5.29 | 5.30 | 5.80 | 5.83 | 12.9 | 12.8 | 12.9 | 12.6 | 12.7 | 12.5 | 12.4 | 12.5 | 2.42 simdjson |
| orders | 0.674 | 4.81 | 4.81 | 5.51 | 5.50 | 11.4 | 11.4 | 11.5 | 11.1 | 11.1 | 11.2 | 11.1 | 11.3 | 2.50 simdjson |
| products | 0.466 | 3.29 | 3.40 | 4.36 | 4.34 | 12.2 | 11.8 | 12.0 | 12.0 | 12.2 | 13.3 | 12.5 | 12.6 | 2.32 simdjson |
| events | 0.990 | 3.81 | 3.82 | 5.92 | 6.06 | 10.2 | 10.1 | 10.1 | 10.0 | 10.1 | 12.1 | 11.0 | 11.1 | 2.35 simdjson |
| documents_100k | 0.669 | 4.95 | 5.00 | 5.34 | 5.47 | 10.8 | 10.6 | 10.8 | 10.6 | 10.6 | 10.5 | 10.3 | 10.3 | 2.34 simdjson |
| size_1KB | 0.650 | 6.28 | 6.21 | 6.75 | 6.76 | 17.9 | 17.2 | 17.6 | 17.5 | 17.7 | 17.1 | 17.0 | 17.2 | 2.85 simdjson |
| size_100KB | 0.611 | 5.45 | 5.38 | 6.04 | 6.11 | 14.3 | 14.3 | 14.4 | 14.1 | 14.1 | 13.8 | 13.8 | 13.9 | 3.32 simdjson |
| size_10MB | 0.622 | 5.32 | 5.33 | 5.83 | 5.86 | 12.7 | 12.7 | 12.8 | 12.5 | 12.6 | 12.5 | 12.3 | 12.6 | 2.14 simdjson |
| canada | 0.168 | 2.07 | 2.13 | 3.10 | 2.89 | 11.8 | 11.6 | 11.6 | 11.7 | 11.8 | 18.4 | 13.1 | 13.0 | 2.53 serde |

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

|  | ours:baseline | ours:new-tree | ours:new-document | ours:writer-tree | ours:writer-document | ours:half-index-tree | ours:half-index-document | ours:strings-tree | ours:strings-document | ours:index-16-tree | ours:index-16-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:name-hashes-tree | ours:name-hashes-document | ours:direct-typed-2-tree | ours:direct-typed-2-document | ours:zmij-floats-tree | ours:zmij-floats-document | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | jackson |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| strings_escapes | 1.27 | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 |  | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 1.27 | 0.98 | 0.98 | 0.98 |
| strings_unicode_escapes | 0.40 | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 |  | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 | 0.40 |
| strings_non_ascii | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_lines | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_french | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| texts_short | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| whitespace | 0.09 | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 |  | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 | 0.09 |
| small_containers | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| array_flat | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| object_flat | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| nested_100 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 0.96 | 1.00 | 0.96 | 0.96 | 0.96 |
| exponents | 8.49 | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.04 | 1.01 | 1.33 | 1.05 | 1.37 | 1.05 | 8.49 | 1.15 | 1.05 | 0.99 |
| orders | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| products | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| events | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| documents_100k | 0.99 | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 |  | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 0.99 | 1.01 | 0.99 | 0.99 |
| size_1KB | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| size_100KB | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| size_10MB | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| twitter | 0.74 | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 |  | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 |  | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 0.93 | 0.93 | 0.91 | 0.93 | 0.92 | 0.93 | 1.00 | 0.94 | 0.93 | 0.93 |
| twitterescaped | 0.83 | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 |  | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 | 0.83 |
| gsoc-2018 | 0.92 | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 |  | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| poet | 0.94 | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 |  | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 | 0.94 |
| lottie | 1.00 | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 |
| github_events | 0.82 | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 |  | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:baseline | ours:new-tree | ours:writer-tree | ours:half-index-tree | ours:strings-tree | ours:index-16-tree | ours:direct-tree | ours:flat-numbers-tree | ours:name-hashes-tree | ours:direct-typed-2-tree | ours:zmij-floats-tree | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | jackson |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4.22 | 2.13 | 2.13 | 2.16 | 2.13 | 2.13 | 0.0328 | 0.0328 | 0.0328 | 0.0328 | 1.08 | 1.08 | 1.11 | 1.08 | 1.12 | 1.12 | 1.11 | 1.12 | 1.11 | 1.12 | 2.03 | 4.22 | 1.55 | 2.62 | 2.62 |
| strings_escapes | 3.18 | 3.18 | 3.18 | 3.18 | 2.16 | 2.13 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.12 | 1.08 | 1.11 | 1.24 | 1.17 | 0.999 | 1.05 | 0.961 | 1.96 | 3.18 | 1.60 | 2.51 | 2.62 |
| strings_unicode_escapes | 3.14 | 3.18 | 3.22 | 3.18 | 2.16 | 2.13 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.12 | 1.08 | 1.12 | 0.573 | 1.12 | 0.573 | 0.598 | 0.541 | 1.73 | 3.18 | 1.04 | 1.99 | 2.63 |
| strings_non_ascii | 3.15 | 3.18 | 3.18 | 3.18 | 2.13 | 2.16 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.11 | 1.08 | 1.11 | 2.53 | 1.13 | 1.16 | 1.24 | 1.18 | 4.81 | 3.19 | 1.71 | 4.09 | 3.70 |
| texts_lines | 3.14 | 3.18 | 3.18 | 3.18 | 2.13 | 2.16 | 1.08 | 1.08 | 1.08 | 1.08 | 1.09 | 1.08 | 1.11 | 1.08 | 1.11 | 1.79 | 1.12 | 1.09 | 1.14 | 1.09 | 2.08 | 3.18 | 1.79 | 2.67 | 2.64 |
| texts_french | 4.19 | 3.18 | 3.18 | 3.18 | 2.16 | 2.13 | 1.08 | 1.08 | 1.08 | 1.08 | 1.09 | 1.08 | 1.12 | 1.08 | 1.11 | 1.64 | 1.13 | 1.16 | 1.23 | 1.14 | 1.97 | 4.23 | 1.73 | 3.57 | 2.58 |
| texts_short | 6.29 | 5.28 | 5.28 | 5.31 | 4.23 | 4.23 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 1.11 | 3.18 | 1.12 | 2.86 | 2.35 | 2.31 | 4.49 | 4.15 | 4.10 | 6.33 | 5.21 | 4.70 | 9.87 |
| whitespace | 5.24 | 4.23 | 5.28 | 5.28 | 4.24 | 4.26 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 1.12 | 3.18 | 1.11 | 1.52 | 1.46 | 0.793 | 0.952 | 0.825 | 1.27 | 4.23 | 1.60 | 1.60 | 2.74 |
| small_containers | 22.0 | 25.2 | 20.0 | 16.8 | 15.8 | 15.8 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 3.21 | 8.42 | 3.21 | 10.9 | 8.48 | 10.0 | 26.6 | 48.2 | 22.5 | 22.0 | 23.3 | 24.9 | 24.6 |
| array_flat | 6.32 | 10.5 | 12.6 | 10.5 | 9.48 | 9.47 | 6.33 | 6.33 | 6.33 | 6.33 | 6.33 | 6.33 | 1.11 | 6.32 | 1.11 | 4.35 | 5.93 | 6.82 | 8.01 | 7.12 | 2.59 | 6.34 | 9.25 | 6.24 | 6.88 |
| object_flat | 10.6 | 12.7 | 12.7 | 11.6 | 10.6 | 10.6 | 8.47 | 8.47 | 7.41 | 7.42 | 7.42 | 7.42 | 1.12 | 7.42 | 1.12 | 4.56 | 3.26 | 3.26 | 8.10 | 7.72 | 9.34 | 10.6 | 6.69 | 10.1 | 15.5 |
| records | 11.5 | 10.5 | 10.5 | 9.47 | 8.44 | 8.43 | 6.32 | 6.33 | 6.32 | 6.33 | 6.32 | 6.32 | 1.11 | 6.33 | 1.11 | 5.04 | 3.46 | 2.75 | 9.00 | 10.5 | 6.87 | 11.6 | 7.62 | 4.97 | 10.6 |
| nested_100 | 25.2 | 23.1 | 23.1 | 21.0 | 20.0 | 20.0 | 14.7 | 14.7 | 14.7 | 14.7 | 14.7 | 14.7 | 3.21 | 14.7 | 3.21 | 10.4 | 8.21 | 6.21 | 28.0 | 102 | 37.0 | 25.2 | 18.2 | 17.4 | 39.5 |
| integers | 10.5 | 16.8 | 16.8 | 14.7 | 13.7 | 13.7 | 10.5 | 7.37 | 7.37 | 7.37 | 7.38 | 7.37 | 1.11 | 7.37 | 1.11 | 5.61 | 5.85 | 6.55 | 7.87 | 7.28 | 8.42 | 10.5 | 13.9 | 4.28 | 9.05 |
| decimals_17 | 7.94 | 6.33 | 6.32 | 5.28 | 4.24 | 4.23 | 3.18 | 3.18 | 3.18 | 3.18 | 3.19 | 3.18 | 1.12 | 3.18 | 1.11 | 2.24 | 2.92 | 1.72 | 1.94 | 1.78 | 3.07 | 7.97 | 5.15 | 2.32 | 7.50 |
| exponents | 12.3 | 9.47 | 9.47 | 8.46 | 7.38 | 7.37 | 5.28 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 1.11 | 4.23 | 1.11 | 3.17 | 2.83 | 3.23 | 3.89 | 4.33 | 4.98 | 12.3 | 9.15 | 3.60 | 8.67 |
| orders | 9.44 | 7.37 | 7.38 | 6.33 | 6.33 | 6.33 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 1.11 | 3.18 | 1.11 | 4.31 | 3.61 | 2.07 | 7.05 | 8.62 | 5.98 | 9.47 | 5.63 | 5.72 | 10.9 |
| products | 8.56 | 6.32 | 6.32 | 5.28 | 4.24 | 4.23 | 3.18 | 3.18 | 3.18 | 3.18 | 3.19 | 3.18 | 1.11 | 3.18 | 1.11 | 4.44 | 3.48 | 1.88 | 5.96 | 7.17 | 4.57 | 8.59 | 5.60 | 5.61 | 9.45 |
| events | 9.66 | 7.37 | 7.37 | 6.33 | 5.29 | 5.28 | 5.28 | 3.18 | 3.18 | 3.18 | 5.28 | 5.28 | 1.11 | 5.28 | 1.11 | 4.07 | 3.29 | 2.07 | 6.58 | 10.4 | 6.33 | 9.67 | 5.76 | 5.82 | 10.9 |
| size_10MB | 10.5 | 7.14 | 6.93 | 5.88 | 5.88 | 5.88 | 4.41 | 3.99 | 3.99 | 3.99 | 3.99 | 3.99 | 1.27 | 3.99 | 1.27 | 3.81 | 3.38 | 2.68 | 9.08 | 10.5 | 6.91 | 10.5 | 7.91 | 4.66 | 7.05 |
| twitter | 3.45 | 3.42 | 3.45 | 3.42 | 6.85 | 6.75 | 0.104 | 0.104 | 3.42 | 3.42 | 3.42 | 3.42 | 3.53 | 3.42 | 3.53 | 1.90 | 2.01 | 1.33 | 3.41 | 4.40 | 5.34 | 3.37 | 1.25 | 4.77 | 12.0 |
| citm_catalog | 3.69 | 2.47 | 2.48 | 2.50 | 2.48 | 2.47 | 1.25 | 1.25 | 1.25 | 1.25 | 0.0379 | 0.0379 | 1.29 | 0.0379 | 1.29 | 1.15 | 1.71 | 0.678 | 2.31 | 5.04 | 4.06 | 3.69 | 2.47 | 3.85 | 4.86 |
| canada | 10.9 | 7.48 | 7.49 | 6.55 | 8.43 | 8.42 | 5.62 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 0.990 | 4.69 | 0.990 | 2.87 | 2.75 | 1.41 | 2.62 | 4.62 | 5.14 | 10.9 | 5.26 | 4.71 | 7.65 |
| twitterescaped | 3.87 | 3.85 | 3.87 | 3.85 | 7.60 | 7.57 | 3.85 | 0.117 | 3.85 | 3.85 | 3.86 | 3.85 | 3.96 | 3.85 | 3.96 | 2.18 | 2.13 | 1.61 | 3.82 | 4.68 | 2.91 | 3.87 | 1.26 | 2.13 | 13.3 |
| gsoc-2018 | 3.15 | 3.17 | 3.17 | 3.17 | 3.18 | 3.17 | 1.91 | 1.91 | 1.91 | 1.91 | 1.91 | 1.91 | 1.30 | 1.91 | 1.30 | 1.54 | 1.69 | 1.14 | 1.79 | 1.95 | 2.57 | 3.17 | 2.08 | 3.19 | 5.51 |
| poet | 4.18 | 3.62 | 3.60 | 3.01 | 3.01 | 3.01 | 2.41 | 2.41 | 2.41 | 2.41 | 3.60 | 3.60 | 1.83 | 3.60 | 1.83 | 2.16 | 1.69 | 1.30 | 2.33 | 3.00 | 3.64 | 4.20 | 2.77 | 3.11 | 5.47 |

### The first call of `read` in a process, in times of a later one

|  | ours:baseline | ours:new-tree | ours:new-document | ours:writer-tree | ours:writer-document | ours:half-index-tree | ours:half-index-document | ours:strings-tree | ours:strings-document | ours:index-16-tree | ours:index-16-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:name-hashes-tree | ours:name-hashes-document | ours:direct-typed-2-tree | ours:direct-typed-2-document | ours:zmij-floats-tree | ours:zmij-floats-document | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | jackson |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.07 | 1.06 |  | 1.05 |  | 1.05 |  | 1.37 |  | 1.42 |  | 1.01 |  | 1.02 |  | 1.02 |  | 1.03 |  | 1.23 |  | 1.55 | 2.45 | 1.23 | 2.47 | 3.19 | 1.84 | 3.33 | 1.06 | 2.26 | 1.67 | 1.06 | 1.19 | 3.05 | 68.4 |
| strings_escapes | 1.02 | 1.03 |  | 1.02 |  | 1.03 |  | 1.02 |  | 1.03 |  | 1.02 |  | 1.02 |  | 1.02 |  | 1.01 |  | 1.02 |  | 1.02 | 1.04 | 1.02 | 1.04 | 1.15 | 1.07 | 1.09 | 1.04 | 1.05 | 1.07 | 1.02 | 1.05 | 1.16 | 9.46 |
| strings_unicode_escapes | 1.02 | 1.04 |  | 1.03 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.02 |  | 1.03 |  | 1.02 |  | 1.02 |  | 1.02 |  | 1.02 | 1.09 | 1.02 | 1.09 | 1.14 | 1.21 | 1.04 | 1.03 | 1.05 | 1.27 | 1.01 | 1.04 | 1.17 | 28.5 |
| strings_non_ascii | 1.05 | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.06 |  | 1.04 |  | 1.04 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 | 1.10 | 1.07 | 1.08 | 2.16 | 1.50 | 3.19 | 1.05 | 1.29 | 1.52 | 1.04 | 1.14 | 2.05 | 24.1 |
| texts_lines | 1.04 | 1.04 |  | 1.04 |  | 1.05 |  | 1.05 |  | 1.07 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.06 | 1.25 | 1.06 | 1.24 | 1.60 | 1.38 | 1.40 | 1.04 | 1.39 | 1.30 | 1.05 | 1.11 | 1.73 | 42.6 |
| texts_french | 1.04 | 1.04 |  | 1.06 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.03 |  | 1.03 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.08 | 1.13 | 1.06 | 1.13 | 1.97 | 1.26 | 3.10 | 1.07 | 1.20 | 1.26 | 1.04 | 1.14 | 1.74 | 28.3 |
| texts_short | 1.09 | 1.06 |  | 1.06 |  | 1.07 |  | 1.09 |  | 1.10 |  | 1.10 |  | 1.08 |  | 1.09 |  | 1.09 |  | 1.09 |  | 1.13 | 1.12 | 1.09 | 1.12 | 2.11 | 1.48 | 1.43 | 1.17 | 1.27 | 1.21 | 1.06 | 1.12 | 2.50 | 26.3 |
| whitespace | 1.10 | 1.15 |  | 1.23 |  | 1.24 |  | 1.26 |  | 1.35 |  | 1.37 |  | 1.36 |  | 1.36 |  | 1.39 |  | 1.38 |  | 1.37 | 1.16 | 1.38 | 1.15 | 1.59 | 1.67 | 1.28 | 1.08 | 1.18 | 1.31 | 1.08 | 1.04 | 1.48 | 42.5 |
| small_containers | 1.06 | 1.08 |  | 1.08 |  | 1.08 |  | 1.07 |  | 1.07 |  | 1.06 |  | 1.07 |  | 1.06 |  | 1.06 |  | 1.07 |  | 1.06 | 1.05 | 1.06 | 1.05 | 1.31 | 1.36 | 1.36 | 1.22 | 1.65 | 1.05 | 1.06 | 1.10 | 1.76 | 2.98 |
| array_flat | 1.07 | 1.11 |  | 1.14 |  | 1.12 |  | 1.14 |  | 1.15 |  | 1.17 |  | 1.17 |  | 1.17 |  | 1.17 |  | 1.17 |  | 1.17 | 1.04 | 1.17 | 1.04 | 1.30 | 1.52 | 1.51 | 1.17 | 1.38 | 1.25 | 1.04 | 1.12 | 1.62 | 14.5 |
| object_flat | 1.03 | 1.03 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.04 |  | 1.03 |  | 1.03 |  | 1.10 |  | 1.09 |  | 1.10 |  | 1.14 | 1.17 | 1.09 | 1.13 | 2.82 | 1.92 | 1.53 | 0.988 | 0.970 | 1.23 | 1.02 | 1.07 | 1.63 | 3.78 |
| records | 1.07 | 1.11 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.11 |  | 1.12 |  | 1.12 |  | 1.13 |  | 1.13 |  | 1.13 |  | 1.15 | 1.06 | 1.13 | 1.06 | 1.84 | 1.49 | 1.31 | 1.21 | 1.45 | 1.20 | 1.06 | 1.10 | 1.92 | 14.7 |
| nested_100 | 1.08 | 1.09 |  | 1.09 |  | 1.08 |  | 1.08 |  | 1.08 |  | 1.09 |  | 1.10 |  | 1.09 |  | 1.10 |  | 1.10 |  | 1.10 | 1.06 | 1.10 | 1.06 | 1.68 | 1.70 | 1.26 | 1.37 | 2.09 | 1.03 | 1.08 | 1.13 | 1.58 | 2.58 |
| integers | 1.05 | 1.14 |  | 1.13 |  | 1.12 |  | 1.12 |  | 1.12 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.09 |  | 1.10 |  | 1.09 | 1.04 | 1.10 | 1.03 | 1.28 | 1.43 | 1.38 | 1.11 | 1.30 | 1.12 | 1.05 | 1.13 | 1.37 | 10.4 |
| decimals_17 | 1.01 | 1.12 |  | 1.11 |  | 1.10 |  | 1.11 |  | 1.12 |  | 1.09 |  | 1.12 |  | 1.11 |  | 1.11 |  | 1.11 |  | 1.11 | 1.10 | 1.11 | 1.09 | 1.40 | 1.61 | 1.30 | 1.06 | 1.25 | 1.10 | 1.01 | 1.05 | 1.31 | 29.1 |
| exponents | 1.06 | 1.10 |  | 1.09 |  | 1.09 |  | 1.09 |  | 1.09 |  | 1.08 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.07 | 1.03 | 1.06 | 1.02 | 1.19 | 1.27 | 1.30 | 1.04 | 1.33 | 1.06 | 1.06 | 1.04 | 1.25 | 16.7 |
| orders | 1.06 | 1.08 |  | 1.08 |  | 1.06 |  | 1.08 |  | 1.09 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.07 |  | 1.06 |  | 1.07 | 1.09 | 1.07 | 1.08 | 1.97 | 1.62 | 1.27 | 1.21 | 1.40 | 1.17 | 1.06 | 1.06 | 1.91 | 13.5 |
| products | 1.05 | 1.07 |  | 1.07 |  | 1.05 |  | 1.06 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.08 |  | 1.08 |  | 1.08 |  | 1.09 | 1.11 | 1.08 | 1.10 | 1.86 | 1.57 | 1.26 | 1.18 | 1.32 | 1.15 | 1.05 | 1.05 | 2.14 | 14.1 |
| events | 1.07 | 1.08 |  | 1.08 |  | 1.07 |  | 1.08 |  | 1.09 |  | 1.12 |  | 1.08 |  | 1.09 |  | 1.09 |  | 1.13 |  | 1.15 | 1.10 | 1.13 | 1.10 | 2.05 | 1.56 | 1.32 | 1.19 | 1.59 | 1.20 | 1.07 | 1.07 | 1.91 | 12.5 |
| documents_100k | 1.00 | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.01 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 |  | 1.00 | 1.00 | 1.00 | 1.00 | 0.999 | 1.01 | 1.000 | 1.00 | 0.991 | 0.999 | 1.00 | 1.01 | 1.29 | 12.1 |
| size_1KB | 1.87 | 2.92 |  | 2.89 |  | 2.99 |  | 2.94 |  | 3.15 |  | 3.69 |  | 3.66 |  | 3.79 |  | 3.63 |  | 3.57 |  | 4.07 | 6.05 | 3.65 | 6.16 | 28.4 | 19.3 | 5.64 | 2.54 | 3.75 | 2.74 | 2.08 | 1.66 | 13.9 | 5364 |
| size_100KB | 1.06 | 1.48 |  | 1.49 |  | 1.49 |  | 1.30 |  | 1.32 |  | 1.10 |  | 1.10 |  | 1.10 |  | 1.11 |  | 1.10 |  | 1.10 | 1.08 | 1.11 | 1.08 | 2.62 | 3.04 | 1.52 | 1.23 | 1.38 | 1.33 | 1.05 | 0.873 | 1.51 | 167 |
| size_10MB | 1.04 | 1.06 |  | 1.06 |  | 1.05 |  | 1.05 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.06 |  | 1.07 | 1.07 | 1.06 | 1.07 | 1.46 | 1.27 | 1.29 | 1.20 | 1.44 | 1.03 | 1.04 | 1.05 | 1.48 | 3.37 |
| twitter | 1.06 | 1.01 |  | 1.01 |  | 1.07 |  | 1.13 |  | 1.15 |  | 1.10 |  | 1.10 |  | 1.24 |  | 1.25 |  | 1.22 |  | 1.25 | 1.45 | 1.25 | 1.47 | 2.95 | 2.73 | 1.31 | 1.09 | 1.13 | 1.27 | 1.06 | 0.988 | 1.90 | 34.4 |
| citm_catalog | 1.07 | 1.06 |  | 1.07 |  | 1.07 |  | 1.07 |  | 1.08 |  | 1.05 |  | 1.06 |  | 1.04 |  | 1.06 |  | 1.04 |  | 1.05 | 1.20 | 1.04 | 1.20 | 2.11 | 2.13 | 1.39 | 1.06 | 1.77 | 1.23 | 1.07 | 1.06 | 1.91 | 58.9 |
| canada | 1.03 | 1.14 |  | 1.14 |  | 1.12 |  | 1.15 |  | 1.17 |  | 1.14 |  | 1.15 |  | 1.14 |  | 1.14 |  | 1.14 |  | 1.14 | 1.12 | 1.14 | 1.12 | 1.44 | 1.54 | 1.30 | 1.06 | 1.41 | 1.15 | 1.03 | 1.03 | 2.10 | 19.7 |
| twitterescaped | 1.05 | 0.999 |  | 0.998 |  | 1.08 |  | 1.14 |  | 1.16 |  | 1.14 |  | 1.08 |  | 1.17 |  | 1.16 |  | 1.15 |  | 1.16 | 1.32 | 1.15 | 1.31 | 2.49 | 2.20 | 1.27 | 1.08 | 1.12 | 1.24 | 1.06 | 0.982 | 1.50 | 34.6 |
| gsoc-2018 | 1.06 | 1.08 |  | 1.08 |  | 1.08 |  | 1.11 |  | 1.12 |  | 1.08 |  | 1.08 |  | 1.09 |  | 1.09 |  | 1.09 |  | 1.13 | 1.45 | 1.12 | 1.44 | 2.31 | 1.48 | 1.59 | 1.10 | 1.36 | 1.30 | 1.06 | 1.08 | 2.17 | 58.7 |
| poet | 1.07 | 1.04 |  | 1.04 |  | 1.07 |  | 1.08 |  | 1.08 |  | 1.08 |  | 1.08 |  | 1.15 |  | 1.15 |  | 1.17 |  | 1.18 | 1.14 | 1.18 | 1.14 | 1.93 | 1.75 | 1.75 | 1.15 | 1.42 | 1.23 | 1.08 | 1.13 | 1.98 | 20.9 |
| lottie | 1.11 | 1.08 |  | 1.08 |  | 1.09 |  | 1.09 |  | 1.11 |  | 1.15 |  | 1.16 |  | 1.16 |  | 1.16 |  | 1.15 |  | 1.17 | 1.04 | 1.16 | 1.04 | 2.27 | 2.45 | 1.43 | 1.19 | 1.50 | 1.20 | 1.08 | 1.07 | 1.86 | 39.6 |
| github_events | 1.12 | 1.88 |  | 1.90 |  | 1.30 |  | 1.36 |  | 1.45 |  | 1.51 |  | 1.46 |  | 1.50 |  | 1.51 |  | 1.49 |  | 1.79 | 1.74 | 1.52 | 1.65 | 4.70 | 3.75 | 2.33 | 1.14 | 1.33 | 1.65 | 1.14 | 1.06 | 4.41 | 698 |

### Instructions for each byte of text

|  | ours:baseline | ours:new-tree | ours:new-document | ours:writer-tree | ours:writer-document | ours:half-index-tree | ours:half-index-document | ours:strings-tree | ours:strings-document | ours:index-16-tree | ours:index-16-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:name-hashes-tree | ours:name-hashes-document | ours:direct-typed-2-tree | ours:direct-typed-2-document | ours:zmij-floats-tree | ours:zmij-floats-document | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | jackson |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 100 | 37.8 |  | 37.8 |  | 37.8 |  | 11.6 |  | 10.3 |  | 10.2 |  | 10.2 |  | 9.96 |  | 9.96 |  | 9.96 |  | 3.09 | 1.33 | 9.96 | 1.33 | 1.78 | 4.02 | 1.63 | 77.9 | 3.07 | 13.3 | 100 | 37.6 | 5.12 | 12.9 |
| strings_plain, write | 16.6 | 23.2 |  | 23.2 |  | 23.2 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 1.27 |  | 0.565 | 0.340 | 1.27 | 36.8 | 8.15 | 37.2 | 16.6 | 29.5 | 2.18 | 10.8 |
| strings_escapes, read | 117 | 77.8 |  | 77.8 |  | 77.8 |  | 63.7 |  | 62.8 |  | 62.3 |  | 62.3 |  | 62.4 |  | 62.4 |  | 62.4 |  | 64.0 | 15.4 | 64.0 | 15.4 | 6.62 | 8.39 | 17.5 | 74.0 | 26.9 | 47.8 | 117 | 95.9 | 22.4 | 41.7 |
| strings_escapes, write | 63.9 | 48.3 |  | 48.0 |  | 48.0 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 50.4 |  | 10.2 | 10.5 | 17.9 | 30.0 | 14.7 | 28.7 | 63.9 | 56.8 | 17.4 | 21.0 |
| strings_unicode_escapes, read | 170 | 68.1 |  | 68.2 |  | 68.1 |  | 67.5 |  | 67.5 |  | 67.2 |  | 67.2 |  | 67.2 |  | 67.2 |  | 67.2 |  | 69.1 | 24.7 | 69.1 | 24.7 | 7.11 | 11.1 | 25.4 | 59.1 | 26.5 | 29.9 | 170 | 86.6 | 30.8 | 26.4 |
| strings_unicode_escapes, write | 7.72 | 9.64 |  | 9.47 |  | 9.47 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.859 |  | 0.388 | 3.50 | 1.04 | 11.9 | 3.40 | 9.68 | 7.72 | 12.1 | 9.06 | 8.75 |
| strings_non_ascii, read | 79.0 | 45.5 |  | 45.5 |  | 45.4 |  | 44.2 |  | 43.8 |  | 39.1 |  | 39.1 |  | 23.2 |  | 23.2 |  | 23.2 |  | 22.5 | 15.6 | 23.2 | 15.6 | 2.94 | 5.54 | 2.15 | 73.2 | 13.5 | 22.3 | 79.0 | 40.5 | 9.09 | 31.6 |
| strings_non_ascii, write | 17.7 | 23.5 |  | 23.3 |  | 23.3 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 1.67 |  | 0.750 | 0.430 | 1.90 | 31.1 | 8.27 | 28.2 | 17.7 | 29.5 | 12.7 | 18.8 |
| texts_lines, read | 103 | 69.2 |  | 69.2 |  | 69.2 |  | 47.4 |  | 43.9 |  | 43.7 |  | 43.7 |  | 43.7 |  | 43.7 |  | 43.7 |  | 27.4 | 3.80 | 27.4 | 3.80 | 2.56 | 4.03 | 6.71 | 77.6 | 6.62 | 20.9 | 103 | 47.8 | 9.96 | 18.5 |
| texts_lines, write | 57.0 | 51.1 |  | 51.0 |  | 51.0 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 52.5 |  | 2.64 | 4.75 | 6.23 | 35.9 | 9.16 | 36.2 | 57.0 | 33.7 | 5.13 | 17.3 |
| texts_french, read | 99.1 | 39.2 |  | 39.3 |  | 39.2 |  | 37.5 |  | 33.6 |  | 33.3 |  | 33.3 |  | 15.2 |  | 15.2 |  | 15.2 |  | 13.1 | 6.20 | 15.2 | 6.20 | 2.91 | 5.88 | 2.12 | 78.8 | 8.98 | 19.6 | 99.1 | 40.5 | 15.3 | 18.1 |
| texts_french, write | 17.7 | 23.5 |  | 23.3 |  | 23.3 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 1.65 |  | 0.741 | 0.427 | 1.76 | 36.3 | 8.26 | 42.8 | 17.7 | 30.2 | 3.32 | 19.2 |
| texts_short, read | 123 | 72.8 |  | 74.1 |  | 72.6 |  | 56.6 |  | 51.7 |  | 42.7 |  | 42.7 |  | 39.8 |  | 39.7 |  | 39.7 |  | 24.8 | 11.6 | 39.7 | 11.6 | 4.08 | 5.37 | 15.9 | 112 | 32.8 | 31.6 | 123 | 105 | 21.4 | 32.2 |
| texts_short, read-typed | 128 |  | 69.6 |  | 69.7 |  | 68.8 |  | 52.8 |  | 47.9 |  | 47.1 |  | 47.1 |  | 47.1 |  | 32.8 |  | 32.8 |  | 17.9 |  | 32.8 | 17.7 | 20.5 |  |  | 30.9 |  | 128 | 127 |  | 42.5 |
| texts_short, write | 51.8 | 32.2 |  | 27.1 |  | 27.1 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 11.0 |  | 5.78 | 2.74 | 13.5 | 39.9 | 11.2 | 53.3 | 51.8 | 40.9 | 8.07 | 10.9 |
| texts_short, write-typed | 56.4 |  | 26.0 |  | 26.0 |  | 26.0 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 |  | 9.82 | 3.31 | 7.41 |  |  | 10.1 |  | 56.4 | 74.9 |  | 1.09 |
| whitespace, read | 67.4 | 18.9 |  | 16.4 |  | 14.6 |  | 14.6 |  | 9.19 |  | 6.98 |  | 7.02 |  | 7.39 |  | 6.86 |  | 6.86 |  | 6.86 | 6.35 | 6.86 | 6.35 | 2.71 | 3.30 | 4.00 | 34.3 | 14.2 | 15.9 | 66.7 | 57.1 | 7.71 | 15.3 |
| whitespace, write | 18.4 | 6.74 |  | 3.15 |  | 3.15 |  | 3.15 |  | 3.15 |  | 3.15 |  | 3.18 |  | 3.18 |  | 3.18 |  | 3.18 |  | 3.18 |  | 3.18 |  | 1.44 | 0.780 | 2.51 | 2.94 | 1.48 | 6.55 | 18.3 | 4.05 | 1.35 | 2.76 |
| small_containers, read | 285 | 263 |  | 228 |  | 227 |  | 228 |  | 226 |  | 135 |  | 137 |  | 138 |  | 135 |  | 135 |  | 136 | 72.1 | 135 | 72.1 | 30.2 | 24.2 | 50.5 | 338 | 180 | 268 | 289 | 537 | 241 | 685 |
| small_containers, write | 326 | 167 |  | 77.6 |  | 77.6 |  | 76.6 |  | 76.6 |  | 76.6 |  | 77.2 |  | 77.2 |  | 77.2 |  | 77.2 |  | 77.2 |  | 77.2 |  | 29.0 | 18.5 | 44.9 | 55.5 | 31.5 | 240 | 326 | 77.7 | 53.5 | 73.9 |
| array_flat, read | 185 | 63.9 |  | 54.9 |  | 47.2 |  | 47.2 |  | 39.8 |  | 27.5 |  | 28.1 |  | 27.8 |  | 26.6 |  | 26.6 |  | 27.2 | 23.2 | 26.6 | 23.2 | 9.75 | 7.25 | 16.5 | 86.3 | 32.8 | 35.7 | 180 | 214 | 13.5 | 34.6 |
| array_flat, write | 146 | 45.3 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 21.6 |  | 10.3 | 5.38 | 19.7 | 24.5 | 9.82 | 39.7 | 146 | 39.2 | 9.79 | 14.7 |
| object_flat, read | 285 | 239 |  | 240 |  | 241 |  | 230 |  | 225 |  | 208 |  | 208 |  | 96.4 |  | 96.7 |  | 96.7 |  | 68.6 | 15.4 | 96.7 | 15.4 | 7.16 | 5.82 | 28.2 | 164 | 121 | 76.7 | 331 | 184 | 98.2 | 381 |
| object_flat, write | 77.7 | 42.1 |  | 31.7 |  | 31.7 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 22.1 |  | 10.9 | 5.61 | 22.6 | 45.1 | 15.8 | 83.3 | 77.7 | 53.8 | 63.7 | 33.0 |
| records, read | 191 | 107 |  | 108 |  | 107 |  | 103 |  | 101 |  | 69.2 |  | 68.2 |  | 66.4 |  | 65.4 |  | 65.4 |  | 57.2 | 23.2 | 65.4 | 23.2 | 10.9 | 9.03 | 31.0 | 173 | 93.1 | 115 | 197 | 217 | 50.0 | 177 |
| records, read-typed | 223 |  | 125 |  | 118 |  | 107 |  | 103 |  | 101 |  | 86.0 |  | 86.0 |  | 86.0 |  | 45.2 |  | 45.2 |  | 36.9 |  | 45.2 | 18.7 | 20.4 | 46.1 | 196 | 48.5 | 214 | 229 | 244 | 53.9 | 165 |
| records, write | 127 | 67.3 |  | 36.3 |  | 36.3 |  | 30.5 |  | 30.5 |  | 29.9 |  | 29.9 |  | 29.9 |  | 29.9 |  | 29.9 |  | 30.0 |  | 30.0 |  | 15.6 | 9.23 | 25.9 | 46.8 | 18.1 | 115 | 127 | 115 | 18.6 | 60.4 |
| records, write-typed | 226 |  | 436 |  | 48.4 |  | 48.4 |  | 45.0 |  | 45.0 |  | 17.9 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 | 6.33 | 14.5 | 21.3 | 131 | 15.9 | 146 | 226 | 189 | 32.8 | 99.0 |
| nested_100, read | 234 | 290 |  | 292 |  | 294 |  | 295 |  | 291 |  | 199 |  | 201 |  | 201 |  | 198 |  | 198 |  | 199 | 80.6 | 198 | 80.6 | 27.3 | 22.0 | 54.9 | 381 | 256 | 260 | 242 | 454 | 223 | 670 |
| nested_100, write | 272 | 163 |  | 69.5 |  | 69.5 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 67.7 |  | 26.0 | 19.5 | 38.1 | 53.7 | 28.6 | 322 | 272 | 62.6 | 57.1 | 343 |
| integers, read | 225 | 131 |  | 131 |  | 128 |  | 129 |  | 128 |  | 105 |  | 88.8 |  | 88.5 |  | 87.5 |  | 87.5 |  | 87.3 | 28.9 | 87.5 | 28.9 | 21.7 | 16.6 | 29.7 | 158 | 48.4 | 182 | 223 | 292 | 26.1 | 60.8 |
| integers, write | 232 | 121 |  | 54.1 |  | 54.1 |  | 54.1 |  | 54.1 |  | 48.1 |  | 48.8 |  | 48.8 |  | 48.8 |  | 48.8 |  | 48.8 |  | 48.8 |  | 19.3 | 10.7 | 25.7 | 34.4 | 20.5 | 94.4 | 232 | 73.5 | 22.8 | 33.9 |
| decimals_17, read | 450 | 60.3 |  | 60.7 |  | 57.4 |  | 57.6 |  | 53.3 |  | 44.5 |  | 40.2 |  | 40.4 |  | 40.1 |  | 40.1 |  | 39.9 | 12.3 | 40.1 | 12.3 | 14.0 | 13.6 | 20.5 | 153 | 28.0 | 156 | 449 | 186 | 35.1 | 98.2 |
| decimals_17, write | 229 | 170 |  | 45.2 |  | 45.2 |  | 45.2 |  | 45.2 |  | 42.4 |  | 42.5 |  | 42.5 |  | 42.5 |  | 42.5 |  | 19.9 |  | 35.7 |  | 13.0 | 13.7 | 33.8 | 37.9 | 11.7 | 258 | 229 | 435 | 17.5 | 83.5 |
| exponents, read | 464 | 85.2 |  | 86.0 |  | 84.4 |  | 84.7 |  | 85.0 |  | 72.7 |  | 64.9 |  | 65.0 |  | 64.8 |  | 64.8 |  | 64.2 | 22.7 | 64.8 | 22.7 | 25.2 | 23.3 | 22.9 | 242 | 43.5 | 315 | 464 | 349 | 59.6 | 118 |
| exponents, write | 34296 | 235 |  | 95.9 |  | 95.9 |  | 95.9 |  | 95.9 |  | 94.5 |  | 94.8 |  | 94.8 |  | 94.8 |  | 94.8 |  | 95.1 |  | 95.2 |  | 24.2 | 22.2 | 47.6 | 52.7 | 21.1 | 546 | 34296 | 880 | 31.9 | 69.4 |
| orders, read | 170 | 93.7 |  | 93.4 |  | 93.4 |  | 88.4 |  | 85.6 |  | 64.2 |  | 63.8 |  | 60.9 |  | 60.4 |  | 60.4 |  | 52.7 | 18.0 | 60.1 | 18.0 | 8.75 | 7.41 | 26.3 | 150 | 75.0 | 114 | 174 | 167 | 56.5 | 135 |
| orders, read-typed | 197 |  | 106 |  | 101 |  | 94.3 |  | 89.5 |  | 86.7 |  | 74.1 |  | 74.1 |  | 74.1 |  | 71.3 |  | 71.3 |  | 64.2 |  | 71.1 | 17.4 | 16.9 |  |  | 37.7 |  | 202 | 179 |  | 46.5 |
| orders, write | 96.4 | 55.7 |  | 33.6 |  | 33.6 |  | 24.1 |  | 24.1 |  | 24.0 |  | 24.0 |  | 24.0 |  | 24.0 |  | 24.0 |  | 23.6 |  | 23.8 |  | 11.9 | 7.31 | 22.3 | 44.6 | 15.9 | 112 | 96.4 | 92.0 | 18.0 | 53.3 |
| orders, write-typed | 173 |  | 304 |  | 39.4 |  | 39.4 |  | 33.7 |  | 33.7 |  | 14.6 |  | 14.6 |  | 14.6 |  | 14.6 |  | 14.6 |  | 14.2 |  | 14.4 | 5.76 | 11.2 |  |  | 13.4 |  | 173 | 141 |  | 77.8 |
| products, read | 210 | 87.2 |  | 87.3 |  | 87.2 |  | 82.3 |  | 79.3 |  | 58.3 |  | 57.2 |  | 52.8 |  | 52.2 |  | 52.2 |  | 45.7 | 15.7 | 52.0 | 15.7 | 8.82 | 7.65 | 25.3 | 153 | 76.1 | 100 | 219 | 165 | 49.5 | 125 |
| products, read-typed | 270 |  | 154 |  | 147 |  | 98.1 |  | 84.0 |  | 81.0 |  | 67.0 |  | 67.0 |  | 67.0 |  | 64.7 |  | 64.7 |  | 58.2 |  | 64.5 | 17.3 | 16.3 |  |  | 35.4 |  | 279 | 179 |  | 304 |
| products, write | 102 | 62.1 |  | 33.8 |  | 33.8 |  | 25.0 |  | 25.0 |  | 24.6 |  | 24.7 |  | 24.7 |  | 24.7 |  | 24.7 |  | 22.7 |  | 24.1 |  | 11.9 | 7.80 | 22.9 | 44.3 | 15.6 | 110 | 102 | 128 | 13.3 | 67.7 |
| products, write-typed | 205 |  | 504 |  | 64.6 |  | 64.6 |  | 50.7 |  | 50.7 |  | 16.8 |  | 16.8 |  | 16.8 |  | 16.8 |  | 16.8 |  | 14.9 |  | 16.3 | 6.45 | 11.1 |  |  | 14.0 |  | 205 | 170 |  | 86.0 |
| events, read | 174 | 85.9 |  | 86.8 |  | 87.0 |  | 80.3 |  | 76.6 |  | 55.6 |  | 55.1 |  | 52.7 |  | 52.2 |  | 52.2 |  | 45.0 | 16.3 | 52.2 | 16.3 | 8.10 | 7.23 | 23.9 | 143 | 64.4 | 108 | 177 | 149 | 54.1 | 122 |
| events, read-typed | 214 |  | 99.2 |  | 93.4 |  | 104 |  | 92.5 |  | 88.8 |  | 62.1 |  | 62.1 |  | 62.1 |  | 60.0 |  | 60.0 |  | 53.0 |  | 60.0 | 16.9 | 17.3 |  |  | 32.1 |  | 217 | 161 |  | 390 |
| events, write | 80.1 | 50.2 |  | 31.8 |  | 31.8 |  | 22.0 |  | 22.0 |  | 21.8 |  | 21.8 |  | 21.8 |  | 21.8 |  | 21.8 |  | 19.6 |  | 21.3 |  | 9.81 | 5.95 | 19.2 | 40.6 | 13.9 | 104 | 80.1 | 74.2 | 17.5 | 33.3 |
| events, write-typed | 126 |  | 143 |  | 32.1 |  | 32.1 |  | 19.5 |  | 19.5 |  | 12.6 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.7 |  | 10.5 |  | 12.2 | 4.53 | 9.91 |  |  | 12.0 |  | 126 | 113 |  | 88.6 |
| documents_100k, read | 193 | 143 |  | 144 |  | 143 |  | 136 |  | 134 |  | 113 |  | 112 |  | 107 |  | 107 |  | 107 |  | 83.5 | 31.9 | 107 | 31.9 | 13.3 | 12.8 | 48.8 | 163 | 69.4 | 240 | 198 | 136 | 74.1 | 177 |
| documents_100k, read-typed | 223 |  | 131 |  | 125 |  | 113 |  | 109 |  | 107 |  | 93.4 |  | 93.4 |  | 93.4 |  | 51.6 |  | 51.6 |  | 43.4 |  | 51.6 | 16.3 | 20.5 | 60.7 | 181 | 39.3 | 323 | 228 | 140 | 74.4 | 116 |
| documents_100k, write | 137 | 70.9 |  | 42.2 |  | 42.2 |  | 36.4 |  | 36.4 |  | 35.8 |  | 35.8 |  | 35.8 |  | 35.8 |  | 35.8 |  | 35.9 |  | 35.9 |  | 20.5 | 11.4 | 31.8 | 57.9 | 19.2 | 311 | 137 | 104 | 33.6 | 145 |
| documents_100k, write-typed | 234 |  | 441 |  | 53.8 |  | 53.7 |  | 50.4 |  | 50.4 |  | 23.2 |  | 23.2 |  | 23.2 |  | 23.4 |  | 23.4 |  | 23.4 |  | 23.4 | 12.0 | 21.3 | 27.3 | 113 | 17.1 | 335 | 234 | 106 | 60.4 | 13.1 |
| size_1KB, read | 195 | 120 |  | 118 |  | 118 |  | 114 |  | 112 |  | 79.9 |  | 79.7 |  | 77.7 |  | 72.4 |  | 72.4 |  | 63.1 | 25.9 | 72.4 | 25.9 | 11.5 | 10.5 | 33.3 | 157 | 77.8 | 122 | 200 | 138 | 57.1 | 177 |
| size_1KB, read-typed | 228 |  | 130 |  | 123 |  | 110 |  | 107 |  | 105 |  | 90.2 |  | 90.2 |  | 90.2 |  | 46.6 |  | 46.6 |  | 38.5 |  | 46.6 | 17.0 | 19.9 | 46.8 | 178 | 43.2 | 207 | 234 | 143 | 60.3 | 282 |
| size_1KB, write | 134 | 70.0 |  | 38.3 |  | 38.3 |  | 32.4 |  | 32.4 |  | 32.2 |  | 32.3 |  | 32.3 |  | 32.3 |  | 32.3 |  | 32.3 |  | 32.3 |  | 17.9 | 10.2 | 29.2 | 50.5 | 20.0 | 147 | 134 | 110 | 20.4 | 77.0 |
| size_1KB, write-typed | 238 |  | 445 |  | 50.8 |  | 50.8 |  | 47.4 |  | 47.4 |  | 19.1 |  | 19.2 |  | 19.2 |  | 19.2 |  | 19.2 |  | 19.2 |  | 19.2 | 7.65 | 17.1 | 24.3 | 116 | 17.7 | 174 | 239 | 112 | 37.7 | 77.6 |
| size_100KB, read | 191 | 107 |  | 107 |  | 106 |  | 102 |  | 100 |  | 67.9 |  | 67.3 |  | 65.5 |  | 64.5 |  | 64.5 |  | 56.4 | 23.5 | 64.5 | 23.5 | 10.9 | 9.05 | 31.4 | 174 | 94.6 | 107 | 197 | 168 | 52.0 | 142 |
| size_100KB, read-typed | 224 |  | 126 |  | 119 |  | 107 |  | 103 |  | 101 |  | 86.7 |  | 86.7 |  | 86.7 |  | 45.3 |  | 45.3 |  | 36.9 |  | 45.3 | 18.6 | 20.6 | 46.8 | 197 | 49.2 | 195 | 230 | 189 | 55.6 | 509 |
| size_100KB, write | 129 | 67.9 |  | 36.4 |  | 36.4 |  | 30.4 |  | 30.4 |  | 30.1 |  | 30.1 |  | 30.1 |  | 30.1 |  | 30.1 |  | 30.2 |  | 30.2 |  | 15.8 | 9.32 | 26.3 | 47.4 | 18.3 | 118 | 129 | 113 | 18.5 | 65.7 |
| size_100KB, write-typed | 229 |  | 441 |  | 48.7 |  | 48.7 |  | 45.2 |  | 45.2 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 | 6.40 | 14.7 | 21.6 | 133 | 16.1 | 143 | 229 | 121 | 33.8 | 73.9 |
| size_10MB, read | 192 | 107 |  | 108 |  | 108 |  | 104 |  | 102 |  | 69.6 |  | 68.6 |  | 66.7 |  | 65.7 |  | 65.7 |  | 57.5 | 23.3 | 65.7 | 23.3 | 10.9 | 9.03 | 31.1 | 173 | 93.6 | 118 | 197 | 225 | 60.6 | 216 |
| size_10MB, read-typed | 224 |  | 126 |  | 119 |  | 107 |  | 103 |  | 101 |  | 86.5 |  | 86.5 |  | 86.5 |  | 45.5 |  | 45.5 |  | 37.0 |  | 45.5 | 18.6 | 20.5 | 46.4 | 196 | 48.7 | 230 | 229 | 248 | 56.0 | 106 |
| size_10MB, write | 128 | 67.6 |  | 36.3 |  | 36.3 |  | 30.4 |  | 30.4 |  | 30.0 |  | 30.0 |  | 30.0 |  | 30.0 |  | 30.0 |  | 30.1 |  | 30.1 |  | 15.6 | 9.23 | 26.0 | 46.9 | 18.1 | 118 | 128 | 127 | 18.0 | 53.6 |
| size_10MB, write-typed | 227 |  | 438 |  | 48.5 |  | 48.5 |  | 45.1 |  | 45.1 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 |  | 18.0 | 6.38 | 14.5 | 21.4 | 132 | 15.9 | 149 | 227 | 187 | 33.9 | 46.2 |
| twitter, read | 119 | 62.7 |  | 62.2 |  | 60.0 |  | 55.9 |  | 53.1 |  | 38.0 |  | 38.0 |  | 34.6 |  | 33.9 |  | 33.9 |  | 30.1 | 13.9 | 32.7 | 13.9 | 4.36 | 4.54 | 13.8 | 88.8 | 37.6 | 58.4 | 124 | 78.2 | 26.2 | 78.7 |
| twitter, write | 39.8 | 27.6 |  | 22.1 |  | 22.1 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.7 |  | 12.6 |  | 12.7 |  | 4.63 | 3.12 | 10.4 | 27.4 | 8.58 | 49.9 | 39.7 | 30.4 | 9.80 | 32.4 |
| citm_catalog, read | 84.2 | 38.2 |  | 38.4 |  | 36.6 |  | 36.4 |  | 32.3 |  | 21.4 |  | 20.7 |  | 21.2 |  | 20.4 |  | 20.4 |  | 20.0 | 10.7 | 20.4 | 10.7 | 4.34 | 5.05 | 10.2 | 64.1 | 29.2 | 56.0 | 85.3 | 83.5 | 25.2 | 61.5 |
| citm_catalog, write | 29.8 | 18.0 |  | 11.4 |  | 11.4 |  | 9.60 |  | 9.60 |  | 9.44 |  | 9.47 |  | 9.47 |  | 9.47 |  | 9.47 |  | 8.25 |  | 8.96 |  | 3.42 | 2.22 | 6.27 | 11.1 | 4.38 | 31.1 | 29.8 | 16.4 | 11.1 | 12.0 |
| canada, read | 439 | 71.7 |  | 72.3 |  | 71.7 |  | 71.9 |  | 67.7 |  | 54.9 |  | 51.0 |  | 51.2 |  | 50.8 |  | 50.8 |  | 50.5 | 15.7 | 50.8 | 15.7 | 15.2 | 14.4 | 23.0 | 187 | 45.1 | 168 | 439 | 204 | 54.2 | 235 |
| canada, read-typed | 1254 |  | 317 |  | 297 |  | 298 |  | 80.5 |  | 76.3 |  | 70.5 |  | 70.5 |  | 70.5 |  | 51.8 |  | 51.8 |  | 51.8 |  | 51.8 | 14.3 | 15.6 | 23.5 | 190 | 25.5 |  | 1254 | 222 |  | 134 |
| canada, write | 230 | 166 |  | 49.5 |  | 49.5 |  | 49.5 |  | 49.5 |  | 46.2 |  | 46.3 |  | 46.3 |  | 46.3 |  | 46.3 |  | 25.2 |  | 40.6 |  | 13.8 | 14.3 | 33.6 | 38.5 | 12.5 | 256 | 230 | 403 | 26.2 | 52.1 |
| canada, write-typed | 392 |  | 2681 |  | 213 |  | 213 |  | 158 |  | 158 |  | 41.0 |  | 41.0 |  | 41.0 |  | 41.0 |  | 41.0 |  | 22.3 |  | 35.6 | 10.7 | 15.8 | 29.0 | 69.7 | 9.82 |  | 392 | 448 |  | 126 |
| twitterescaped, read | 164 | 83.0 |  | 82.4 |  | 79.9 |  | 75.4 |  | 72.4 |  | 56.0 |  | 56.0 |  | 53.6 |  | 53.3 |  | 53.3 |  | 51.2 | 19.4 | 53.8 | 19.4 | 6.67 | 7.77 | 22.2 | 102 | 47.6 | 53.1 | 169 | 95.5 | 29.4 | 91.8 |
| twitterescaped, write | 44.6 | 31.0 |  | 24.8 |  | 24.8 |  | 14.3 |  | 14.3 |  | 14.3 |  | 14.3 |  | 14.3 |  | 14.3 |  | 14.3 |  | 14.1 |  | 14.2 |  | 5.20 | 4.57 | 11.7 | 30.8 | 9.63 | 57.0 | 44.6 | 34.2 | 11.0 | 24.9 |
| gsoc-2018, read | 105 | 61.9 |  | 62.1 |  | 61.6 |  | 44.4 |  | 42.4 |  | 39.8 |  | 39.8 |  | 39.2 |  | 39.0 |  | 39.0 |  | 23.1 | 4.57 | 25.9 | 4.57 | 2.47 | 3.66 | 5.89 | 82.9 | 13.3 | 23.2 | 105 | 54.5 | 13.9 | 26.7 |
| gsoc-2018, write | 46.9 | 42.2 |  | 40.8 |  | 40.8 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 15.3 |  | 2.05 | 3.06 | 4.32 | 34.4 | 8.44 | 49.8 | 46.9 | 31.7 | 15.4 | -5.37 |
| poet, read | 84.1 | 58.4 |  | 58.7 |  | 58.0 |  | 54.8 |  | 54.6 |  | 40.7 |  | 40.7 |  | 28.2 |  | 27.8 |  | 27.8 |  | 25.5 | 16.0 | 27.8 | 16.0 | 3.82 | 4.19 | 6.62 | 79.1 | 24.0 | 34.9 | 84.7 | 62.0 | 15.3 | 55.0 |
| poet, write | 26.6 | 25.7 |  | 23.2 |  | 23.2 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 4.71 |  | 2.42 | 1.28 | 5.01 | 30.1 | 8.91 | 35.3 | 26.6 | 32.9 | 9.53 | 44.3 |
| lottie, read | 269 | 162 |  | 154 |  | 153 |  | 151 |  | 148 |  | 101 |  | 100 |  | 99.6 |  | 98.3 |  | 98.3 |  | 94.2 | 40.7 | 98.3 | 40.7 | 20.6 | 15.8 | 40.0 | 236 | 135 | 177 | 276 | 310 | 93.0 | 203 |
| lottie, write | 238 | 132 |  | 52.7 |  | 52.7 |  | 48.9 |  | 48.9 |  | 48.3 |  | 48.6 |  | 48.6 |  | 48.6 |  | 48.6 |  | 48.2 |  | 48.5 |  | 24.0 | 17.1 | 37.7 | 55.7 | 27.0 | 207 | 238 | 210 | 30.8 | 87.3 |
| github_events, read | 116 | 61.9 |  | 62.1 |  | 60.5 |  | 47.0 |  | 44.5 |  | 36.6 |  | 36.5 |  | 34.4 |  | 33.9 |  | 33.9 |  | 25.3 | 10.6 | 32.3 | 10.6 | 3.84 | 4.29 | 12.7 | 94.6 | 30.8 | 39.8 | 119 | 67.9 | 19.3 | 53.9 |
| github_events, write | 38.6 | 29.2 |  | 24.5 |  | 24.5 |  | 13.2 |  | 13.2 |  | 13.1 |  | 13.2 |  | 13.2 |  | 13.2 |  | 13.2 |  | 13.0 |  | 13.1 |  | 4.46 | 2.67 | 9.25 | 31.8 | 9.21 | 52.9 | 38.6 | 31.5 | 6.11 | 21.5 |

### Cycles for each byte of text

|  | ours:baseline | ours:new-tree | ours:new-document | ours:writer-tree | ours:writer-document | ours:half-index-tree | ours:half-index-document | ours:strings-tree | ours:strings-document | ours:index-16-tree | ours:index-16-document | ours:direct-tree | ours:direct-document | ours:flat-numbers-tree | ours:flat-numbers-document | ours:name-hashes-tree | ours:name-hashes-document | ours:direct-typed-2-tree | ours:direct-typed-2-document | ours:zmij-floats-tree | ours:zmij-floats-document | ours:c-routines-tree | ours:c-routines-document | ours:c-routines-lean-tree | ours:c-routines-lean-document | simdjson | yyjson | rapidjson | nlohmann | serde | python | lean-core | yojson | node | jackson |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 15.0 | 6.64 |  | 6.39 |  | 7.42 |  | 1.81 |  | 1.60 |  | 1.51 |  | 1.51 |  | 1.44 |  | 1.43 |  | 1.42 |  | 0.621 | 0.232 | 1.44 | 0.233 | 0.407 | 1.18 | 0.439 | 15.4 | 0.664 | 2.96 | 15.2 | 8.47 | 1.73 | 2.42 |
| strings_plain, write | 4.90 | 5.23 |  | 5.67 |  | 5.64 |  | 0.439 |  | 0.440 |  | 0.443 |  | 0.438 |  | 0.441 |  | 0.437 |  | 0.448 |  | 0.417 |  | 0.455 |  | 0.544 | 0.164 | 0.363 | 13.7 | 1.16 | 10.3 | 4.94 | 10.9 | 0.680 | 2.56 |
| strings_escapes, read | 36.4 | 34.8 |  | 34.8 |  | 36.8 |  | 31.6 |  | 30.5 |  | 30.5 |  | 30.4 |  | 30.5 |  | 30.7 |  | 30.4 |  | 31.7 | 8.17 | 31.8 | 8.12 | 5.14 | 14.8 | 10.4 | 27.8 | 17.3 | 25.2 | 36.7 | 38.2 | 23.3 | 19.9 |
| strings_escapes, write | 24.3 | 19.6 |  | 18.5 |  | 19.1 |  | 19.5 |  | 20.1 |  | 19.2 |  | 19.0 |  | 20.0 |  | 20.0 |  | 19.5 |  | 18.8 |  | 20.4 |  | 8.79 | 8.73 | 9.80 | 19.9 | 8.84 | 21.4 | 25.4 | 27.8 | 11.6 | 11.2 |
| strings_unicode_escapes, read | 46.9 | 22.9 |  | 22.8 |  | 23.3 |  | 22.6 |  | 22.8 |  | 22.8 |  | 22.8 |  | 21.6 |  | 22.7 |  | 22.8 |  | 23.2 | 3.63 | 23.3 | 3.64 | 3.69 | 4.67 | 11.7 | 18.5 | 10.7 | 7.72 | 46.2 | 30.2 | 16.2 | 5.82 |
| strings_unicode_escapes, write | 2.21 | 2.36 |  | 2.33 |  | 2.34 |  | 0.269 |  | 0.264 |  | 0.272 |  | 0.269 |  | 0.265 |  | 0.266 |  | 0.271 |  | 0.271 |  | 0.263 |  | 0.188 | 3.77 | 0.236 | 5.59 | 0.502 | 3.42 | 2.26 | 2.24 | 5.16 | 3.88 |
| strings_non_ascii, read | 18.2 | 11.3 |  | 11.5 |  | 11.2 |  | 10.9 |  | 11.0 |  | 12.8 |  | 10.1 |  | 5.78 |  | 5.77 |  | 5.72 |  | 5.44 | 3.56 | 5.99 | 3.58 | 0.749 | 2.01 | 0.489 | 16.5 | 3.50 | 5.54 | 18.3 | 9.45 | 5.21 | 5.05 |
| strings_non_ascii, write | 5.40 | 5.94 |  | 5.86 |  | 5.91 |  | 0.709 |  | 0.715 |  | 0.704 |  | 0.704 |  | 0.712 |  | 0.718 |  | 0.706 |  | 0.694 |  | 0.712 |  | 0.574 | 0.184 | 0.391 | 7.63 | 1.16 | 5.89 | 5.43 | 6.51 | 3.60 | 6.80 |
| texts_lines, read | 17.4 | 14.8 |  | 14.8 |  | 14.7 |  | 11.2 |  | 9.66 |  | 9.57 |  | 9.51 |  | 9.49 |  | 9.58 |  | 11.1 |  | 7.53 | 1.44 | 7.55 | 1.44 | 1.33 | 2.52 | 2.68 | 16.4 | 2.25 | 6.70 | 17.8 | 12.7 | 4.99 | 6.05 |
| texts_lines, write | 16.7 | 10.1 |  | 9.88 |  | 10.0 |  | 9.97 |  | 10.7 |  | 10.1 |  | 10.2 |  | 10.6 |  | 10.4 |  | 10.1 |  | 10.0 |  | 10.5 |  | 2.29 | 2.24 | 2.77 | 13.7 | 2.71 | 11.7 | 17.2 | 12.6 | 2.72 | 4.47 |
| texts_french, read | 24.4 | 15.1 |  | 15.2 |  | 15.1 |  | 15.4 |  | 12.9 |  | 13.5 |  | 13.7 |  | 7.33 |  | 7.37 |  | 7.33 |  | 5.01 | 3.07 | 7.35 | 3.05 | 0.748 | 3.85 | 0.529 | 16.7 | 5.16 | 7.20 | 24.8 | 9.49 | 4.66 | 5.47 |
| texts_french, write | 5.31 | 5.82 |  | 5.84 |  | 5.83 |  | 0.612 |  | 0.625 |  | 0.617 |  | 0.627 |  | 0.623 |  | 0.632 |  | 0.616 |  | 0.600 |  | 0.627 |  | 0.572 | 0.180 | 0.553 | 14.3 | 1.19 | 13.6 | 5.29 | 11.7 | 1.67 | 4.92 |
| texts_short, read | 24.7 | 20.7 |  | 21.0 |  | 21.0 |  | 15.7 |  | 13.8 |  | 11.6 |  | 11.4 |  | 10.9 |  | 11.9 |  | 11.1 |  | 7.76 | 2.81 | 11.0 | 2.49 | 1.47 | 2.96 | 5.22 | 25.9 | 10.4 | 8.37 | 25.1 | 28.7 | 6.70 | 8.43 |
| texts_short, read-typed | 27.1 |  | 20.5 |  | 20.2 |  | 20.6 |  | 15.2 |  | 13.0 |  | 12.7 |  | 13.0 |  | 12.8 |  | 10.5 |  | 10.0 |  | 6.65 |  | 10.1 | 6.98 | 8.02 |  |  | 9.93 |  | 26.7 | 34.1 |  | 13.0 |
| texts_short, write | 14.5 | 8.57 |  | 7.54 |  | 7.62 |  | 4.21 |  | 4.23 |  | 4.34 |  | 4.38 |  | 4.13 |  | 4.14 |  | 4.22 |  | 4.22 |  | 4.15 |  | 2.63 | 2.02 | 4.88 | 8.78 | 3.54 | 10.8 | 14.1 | 10.2 | 3.58 | 4.76 |
| texts_short, write-typed | 16.2 |  | 7.22 |  | 6.93 |  | 7.36 |  | 3.67 |  | 3.29 |  | 3.63 |  | 3.71 |  | 3.61 |  | 3.63 |  | 3.64 |  | 3.70 |  | 3.50 | 1.77 | 3.61 |  |  | 3.28 |  | 16.5 | 18.8 |  | -0.0989 |
| whitespace, read | 13.8 | 6.24 |  | 5.43 |  | 5.09 |  | 5.08 |  | 3.64 |  | 2.58 |  | 2.55 |  | 2.64 |  | 2.56 |  | 2.60 |  | 2.52 | 2.31 | 2.54 | 2.30 | 1.06 | 2.01 | 2.70 | 7.68 | 3.67 | 4.27 | 13.7 | 21.1 | 3.16 | 3.98 |
| whitespace, write | 5.09 | 2.05 |  | 1.21 |  | 1.23 |  | 1.23 |  | 1.22 |  | 1.22 |  | 1.22 |  | 1.26 |  | 1.25 |  | 1.26 |  | 1.22 |  | 1.25 |  | 0.971 | 0.542 | 0.937 | 1.08 | 0.839 | 1.62 | 5.72 | 1.67 | 0.768 | 1.40 |
| small_containers, read | 83.0 | 82.1 |  | 80.5 |  | 71.2 |  | 71.0 |  | 69.6 |  | 42.3 |  | 41.8 |  | 42.8 |  | 42.3 |  | 42.0 |  | 42.4 | 21.3 | 42.1 | 21.0 | 13.1 | 11.3 | 19.3 | 103 | 59.3 | 91.7 | 84.5 | 170 | 74.5 | 221 |
| small_containers, write | 84.2 | 44.8 |  | 24.1 |  | 24.6 |  | 23.9 |  | 23.6 |  | 23.9 |  | 23.7 |  | 23.8 |  | 23.7 |  | 24.3 |  | 23.4 |  | 24.3 |  | 13.4 | 7.83 | 15.6 | 18.4 | 14.8 | 55.6 | 85.9 | 27.7 | 22.8 | 23.2 |
| array_flat, read | 40.3 | 23.7 |  | 23.1 |  | 21.7 |  | 21.3 |  | 18.9 |  | 11.0 |  | 10.6 |  | 10.8 |  | 10.7 |  | 10.7 |  | 10.8 | 8.63 | 10.6 | 8.69 | 6.54 | 5.08 | 8.93 | 22.5 | 12.0 | 10.1 | 41.1 | 66.9 | 8.01 | 11.3 |
| array_flat, write | 66.9 | 13.3 |  | 9.71 |  | 9.73 |  | 10.1 |  | 9.84 |  | 9.81 |  | 9.71 |  | 10.3 |  | 9.76 |  | 9.90 |  | 9.75 |  | 10.1 |  | 7.58 | 2.72 | 8.39 | 9.32 | 6.02 | 11.7 | 68.6 | 14.7 | 6.69 | 5.16 |
| object_flat, read | 113 | 94.0 |  | 93.0 |  | 93.0 |  | 89.8 |  | 88.4 |  | 84.4 |  | 82.4 |  | 24.3 |  | 24.2 |  | 24.3 |  | 16.0 | 3.11 | 23.9 | 3.16 | 1.40 | 1.87 | 5.86 | 107 | 75.2 | 27.2 | 145 | 44.0 | 29.1 | 180 |
| object_flat, write | 28.4 | 8.62 |  | 5.68 |  | 6.20 |  | 4.20 |  | 4.03 |  | 4.16 |  | 4.04 |  | 4.12 |  | 4.04 |  | 4.20 |  | 4.21 |  | 4.06 |  | 2.02 | 1.00 | 4.47 | 15.0 | 4.44 | 14.1 | 27.1 | 12.6 | 31.1 | 14.7 |
| records, read | 48.3 | 29.3 |  | 29.8 |  | 29.2 |  | 27.1 |  | 24.7 |  | 17.7 |  | 17.2 |  | 17.2 |  | 17.0 |  | 17.0 |  | 16.4 | 5.64 | 16.8 | 5.67 | 2.90 | 3.79 | 8.85 | 48.4 | 23.8 | 29.8 | 50.3 | 61.5 | 12.1 | 55.2 |
| records, read-typed | 57.0 |  | 33.2 |  | 32.0 |  | 29.5 |  | 27.7 |  | 25.3 |  | 21.1 |  | 21.4 |  | 21.2 |  | 12.3 |  | 12.4 |  | 10.3 |  | 12.4 | 6.35 | 7.22 | 13.9 | 55.1 | 12.5 | 53.1 | 59.7 | 66.8 | 14.9 | 72.5 |
| records, write | 35.5 | 17.4 |  | 8.60 |  | 9.08 |  | 8.08 |  | 7.92 |  | 7.71 |  | 7.66 |  | 7.79 |  | 7.60 |  | 7.67 |  | 7.67 |  | 7.74 |  | 4.35 | 3.04 | 9.74 | 12.7 | 5.28 | 26.6 | 36.2 | 34.3 | 5.83 | 20.2 |
| records, write-typed | 71.7 |  | 109 |  | 12.9 |  | 13.0 |  | 11.7 |  | 11.6 |  | 5.39 |  | 5.29 |  | 5.38 |  | 5.30 |  | 5.39 |  | 5.49 |  | 5.52 | 2.27 | 4.75 | 5.80 | 38.3 | 4.58 | 35.3 | 70.3 | 56.1 | 9.01 | 36.5 |
| nested_100, read | 69.4 | 68.6 |  | 67.4 |  | 67.9 |  | 66.3 |  | 61.4 |  | 44.2 |  | 43.7 |  | 44.4 |  | 43.4 |  | 43.9 |  | 43.3 | 15.9 | 42.3 | 16.0 | 5.71 | 4.93 | 21.4 | 86.3 | 88.0 | 126 | 71.9 | 130 | 65.8 | 226 |
| nested_100, write | 63.9 | 34.8 |  | 21.8 |  | 22.2 |  | 22.1 |  | 22.0 |  | 22.0 |  | 22.0 |  | 22.4 |  | 21.8 |  | 22.4 |  | 21.9 |  | 22.1 |  | 4.80 | 3.06 | 14.5 | 13.7 | 19.6 | 75.4 | 67.6 | 30.6 | 28.2 | 141 |
| integers, read | 49.1 | 33.2 |  | 34.4 |  | 32.4 |  | 31.7 |  | 31.4 |  | 27.1 |  | 23.3 |  | 22.6 |  | 22.5 |  | 22.4 |  | 21.9 | 8.79 | 22.2 | 9.05 | 7.33 | 6.06 | 10.5 | 40.1 | 13.2 | 35.1 | 47.3 | 75.1 | 9.06 | 15.1 |
| integers, write | 83.2 | 30.8 |  | 15.1 |  | 15.3 |  | 15.6 |  | 15.4 |  | 13.8 |  | 12.8 |  | 13.1 |  | 13.0 |  | 13.1 |  | 13.2 |  | 13.1 |  | 4.47 | 1.75 | 7.22 | 10.1 | 7.17 | 19.3 | 102 | 21.3 | 7.48 | 10.8 |
| decimals_17, read | 112 | 13.7 |  | 14.9 |  | 13.1 |  | 12.9 |  | 12.3 |  | 10.5 |  | 8.72 |  | 8.65 |  | 9.13 |  | 9.14 |  | 8.63 | 3.52 | 9.16 | 3.52 | 3.00 | 3.36 | 5.22 | 38.1 | 6.54 | 37.6 | 112 | 53.5 | 7.32 | 29.0 |
| decimals_17, write | 65.8 | 43.8 |  | 11.4 |  | 12.3 |  | 13.7 |  | 10.6 |  | 9.06 |  | 8.98 |  | 9.23 |  | 8.73 |  | 8.99 |  | 4.68 |  | 7.61 |  | 4.72 | 4.19 | 13.5 | 12.1 | 3.24 | 56.3 | 66.2 | 142 | 6.11 | 32.1 |
| exponents, read | 127 | 25.6 |  | 25.1 |  | 23.5 |  | 23.8 |  | 23.8 |  | 19.8 |  | 18.2 |  | 18.0 |  | 18.4 |  | 18.2 |  | 18.0 | 7.87 | 18.0 | 8.02 | 7.63 | 7.16 | 7.80 | 76.4 | 10.1 | 86.0 | 127 | 107 | 13.6 | 28.1 |
| exponents, write | 7994 | 64.8 |  | 26.7 |  | 25.2 |  | 26.2 |  | 26.6 |  | 25.0 |  | 25.1 |  | 25.9 |  | 24.1 |  | 26.0 |  | 25.2 |  | 24.6 |  | 8.05 | 9.05 | 24.2 | 22.1 | 8.33 | 136 | 8264 | 286 | 10.7 | 13.9 |
| orders, read | 43.3 | 27.1 |  | 26.8 |  | 27.1 |  | 25.0 |  | 23.1 |  | 19.1 |  | 19.2 |  | 18.0 |  | 17.9 |  | 17.9 |  | 15.6 | 4.47 | 17.9 | 4.59 | 2.57 | 3.59 | 8.04 | 42.8 | 22.9 | 31.8 | 45.0 | 48.2 | 15.5 | 48.7 |
| orders, read-typed | 52.7 |  | 29.9 |  | 28.0 |  | 27.5 |  | 25.2 |  | 23.7 |  | 20.3 |  | 19.8 |  | 20.1 |  | 18.8 |  | 18.9 |  | 17.1 |  | 18.8 | 6.46 | 6.94 |  |  | 11.9 |  | 53.4 | 53.1 |  | 11.8 |
| orders, write | 26.9 | 14.1 |  | 8.12 |  | 8.36 |  | 6.47 |  | 6.45 |  | 6.53 |  | 6.28 |  | 6.32 |  | 6.31 |  | 6.33 |  | 6.33 |  | 6.27 |  | 3.44 | 2.63 | 8.13 | 13.3 | 4.59 | 24.8 | 27.3 | 28.8 | 6.08 | 18.9 |
| orders, write-typed | 52.6 |  | 82.5 |  | 11.0 |  | 10.9 |  | 9.53 |  | 9.47 |  | 4.60 |  | 4.48 |  | 4.56 |  | 4.72 |  | 4.74 |  | 4.71 |  | 4.72 | 1.99 | 4.14 |  |  | 3.79 |  | 52.5 | 42.2 |  | 30.6 |
| products, read | 55.4 | 24.1 |  | 24.7 |  | 24.1 |  | 22.7 |  | 20.8 |  | 16.3 |  | 16.0 |  | 14.4 |  | 14.1 |  | 14.2 |  | 13.3 | 3.69 | 14.2 | 3.62 | 2.42 | 3.26 | 7.39 | 43.6 | 22.9 | 30.1 | 58.7 | 47.2 | 12.4 | 45.9 |
| products, read-typed | 73.1 |  | 37.2 |  | 36.2 |  | 27.8 |  | 22.8 |  | 21.1 |  | 17.6 |  | 17.4 |  | 17.5 |  | 16.5 |  | 16.4 |  | 15.5 |  | 16.6 | 5.32 | 6.16 |  |  | 10.1 |  | 74.1 | 52.6 |  | 127 |
| products, write | 29.0 | 15.7 |  | 8.12 |  | 8.26 |  | 6.35 |  | 6.38 |  | 6.00 |  | 6.07 |  | 6.05 |  | 5.88 |  | 6.11 |  | 5.74 |  | 5.82 |  | 3.14 | 2.52 | 6.25 | 13.1 | 4.26 | 24.8 | 31.9 | 39.9 | 4.54 | 23.9 |
| products, write-typed | 63.9 |  | 131 |  | 18.2 |  | 17.9 |  | 13.8 |  | 13.8 |  | 4.90 |  | 5.11 |  | 5.09 |  | 5.11 |  | 5.04 |  | 4.52 |  | 4.83 | 2.13 | 3.70 |  |  | 3.82 |  | 60.8 | 54.2 |  | 35.0 |
| events, read | 43.8 | 23.5 |  | 23.9 |  | 23.6 |  | 21.3 |  | 19.6 |  | 15.0 |  | 14.7 |  | 14.0 |  | 14.0 |  | 13.8 |  | 11.6 | 3.70 | 13.8 | 3.75 | 2.17 | 2.83 | 6.35 | 39.2 | 18.5 | 29.0 | 49.0 | 42.9 | 13.8 | 38.5 |
| events, read-typed | 54.8 |  | 27.5 |  | 25.8 |  | 29.9 |  | 25.6 |  | 24.0 |  | 15.4 |  | 15.7 |  | 15.6 |  | 14.5 |  | 15.2 |  | 13.0 |  | 14.9 | 5.39 | 6.14 |  |  | 8.99 |  | 55.6 | 46.1 |  | 131 |
| events, write | 21.2 | 12.7 |  | 7.52 |  | 7.93 |  | 5.76 |  | 5.92 |  | 5.32 |  | 5.28 |  | 5.41 |  | 5.26 |  | 5.28 |  | 4.70 |  | 5.03 |  | 2.60 | 1.76 | 7.89 | 10.9 | 4.25 | 21.3 | 21.8 | 22.0 | 5.67 | 14.9 |
| events, write-typed | 37.5 |  | 37.6 |  | 9.78 |  | 9.78 |  | 6.33 |  | 6.18 |  | 3.63 |  | 3.72 |  | 3.65 |  | 3.71 |  | 3.78 |  | 3.07 |  | 3.44 | 1.43 | 3.09 |  |  | 3.35 |  | 37.5 | 32.1 |  | 35.1 |
| documents_100k, read | 52.0 | 44.2 |  | 44.2 |  | 44.3 |  | 41.7 |  | 38.0 |  | 33.1 |  | 32.9 |  | 31.2 |  | 30.4 |  | 30.6 |  | 24.0 | 8.98 | 30.0 | 9.13 | 3.17 | 4.12 | 13.4 | 101 | 17.7 | 63.9 | 53.3 | 41.5 | 20.9 | 72.4 |
| documents_100k, read-typed | 60.8 |  | 38.7 |  | 37.2 |  | 34.6 |  | 32.5 |  | 30.6 |  | 26.7 |  | 27.0 |  | 26.8 |  | 14.9 |  | 15.0 |  | 13.1 |  | 14.9 | 4.45 | 6.72 | 17.3 | 53.4 | 10.3 | 82.1 | 64.2 | 43.0 | 21.9 | 36.3 |
| documents_100k, write | 42.3 | 18.7 |  | 13.0 |  | 10.6 |  | 9.75 |  | 9.61 |  | 9.58 |  | 9.56 |  | 9.55 |  | 9.28 |  | 9.60 |  | 9.58 |  | 9.77 |  | 6.19 | 3.44 | 9.30 | 16.8 | 5.76 | 82.2 | 41.3 | 31.7 | 9.09 | 58.6 |
| documents_100k, write-typed | 75.5 |  | 112 |  | 15.3 |  | 14.9 |  | 14.2 |  | 13.7 |  | 6.90 |  | 7.04 |  | 7.05 |  | 7.04 |  | 7.14 |  | 7.14 |  | 7.22 | 3.10 | 5.83 | 8.00 | 32.4 | 4.70 | 91.6 | 75.4 | 32.2 | 18.2 | 3.83 |
| size_1KB, read | 48.3 | 31.6 |  | 31.4 |  | 30.7 |  | 29.2 |  | 26.7 |  | 19.6 |  | 19.2 |  | 18.8 |  | 18.1 |  | 17.9 |  | 14.5 | 6.30 | 17.8 | 6.21 | 2.18 | 2.07 | 7.04 | 43.3 | 16.9 | 28.2 | 52.5 | 41.0 | 13.1 | 62.5 |
| size_1KB, read-typed | 58.9 |  | 33.6 |  | 32.3 |  | 29.6 |  | 28.4 |  | 25.6 |  | 21.7 |  | 21.8 |  | 21.5 |  | 11.3 |  | 11.3 |  | 8.79 |  | 11.5 | 3.68 | 5.00 | 11.2 | 49.7 | 9.16 | 46.3 | 61.4 | 43.1 | 14.0 | 110 |
| size_1KB, write | 37.0 | 17.1 |  | 7.67 |  | 8.02 |  | 6.85 |  | 6.70 |  | 6.54 |  | 6.61 |  | 6.55 |  | 6.53 |  | 6.57 |  | 6.87 |  | 6.53 |  | 3.31 | 1.85 | 7.83 | 12.0 | 4.57 | 35.4 | 36.7 | 30.9 | 5.36 | 27.2 |
| size_1KB, write-typed | 71.8 |  | 112 |  | 11.4 |  | 11.7 |  | 10.8 |  | 9.00 |  | 4.37 |  | 4.21 |  | 4.16 |  | 4.19 |  | 4.11 |  | 4.12 |  | 4.16 | 1.50 | 3.42 | 8.88 | 30.9 | 3.90 | 40.6 | 71.7 | 31.9 | 9.84 | 31.8 |
| size_100KB, read | 47.5 | 28.9 |  | 28.7 |  | 28.8 |  | 27.0 |  | 24.1 |  | 16.8 |  | 16.4 |  | 16.3 |  | 16.6 |  | 16.3 |  | 13.6 | 5.89 | 16.1 | 5.83 | 2.47 | 2.34 | 8.33 | 46.6 | 24.2 | 25.5 | 49.8 | 48.9 | 13.0 | 47.9 |
| size_100KB, read-typed | 56.0 |  | 33.2 |  | 32.1 |  | 29.1 |  | 27.6 |  | 25.1 |  | 20.9 |  | 21.1 |  | 20.9 |  | 11.8 |  | 12.1 |  | 9.94 |  | 12.0 | 5.19 | 6.04 | 13.3 | 55.0 | 12.4 | 42.8 | 58.8 | 55.4 | 14.9 | 223 |
| size_100KB, write | 35.3 | 17.1 |  | 8.50 |  | 8.50 |  | 7.44 |  | 7.56 |  | 7.45 |  | 7.05 |  | 7.26 |  | 6.96 |  | 7.20 |  | 7.12 |  | 7.38 |  | 3.78 | 2.31 | 8.21 | 12.6 | 5.00 | 26.6 | 35.7 | 33.7 | 6.13 | 25.8 |
| size_100KB, write-typed | 68.1 |  | 111 |  | 12.6 |  | 15.2 |  | 11.5 |  | 11.3 |  | 4.77 |  | 4.74 |  | 4.82 |  | 4.82 |  | 4.85 |  | 4.73 |  | 4.94 | 1.55 | 4.06 | 8.12 | 36.2 | 4.27 | 32.6 | 69.3 | 36.4 | 9.14 | 27.1 |
| size_10MB, read | 49.8 | 29.7 |  | 30.4 |  | 29.8 |  | 27.9 |  | 25.6 |  | 18.0 |  | 17.3 |  | 17.7 |  | 17.8 |  | 17.5 |  | 14.6 | 5.71 | 16.8 | 5.75 | 2.91 | 3.65 | 8.81 | 52.9 | 25.0 | 31.8 | 53.0 | 63.4 | 16.8 | 70.2 |
| size_10MB, read-typed | 55.6 |  | 33.8 |  | 32.5 |  | 29.7 |  | 28.1 |  | 25.8 |  | 21.7 |  | 21.8 |  | 21.7 |  | 12.6 |  | 12.8 |  | 10.5 |  | 12.6 | 6.21 | 7.21 | 13.9 | 58.6 | 12.5 | 64.4 | 61.0 | 71.2 | 15.2 | 29.9 |
| size_10MB, write | 36.2 | 17.4 |  | 8.85 |  | 9.14 |  | 7.94 |  | 7.83 |  | 7.94 |  | 7.76 |  | 7.84 |  | 7.71 |  | 7.84 |  | 7.93 |  | 7.68 |  | 4.70 | 3.01 | 9.18 | 12.6 | 5.57 | 27.0 | 36.0 | 36.8 | 6.36 | 18.2 |
| size_10MB, write-typed | 69.8 |  | 117 |  | 13.0 |  | 13.2 |  | 12.0 |  | 11.8 |  | 5.47 |  | 5.46 |  | 5.37 |  | 5.59 |  | 5.51 |  | 5.64 |  | 5.62 | 2.63 | 4.79 | 7.63 | 40.7 | 4.59 | 38.4 | 69.9 | 55.8 | 9.49 | 14.1 |
| twitter, read | 29.0 | 17.3 |  | 16.8 |  | 15.8 |  | 14.6 |  | 13.1 |  | 9.20 |  | 9.13 |  | 8.11 |  | 7.95 |  | 7.99 |  | 7.02 | 2.64 | 7.88 | 2.62 | 0.899 | 1.28 | 5.34 | 25.0 | 14.2 | 19.1 | 30.7 | 23.0 | 6.38 | 27.1 |
| twitter, write | 10.4 | 6.46 |  | 4.83 |  | 5.14 |  | 2.77 |  | 3.03 |  | 2.78 |  | 2.74 |  | 2.76 |  | 2.73 |  | 2.82 |  | 2.71 |  | 2.77 |  | 1.01 | 0.621 | 3.89 | 6.62 | 2.33 | 9.27 | 10.5 | 7.98 | 2.69 | 10.6 |
| citm_catalog, read | 18.9 | 8.87 |  | 8.46 |  | 7.78 |  | 7.65 |  | 6.58 |  | 4.39 |  | 4.13 |  | 4.28 |  | 3.94 |  | 4.06 |  | 3.98 | 1.99 | 4.02 | 1.99 | 0.872 | 1.25 | 2.16 | 17.3 | 6.72 | 14.7 | 17.4 | 27.5 | 5.72 | 16.1 |
| citm_catalog, write | 8.31 | 4.11 |  | 2.16 |  | 2.32 |  | 1.94 |  | 1.92 |  | 1.79 |  | 1.79 |  | 1.79 |  | 1.78 |  | 1.76 |  | 1.60 |  | 1.66 |  | 0.723 | 0.380 | 1.82 | 2.64 | 1.03 | 5.84 | 7.63 | 3.87 | 2.38 | 4.39 |
| canada, read | 100 | 15.9 |  | 17.3 |  | 16.1 |  | 16.1 |  | 14.5 |  | 11.8 |  | 10.3 |  | 10.4 |  | 10.6 |  | 10.7 |  | 10.0 | 3.24 | 10.6 | 3.25 | 3.02 | 3.25 | 4.57 | 44.7 | 10.1 | 39.4 | 109 | 60.8 | 11.3 | 92.6 |
| canada, read-typed | 312 |  | 78.9 |  | 74.8 |  | 74.6 |  | 17.5 |  | 15.8 |  | 13.9 |  | 14.1 |  | 13.9 |  | 10.5 |  | 10.8 |  | 10.6 |  | 10.7 | 3.25 | 3.45 | 4.68 | 46.4 | 4.71 |  | 312 | 66.1 |  | 27.6 |
| canada, write | 62.4 | 40.4 |  | 10.8 |  | 12.0 |  | 10.9 |  | 11.0 |  | 8.60 |  | 8.36 |  | 8.37 |  | 8.78 |  | 8.44 |  | 4.83 |  | 7.44 |  | 4.08 | 3.60 | 11.2 | 11.2 | 4.32 | 59.5 | 61.7 | 132 | 9.41 | 18.5 |
| canada, write-typed | 113 |  | 672 |  | 54.1 |  | 54.7 |  | 36.2 |  | 38.5 |  | 9.37 |  | 9.72 |  | 9.55 |  | 9.92 |  | 9.63 |  | 6.06 |  | 8.50 | 3.66 | 4.35 | 10.4 | 17.8 | 3.35 |  | 112 | 144 |  | 42.7 |
| twitterescaped, read | 41.1 | 23.8 |  | 23.6 |  | 19.7 |  | 20.1 |  | 18.9 |  | 15.3 |  | 15.1 |  | 14.4 |  | 14.3 |  | 14.4 |  | 13.8 | 4.31 | 14.7 | 4.51 | 1.37 | 1.81 | 7.10 | 27.9 | 16.0 | 13.4 | 43.4 | 29.3 | 8.27 | 29.7 |
| twitterescaped, write | 11.8 | 7.21 |  | 5.44 |  | 5.53 |  | 3.13 |  | 3.17 |  | 3.16 |  | 3.05 |  | 3.14 |  | 3.09 |  | 3.12 |  | 3.07 |  | 3.10 |  | 1.10 | 0.912 | 4.61 | 7.13 | 2.35 | 10.9 | 11.7 | 9.06 | 3.07 | 9.52 |
| gsoc-2018, read | 19.2 | 12.1 |  | 12.4 |  | 12.2 |  | 9.06 |  | 8.32 |  | 8.01 |  | 7.86 |  | 7.48 |  | 7.43 |  | 7.53 |  | 5.15 | 0.976 | 5.70 | 0.974 | 0.746 | 1.57 | 1.89 | 18.5 | 4.11 | 6.40 | 21.3 | 14.3 | 4.41 | 7.17 |
| gsoc-2018, write | 13.6 | 8.11 |  | 7.82 |  | 7.99 |  | 3.39 |  | 3.43 |  | 3.42 |  | 3.42 |  | 3.45 |  | 3.44 |  | 3.44 |  | 3.41 |  | 3.44 |  | 0.834 | 0.986 | 1.46 | 12.2 | 1.63 | 12.2 | 13.7 | 11.0 | 4.41 | -10.6 |
| poet, read | 17.8 | 13.7 |  | 13.8 |  | 13.0 |  | 12.0 |  | 11.6 |  | 9.54 |  | 9.34 |  | 5.48 |  | 5.56 |  | 5.59 |  | 4.62 | 2.77 | 5.46 | 2.77 | 0.947 | 1.09 | 1.62 | 16.9 | 6.63 | 9.01 | 18.2 | 15.7 | 4.99 | 14.3 |
| poet, write | 7.49 | 6.26 |  | 5.62 |  | 5.67 |  | 1.24 |  | 1.23 |  | 1.22 |  | 1.21 |  | 1.20 |  | 1.20 |  | 1.28 |  | 1.21 |  | 1.20 |  | 0.938 | 0.375 | 1.80 | 5.47 | 1.67 | 6.42 | 7.11 | 6.44 | 2.16 | 11.7 |
| lottie, read | 71.5 | 42.9 |  | 40.6 |  | 39.9 |  | 39.0 |  | 35.6 |  | 25.4 |  | 25.5 |  | 25.2 |  | 24.4 |  | 24.6 |  | 22.9 | 9.27 | 24.3 | 9.39 | 4.56 | 3.81 | 10.7 | 67.7 | 36.5 | 44.6 | 75.6 | 95.1 | 20.1 | 55.5 |
| lottie, write | 66.4 | 32.9 |  | 11.6 |  | 11.8 |  | 11.3 |  | 10.9 |  | 10.2 |  | 10.0 |  | 10.4 |  | 10.1 |  | 10.5 |  | 10.2 |  | 10.1 |  | 5.55 | 3.71 | 13.2 | 13.9 | 7.42 | 51.0 | 66.8 | 66.2 | 9.80 | 27.1 |
| github_events, read | 24.9 | 16.3 |  | 16.1 |  | 15.4 |  | 12.4 |  | 10.8 |  | 9.16 |  | 9.26 |  | 8.23 |  | 8.09 |  | 8.22 |  | 6.00 | 2.06 | 8.10 | 2.05 | 0.778 | 1.20 | 3.36 | 25.3 | 11.5 | 11.0 | 25.9 | 18.8 | 4.34 | 17.8 |
| github_events, write | 10.1 | 6.73 |  | 5.50 |  | 5.64 |  | 2.61 |  | 2.65 |  | 2.59 |  | 2.63 |  | 2.66 |  | 2.62 |  | 2.50 |  | 2.58 |  | 2.66 |  | 0.915 | 0.548 | 3.77 | 6.97 | 2.14 | 10.1 | 10.5 | 7.11 | 1.54 | 7.64 |
