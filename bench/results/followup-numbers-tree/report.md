# Benchmark results: followup-numbers-tree (final run)

Started 2026-12-30T16:40:00+01:00, finished 2026-12-30T17:05:30+01:00. Suite at commit `11465433b80afb5e`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-numbers-tree --points integers decimals_17 exponents canada citm_catalog records small_containers strings_plain twitter --tasks read read-use write write-indented --libraries ours:bounded-copy-tree ours:fast-opt-in-tree ours:number-scan-tree ours:scalar-runs-tree ours:bounded-copy-lean-tree ours:fast-opt-in-lean-tree ours:number-scan-lean-tree ours:scalar-runs-lean-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 157 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 144 texts equal; 72 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 72 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 288 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 288.
* Processes measured: 1440; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2083 to 2100 MHz, median 2100. Temperature: 25 to 30 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:bounded-copy-tree | leanprover/lean4:v4.37.0 | `c2723741b5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:bounded-copy-lean-tree | leanprover/lean4:v4.37.0 | `c2723741b5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fast-opt-in-tree | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fast-opt-in-lean-tree | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-lean-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-lean-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 6351 | 1464 | 6193 | 1461 | 6150 | 1464 | 6162 | 1463 |
| small_containers | 48.5 | 49.3 | 48.7 | 49.3 | 50.4 | 49.8 | 49.7 | 49.0 |
| records | 155 | 125 | 155 | 124 | 158 | 127 | 158 | 126 |
| integers | 93.5 | 92.3 | 93.2 | 92.7 | 107 | 106 | 107 | 107 |
| decimals_17 | 224 | 231 | 225 | 233 | 250 | 252 | 252 | 251 |
| exponents | 113 | 112 | 113 | 112 | 120 | 119 | 121 | 119 |
| twitter | 412 | 272 | 414 | 273 | 416 | 269 | 412 | 269 |
| citm_catalog | 552 | 514 | 554 | 514 | 612 | 529 | 615 | 528 |
| canada | 193 | 194 | 193 | 198 | 217 | 216 | 218 | 218 |

| `read` | bounded-copy-lean-tree : bounded-copy-tree | fast-opt-in-tree : bounded-copy-tree | fast-opt-in-lean-tree : bounded-copy-tree | number-scan-tree : bounded-copy-tree | number-scan-lean-tree : bounded-copy-tree | scalar-runs-tree : bounded-copy-tree | scalar-runs-lean-tree : bounded-copy-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.230 | 0.975 | 0.230 | 0.968 | 0.230 | 0.970 | 0.230 |  |  |  |  |
| small_containers | 1.02 | 1.00 | 1.02 | 1.04 | 1.03 | 1.02 | 1.01 |  |  |  |  |
| records | 0.805 | 1.000 | 0.801 | 1.02 | 0.819 | 1.02 | 0.817 |  |  |  |  |
| integers | 0.987 | 0.997 | 0.991 | 1.14 | 1.14 | 1.14 | 1.14 |  |  |  |  |
| decimals_17 | 1.03 | 1.00 | 1.04 | 1.11 | 1.12 | 1.12 | 1.12 |  |  |  |  |
| exponents | 0.991 | 1.00 | 0.988 | 1.06 | 1.06 | 1.07 | 1.06 |  |  |  |  |
| twitter | 0.661 | 1.00 | 0.662 | 1.01 | 0.653 | 1.000 | 0.653 |  |  |  |  |
| citm_catalog | 0.930 | 1.00 | 0.931 | 1.11 | 0.957 | 1.11 | 0.955 |  |  |  |  |
| canada | 1.01 | 0.999 | 1.02 | 1.13 | 1.12 | 1.13 | 1.13 |  |  |  |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 6140 | 1450 | 5971 | 1450 | 5912 | 1452 | 5972 | 1452 |
| small_containers | 38.7 | 39.2 | 38.9 | 39.2 | 39.7 | 39.6 | 39.3 | 39.2 |
| records | 138 | 113 | 137 | 112 | 139 | 115 | 138 | 114 |
| integers | 85.9 | 85.2 | 86.0 | 85.3 | 97.4 | 97.0 | 97.1 | 97.0 |
| decimals_17 | 212 | 217 | 212 | 220 | 233 | 236 | 235 | 235 |
| exponents | 97.2 | 96.3 | 97.6 | 96.3 | 103 | 102 | 103 | 102 |
| twitter | 381 | 257 | 381 | 258 | 381 | 255 | 378 | 255 |
| citm_catalog | 504 | 472 | 503 | 469 | 546 | 482 | 549 | 479 |
| canada | 175 | 177 | 178 | 182 | 197 | 197 | 197 | 199 |

| `read-use` | bounded-copy-lean-tree : bounded-copy-tree | fast-opt-in-tree : bounded-copy-tree | fast-opt-in-lean-tree : bounded-copy-tree | number-scan-tree : bounded-copy-tree | number-scan-lean-tree : bounded-copy-tree | scalar-runs-tree : bounded-copy-tree | scalar-runs-lean-tree : bounded-copy-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.236 | 0.972 | 0.236 | 0.963 | 0.236 | 0.973 | 0.236 |  |  |  |  |
| small_containers | 1.01 | 1.00 | 1.01 | 1.02 | 1.02 | 1.01 | 1.01 |  |  |  |  |
| records | 0.823 | 0.995 | 0.816 | 1.01 | 0.832 | 1.00 | 0.829 |  |  |  |  |
| integers | 0.992 | 1.00 | 0.992 | 1.13 | 1.13 | 1.13 | 1.13 |  |  |  |  |
| decimals_17 | 1.03 | 1.00 | 1.04 | 1.10 | 1.11 | 1.11 | 1.11 |  |  |  |  |
| exponents | 0.991 | 1.00 | 0.991 | 1.06 | 1.05 | 1.06 | 1.05 |  |  |  |  |
| twitter | 0.676 | 1.00 | 0.678 | 1.00 | 0.669 | 0.993 | 0.671 |  |  |  |  |
| citm_catalog | 0.935 | 0.998 | 0.931 | 1.08 | 0.956 | 1.09 | 0.950 |  |  |  |  |
| canada | 1.01 | 1.01 | 1.04 | 1.13 | 1.13 | 1.12 | 1.14 |  |  |  |  |

### `write`: write a tree compactly

| MB/s | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 5065 | 4742 | 5035 | 4762 | 5029 | 4694 | 4888 | 4700 |
| small_containers | 87.7 | 87.6 | 92.2 | 92.6 | 92.4 | 91.9 | 97.7 | 91.5 |
| records | 275 | 268 | 274 | 274 | 275 | 272 | 395 | 272 |
| integers | 161 | 160 | 191 | 189 | 191 | 191 | 223 | 191 |
| decimals_17 | 458 | 275 | 445 | 275 | 448 | 278 | 531 | 278 |
| exponents | 84.7 | 82.9 | 83.1 | 82.3 | 83.4 | 83.5 | 289 | 82.3 |
| twitter | 1009 | 765 | 1011 | 768 | 1006 | 766 | 1256 | 761 |
| citm_catalog | 1313 | 1244 | 1366 | 1293 | 1350 | 1293 | 1466 | 1285 |
| canada | 432 | 282 | 421 | 284 | 423 | 283 | 460 | 283 |

| `write` | bounded-copy-lean-tree : bounded-copy-tree | fast-opt-in-tree : bounded-copy-tree | fast-opt-in-lean-tree : bounded-copy-tree | number-scan-tree : bounded-copy-tree | number-scan-lean-tree : bounded-copy-tree | scalar-runs-tree : bounded-copy-tree | scalar-runs-lean-tree : bounded-copy-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.936 | 0.994 | 0.940 | 0.993 | 0.927 | 0.965 | 0.928 |  |  |  |  |
| small_containers | 0.999 | 1.05 | 1.06 | 1.05 | 1.05 | 1.11 | 1.04 |  |  |  |  |
| records | 0.975 | 0.994 | 0.995 | 0.999 | 0.988 | 1.44 | 0.990 |  |  |  |  |
| integers | 0.993 | 1.19 | 1.18 | 1.19 | 1.19 | 1.38 | 1.18 |  |  |  |  |
| decimals_17 | 0.601 | 0.973 | 0.600 | 0.978 | 0.606 | 1.16 | 0.606 |  |  |  |  |
| exponents | 0.979 | 0.982 | 0.971 | 0.984 | 0.985 | 3.41 | 0.971 |  |  |  |  |
| twitter | 0.758 | 1.00 | 0.762 | 0.997 | 0.759 | 1.25 | 0.754 |  |  |  |  |
| citm_catalog | 0.947 | 1.04 | 0.985 | 1.03 | 0.985 | 1.12 | 0.979 |  |  |  |  |
| canada | 0.653 | 0.976 | 0.657 | 0.980 | 0.656 | 1.07 | 0.656 |  |  |  |  |

### `write-indented`: write a tree with indentation

| MB/s | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4890 | 4642 | 4855 | 4621 | 4855 | 4569 | 4861 | 4581 |
| small_containers | 49.4 | 50.0 | 51.3 | 50.3 | 51.4 | 51.4 | 50.1 | 49.7 |
| records | 170 | 170 | 172 | 170 | 170 | 170 | 172 | 166 |
| integers | 112 | 112 | 127 | 126 | 127 | 127 | 124 | 126 |
| decimals_17 | 340 | 233 | 327 | 231 | 329 | 233 | 322 | 232 |
| exponents | 73.4 | 72.9 | 72.4 | 68.9 | 72.6 | 70.8 | 69.7 | 69.2 |
| twitter | 597 | 483 | 591 | 493 | 587 | 488 | 595 | 479 |
| citm_catalog | 665 | 668 | 680 | 679 | 677 | 674 | 691 | 652 |
| canada | 236 | 192 | 237 | 185 | 236 | 193 | 224 | 190 |

| `write-indented` | bounded-copy-lean-tree : bounded-copy-tree | fast-opt-in-tree : bounded-copy-tree | fast-opt-in-lean-tree : bounded-copy-tree | number-scan-tree : bounded-copy-tree | number-scan-lean-tree : bounded-copy-tree | scalar-runs-tree : bounded-copy-tree | scalar-runs-lean-tree : bounded-copy-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.949 | 0.993 | 0.945 | 0.993 | 0.934 | 0.994 | 0.937 |  |  |  |  |
| small_containers | 1.01 | 1.04 | 1.02 | 1.04 | 1.04 | 1.01 | 1.00 |  |  |  |  |
| records | 0.997 | 1.01 | 0.997 | 0.998 | 0.995 | 1.01 | 0.975 |  |  |  |  |
| integers | 0.998 | 1.13 | 1.12 | 1.13 | 1.13 | 1.11 | 1.12 |  |  |  |  |
| decimals_17 | 0.686 | 0.961 | 0.678 | 0.968 | 0.686 | 0.947 | 0.684 |  |  |  |  |
| exponents | 0.993 | 0.986 | 0.937 | 0.989 | 0.964 | 0.949 | 0.942 |  |  |  |  |
| twitter | 0.809 | 0.990 | 0.825 | 0.982 | 0.817 | 0.997 | 0.803 |  |  |  |  |
| citm_catalog | 1.00 | 1.02 | 1.02 | 1.02 | 1.01 | 1.04 | 0.980 |  |  |  |  |
| canada | 0.812 | 1.00 | 0.784 | 0.997 | 0.817 | 0.948 | 0.803 |  |  |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| small_containers | 279,307 | 0 | 0 |
| records | 20,230 | 0 | 18,680 |
| integers | 371,112 | 0 | 0 |
| decimals_17 | 0 | 0 | 103,134 |
| exponents | 6,249 | 0 | 191,121 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| small_containers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| exponents | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |

### Length of the output of `write-indented`, for each byte of input

|  | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| small_containers | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 |
| records | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 |
| integers | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 |
| decimals_17 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 |
| exponents | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 |
| twitter | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| citm_catalog | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 |
| canada | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 |
| small_containers | 8.42 | 8.42 | 8.42 | 8.42 | 8.43 | 8.42 | 8.42 | 8.42 |
| records | 6.32 | 6.32 | 6.33 | 6.32 | 6.33 | 6.32 | 6.32 | 6.33 |
| integers | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 |
| decimals_17 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 |
| exponents | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 |
| twitter | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 |
| citm_catalog | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0451 | 0.0379 | 0.0379 | 0.0379 |
| canada | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 |

### The first call of `read` in a process, in times of a later one

|  | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.04 | 1.23 | 2.00 | 1.23 | 1.98 | 1.24 | 2.00 | 1.23 |
| small_containers | 1.06 | 1.06 | 1.06 | 1.06 | 1.07 | 1.06 | 1.06 | 1.06 |
| records | 1.15 | 1.13 | 1.15 | 1.13 | 1.16 | 1.13 | 1.16 | 1.13 |
| integers | 1.10 | 1.09 | 1.10 | 1.09 | 1.11 | 1.11 | 1.11 | 1.11 |
| decimals_17 | 1.10 | 1.11 | 1.11 | 1.11 | 1.12 | 1.12 | 1.12 | 1.12 |
| exponents | 1.07 | 1.07 | 1.07 | 1.06 | 1.08 | 1.08 | 1.08 | 1.07 |
| twitter | 1.34 | 1.23 | 1.34 | 1.24 | 1.36 | 1.24 | 1.35 | 1.24 |
| citm_catalog | 1.05 | 1.04 | 1.04 | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 |
| canada | 1.14 | 1.13 | 1.13 | 1.14 | 1.15 | 1.15 | 1.16 | 1.15 |

### Instructions for each byte of text

|  | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 |
| strings_plain, read-use | 1.56 | 9.99 | 1.56 | 9.99 | 1.56 | 9.99 | 1.56 | 9.99 |
| strings_plain, write | 1.27 | 1.27 | 1.27 | 1.27 | 1.27 | 1.27 | 1.28 | 1.27 |
| strings_plain, write-indented | 1.35 | 1.36 | 1.35 | 1.36 | 1.35 | 1.36 | 1.35 | 1.36 |
| small_containers, read | 135 | 135 | 135 | 135 | 136 | 137 | 136 | 137 |
| small_containers, read-use | 155 | 155 | 155 | 155 | 156 | 156 | 156 | 156 |
| small_containers, write | 76.4 | 76.9 | 67.9 | 68.4 | 67.9 | 68.4 | 72.0 | 68.4 |
| small_containers, write-indented | 157 | 157 | 148 | 149 | 148 | 149 | 148 | 149 |
| records, read | 54.3 | 65.4 | 54.3 | 65.4 | 53.9 | 65.3 | 53.9 | 65.3 |
| records, read-use | 60.6 | 71.7 | 60.6 | 71.7 | 60.2 | 71.6 | 60.2 | 71.6 |
| records, write | 29.4 | 30.0 | 28.8 | 29.4 | 28.8 | 29.4 | 23.3 | 29.4 |
| records, write-indented | 49.8 | 50.4 | 49.3 | 49.9 | 49.3 | 49.9 | 49.3 | 49.9 |
| integers, read | 87.3 | 87.5 | 87.3 | 87.5 | 76.1 | 76.1 | 76.1 | 76.1 |
| integers, read-use | 99.1 | 99.4 | 99.1 | 99.4 | 88.0 | 88.0 | 88.0 | 88.0 |
| integers, write | 48.5 | 48.5 | 38.4 | 38.4 | 38.4 | 38.4 | 21.3 | 38.4 |
| integers, write-indented | 80.4 | 80.4 | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 |
| decimals_17, read | 39.9 | 40.1 | 39.9 | 40.1 | 38.4 | 38.4 | 38.4 | 38.4 |
| decimals_17, read-use | 43.7 | 43.9 | 43.7 | 43.9 | 42.2 | 42.2 | 42.2 | 42.2 |
| decimals_17, write | 19.9 | 35.7 | 20.0 | 35.8 | 20.0 | 35.8 | 12.5 | 35.8 |
| decimals_17, write-indented | 28.8 | 44.6 | 28.8 | 44.7 | 28.8 | 44.7 | 28.8 | 44.7 |
| exponents, read | 64.2 | 64.8 | 64.2 | 64.8 | 66.2 | 66.2 | 66.2 | 66.2 |
| exponents, read-use | 71.0 | 71.6 | 71.0 | 71.6 | 72.9 | 72.9 | 72.9 | 72.9 |
| exponents, write | 95.0 | 95.0 | 95.3 | 95.3 | 95.3 | 95.3 | 18.1 | 95.3 |
| exponents, write-indented | 112 | 112 | 112 | 112 | 112 | 112 | 112 | 112 |
| twitter, read | 21.2 | 32.7 | 21.2 | 32.7 | 21.7 | 33.0 | 21.7 | 33.0 |
| twitter, read-use | 23.0 | 34.5 | 23.0 | 34.5 | 23.4 | 34.8 | 23.4 | 34.8 |
| twitter, write | 9.78 | 12.7 | 9.62 | 12.5 | 9.62 | 12.5 | 8.04 | 12.5 |
| twitter, write-indented | 15.2 | 18.1 | 15.0 | 17.9 | 15.0 | 17.9 | 15.0 | 17.9 |
| citm_catalog, read | 17.9 | 20.4 | 17.9 | 20.4 | 17.7 | 20.1 | 17.7 | 20.1 |
| citm_catalog, read-use | 19.5 | 22.0 | 19.5 | 22.0 | 19.3 | 21.7 | 19.3 | 21.7 |
| citm_catalog, write | 8.14 | 8.94 | 7.73 | 8.54 | 7.73 | 8.54 | 7.45 | 8.54 |
| citm_catalog, write-indented | 14.0 | 14.8 | 13.6 | 14.4 | 13.6 | 14.4 | 13.6 | 14.4 |
| canada, read | 50.5 | 50.8 | 50.5 | 50.8 | 49.3 | 49.3 | 49.3 | 49.3 |
| canada, read-use | 55.3 | 55.5 | 55.3 | 55.5 | 54.1 | 54.1 | 54.1 | 54.1 |
| canada, write | 25.2 | 40.6 | 25.3 | 40.6 | 25.3 | 40.6 | 22.0 | 40.6 |
| canada, write-indented | 42.0 | 57.3 | 42.0 | 57.4 | 42.0 | 57.4 | 42.0 | 57.4 |

### Cycles for each byte of text

|  | ours:bounded-copy-tree | ours:bounded-copy-lean-tree | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 0.327 | 1.44 | 0.339 | 1.42 | 0.345 | 1.43 | 0.346 | 1.43 |
| strings_plain, read-use | 0.339 | 1.44 | 0.350 | 1.44 | 0.354 | 1.43 | 0.350 | 1.43 |
| strings_plain, write | 0.413 | 0.438 | 0.416 | 0.441 | 0.414 | 0.443 | 0.425 | 0.445 |
| strings_plain, write-indented | 0.427 | 0.448 | 0.430 | 0.455 | 0.429 | 0.452 | 0.431 | 0.459 |
| small_containers, read | 43.0 | 42.6 | 46.6 | 42.3 | 41.3 | 42.0 | 42.1 | 42.5 |
| small_containers, read-use | 53.9 | 54.1 | 54.1 | 53.4 | 52.4 | 52.5 | 53.9 | 53.5 |
| small_containers, write | 24.0 | 23.8 | 22.6 | 22.7 | 23.0 | 22.7 | 21.5 | 22.9 |
| small_containers, write-indented | 42.6 | 41.8 | 40.6 | 41.7 | 40.8 | 40.9 | 41.6 | 42.7 |
| records, read | 13.7 | 16.9 | 13.7 | 17.5 | 13.4 | 16.7 | 13.4 | 16.5 |
| records, read-use | 15.2 | 18.7 | 15.5 | 18.7 | 15.2 | 18.2 | 15.1 | 18.3 |
| records, write | 7.58 | 7.77 | 7.60 | 7.47 | 7.73 | 7.73 | 5.20 | 7.70 |
| records, write-indented | 12.3 | 12.5 | 12.4 | 12.4 | 12.5 | 12.5 | 12.1 | 12.6 |
| integers, read | 22.3 | 22.8 | 23.6 | 22.6 | 19.7 | 19.6 | 20.1 | 19.6 |
| integers, read-use | 24.1 | 24.6 | 24.3 | 23.2 | 21.6 | 21.6 | 21.6 | 21.5 |
| integers, write | 12.8 | 13.0 | 10.8 | 11.0 | 11.0 | 11.2 | 9.35 | 10.9 |
| integers, write-indented | 18.4 | 18.4 | 16.4 | 16.5 | 16.5 | 16.3 | 16.8 | 16.7 |
| decimals_17, read | 9.37 | 9.11 | 9.27 | 8.97 | 8.47 | 8.29 | 8.28 | 8.32 |
| decimals_17, read-use | 9.86 | 9.53 | 9.85 | 9.54 | 9.00 | 8.90 | 8.91 | 8.92 |
| decimals_17, write | 4.60 | 7.55 | 4.67 | 7.60 | 4.66 | 7.47 | 3.92 | 7.47 |
| decimals_17, write-indented | 6.13 | 9.04 | 6.60 | 9.02 | 6.34 | 8.92 | 6.49 | 10.7 |
| exponents, read | 18.5 | 18.9 | 18.6 | 19.2 | 16.5 | 17.8 | 17.4 | 17.5 |
| exponents, read-use | 21.4 | 21.8 | 21.3 | 21.5 | 20.4 | 20.3 | 20.2 | 20.5 |
| exponents, write | 24.8 | 25.0 | 24.7 | 25.2 | 25.0 | 28.6 | 7.24 | 25.2 |
| exponents, write-indented | 28.2 | 28.8 | 28.7 | 30.0 | 28.7 | 30.0 | 29.7 | 30.3 |
| twitter, read | 5.06 | 7.57 | 5.16 | 7.74 | 5.03 | 7.76 | 5.08 | 7.82 |
| twitter, read-use | 5.60 | 8.17 | 5.56 | 8.14 | 5.52 | 8.25 | 5.52 | 8.28 |
| twitter, write | 2.06 | 2.71 | 2.08 | 2.71 | 2.09 | 2.76 | 1.66 | 2.74 |
| twitter, write-indented | 3.57 | 4.32 | 3.57 | 4.28 | 3.62 | 4.29 | 3.50 | 4.41 |
| citm_catalog, read | 3.82 | 4.09 | 3.80 | 4.08 | 3.44 | 3.95 | 3.42 | 3.95 |
| citm_catalog, read-use | 4.15 | 4.45 | 4.21 | 4.49 | 3.84 | 4.33 | 3.80 | 4.33 |
| citm_catalog, write | 1.57 | 1.70 | 1.53 | 1.64 | 1.54 | 1.63 | 1.43 | 1.66 |
| citm_catalog, write-indented | 3.16 | 3.11 | 3.09 | 3.08 | 3.09 | 3.10 | 3.06 | 3.19 |
| canada, read | 10.8 | 10.8 | 10.8 | 10.6 | 9.60 | 9.74 | 9.62 | 9.55 |
| canada, read-use | 11.9 | 12.0 | 11.5 | 11.7 | 10.5 | 10.7 | 10.6 | 10.6 |
| canada, write | 4.87 | 7.43 | 4.96 | 7.36 | 5.04 | 7.38 | 4.51 | 7.35 |
| canada, write-indented | 8.79 | 10.9 | 8.83 | 11.2 | 8.86 | 10.8 | 9.43 | 11.0 |
