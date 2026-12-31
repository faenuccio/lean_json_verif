# Benchmark results: followup-room-tree (final run)

Started 2026-12-30T19:45:15+01:00, finished 2026-12-30T20:06:46+01:00. Suite at commit `9d9317aeb40e28a9`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-room-tree --points integers decimals_17 exponents canada citm_catalog records small_containers strings_plain twitter prices --tasks read write write-indented --libraries ours:number-scan-tree ours:scalar-runs-tree ours:zero-tail-tree ours:room-jump-tree ours:number-scan-lean-tree ours:scalar-runs-lean-tree ours:zero-tail-lean-tree ours:room-jump-lean-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 156 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 160 texts equal; 80 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 240 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 240.
* Processes measured: 1200; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2079 to 2100 MHz, median 2100. Temperature: 25 to 29 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:number-scan-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-lean-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-lean-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zero-tail-tree | leanprover/lean4:v4.37.0 | `4431b45451` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zero-tail-lean-tree | leanprover/lean4:v4.37.0 | `4431b45451` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:room-jump-tree | leanprover/lean4:v4.37.0 | `f924e34cb0` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:room-jump-lean-tree | leanprover/lean4:v4.37.0 | `f924e34cb0` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 6148 | 1464 | 6164 | 1463 | 6383 | 1460 | 6445 | 1460 |
| small_containers | 50.4 | 49.9 | 49.7 | 49.1 | 49.8 | 50.2 | 50.1 | 50.3 |
| records | 158 | 127 | 158 | 127 | 161 | 130 | 161 | 130 |
| integers | 107 | 106 | 107 | 107 | 107 | 106 | 107 | 106 |
| decimals_17 | 250 | 251 | 251 | 251 | 255 | 255 | 254 | 255 |
| exponents | 120 | 119 | 121 | 120 | 122 | 122 | 122 | 122 |
| prices | 104 | 107 | 105 | 107 | 121 | 120 | 120 | 120 |
| twitter | 417 | 269 | 413 | 269 | 415 | 275 | 417 | 275 |
| citm_catalog | 613 | 528 | 615 | 528 | 614 | 550 | 613 | 551 |
| canada | 217 | 215 | 218 | 217 | 219 | 223 | 220 | 224 |

| `read` | number-scan-lean-tree : number-scan-tree | scalar-runs-tree : number-scan-tree | scalar-runs-lean-tree : number-scan-tree | zero-tail-tree : number-scan-tree | zero-tail-lean-tree : number-scan-tree | room-jump-tree : number-scan-tree | room-jump-lean-tree : number-scan-tree | room-jump-lean-tree : core | exact : room-jump-lean-tree | rounding : room-jump-lean-tree | text : room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.238 | 1.00 | 0.238 | 1.04 | 0.238 | 1.05 | 0.237 |  |  |  |  |
| small_containers | 0.989 | 0.986 | 0.974 | 0.988 | 0.996 | 0.993 | 0.997 |  |  |  |  |
| records | 0.800 | 0.996 | 0.799 | 1.01 | 0.822 | 1.02 | 0.821 |  |  |  |  |
| integers | 0.995 | 1.00 | 0.999 | 1.00 | 0.991 | 1.00 | 0.994 |  |  |  |  |
| decimals_17 | 1.01 | 1.00 | 1.01 | 1.02 | 1.02 | 1.02 | 1.02 |  |  |  |  |
| exponents | 0.995 | 1.01 | 0.997 | 1.02 | 1.01 | 1.01 | 1.01 |  |  |  |  |
| prices | 1.03 | 1.00 | 1.03 | 1.16 | 1.15 | 1.16 | 1.15 |  |  |  |  |
| twitter | 0.646 | 0.991 | 0.646 | 0.996 | 0.660 | 1.00 | 0.661 |  |  |  |  |
| citm_catalog | 0.861 | 1.00 | 0.861 | 1.00 | 0.897 | 0.999 | 0.898 |  |  |  |  |
| canada | 0.991 | 1.00 | 0.998 | 1.01 | 1.03 | 1.01 | 1.03 |  |  |  |  |

### `write`: write a tree compactly

| MB/s | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 5029 | 4694 | 4888 | 4713 | 4936 | 4788 | 4877 | 4790 |
| small_containers | 92.3 | 92.0 | 97.6 | 91.7 | 99.1 | 93.3 | 100 | 93.2 |
| records | 274 | 271 | 395 | 273 | 391 | 277 | 401 | 277 |
| integers | 191 | 191 | 221 | 191 | 218 | 191 | 222 | 191 |
| decimals_17 | 446 | 277 | 531 | 278 | 529 | 278 | 549 | 278 |
| exponents | 83.3 | 83.3 | 289 | 82.4 | 288 | 84.0 | 296 | 84.0 |
| prices | 217 | 216 | 324 | 217 | 322 | 218 | 330 | 218 |
| twitter | 1002 | 766 | 1258 | 764 | 1241 | 781 | 1395 | 780 |
| citm_catalog | 1350 | 1294 | 1462 | 1282 | 1461 | 1299 | 1474 | 1297 |
| canada | 422 | 283 | 460 | 283 | 461 | 284 | 474 | 284 |

| `write` | number-scan-lean-tree : number-scan-tree | scalar-runs-tree : number-scan-tree | scalar-runs-lean-tree : number-scan-tree | zero-tail-tree : number-scan-tree | zero-tail-lean-tree : number-scan-tree | room-jump-tree : number-scan-tree | room-jump-lean-tree : number-scan-tree | room-jump-lean-tree : core | exact : room-jump-lean-tree | rounding : room-jump-lean-tree | text : room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.933 | 0.972 | 0.937 | 0.982 | 0.952 | 0.970 | 0.953 |  |  |  |  |
| small_containers | 0.997 | 1.06 | 0.994 | 1.07 | 1.01 | 1.08 | 1.01 |  |  |  |  |
| records | 0.988 | 1.44 | 0.996 | 1.43 | 1.01 | 1.46 | 1.01 |  |  |  |  |
| integers | 1.00 | 1.16 | 0.999 | 1.14 | 0.999 | 1.17 | 1.000 |  |  |  |  |
| decimals_17 | 0.622 | 1.19 | 0.622 | 1.19 | 0.624 | 1.23 | 0.623 |  |  |  |  |
| exponents | 1.00 | 3.47 | 0.990 | 3.46 | 1.01 | 3.56 | 1.01 |  |  |  |  |
| prices | 0.996 | 1.50 | 1.00 | 1.48 | 1.01 | 1.52 | 1.01 |  |  |  |  |
| twitter | 0.765 | 1.26 | 0.762 | 1.24 | 0.780 | 1.39 | 0.779 |  |  |  |  |
| citm_catalog | 0.959 | 1.08 | 0.950 | 1.08 | 0.963 | 1.09 | 0.961 |  |  |  |  |
| canada | 0.671 | 1.09 | 0.671 | 1.09 | 0.672 | 1.12 | 0.673 |  |  |  |  |

### `write-indented`: write a tree with indentation

| MB/s | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 4854 | 4568 | 4864 | 4579 | 4828 | 4639 | 4839 | 4638 |
| small_containers | 51.3 | 51.3 | 50.1 | 49.6 | 50.4 | 49.1 | 50.6 | 49.1 |
| records | 170 | 169 | 172 | 166 | 169 | 165 | 170 | 164 |
| integers | 127 | 127 | 124 | 126 | 124 | 124 | 124 | 124 |
| decimals_17 | 330 | 233 | 320 | 233 | 323 | 234 | 325 | 234 |
| exponents | 72.7 | 70.8 | 69.7 | 69.2 | 69.6 | 70.3 | 70.3 | 70.2 |
| prices | 155 | 153 | 151 | 153 | 152 | 153 | 151 | 153 |
| twitter | 588 | 488 | 597 | 480 | 578 | 484 | 580 | 483 |
| citm_catalog | 680 | 674 | 689 | 653 | 664 | 647 | 668 | 647 |
| canada | 236 | 193 | 224 | 190 | 229 | 186 | 228 | 186 |

| `write-indented` | number-scan-lean-tree : number-scan-tree | scalar-runs-tree : number-scan-tree | scalar-runs-lean-tree : number-scan-tree | zero-tail-tree : number-scan-tree | zero-tail-lean-tree : number-scan-tree | room-jump-tree : number-scan-tree | room-jump-lean-tree : number-scan-tree | room-jump-lean-tree : core | exact : room-jump-lean-tree | rounding : room-jump-lean-tree | text : room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.941 | 1.00 | 0.943 | 0.995 | 0.956 | 0.997 | 0.955 |  |  |  |  |
| small_containers | 0.999 | 0.976 | 0.967 | 0.983 | 0.957 | 0.985 | 0.957 |  |  |  |  |
| records | 0.991 | 1.01 | 0.975 | 0.991 | 0.969 | 0.997 | 0.966 |  |  |  |  |
| integers | 1.00 | 0.982 | 0.992 | 0.983 | 0.980 | 0.983 | 0.981 |  |  |  |  |
| decimals_17 | 0.708 | 0.972 | 0.707 | 0.979 | 0.710 | 0.987 | 0.710 |  |  |  |  |
| exponents | 0.973 | 0.958 | 0.951 | 0.957 | 0.966 | 0.967 | 0.964 |  |  |  |  |
| prices | 0.989 | 0.978 | 0.988 | 0.981 | 0.989 | 0.977 | 0.989 |  |  |  |  |
| twitter | 0.830 | 1.01 | 0.816 | 0.982 | 0.822 | 0.985 | 0.821 |  |  |  |  |
| citm_catalog | 0.992 | 1.01 | 0.961 | 0.977 | 0.952 | 0.982 | 0.952 |  |  |  |  |
| canada | 0.817 | 0.949 | 0.804 | 0.970 | 0.789 | 0.965 | 0.790 |  |  |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| small_containers | 279,307 | 0 | 0 |
| records | 20,230 | 0 | 18,680 |
| integers | 371,112 | 0 | 0 |
| decimals_17 | 0 | 0 | 103,134 |
| exponents | 6,249 | 0 | 191,121 |
| prices | 27,744 | 0 | 222,256 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| small_containers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| exponents | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 |
| prices | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |

### Length of the output of `write-indented`, for each byte of input

|  | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| small_containers | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 | 2.72 |
| records | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 | 1.55 |
| integers | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 | 1.56 |
| decimals_17 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 |
| exponents | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 | 1.35 |
| prices | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 | 1.30 |
| twitter | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| citm_catalog | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 | 0.67 |
| canada | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 | 2.39 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 |
| small_containers | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 | 8.42 |
| records | 6.32 | 6.33 | 6.33 | 6.32 | 6.32 | 6.33 | 6.33 | 6.33 |
| integers | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 |
| decimals_17 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 |
| exponents | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 | 4.23 |
| prices | 5.36 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 |
| twitter | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 |
| citm_catalog | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 |
| canada | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 |

### The first call of `read` in a process, in times of a later one

|  | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.02 | 1.23 | 1.98 | 1.24 | 2.03 | 1.24 | 2.06 | 1.23 |
| small_containers | 1.07 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 | 1.06 |
| records | 1.15 | 1.13 | 1.16 | 1.13 | 1.16 | 1.13 | 1.16 | 1.13 |
| integers | 1.11 | 1.11 | 1.11 | 1.11 | 1.11 | 1.11 | 1.11 | 1.12 |
| decimals_17 | 1.12 | 1.12 | 1.12 | 1.12 | 1.12 | 1.13 | 1.12 | 1.12 |
| exponents | 1.08 | 1.07 | 1.08 | 1.07 | 1.07 | 1.07 | 1.08 | 1.08 |
| prices | 1.08 | 1.08 | 1.08 | 1.08 | 1.09 | 1.09 | 1.09 | 1.09 |
| twitter | 1.35 | 1.23 | 1.35 | 1.24 | 1.35 | 1.24 | 1.35 | 1.24 |
| citm_catalog | 1.05 | 1.05 | 1.05 | 1.05 | 1.05 | 1.04 | 1.05 | 1.04 |
| canada | 1.15 | 1.15 | 1.16 | 1.15 | 1.15 | 1.15 | 1.15 | 1.15 |

### Instructions for each byte of text

|  | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 |
| strings_plain, write | 1.27 | 1.27 | 1.28 | 1.27 | 1.28 | 1.27 | 1.27 | 1.27 |
| strings_plain, write-indented | 1.35 | 1.36 | 1.35 | 1.36 | 1.35 | 1.36 | 1.35 | 1.36 |
| small_containers, read | 136 | 137 | 136 | 137 | 136 | 137 | 136 | 137 |
| small_containers, write | 67.9 | 68.4 | 72.0 | 68.4 | 72.0 | 68.4 | 72.0 | 68.4 |
| small_containers, write-indented | 148 | 149 | 148 | 149 | 148 | 149 | 148 | 149 |
| records, read | 53.9 | 65.3 | 53.9 | 65.3 | 53.9 | 65.3 | 53.9 | 65.3 |
| records, write | 28.8 | 29.4 | 23.3 | 29.4 | 23.3 | 29.4 | 23.3 | 29.4 |
| records, write-indented | 49.3 | 49.9 | 49.3 | 49.9 | 49.3 | 49.9 | 49.3 | 49.9 |
| integers, read | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 |
| integers, write | 38.4 | 38.4 | 21.3 | 38.4 | 21.3 | 38.4 | 21.3 | 38.4 |
| integers, write-indented | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 | 70.3 |
| decimals_17, read | 38.4 | 38.4 | 38.4 | 38.4 | 38.3 | 38.3 | 38.3 | 38.3 |
| decimals_17, write | 20.0 | 35.8 | 12.5 | 35.8 | 12.5 | 35.8 | 12.5 | 35.8 |
| decimals_17, write-indented | 28.8 | 44.7 | 28.8 | 44.7 | 28.8 | 44.7 | 28.8 | 44.7 |
| exponents, read | 66.2 | 66.2 | 66.2 | 66.2 | 65.4 | 65.4 | 65.4 | 65.4 |
| exponents, write | 95.3 | 95.3 | 18.1 | 95.3 | 18.1 | 95.3 | 18.1 | 95.3 |
| exponents, write-indented | 112 | 112 | 112 | 112 | 112 | 112 | 112 | 112 |
| prices, read | 85.0 | 85.0 | 85.0 | 85.0 | 77.5 | 77.5 | 77.5 | 77.5 |
| prices, write | 41.5 | 41.5 | 20.0 | 41.5 | 20.0 | 41.5 | 20.0 | 41.5 |
| prices, write-indented | 63.3 | 63.3 | 63.3 | 63.3 | 63.3 | 63.3 | 63.3 | 63.3 |
| twitter, read | 21.7 | 33.0 | 21.7 | 33.0 | 21.7 | 33.0 | 21.7 | 33.0 |
| twitter, write | 9.62 | 12.5 | 8.04 | 12.5 | 8.04 | 12.5 | 8.02 | 12.5 |
| twitter, write-indented | 15.0 | 17.9 | 15.0 | 17.9 | 15.0 | 17.9 | 15.0 | 17.9 |
| citm_catalog, read | 17.7 | 20.1 | 17.7 | 20.1 | 17.7 | 20.1 | 17.7 | 20.1 |
| citm_catalog, write | 7.73 | 8.54 | 7.45 | 8.54 | 7.45 | 8.54 | 7.45 | 8.54 |
| citm_catalog, write-indented | 13.6 | 14.4 | 13.6 | 14.4 | 13.6 | 14.4 | 13.6 | 14.4 |
| canada, read | 49.3 | 49.3 | 49.3 | 49.3 | 49.2 | 49.2 | 49.2 | 49.2 |
| canada, write | 25.3 | 40.6 | 22.0 | 40.6 | 22.0 | 40.6 | 22.0 | 40.6 |
| canada, write-indented | 42.0 | 57.4 | 42.0 | 57.4 | 42.0 | 57.4 | 42.0 | 57.4 |

### Cycles for each byte of text

|  | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree | ours:room-jump-tree | ours:room-jump-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 0.344 | 1.43 | 0.340 | 1.42 | 0.328 | 1.23 | 0.325 | 1.43 |
| strings_plain, write | 0.417 | 0.446 | 0.426 | 0.444 | 0.424 | 0.437 | 0.425 | 0.437 |
| strings_plain, write-indented | 0.430 | 0.455 | 0.431 | 0.458 | 0.431 | 0.460 | 0.432 | 0.451 |
| small_containers, read | 41.2 | 41.8 | 42.1 | 42.3 | 42.0 | 41.7 | 42.0 | 41.9 |
| small_containers, write | 22.5 | 23.0 | 21.6 | 23.0 | 20.4 | 22.2 | 21.0 | 22.4 |
| small_containers, write-indented | 40.3 | 40.9 | 41.9 | 42.6 | 42.1 | 42.5 | 41.5 | 42.4 |
| records, read | 13.1 | 16.6 | 13.3 | 16.6 | 13.1 | 16.1 | 13.1 | 16.2 |
| records, write | 7.47 | 7.59 | 5.25 | 7.14 | 5.34 | 7.53 | 5.20 | 8.35 |
| records, write-indented | 12.3 | 12.4 | 12.2 | 12.5 | 12.5 | 12.8 | 12.3 | 12.6 |
| integers, read | 19.7 | 19.8 | 19.7 | 19.6 | 19.6 | 19.9 | 19.5 | 19.9 |
| integers, write | 10.9 | 11.2 | 9.62 | 11.0 | 9.66 | 10.9 | 9.49 | 11.0 |
| integers, write-indented | 16.4 | 16.1 | 16.8 | 16.5 | 16.8 | 16.9 | 16.6 | 17.0 |
| decimals_17, read | 8.30 | 8.34 | 8.33 | 8.32 | 8.33 | 8.34 | 8.25 | 8.09 |
| decimals_17, write | 4.65 | 7.52 | 3.95 | 7.53 | 3.96 | 7.51 | 3.79 | 7.38 |
| decimals_17, write-indented | 6.42 | 8.93 | 6.59 | 8.98 | 6.30 | 8.90 | 6.41 | 8.91 |
| exponents, read | 17.4 | 17.6 | 17.4 | 18.6 | 17.1 | 17.3 | 17.3 | 17.2 |
| exponents, write | 27.3 | 25.0 | 7.25 | 25.4 | 7.22 | 24.8 | 7.06 | 24.9 |
| exponents, write-indented | 28.7 | 29.2 | 29.9 | 30.1 | 29.9 | 29.9 | 29.7 | 33.9 |
| prices, read | 20.0 | 19.6 | 20.2 | 19.7 | 17.5 | 17.6 | 17.5 | 17.6 |
| prices, write | 9.71 | 9.60 | 6.43 | 9.53 | 6.54 | 9.56 | 6.37 | 9.55 |
| prices, write-indented | 13.4 | 13.5 | 13.7 | 13.4 | 13.7 | 13.6 | 13.7 | 13.6 |
| twitter, read | 5.03 | 7.85 | 5.12 | 7.70 | 5.06 | 7.61 | 4.96 | 7.66 |
| twitter, write | 2.12 | 2.73 | 1.68 | 2.77 | 1.69 | 2.69 | 1.50 | 2.69 |
| twitter, write-indented | 3.59 | 4.35 | 3.50 | 4.35 | 3.60 | 4.34 | 3.61 | 4.34 |
| citm_catalog, read | 3.41 | 3.95 | 3.40 | 3.96 | 3.41 | 3.80 | 3.57 | 3.81 |
| citm_catalog, write | 1.55 | 1.61 | 1.45 | 1.68 | 1.16 | 1.61 | 1.42 | 1.59 |
| citm_catalog, write-indented | 3.05 | 3.06 | 3.07 | 3.18 | 3.18 | 3.27 | 3.15 | 3.22 |
| canada, read | 9.64 | 9.72 | 9.58 | 9.53 | 9.69 | 9.31 | 9.58 | 9.45 |
| canada, write | 5.11 | 7.41 | 4.53 | 7.47 | 4.50 | 7.36 | 4.35 | 7.37 |
| canada, write-indented | 8.89 | 10.9 | 9.39 | 11.1 | 9.01 | 11.2 | 9.01 | 11.2 |
