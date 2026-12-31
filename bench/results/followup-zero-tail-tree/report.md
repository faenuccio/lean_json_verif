# Benchmark results: followup-zero-tail-tree (final run)

Started 2026-12-30T19:24:04+01:00, finished 2026-12-30T19:38:17+01:00. Suite at commit `f924e34cb0e3d337`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-zero-tail-tree --points prices canada decimals_17 integers citm_catalog strings_plain twitter --tasks read read-use write --libraries ours:fast-opt-in-tree ours:number-scan-tree ours:scalar-runs-tree ours:zero-tail-tree ours:fast-opt-in-lean-tree ours:number-scan-lean-tree ours:scalar-runs-lean-tree ours:zero-tail-lean-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 156 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 56 texts equal; 56 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 56 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 168 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 168.
* Processes measured: 840; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2081 to 2100 MHz, median 2100. Temperature: 25 to 29 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:fast-opt-in-tree | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fast-opt-in-lean-tree | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-lean-tree | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-lean-tree | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zero-tail-tree | leanprover/lean4:v4.37.0 | `4431b45451` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:zero-tail-lean-tree | leanprover/lean4:v4.37.0 | `4431b45451` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 6206 | 1462 | 6151 | 1463 | 6175 | 1463 | 6380 | 1461 |
| integers | 93.3 | 92.7 | 107 | 106 | 107 | 107 | 107 | 106 |
| decimals_17 | 225 | 234 | 250 | 252 | 252 | 251 | 254 | 255 |
| prices | 114 | 113 | 104 | 107 | 105 | 107 | 121 | 120 |
| twitter | 413 | 272 | 416 | 269 | 413 | 269 | 415 | 274 |
| citm_catalog | 554 | 514 | 614 | 529 | 615 | 528 | 614 | 551 |
| canada | 193 | 198 | 216 | 216 | 218 | 218 | 219 | 223 |

| `read` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | zero-tail-tree : fast-opt-in-tree | zero-tail-lean-tree : fast-opt-in-tree | zero-tail-lean-tree : core | exact : zero-tail-lean-tree | rounding : zero-tail-lean-tree | text : zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.236 | 0.991 | 0.236 | 0.995 | 0.236 | 1.03 | 0.235 |  |  |  |  |
| integers | 0.993 | 1.14 | 1.14 | 1.15 | 1.14 | 1.14 | 1.13 |  |  |  |  |
| decimals_17 | 1.04 | 1.11 | 1.12 | 1.12 | 1.12 | 1.13 | 1.13 |  |  |  |  |
| prices | 0.986 | 0.912 | 0.932 | 0.914 | 0.935 | 1.05 | 1.05 |  |  |  |  |
| twitter | 0.660 | 1.01 | 0.652 | 1.000 | 0.651 | 1.00 | 0.664 |  |  |  |  |
| citm_catalog | 0.928 | 1.11 | 0.954 | 1.11 | 0.952 | 1.11 | 0.995 |  |  |  |  |
| canada | 1.03 | 1.12 | 1.12 | 1.13 | 1.13 | 1.14 | 1.16 |  |  |  |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 5972 | 1450 | 5918 | 1453 | 5972 | 1452 | 6174 | 1448 |
| integers | 86.1 | 85.4 | 97.2 | 97.0 | 97.1 | 97.1 | 97.4 | 96.6 |
| decimals_17 | 212 | 220 | 234 | 236 | 235 | 235 | 238 | 238 |
| prices | 105 | 103 | 95.9 | 98.1 | 95.9 | 98.0 | 109 | 109 |
| twitter | 380 | 258 | 381 | 254 | 378 | 255 | 382 | 259 |
| citm_catalog | 503 | 468 | 547 | 482 | 550 | 481 | 550 | 497 |
| canada | 177 | 182 | 197 | 198 | 198 | 199 | 199 | 202 |

| `read-use` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | zero-tail-tree : fast-opt-in-tree | zero-tail-lean-tree : fast-opt-in-tree | zero-tail-lean-tree : core | exact : zero-tail-lean-tree | rounding : zero-tail-lean-tree | text : zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.243 | 0.991 | 0.243 | 1.000 | 0.243 | 1.03 | 0.242 |  |  |  |  |
| integers | 0.991 | 1.13 | 1.13 | 1.13 | 1.13 | 1.13 | 1.12 |  |  |  |  |
| decimals_17 | 1.04 | 1.10 | 1.11 | 1.11 | 1.11 | 1.12 | 1.12 |  |  |  |  |
| prices | 0.983 | 0.915 | 0.936 | 0.915 | 0.935 | 1.04 | 1.04 |  |  |  |  |
| twitter | 0.679 | 1.00 | 0.669 | 0.995 | 0.670 | 1.00 | 0.682 |  |  |  |  |
| citm_catalog | 0.932 | 1.09 | 0.960 | 1.09 | 0.957 | 1.09 | 0.988 |  |  |  |  |
| canada | 1.03 | 1.11 | 1.12 | 1.12 | 1.12 | 1.13 | 1.14 |  |  |  |  |

### `write`: write a tree compactly

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 5034 | 4760 | 5025 | 4695 | 4889 | 4705 | 4938 | 4786 |
| integers | 190 | 189 | 191 | 191 | 223 | 191 | 221 | 191 |
| decimals_17 | 445 | 275 | 448 | 277 | 531 | 277 | 529 | 278 |
| prices | 216 | 216 | 216 | 216 | 325 | 217 | 321 | 218 |
| twitter | 1010 | 767 | 1004 | 766 | 1256 | 763 | 1242 | 781 |
| citm_catalog | 1363 | 1292 | 1350 | 1295 | 1460 | 1285 | 1461 | 1298 |
| canada | 424 | 284 | 423 | 283 | 460 | 283 | 461 | 284 |

| `write` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | zero-tail-tree : fast-opt-in-tree | zero-tail-lean-tree : fast-opt-in-tree | zero-tail-lean-tree : core | exact : zero-tail-lean-tree | rounding : zero-tail-lean-tree | text : zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.946 | 0.998 | 0.933 | 0.971 | 0.935 | 0.981 | 0.951 |  |  |  |  |
| integers | 0.993 | 1.00 | 1.00 | 1.17 | 1.00 | 1.16 | 1.00 |  |  |  |  |
| decimals_17 | 0.616 | 1.01 | 0.623 | 1.19 | 0.623 | 1.19 | 0.625 |  |  |  |  |
| prices | 1.00 | 1.00 | 1.00 | 1.51 | 1.01 | 1.49 | 1.01 |  |  |  |  |
| twitter | 0.759 | 0.994 | 0.758 | 1.24 | 0.755 | 1.23 | 0.773 |  |  |  |  |
| citm_catalog | 0.948 | 0.990 | 0.950 | 1.07 | 0.943 | 1.07 | 0.952 |  |  |  |  |
| canada | 0.670 | 0.998 | 0.669 | 1.09 | 0.669 | 1.09 | 0.670 |  |  |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| integers | 371,112 | 0 | 0 |
| decimals_17 | 0 | 0 | 103,134 |
| prices | 27,744 | 0 | 222,256 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| prices | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 | 0.29 |
| canada | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.08 | 1.08 | 1.09 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 |
| integers | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 | 7.37 |
| decimals_17 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 | 3.18 |
| prices | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 | 5.35 |
| twitter | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 |
| citm_catalog | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 | 0.0379 |
| canada | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 | 4.69 |

### The first call of `read` in a process, in times of a later one

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 2.09 | 1.23 | 2.00 | 1.23 | 2.01 | 1.24 | 2.06 | 1.23 |
| integers | 1.10 | 1.10 | 1.11 | 1.12 | 1.11 | 1.11 | 1.11 | 1.11 |
| decimals_17 | 1.10 | 1.12 | 1.12 | 1.12 | 1.11 | 1.12 | 1.12 | 1.12 |
| prices | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.09 | 1.09 |
| twitter | 1.34 | 1.24 | 1.35 | 1.24 | 1.35 | 1.24 | 1.35 | 1.24 |
| citm_catalog | 1.04 | 1.05 | 1.06 | 1.05 | 1.06 | 1.05 | 1.05 | 1.05 |
| canada | 1.14 | 1.14 | 1.14 | 1.15 | 1.15 | 1.16 | 1.15 | 1.15 |

### Instructions for each byte of text

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 |
| strings_plain, read-use | 1.56 | 9.99 | 1.56 | 9.99 | 1.56 | 9.99 | 1.56 | 9.99 |
| strings_plain, write | 1.27 | 1.27 | 1.27 | 1.27 | 1.28 | 1.27 | 1.28 | 1.27 |
| integers, read | 87.3 | 87.5 | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 | 76.1 |
| integers, read-use | 99.1 | 99.4 | 88.0 | 88.0 | 88.0 | 88.0 | 88.0 | 88.0 |
| integers, write | 38.4 | 38.4 | 38.4 | 38.4 | 21.3 | 38.4 | 21.3 | 38.4 |
| decimals_17, read | 39.9 | 40.1 | 38.4 | 38.4 | 38.4 | 38.4 | 38.3 | 38.3 |
| decimals_17, read-use | 43.7 | 43.9 | 42.2 | 42.2 | 42.2 | 42.2 | 42.1 | 42.1 |
| decimals_17, write | 20.0 | 35.8 | 20.0 | 35.8 | 12.5 | 35.8 | 12.5 | 35.8 |
| prices, read | 73.2 | 73.7 | 85.0 | 85.0 | 85.0 | 85.0 | 77.5 | 77.5 |
| prices, read-use | 82.4 | 82.9 | 94.2 | 94.2 | 94.2 | 94.2 | 86.7 | 86.7 |
| prices, write | 41.5 | 41.5 | 41.5 | 41.5 | 20.0 | 41.5 | 20.0 | 41.5 |
| twitter, read | 21.2 | 32.7 | 21.7 | 33.0 | 21.7 | 33.0 | 21.7 | 33.0 |
| twitter, read-use | 23.0 | 34.5 | 23.4 | 34.8 | 23.4 | 34.8 | 23.4 | 34.8 |
| twitter, write | 9.62 | 12.5 | 9.62 | 12.5 | 8.04 | 12.5 | 8.04 | 12.5 |
| citm_catalog, read | 17.9 | 20.4 | 17.7 | 20.1 | 17.7 | 20.1 | 17.7 | 20.1 |
| citm_catalog, read-use | 19.5 | 22.0 | 19.3 | 21.7 | 19.3 | 21.7 | 19.3 | 21.7 |
| citm_catalog, write | 7.73 | 8.54 | 7.73 | 8.54 | 7.45 | 8.54 | 7.45 | 8.54 |
| canada, read | 50.5 | 50.8 | 49.3 | 49.3 | 49.3 | 49.3 | 49.2 | 49.2 |
| canada, read-use | 55.3 | 55.5 | 54.1 | 54.1 | 54.1 | 54.1 | 54.0 | 54.0 |
| canada, write | 25.3 | 40.6 | 25.3 | 40.6 | 22.0 | 40.6 | 22.0 | 40.6 |

### Cycles for each byte of text

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree | ours:zero-tail-tree | ours:zero-tail-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 0.338 | 1.46 | 0.339 | 1.43 | 0.342 | 1.43 | 0.326 | 1.45 |
| strings_plain, read-use | 0.351 | 1.45 | 0.348 | 1.43 | 0.350 | 1.44 | 0.341 | 1.77 |
| strings_plain, write | 0.415 | 0.439 | 0.411 | 0.448 | 0.427 | 0.444 | 0.423 | 0.437 |
| integers, read | 22.5 | 24.7 | 19.6 | 19.7 | 19.5 | 19.8 | 19.7 | 19.6 |
| integers, read-use | 24.0 | 24.6 | 21.5 | 21.6 | 21.5 | 21.5 | 21.0 | 21.7 |
| integers, write | 11.0 | 10.9 | 11.0 | 10.8 | 9.52 | 11.0 | 9.32 | 10.9 |
| decimals_17, read | 9.26 | 8.71 | 8.31 | 8.31 | 8.32 | 8.34 | 8.29 | 8.31 |
| decimals_17, read-use | 9.86 | 9.51 | 8.83 | 8.95 | 8.99 | 8.92 | 8.77 | 8.82 |
| decimals_17, write | 4.77 | 7.70 | 4.68 | 7.88 | 3.96 | 7.48 | 3.96 | 7.46 |
| prices, read | 18.5 | 19.0 | 20.1 | 19.6 | 20.1 | 19.4 | 17.5 | 17.6 |
| prices, read-use | 20.1 | 20.7 | 21.8 | 21.2 | 21.7 | 21.4 | 18.8 | 19.1 |
| prices, write | 9.57 | 9.62 | 9.63 | 9.63 | 6.46 | 9.49 | 6.52 | 9.42 |
| twitter, read | 5.03 | 7.73 | 5.06 | 7.80 | 5.09 | 7.78 | 5.06 | 7.54 |
| twitter, read-use | 5.55 | 8.04 | 5.46 | 8.18 | 5.52 | 8.25 | 5.53 | 8.00 |
| twitter, write | 2.09 | 2.75 | 2.12 | 2.31 | 1.67 | 2.75 | 1.69 | 2.67 |
| citm_catalog, read | 3.79 | 4.09 | 3.42 | 4.00 | 3.41 | 4.03 | 3.40 | 3.77 |
| citm_catalog, read-use | 4.17 | 4.48 | 3.86 | 4.32 | 3.76 | 4.37 | 3.80 | 4.24 |
| citm_catalog, write | 1.53 | 1.62 | 1.56 | 1.60 | 1.41 | 1.63 | 1.40 | 1.61 |
| canada, read | 10.8 | 10.4 | 9.65 | 9.68 | 9.62 | 9.47 | 9.66 | 9.33 |
| canada, read-use | 11.8 | 11.5 | 10.7 | 10.5 | 10.7 | 10.6 | 10.4 | 10.4 |
| canada, write | 4.86 | 7.41 | 4.85 | 7.35 | 4.49 | 7.35 | 4.60 | 7.57 |
