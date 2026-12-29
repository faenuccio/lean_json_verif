# Benchmark results: followup-baseline-tree (final run)

Started 2026-12-29T20:15:54+01:00, finished 2026-12-29T20:19:01+01:00. Suite at commit `847f59183b84f981`.

Measured by:

```
bench/bench.py run --final --rounds 5 --name followup-baseline-tree --points integers records canada decimals_17 citm_catalog strings_plain --tasks read read-use write --libraries ours:vector-routines-tree ours:vector-routines-lean-tree --cpu 2
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 157 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 12 texts equal; 12 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 12 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 36 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 36.
* Processes measured: 180; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.1).
* Frequency while measuring: 2087 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:vector-routines-tree | leanprover/lean4:v4.37.0 | `f1de379f81` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:vector-routines-lean-tree | leanprover/lean4:v4.37.0 | `f1de379f81` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 6435 | 1461 |
| records | 148 | 124 |
| integers | 90.9 | 92.4 |
| decimals_17 | 221 | 226 |
| citm_catalog | 540 | 517 |
| canada | 185 | 194 |

| `read` | vector-routines-lean-tree : vector-routines-tree | vector-routines-lean-tree : core | exact : vector-routines-lean-tree | rounding : vector-routines-lean-tree | text : vector-routines-lean-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.227 |  |  |  |  |
| records | 0.833 |  |  |  |  |
| integers | 1.02 |  |  |  |  |
| decimals_17 | 1.02 |  |  |  |  |
| citm_catalog | 0.957 |  |  |  |  |
| canada | 1.05 |  |  |  |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 6212 | 1449 |
| records | 133 | 112 |
| integers | 83.9 | 85.3 |
| decimals_17 | 209 | 213 |
| citm_catalog | 495 | 470 |
| canada | 169 | 178 |

| `read-use` | vector-routines-lean-tree : vector-routines-tree | vector-routines-lean-tree : core | exact : vector-routines-lean-tree | rounding : vector-routines-lean-tree | text : vector-routines-lean-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.233 |  |  |  |  |
| records | 0.839 |  |  |  |  |
| integers | 1.02 |  |  |  |  |
| decimals_17 | 1.02 |  |  |  |  |
| citm_catalog | 0.949 |  |  |  |  |
| canada | 1.05 |  |  |  |  |

### `write`: write a tree compactly

| MB/s | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 5038 | 4779 |
| records | 277 | 270 |
| integers | 159 | 159 |
| decimals_17 | 451 | 277 |
| citm_catalog | 1316 | 1239 |
| canada | 430 | 283 |

| `write` | vector-routines-lean-tree : vector-routines-tree | vector-routines-lean-tree : core | exact : vector-routines-lean-tree | rounding : vector-routines-lean-tree | text : vector-routines-lean-tree |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 0.949 |  |  |  |  |
| records | 0.973 |  |  |  |  |
| integers | 1.00 |  |  |  |  |
| decimals_17 | 0.615 |  |  |  |  |
| citm_catalog | 0.942 |  |  |  |  |
| canada | 0.658 |  |  |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| integers | 371,112 | 0 | 0 |
| decimals_17 | 0 | 0 | 103,134 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 1.00 | 1.00 |
| records | 1.00 | 1.00 |
| integers | 1.00 | 1.00 |
| decimals_17 | 1.00 | 1.00 |
| citm_catalog | 0.29 | 0.29 |
| canada | 1.00 | 1.00 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 1.08 | 1.08 |
| records | 6.32 | 6.33 |
| integers | 7.37 | 7.37 |
| decimals_17 | 3.18 | 3.18 |
| citm_catalog | 0.0379 | 0.0379 |
| canada | 4.69 | 4.69 |

### The first call of `read` in a process, in times of a later one

|  | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain | 2.00 | 1.23 |
| records | 1.14 | 1.13 |
| integers | 1.10 | 1.10 |
| decimals_17 | 1.10 | 1.11 |
| citm_catalog | 1.04 | 1.05 |
| canada | 1.13 | 1.15 |

### Instructions for each byte of text

|  | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain, read | 1.53 | 9.96 |
| strings_plain, read-use | 1.56 | 9.99 |
| strings_plain, write | 1.27 | 1.27 |
| records, read | 54.3 | 65.4 |
| records, read-use | 60.6 | 71.7 |
| records, write | 29.4 | 30.0 |
| integers, read | 87.3 | 87.5 |
| integers, read-use | 99.1 | 99.4 |
| integers, write | 48.8 | 48.8 |
| decimals_17, read | 39.9 | 40.1 |
| decimals_17, read-use | 43.7 | 43.9 |
| decimals_17, write | 19.9 | 35.7 |
| citm_catalog, read | 17.9 | 20.4 |
| citm_catalog, read-use | 19.5 | 22.0 |
| citm_catalog, write | 8.15 | 8.96 |
| canada, read | 50.5 | 50.8 |
| canada, read-use | 55.3 | 55.5 |
| canada, write | 25.2 | 40.6 |

### Cycles for each byte of text

|  | ours:vector-routines-tree | ours:vector-routines-lean-tree |
| --- | --: | --: |
| strings_plain, read | 0.324 | 1.43 |
| strings_plain, read-use | 0.348 | 1.44 |
| strings_plain, write | 0.416 | 0.437 |
| records, read | 14.1 | 17.0 |
| records, read-use | 15.9 | 18.8 |
| records, write | 7.58 | 7.66 |
| integers, read | 23.4 | 22.8 |
| integers, read-use | 24.9 | 24.8 |
| integers, write | 13.0 | 13.0 |
| decimals_17, read | 9.45 | 9.20 |
| decimals_17, read-use | 10.1 | 9.80 |
| decimals_17, write | 4.68 | 7.52 |
| citm_catalog, read | 3.85 | 4.11 |
| citm_catalog, read-use | 4.14 | 4.48 |
| citm_catalog, write | 1.59 | 1.69 |
| canada, read | 11.5 | 10.8 |
| canada, read-use | 12.6 | 11.8 |
| canada, write | 5.01 | 7.47 |
