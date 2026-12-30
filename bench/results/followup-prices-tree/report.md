# Benchmark results: followup-prices-tree (final run)

Started 2026-12-30T17:33:55+01:00, finished 2026-12-30T17:38:29+01:00. Suite at commit `49bb248667ef56af`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-prices-tree --points prices strings_plain twitter --tasks read read-use write --libraries ours:fast-opt-in-tree ours:number-scan-tree ours:scalar-runs-tree ours:fast-opt-in-lean-tree ours:number-scan-lean-tree ours:scalar-runs-lean-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 157 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 18 texts equal; 18 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 18 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 54 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 54.
* Processes measured: 270; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2081 to 2100 MHz, median 2100. Temperature: 23 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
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

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 6201 | 1461 | 6155 | 1464 | 6171 | 1464 |
| prices | 115 | 113 | 105 | 107 | 105 | 107 |
| twitter | 413 | 272 | 415 | 269 | 412 | 269 |

| `read` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.236 | 0.993 | 0.236 | 0.995 | 0.236 |  |  |  |  |
| prices | 0.983 | 0.911 | 0.935 | 0.912 | 0.933 |  |  |  |  |
| twitter | 0.659 | 1.01 | 0.650 | 0.997 | 0.651 |  |  |  |  |

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 5968 | 1450 | 5923 | 1453 | 5973 | 1452 |
| prices | 105 | 103 | 95.9 | 98.3 | 96.4 | 98.3 |
| twitter | 381 | 258 | 381 | 255 | 378 | 254 |

| `read-use` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.243 | 0.992 | 0.243 | 1.00 | 0.243 |  |  |  |  |
| prices | 0.986 | 0.917 | 0.940 | 0.921 | 0.940 |  |  |  |  |
| twitter | 0.677 | 1.000 | 0.669 | 0.993 | 0.668 |  |  |  |  |

### `write`: write a tree compactly

| MB/s | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 5032 | 4761 | 5025 | 4697 | 4891 | 4699 |
| prices | 216 | 215 | 215 | 215 | 324 | 215 |
| twitter | 1006 | 769 | 1005 | 767 | 1258 | 762 |

| `write` | fast-opt-in-lean-tree : fast-opt-in-tree | number-scan-tree : fast-opt-in-tree | number-scan-lean-tree : fast-opt-in-tree | scalar-runs-tree : fast-opt-in-tree | scalar-runs-lean-tree : fast-opt-in-tree | scalar-runs-lean-tree : core | exact : scalar-runs-lean-tree | rounding : scalar-runs-lean-tree | text : scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| strings_plain | 0.946 | 0.999 | 0.933 | 0.972 | 0.934 |  |  |  |  |
| prices | 0.998 | 0.994 | 0.996 | 1.50 | 0.999 |  |  |  |  |
| twitter | 0.765 | 0.999 | 0.762 | 1.25 | 0.757 |  |  |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| prices | 27,744 | 0 | 222,256 |
| twitter | 2,108 | 0 | 1 |

### Length of the output of `write`, for each byte of input

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| prices | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 | 0.92 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 | 0.74 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 |
| prices | 5.35 | 5.35 | 5.36 | 5.35 | 5.35 | 5.35 |
| twitter | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 | 3.42 |

### The first call of `read` in a process, in times of a later one

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain | 1.99 | 1.23 | 2.00 | 1.23 | 2.02 | 1.24 |
| prices | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 | 1.08 |
| twitter | 1.34 | 1.24 | 1.35 | 1.24 | 1.35 | 1.24 |

### Instructions for each byte of text

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 1.53 | 9.96 | 1.53 | 9.96 | 1.53 | 9.96 |
| strings_plain, read-use | 1.56 | 9.99 | 1.56 | 9.99 | 1.56 | 9.99 |
| strings_plain, write | 1.27 | 1.27 | 1.27 | 1.27 | 1.28 | 1.27 |
| prices, read | 73.2 | 73.7 | 85.0 | 85.0 | 85.0 | 85.0 |
| prices, read-use | 82.4 | 82.9 | 94.2 | 94.2 | 94.2 | 94.2 |
| prices, write | 41.5 | 41.5 | 41.5 | 41.5 | 20.0 | 41.5 |
| twitter, read | 21.2 | 32.7 | 21.7 | 33.0 | 21.7 | 33.0 |
| twitter, read-use | 23.0 | 34.5 | 23.4 | 34.8 | 23.4 | 34.8 |
| twitter, write | 9.62 | 12.5 | 9.62 | 12.5 | 8.04 | 12.5 |

### Cycles for each byte of text

|  | ours:fast-opt-in-tree | ours:fast-opt-in-lean-tree | ours:number-scan-tree | ours:number-scan-lean-tree | ours:scalar-runs-tree | ours:scalar-runs-lean-tree |
| --- | --: | --: | --: | --: | --: | --: |
| strings_plain, read | 0.341 | 1.44 | 0.339 | 1.43 | 0.338 | 1.43 |
| strings_plain, read-use | 0.351 | 1.45 | 0.355 | 1.45 | 0.356 | 1.44 |
| strings_plain, write | 0.416 | 0.438 | 0.416 | 0.446 | 0.470 | 0.442 |
| prices, read | 18.3 | 18.8 | 20.0 | 19.7 | 20.1 | 19.6 |
| prices, read-use | 19.8 | 18.4 | 21.5 | 21.2 | 21.7 | 21.4 |
| prices, write | 9.66 | 9.60 | 9.61 | 9.77 | 6.38 | 9.76 |
| twitter, read | 5.08 | 7.69 | 5.07 | 7.69 | 5.01 | 7.81 |
| twitter, read-use | 5.52 | 8.15 | 5.49 | 8.29 | 5.44 | 8.22 |
| twitter, write | 2.08 | 2.74 | 2.06 | 2.70 | 1.68 | 2.75 |
