# Benchmark results: followup-numbers-typed (final run)

Started 2026-12-30T17:05:42+01:00, finished 2026-12-30T17:10:12+01:00. Suite at commit `11465433b80afb5e`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-numbers-typed --points records canada size_10MB --tasks read-typed write-typed --libraries ours:bounded-copy-document ours:fast-opt-in-document ours:number-scan-document ours:scalar-runs-document ours:bounded-copy-lean-document ours:fast-opt-in-lean-document ours:number-scan-lean-document ours:scalar-runs-lean-document
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 210 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 16 texts equal; 32 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 48 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 48.
* Processes measured: 240; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:bounded-copy-document | leanprover/lean4:v4.37.0 | `c2723741b5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:bounded-copy-lean-document | leanprover/lean4:v4.37.0 | `c2723741b5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fast-opt-in-document | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:fast-opt-in-lean-document | leanprover/lean4:v4.37.0 | `400e52dad1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-document | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:number-scan-lean-document | leanprover/lean4:v4.37.0 | `e2b9de93ef` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-document | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:scalar-runs-lean-document | leanprover/lean4:v4.37.0 | `4daac34983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

### `read-typed`: read into a given type, and free it

| MB/s | ours:bounded-copy-document | ours:bounded-copy-lean-document | ours:fast-opt-in-document | ours:fast-opt-in-lean-document | ours:number-scan-document | ours:number-scan-lean-document | ours:scalar-runs-document | ours:scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 236 | 169 | 238 | 169 | 235 | 167 | 233 | 170 |
| size_10MB | 233 | 166 | 235 | 165 | 232 | 165 | 230 | 167 |
| canada | 244 | 195 | 246 | 196 | 245 | 194 | 244 | 195 |

| `read-typed` | bounded-copy-lean-document : bounded-copy-document | fast-opt-in-document : bounded-copy-document | fast-opt-in-lean-document : bounded-copy-document | number-scan-document : bounded-copy-document | number-scan-lean-document : bounded-copy-document | scalar-runs-document : bounded-copy-document | scalar-runs-lean-document : bounded-copy-document | scalar-runs-lean-document : core | fastest : scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 0.715 | 1.01 | 0.715 | 0.994 | 0.710 | 0.987 | 0.720 |  |  |
| size_10MB | 0.711 | 1.01 | 0.710 | 0.997 | 0.707 | 0.988 | 0.716 |  |  |
| canada | 0.800 | 1.01 | 0.801 | 1.00 | 0.794 | 1.00 | 0.799 |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:bounded-copy-document | ours:bounded-copy-lean-document | ours:fast-opt-in-document | ours:fast-opt-in-lean-document | ours:number-scan-document | ours:number-scan-lean-document | ours:scalar-runs-document | ours:scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 383 | 386 | 388 | 388 | 386 | 388 | 387 | 388 |
| size_10MB | 378 | 374 | 377 | 376 | 376 | 377 | 376 | 378 |
| canada | 344 | 245 | 340 | 246 | 341 | 245 | 342 | 245 |

| `write-typed` | bounded-copy-lean-document : bounded-copy-document | fast-opt-in-document : bounded-copy-document | fast-opt-in-lean-document : bounded-copy-document | number-scan-document : bounded-copy-document | number-scan-lean-document : bounded-copy-document | scalar-runs-document : bounded-copy-document | scalar-runs-lean-document : bounded-copy-document | scalar-runs-lean-document : core | fastest : scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 | 1.01 |  |  |
| size_10MB | 0.992 | 1.000 | 0.995 | 0.995 | 0.998 | 0.995 | 1.00 |  |  |
| canada | 0.711 | 0.989 | 0.715 | 0.990 | 0.711 | 0.995 | 0.712 |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| size_10MB | 101,870 | 0 | 93,590 |
| canada | 208 | 0 | 110,918 |

### Instructions for each byte of text

|  | ours:bounded-copy-document | ours:bounded-copy-lean-document | ours:fast-opt-in-document | ours:fast-opt-in-lean-document | ours:number-scan-document | ours:number-scan-lean-document | ours:scalar-runs-document | ours:scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| records, read-typed | 32.1 | 45.2 | 32.1 | 45.2 | 32.1 | 45.3 | 32.1 | 45.3 |
| records, write-typed | 17.8 | 18.0 | 17.8 | 18.0 | 17.8 | 18.0 | 17.6 | 18.0 |
| size_10MB, read-typed | 32.3 | 45.5 | 32.3 | 45.5 | 32.3 | 45.5 | 32.3 | 45.5 |
| size_10MB, write-typed | 17.8 | 18.0 | 17.8 | 18.0 | 17.8 | 18.0 | 17.7 | 18.0 |
| canada, read-typed | 33.1 | 51.8 | 33.1 | 51.8 | 33.1 | 51.8 | 33.1 | 51.8 |
| canada, write-typed | 22.3 | 35.6 | 22.3 | 35.6 | 22.3 | 35.6 | 22.3 | 35.6 |

### Cycles for each byte of text

|  | ours:bounded-copy-document | ours:bounded-copy-lean-document | ours:fast-opt-in-document | ours:fast-opt-in-lean-document | ours:number-scan-document | ours:number-scan-lean-document | ours:scalar-runs-document | ours:scalar-runs-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| records, read-typed | 8.84 | 12.4 | 8.68 | 12.4 | 8.89 | 12.6 | 9.01 | 12.4 |
| records, write-typed | 5.49 | 5.41 | 5.41 | 5.37 | 5.44 | 5.41 | 5.42 | 5.40 |
| size_10MB, read-typed | 9.00 | 12.7 | 8.86 | 12.7 | 8.97 | 12.6 | 9.16 | 12.8 |
| size_10MB, write-typed | 5.52 | 5.60 | 6.30 | 5.52 | 5.17 | 5.57 | 5.56 | 5.58 |
| canada, read-typed | 8.82 | 10.8 | 8.56 | 10.6 | 8.52 | 10.7 | 8.54 | 10.7 |
| canada, write-typed | 6.08 | 8.53 | 6.11 | 8.43 | 6.13 | 8.44 | 6.11 | 8.44 |
