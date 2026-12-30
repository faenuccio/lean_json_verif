# Benchmark results: followup-writer-typed (final run)

Started 2026-12-30T10:29:39+01:00, finished 2026-12-30T10:31:58+01:00. Suite at commit `9804ac446f0629f1`.

Measured by:

```
bench/bench.py run --final --rounds 5 --cpu 2 --name followup-writer-typed --points records canada size_10MB --tasks read-typed write-typed --libraries ours:vector-routines-document ours:streaming-document ours:vector-routines-lean-document ours:streaming-lean-document
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 209 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 8 texts equal; 16 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 24 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 24.
* Processes measured: 120; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.5).
* Frequency while measuring: 2089 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:vector-routines-document | leanprover/lean4:v4.37.0 | `f1de379f81` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:vector-routines-lean-document | leanprover/lean4:v4.37.0 | `f1de379f81` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:streaming-document | leanprover/lean4:v4.37.0 | `1d30912388` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:streaming-lean-document | leanprover/lean4:v4.37.0 | `1d30912388` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:vector-routines-document | ours:vector-routines-lean-document | ours:streaming-document | ours:streaming-lean-document |
| --- | --: | --: | --: | --: |
| records | 237 | 167 | 237 | 170 |
| size_10MB | 233 | 164 | 235 | 166 |
| canada | 245 | 193 | 246 | 189 |

| `read-typed` | vector-routines-lean-document : vector-routines-document | streaming-document : vector-routines-document | streaming-lean-document : vector-routines-document | streaming-lean-document : core | fastest : streaming-lean-document |
| --- | --: | --: | --: | --: | --: |
| records | 0.703 | 1.00 | 0.715 |  |  |
| size_10MB | 0.702 | 1.01 | 0.713 |  |  |
| canada | 0.789 | 1.00 | 0.773 |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:vector-routines-document | ours:vector-routines-lean-document | ours:streaming-document | ours:streaming-lean-document |
| --- | --: | --: | --: | --: |
| records | 383 | 390 | 383 | 391 |
| size_10MB | 372 | 378 | 372 | 380 |
| canada | 345 | 247 | 342 | 246 |

| `write-typed` | vector-routines-lean-document : vector-routines-document | streaming-document : vector-routines-document | streaming-lean-document : vector-routines-document | streaming-lean-document : core | fastest : streaming-lean-document |
| --- | --: | --: | --: | --: | --: |
| records | 1.02 | 1.00 | 1.02 |  |  |
| size_10MB | 1.02 | 1.00 | 1.02 |  |  |
| canada | 0.716 | 0.992 | 0.714 |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| size_10MB | 101,870 | 0 | 93,590 |
| canada | 208 | 0 | 110,918 |

### Instructions for each byte of text

|  | ours:vector-routines-document | ours:vector-routines-lean-document | ours:streaming-document | ours:streaming-lean-document |
| --- | --: | --: | --: | --: |
| records, read-typed | 32.1 | 45.2 | 32.1 | 45.2 |
| records, write-typed | 17.8 | 18.0 | 17.8 | 18.0 |
| size_10MB, read-typed | 32.3 | 45.5 | 32.3 | 45.5 |
| size_10MB, write-typed | 17.8 | 18.0 | 17.8 | 18.0 |
| canada, read-typed | 33.1 | 51.8 | 33.1 | 51.8 |
| canada, write-typed | 22.3 | 35.6 | 22.3 | 35.6 |

### Cycles for each byte of text

|  | ours:vector-routines-document | ours:vector-routines-lean-document | ours:streaming-document | ours:streaming-lean-document |
| --- | --: | --: | --: | --: |
| records, read-typed | 8.86 | 13.0 | 9.06 | 12.6 |
| records, write-typed | 5.74 | 5.32 | 5.41 | 5.33 |
| size_10MB, read-typed | 8.92 | 12.8 | 8.84 | 12.5 |
| size_10MB, write-typed | 5.57 | 5.52 | 5.68 | 5.52 |
| canada, read-typed | 8.53 | 10.8 | 8.51 | 11.0 |
| canada, write-typed | 6.07 | 8.40 | 6.09 | 8.45 |
