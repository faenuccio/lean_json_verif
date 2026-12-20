# Benchmark results: final-3-members-no-tree-document (final run)

Started 2026-12-20T23:06:36+01:00, finished 2026-12-20T23:09:03+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-members-no-tree-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:members-no-tree-document
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 242 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 9 texts equal; 11 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 1 of 20 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 20.
* Processes measured: 100; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.1).
* Frequency while measuring: 2091 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:members-no-tree-document | leanprover/lean4:v4.37.0 | `a9734cd281` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:members-no-tree-document |
| --- | --: |
| texts_short | 168 |
| records | 100 |
| orders | 111 |
| products | 128 |
| events | 143 |
| documents_100k | 79.8 |
| size_1KB | 98.7 |
| size_100KB | 101 |
| size_10MB | 98.3 ~ |
| canada | 151 |

### `write-typed`: write a value of a given type

| MB/s | ours:members-no-tree-document |
| --- | --: |
| texts_short | 573 |
| records | 395 |
| orders | 434 |
| products | 413 |
| events | 561 |
| documents_100k | 292 |
| size_1KB | 502 |
| size_100KB | 425 |
| size_10MB | 383 |
| canada | 218 |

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

### Instructions for each byte of text

|  | ours:members-no-tree-document |
| --- | --: |
| texts_short, read-typed | 44.1 |
| texts_short, write-typed | 9.82 |
| records, read-typed | 84.4 |
| records, write-typed | 18.0 |
| orders, read-typed | 71.3 |
| orders, write-typed | 14.6 |
| products, read-typed | 64.7 |
| products, write-typed | 16.8 |
| events, read-typed | 60.0 |
| events, write-typed | 12.7 |
| documents_100k, read-typed | 91.8 |
| documents_100k, write-typed | 23.4 |
| size_1KB, read-typed | 88.7 |
| size_1KB, write-typed | 19.2 |
| size_100KB, read-typed | 85.0 |
| size_100KB, write-typed | 18.0 |
| size_10MB, read-typed | 84.9 |
| size_10MB, write-typed | 18.0 |
| canada, read-typed | 70.5 |
| canada, write-typed | 41.0 |

### Cycles for each byte of text

|  | ours:members-no-tree-document |
| --- | --: |
| texts_short, read-typed | 12.5 |
| texts_short, write-typed | 3.65 |
| records, read-typed | 21.0 |
| records, write-typed | 5.35 |
| orders, read-typed | 19.4 |
| orders, write-typed | 4.83 |
| products, read-typed | 16.5 |
| products, write-typed | 5.04 |
| events, read-typed | 14.6 |
| events, write-typed | 3.66 |
| documents_100k, read-typed | 26.2 |
| documents_100k, write-typed | 7.09 |
| size_1KB, read-typed | 21.0 |
| size_1KB, write-typed | 4.13 |
| size_100KB, read-typed | 20.7 |
| size_100KB, write-typed | 5.01 |
| size_10MB, read-typed | 21.2 |
| size_10MB, write-typed | 5.48 |
| canada, read-typed | 13.9 |
| canada, write-typed | 9.76 |
