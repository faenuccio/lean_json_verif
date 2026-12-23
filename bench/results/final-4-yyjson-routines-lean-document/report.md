# Benchmark results: final-4-yyjson-routines-lean-document (final run)

Started 2026-12-23T08:38:58+01:00, finished 2026-12-23T08:41:13+01:00. Suite at commit `74f50b308d43e918`.

Measured by:

```
bench/bench.py run --final --name final-4-yyjson-routines-lean-document --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read-typed write-typed --libraries ours:yyjson-routines-lean-document
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 243 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 9 texts equal; 11 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.1% typically; more than 5 % for 0 of 20 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 20.
* Processes measured: 100; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2099 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:yyjson-routines-lean-document | leanprover/lean4:v4.37.0 | `fe4913061b` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:yyjson-routines-lean-document |
| --- | --: |
| texts_short | 208 |
| records | 169 |
| orders | 112 |
| products | 128 |
| events | 142 |
| documents_100k | 137 |
| size_1KB | 184 |
| size_100KB | 176 |
| size_10MB | 166 |
| canada | 198 |

### `write-typed`: write a value of a given type

| MB/s | ours:yyjson-routines-lean-document |
| --- | --: |
| texts_short | 580 |
| records | 386 |
| orders | 446 |
| products | 436 |
| events | 616 |
| documents_100k | 291 |
| size_1KB | 497 |
| size_100KB | 424 |
| size_10MB | 374 |
| canada | 246 |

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

|  | ours:yyjson-routines-lean-document |
| --- | --: |
| texts_short, read-typed | 32.8 |
| texts_short, write-typed | 9.82 |
| records, read-typed | 45.2 |
| records, write-typed | 18.0 |
| orders, read-typed | 71.1 |
| orders, write-typed | 14.4 |
| products, read-typed | 64.5 |
| products, write-typed | 16.3 |
| events, read-typed | 60.0 |
| events, write-typed | 12.2 |
| documents_100k, read-typed | 51.6 |
| documents_100k, write-typed | 23.4 |
| size_1KB, read-typed | 46.6 |
| size_1KB, write-typed | 19.2 |
| size_100KB, read-typed | 45.3 |
| size_100KB, write-typed | 18.0 |
| size_10MB, read-typed | 45.5 |
| size_10MB, write-typed | 18.0 |
| canada, read-typed | 51.8 |
| canada, write-typed | 35.6 |

### Cycles for each byte of text

|  | ours:yyjson-routines-lean-document |
| --- | --: |
| texts_short, read-typed | 10.2 |
| texts_short, write-typed | 3.60 |
| records, read-typed | 12.4 |
| records, write-typed | 5.43 |
| orders, read-typed | 18.6 |
| orders, write-typed | 4.76 |
| products, read-typed | 16.4 |
| products, write-typed | 4.43 |
| events, read-typed | 14.9 |
| events, write-typed | 3.49 |
| documents_100k, read-typed | 15.3 |
| documents_100k, write-typed | 7.17 |
| size_1KB, read-typed | 14.4 |
| size_1KB, write-typed | 4.20 |
| size_100KB, read-typed | 12.0 |
| size_100KB, write-typed | 4.97 |
| size_10MB, read-typed | 12.6 |
| size_10MB, write-typed | 5.63 |
| canada, read-typed | 10.5 |
| canada, write-typed | 8.53 |
