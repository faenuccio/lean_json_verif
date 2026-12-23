# Benchmark results: final-4-yyjson-routines-tree (final run)

Started 2026-12-23T08:24:50+01:00, finished 2026-12-23T08:30:43+01:00. Suite at commit `74f50b308d43e918`.

Measured by:

```
bench/bench.py run --final --name final-4-yyjson-routines-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:yyjson-routines-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 245 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 31 texts equal; 31 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.3% typically; more than 5 % for 0 of 62 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 62.
* Processes measured: 310; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.5).
* Frequency while measuring: 2086 to 2100 MHz, median 2100. Temperature: 22 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:yyjson-routines-tree | leanprover/lean4:v4.37.0 | `fe4913061b` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain | 3338 |
| strings_escapes | 66.1 |
| strings_unicode_escapes | 89.1 |
| strings_non_ascii | 386 |
| texts_lines | 276 |
| texts_french | 418 |
| texts_short | 275 |
| whitespace | 828 |
| small_containers | 48.3 |
| array_flat | 193 |
| object_flat | 140 |
| records | 151 |
| nested_100 | 47.7 |
| integers | 89.3 |
| decimals_17 | 230 |
| exponents | 114 |
| orders | 141 |
| products | 186 |
| events | 185 |
| documents_100k | 88.0 |
| size_1KB | 148 |
| size_100KB | 159 |
| size_10MB | 146 |
| twitter | 338 |
| citm_catalog | 566 |
| canada | 193 |
| twitterescaped | 161 |
| gsoc-2018 | 414 |
| poet | 400 |
| lottie | 90.9 |
| github_events | 366 |

### `write`: write a tree compactly

| MB/s | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain | 5038 |
| strings_escapes | 180 |
| strings_unicode_escapes | 7936 |
| strings_non_ascii | 3008 |
| texts_lines | 656 |
| texts_french | 3435 |
| texts_short | 501 |
| whitespace | 1664 |
| small_containers | 87.6 |
| array_flat | 209 |
| object_flat | 515 |
| records | 272 |
| nested_100 | 94.7 |
| integers | 159 |
| decimals_17 | 452 |
| exponents | 84.9 |
| orders | 346 |
| products | 384 |
| events | 445 |
| documents_100k | 217 |
| size_1KB | 313 |
| size_100KB | 287 |
| size_10MB | 271 |
| twitter | 998 |
| citm_catalog | 1309 |
| canada | 428 |
| twitterescaped | 880 |
| gsoc-2018 | 1319 |
| poet | 1734 |
| lottie | 206 |
| github_events | 1141 |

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

|  | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain | 1.00 |
| strings_escapes | 0.98 |
| strings_unicode_escapes | 0.40 |
| strings_non_ascii | 1.00 |
| texts_lines | 1.00 |
| texts_french | 1.00 |
| texts_short | 1.00 |
| whitespace | 0.09 |
| small_containers | 1.00 |
| array_flat | 1.00 |
| object_flat | 1.00 |
| records | 1.00 |
| nested_100 | 1.00 |
| integers | 1.00 |
| decimals_17 | 1.00 |
| exponents | 1.06 |
| orders | 1.00 |
| products | 1.00 |
| events | 1.00 |
| documents_100k | 0.99 |
| size_1KB | 1.00 |
| size_100KB | 1.00 |
| size_10MB | 1.00 |
| twitter | 0.74 |
| citm_catalog | 0.29 |
| canada | 1.00 |
| twitterescaped | 0.83 |
| gsoc-2018 | 0.92 |
| poet | 0.94 |
| lottie | 1.00 |
| github_events | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain | 1.08 |
| strings_escapes | 1.08 |
| strings_unicode_escapes | 1.08 |
| strings_non_ascii | 1.08 |
| texts_lines | 1.08 |
| texts_french | 1.08 |
| texts_short | 3.18 |
| whitespace | 3.18 |
| small_containers | 8.42 |
| array_flat | 6.33 |
| object_flat | 7.41 |
| records | 6.32 |
| nested_100 | 14.7 |
| integers | 7.37 |
| decimals_17 | 3.18 |
| exponents | 4.23 |
| orders | 3.18 |
| products | 3.18 |
| events | 5.28 |
| size_10MB | 3.99 |
| twitter | 3.42 |
| citm_catalog | 0.0379 |
| canada | 4.69 |
| twitterescaped | 3.85 |
| gsoc-2018 | 1.91 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain | 1.51 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.06 |
| texts_french | 1.08 |
| texts_short | 1.13 |
| whitespace | 1.38 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.15 |
| records | 1.14 |
| nested_100 | 1.10 |
| integers | 1.09 |
| decimals_17 | 1.11 |
| exponents | 1.06 |
| orders | 1.08 |
| products | 1.09 |
| events | 1.14 |
| documents_100k | 1.00 |
| size_1KB | 4.36 |
| size_100KB | 1.11 |
| size_10MB | 1.07 |
| twitter | 1.28 |
| citm_catalog | 1.04 |
| canada | 1.14 |
| twitterescaped | 1.16 |
| gsoc-2018 | 1.13 |
| poet | 1.18 |
| lottie | 1.17 |
| github_events | 1.77 |

### Instructions for each byte of text

|  | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain, read | 3.09 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 64.0 |
| strings_escapes, write | 24.3 |
| strings_unicode_escapes, read | 69.1 |
| strings_unicode_escapes, write | 0.851 |
| strings_non_ascii, read | 22.5 |
| strings_non_ascii, write | 1.66 |
| texts_lines, read | 27.4 |
| texts_lines, write | 7.09 |
| texts_french, read | 13.1 |
| texts_french, write | 1.64 |
| texts_short, read | 24.8 |
| texts_short, write | 10.7 |
| whitespace, read | 6.86 |
| whitespace, write | 3.18 |
| small_containers, read | 135 |
| small_containers, write | 76.7 |
| array_flat, read | 27.2 |
| array_flat, write | 21.6 |
| object_flat, read | 64.7 |
| object_flat, write | 21.5 |
| records, read | 53.0 |
| records, write | 29.4 |
| nested_100, read | 199 |
| nested_100, write | 66.8 |
| integers, read | 87.3 |
| integers, write | 48.8 |
| decimals_17, read | 39.9 |
| decimals_17, write | 19.9 |
| exponents, read | 64.2 |
| exponents, write | 95.1 |
| orders, read | 47.9 |
| orders, write | 22.2 |
| products, read | 40.6 |
| products, write | 21.6 |
| events, read | 41.4 |
| events, write | 19.1 |
| documents_100k, read | 83.5 |
| documents_100k, write | 35.3 |
| size_1KB, read | 59.1 |
| size_1KB, write | 31.7 |
| size_100KB, read | 52.2 |
| size_100KB, write | 29.6 |
| size_10MB, read | 53.3 |
| size_10MB, write | 29.5 |
| twitter, read | 25.3 |
| twitter, write | 9.79 |
| citm_catalog, read | 17.9 |
| citm_catalog, write | 8.15 |
| canada, read | 50.5 |
| canada, write | 25.2 |
| twitterescaped, read | 45.9 |
| twitterescaped, write | 11.0 |
| gsoc-2018, read | 22.5 |
| gsoc-2018, write | 5.00 |
| poet, read | 25.2 |
| poet, write | 4.61 |
| lottie, read | 93.2 |
| lottie, write | 47.5 |
| github_events, read | 23.7 |
| github_events, write | 8.78 |

### Cycles for each byte of text

|  | ours:yyjson-routines-tree |
| --- | --: |
| strings_plain, read | 0.627 |
| strings_plain, write | 0.414 |
| strings_escapes, read | 31.6 |
| strings_escapes, write | 11.7 |
| strings_unicode_escapes, read | 23.6 |
| strings_unicode_escapes, write | 0.265 |
| strings_non_ascii, read | 5.43 |
| strings_non_ascii, write | 0.694 |
| texts_lines, read | 7.54 |
| texts_lines, write | 3.29 |
| texts_french, read | 5.01 |
| texts_french, write | 0.609 |
| texts_short, read | 7.84 |
| texts_short, write | 4.19 |
| whitespace, read | 2.54 |
| whitespace, write | 1.23 |
| small_containers, read | 43.2 |
| small_containers, write | 24.0 |
| array_flat, read | 10.8 |
| array_flat, write | 10.1 |
| object_flat, read | 14.8 |
| object_flat, write | 4.03 |
| records, read | 13.7 |
| records, write | 7.83 |
| nested_100, read | 44.4 |
| nested_100, write | 21.8 |
| integers, read | 23.7 |
| integers, write | 13.2 |
| decimals_17, read | 9.14 |
| decimals_17, write | 4.60 |
| exponents, read | 18.3 |
| exponents, write | 22.8 |
| orders, read | 15.0 |
| orders, write | 6.12 |
| products, read | 11.4 |
| products, write | 5.37 |
| events, read | 11.3 |
| events, write | 4.72 |
| documents_100k, read | 23.7 |
| documents_100k, write | 9.45 |
| size_1KB, read | 14.0 |
| size_1KB, write | 7.66 |
| size_100KB, read | 13.1 |
| size_100KB, write | 7.35 |
| size_10MB, read | 14.4 |
| size_10MB, write | 7.77 |
| twitter, read | 6.22 |
| twitter, write | 2.10 |
| citm_catalog, read | 3.72 |
| citm_catalog, write | 1.60 |
| canada, read | 10.8 |
| canada, write | 4.89 |
| twitterescaped, read | 13.0 |
| twitterescaped, write | 2.35 |
| gsoc-2018, read | 5.04 |
| gsoc-2018, write | 1.60 |
| poet, read | 5.25 |
| poet, write | 1.21 |
| lottie, read | 23.1 |
| lottie, write | 10.3 |
| github_events, read | 5.70 |
| github_events, write | 1.85 |
