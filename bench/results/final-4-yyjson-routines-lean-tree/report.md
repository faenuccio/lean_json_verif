# Benchmark results: final-4-yyjson-routines-lean-tree (final run)

Started 2026-12-23T08:33:01+01:00, finished 2026-12-23T08:38:57+01:00. Suite at commit `74f50b308d43e918`.

Measured by:

```
bench/bench.py run --final --name final-4-yyjson-routines-lean-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:yyjson-routines-lean-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 245 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 31 texts equal; 31 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 62 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 62.
* Processes measured: 310; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2085 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:yyjson-routines-lean-tree | leanprover/lean4:v4.37.0 | `fe4913061b` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:yyjson-routines-lean-tree |
| --- | --: |
| strings_plain | 1460 |
| strings_escapes | 66.1 |
| strings_unicode_escapes | 89.2 |
| strings_non_ascii | 368 |
| texts_lines | 274 |
| texts_french | 285 |
| texts_short | 192 |
| whitespace | 831 |
| small_containers | 50.1 |
| array_flat | 195 |
| object_flat | 87.0 |
| records | 125 |
| nested_100 | 49.1 |
| integers | 92.9 |
| decimals_17 | 224 |
| exponents | 112 |
| orders | 117 |
| products | 148 |
| events | 149 |
| documents_100k | 67.7 |
| size_1KB | 118 |
| size_100KB | 131 |
| size_10MB | 121 |
| twitter | 272 |
| citm_catalog | 508 |
| canada | 192 |
| twitterescaped | 143 |
| gsoc-2018 | 365 |
| poet | 369 |
| lottie | 86.2 |
| github_events | 264 |

### `write`: write a tree compactly

| MB/s | ours:yyjson-routines-lean-tree |
| --- | --: |
| strings_plain | 4767 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7866 |
| strings_non_ascii | 2934 |
| texts_lines | 199 |
| texts_french | 3326 |
| texts_short | 504 |
| whitespace | 1666 |
| small_containers | 87.6 |
| array_flat | 205 |
| object_flat | 514 |
| records | 269 |
| nested_100 | 94.1 |
| integers | 160 |
| decimals_17 | 275 |
| exponents | 85.0 |
| orders | 329 |
| products | 356 |
| events | 413 |
| documents_100k | 218 |
| size_1KB | 311 |
| size_100KB | 285 |
| size_10MB | 267 |
| twitter | 754 |
| citm_catalog | 1244 |
| canada | 282 |
| twitterescaped | 670 |
| gsoc-2018 | 609 |
| poet | 1728 |
| lottie | 206 |
| github_events | 789 |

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

|  | ours:yyjson-routines-lean-tree |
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

| bytes per byte | ours:yyjson-routines-lean-tree |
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
| object_flat | 7.42 |
| records | 6.33 |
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

|  | ours:yyjson-routines-lean-tree |
| --- | --: |
| strings_plain | 1.23 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.06 |
| texts_french | 1.06 |
| texts_short | 1.09 |
| whitespace | 1.38 |
| small_containers | 1.07 |
| array_flat | 1.18 |
| object_flat | 1.10 |
| records | 1.13 |
| nested_100 | 1.11 |
| integers | 1.10 |
| decimals_17 | 1.11 |
| exponents | 1.06 |
| orders | 1.06 |
| products | 1.08 |
| events | 1.13 |
| documents_100k | 1.00 |
| size_1KB | 3.73 |
| size_100KB | 1.11 |
| size_10MB | 1.06 |
| twitter | 1.24 |
| citm_catalog | 1.04 |
| canada | 1.13 |
| twitterescaped | 1.15 |
| gsoc-2018 | 1.12 |
| poet | 1.17 |
| lottie | 1.15 |
| github_events | 1.52 |

### Instructions for each byte of text

|  | ours:yyjson-routines-lean-tree |
| --- | --: |
| strings_plain, read | 9.96 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 64.0 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 69.1 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 23.2 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 27.4 |
| texts_lines, write | 52.5 |
| texts_french, read | 15.2 |
| texts_french, write | 1.65 |
| texts_short, read | 39.7 |
| texts_short, write | 11.0 |
| whitespace, read | 6.86 |
| whitespace, write | 3.18 |
| small_containers, read | 135 |
| small_containers, write | 77.2 |
| array_flat, read | 26.6 |
| array_flat, write | 21.6 |
| object_flat, read | 96.7 |
| object_flat, write | 22.1 |
| records, read | 65.4 |
| records, write | 30.0 |
| nested_100, read | 198 |
| nested_100, write | 67.7 |
| integers, read | 87.5 |
| integers, write | 48.8 |
| decimals_17, read | 40.1 |
| decimals_17, write | 35.7 |
| exponents, read | 64.8 |
| exponents, write | 95.2 |
| orders, read | 60.1 |
| orders, write | 23.8 |
| products, read | 52.0 |
| products, write | 24.1 |
| events, read | 52.2 |
| events, write | 21.3 |
| documents_100k, read | 107 |
| documents_100k, write | 35.9 |
| size_1KB, read | 72.4 |
| size_1KB, write | 32.3 |
| size_100KB, read | 64.5 |
| size_100KB, write | 30.2 |
| size_10MB, read | 65.7 |
| size_10MB, write | 30.1 |
| twitter, read | 32.7 |
| twitter, write | 12.7 |
| citm_catalog, read | 20.4 |
| citm_catalog, write | 8.96 |
| canada, read | 50.8 |
| canada, write | 40.6 |
| twitterescaped, read | 53.8 |
| twitterescaped, write | 14.2 |
| gsoc-2018, read | 25.9 |
| gsoc-2018, write | 15.3 |
| poet, read | 27.8 |
| poet, write | 4.71 |
| lottie, read | 98.3 |
| lottie, write | 48.5 |
| github_events, read | 32.3 |
| github_events, write | 13.1 |

### Cycles for each byte of text

|  | ours:yyjson-routines-lean-tree |
| --- | --: |
| strings_plain, read | 1.43 |
| strings_plain, write | 0.437 |
| strings_escapes, read | 31.6 |
| strings_escapes, write | 19.5 |
| strings_unicode_escapes, read | 23.5 |
| strings_unicode_escapes, write | 0.269 |
| strings_non_ascii, read | 5.68 |
| strings_non_ascii, write | 0.714 |
| texts_lines, read | 7.64 |
| texts_lines, write | 10.5 |
| texts_french, read | 7.33 |
| texts_french, write | 0.634 |
| texts_short, read | 10.7 |
| texts_short, write | 4.16 |
| whitespace, read | 2.51 |
| whitespace, write | 1.32 |
| small_containers, read | 41.7 |
| small_containers, write | 24.1 |
| array_flat, read | 10.7 |
| array_flat, write | 10.2 |
| object_flat, read | 23.8 |
| object_flat, write | 4.04 |
| records, read | 16.8 |
| records, write | 7.66 |
| nested_100, read | 42.9 |
| nested_100, write | 22.3 |
| integers, read | 22.5 |
| integers, write | 12.9 |
| decimals_17, read | 9.42 |
| decimals_17, write | 7.66 |
| exponents, read | 18.9 |
| exponents, write | 24.4 |
| orders, read | 17.8 |
| orders, write | 6.26 |
| products, read | 14.1 |
| products, write | 5.87 |
| events, read | 14.0 |
| events, write | 5.12 |
| documents_100k, read | 31.3 |
| documents_100k, write | 9.54 |
| size_1KB, read | 17.9 |
| size_1KB, write | 6.70 |
| size_100KB, read | 16.0 |
| size_100KB, write | 7.43 |
| size_10MB, read | 17.5 |
| size_10MB, write | 7.90 |
| twitter, read | 7.77 |
| twitter, write | 2.81 |
| citm_catalog, read | 4.11 |
| citm_catalog, write | 1.71 |
| canada, read | 11.0 |
| canada, write | 7.42 |
| twitterescaped, read | 14.5 |
| twitterescaped, write | 3.13 |
| gsoc-2018, read | 5.79 |
| gsoc-2018, write | 3.43 |
| poet, read | 5.64 |
| poet, write | 1.20 |
| lottie, read | 24.5 |
| lottie, write | 10.0 |
| github_events, read | 7.87 |
| github_events, write | 2.66 |
