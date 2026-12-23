# Benchmark results: final-4-vector-routines-tree (final run)

Started 2026-12-23T08:41:14+01:00, finished 2026-12-23T08:47:09+01:00. Suite at commit `74f50b308d43e918`.

Measured by:

```
bench/bench.py run --final --name final-4-vector-routines-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:vector-routines-tree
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
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2086 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:vector-routines-tree | leanprover/lean4:v4.37.0 | `f1de379f81` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:vector-routines-tree |
| --- | --: |
| strings_plain | 6428 |
| strings_escapes | 75.4 |
| strings_unicode_escapes | 138 |
| strings_non_ascii | 2234 |
| texts_lines | 327 |
| texts_french | 2326 |
| texts_short | 280 |
| whitespace | 807 |
| small_containers | 48.6 |
| array_flat | 193 |
| object_flat | 139 |
| records | 149 |
| nested_100 | 47.2 |
| integers | 90.9 |
| decimals_17 | 221 |
| exponents | 112 |
| orders | 140 |
| products | 184 |
| events | 187 |
| documents_100k | 82.9 |
| size_1KB | 143 |
| size_100KB | 155 |
| size_10MB | 143 |
| twitter | 401 |
| citm_catalog | 539 |
| canada | 185 |
| twitterescaped | 213 |
| gsoc-2018 | 559 |
| poet | 774 |
| lottie | 89.3 |
| github_events | 370 |

### `write`: write a tree compactly

| MB/s | ours:vector-routines-tree |
| --- | --: |
| strings_plain | 5037 |
| strings_escapes | 182 |
| strings_unicode_escapes | 7836 |
| strings_non_ascii | 2942 |
| texts_lines | 668 |
| texts_french | 3364 |
| texts_short | 500 |
| whitespace | 1703 |
| small_containers | 88.5 |
| array_flat | 213 |
| object_flat | 522 |
| records | 277 |
| nested_100 | 95.4 |
| integers | 160 |
| decimals_17 | 450 |
| exponents | 83.1 |
| orders | 345 |
| products | 376 |
| events | 449 |
| documents_100k | 220 |
| size_1KB | 321 |
| size_100KB | 296 |
| size_10MB | 276 |
| twitter | 1004 |
| citm_catalog | 1313 |
| canada | 430 |
| twitterescaped | 892 |
| gsoc-2018 | 1376 |
| poet | 1746 |
| lottie | 209 |
| github_events | 1132 |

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

|  | ours:vector-routines-tree |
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

| bytes per byte | ours:vector-routines-tree |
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
| array_flat | 6.32 |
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

|  | ours:vector-routines-tree |
| --- | --: |
| strings_plain | 2.08 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.38 |
| texts_lines | 1.07 |
| texts_french | 1.41 |
| texts_short | 1.14 |
| whitespace | 1.37 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.15 |
| records | 1.14 |
| nested_100 | 1.09 |
| integers | 1.10 |
| decimals_17 | 1.11 |
| exponents | 1.07 |
| orders | 1.08 |
| products | 1.09 |
| events | 1.16 |
| documents_100k | 1.00 |
| size_1KB | 4.67 |
| size_100KB | 1.12 |
| size_10MB | 1.06 |
| twitter | 1.33 |
| citm_catalog | 1.04 |
| canada | 1.13 |
| twitterescaped | 1.24 |
| gsoc-2018 | 1.18 |
| poet | 1.36 |
| lottie | 1.16 |
| github_events | 1.75 |

### Instructions for each byte of text

|  | ours:vector-routines-tree |
| --- | --: |
| strings_plain, read | 1.53 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 52.4 |
| strings_escapes, write | 24.3 |
| strings_unicode_escapes, read | 42.5 |
| strings_unicode_escapes, write | 0.851 |
| strings_non_ascii, read | 3.09 |
| strings_non_ascii, write | 1.66 |
| texts_lines, read | 18.4 |
| texts_lines, write | 7.09 |
| texts_french, read | 2.94 |
| texts_french, write | 1.64 |
| texts_short, read | 24.8 |
| texts_short, write | 10.7 |
| whitespace, read | 6.86 |
| whitespace, write | 3.18 |
| small_containers, read | 135 |
| small_containers, write | 76.7 |
| array_flat, read | 27.2 |
| array_flat, write | 21.6 |
| object_flat, read | 68.7 |
| object_flat, write | 21.5 |
| records, read | 54.3 |
| records, write | 29.4 |
| nested_100, read | 199 |
| nested_100, write | 66.8 |
| integers, read | 87.3 |
| integers, write | 48.8 |
| decimals_17, read | 39.9 |
| decimals_17, write | 19.9 |
| exponents, read | 64.2 |
| exponents, write | 95.1 |
| orders, read | 48.0 |
| orders, write | 22.2 |
| products, read | 40.7 |
| products, write | 21.6 |
| events, read | 41.0 |
| events, write | 19.1 |
| documents_100k, read | 87.4 |
| documents_100k, write | 35.3 |
| size_1KB, read | 60.6 |
| size_1KB, write | 31.7 |
| size_100KB, read | 53.4 |
| size_100KB, write | 29.6 |
| size_10MB, read | 54.6 |
| size_10MB, write | 29.5 |
| twitter, read | 21.2 |
| twitter, write | 9.79 |
| citm_catalog, read | 17.9 |
| citm_catalog, write | 8.15 |
| canada, read | 50.5 |
| canada, write | 25.2 |
| twitterescaped, read | 35.3 |
| twitterescaped, write | 11.0 |
| gsoc-2018, read | 13.5 |
| gsoc-2018, write | 5.00 |
| poet, read | 11.5 |
| poet, write | 4.61 |
| lottie, read | 93.7 |
| lottie, write | 47.5 |
| github_events, read | 22.8 |
| github_events, write | 8.78 |

### Cycles for each byte of text

|  | ours:vector-routines-tree |
| --- | --: |
| strings_plain, read | 0.326 |
| strings_plain, write | 0.415 |
| strings_escapes, read | 27.8 |
| strings_escapes, write | 11.4 |
| strings_unicode_escapes, read | 15.2 |
| strings_unicode_escapes, write | 0.270 |
| strings_non_ascii, read | 0.936 |
| strings_non_ascii, write | 0.715 |
| texts_lines, read | 6.41 |
| texts_lines, write | 3.10 |
| texts_french, read | 0.900 |
| texts_french, write | 0.626 |
| texts_short, read | 7.50 |
| texts_short, write | 4.18 |
| whitespace, read | 2.54 |
| whitespace, write | 1.22 |
| small_containers, read | 43.5 |
| small_containers, write | 23.4 |
| array_flat, read | 10.8 |
| array_flat, write | 9.71 |
| object_flat, read | 14.8 |
| object_flat, write | 3.98 |
| records, read | 14.0 |
| records, write | 7.77 |
| nested_100, read | 44.4 |
| nested_100, write | 22.1 |
| integers, read | 23.0 |
| integers, write | 13.0 |
| decimals_17, read | 9.43 |
| decimals_17, write | 4.67 |
| exponents, read | 18.7 |
| exponents, write | 25.2 |
| orders, read | 15.0 |
| orders, write | 6.08 |
| products, read | 11.3 |
| products, write | 5.54 |
| events, read | 11.1 |
| events, write | 4.83 |
| documents_100k, read | 25.4 |
| documents_100k, write | 9.57 |
| size_1KB, read | 18.0 |
| size_1KB, write | 6.57 |
| size_100KB, read | 13.5 |
| size_100KB, write | 7.05 |
| size_10MB, read | 14.7 |
| size_10MB, write | 7.65 |
| twitter, read | 5.23 |
| twitter, write | 2.08 |
| citm_catalog, read | 3.85 |
| citm_catalog, write | 1.61 |
| canada, read | 11.3 |
| canada, write | 4.86 |
| twitterescaped, read | 9.78 |
| twitterescaped, write | 2.28 |
| gsoc-2018, read | 3.74 |
| gsoc-2018, write | 1.52 |
| poet, read | 2.67 |
| poet, write | 1.20 |
| lottie, read | 23.2 |
| lottie, write | 9.94 |
| github_events, read | 5.69 |
| github_events, write | 1.86 |
