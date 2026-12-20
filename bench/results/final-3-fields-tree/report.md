# Benchmark results: final-3-fields-tree (final run)

Started 2026-12-20T19:50:25+01:00, finished 2026-12-20T19:56:40+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-fields-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:fields-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 245 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 31 texts equal; 31 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.3% typically; more than 5 % for 0 of 62 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 62.
* Processes measured: 310; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.1).
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:fields-tree | leanprover/lean4:v4.37.0 | `cf5224e86e` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:fields-tree |
| --- | --: |
| strings_plain | 319 |
| strings_escapes | 60.1 |
| strings_unicode_escapes | 91.4 |
| strings_non_ascii | 186 |
| texts_lines | 143 |
| texts_french | 139 |
| texts_short | 100 |
| whitespace | 385 |
| small_containers | 29.1 |
| array_flat | 87.9 |
| object_flat | 22.2 |
| records | 70.9 |
| nested_100 | 30.6 |
| integers | 61.1 |
| decimals_17 | 146 |
| exponents | 83.1 |
| orders | 77.7 |
| products | 85.1 |
| events | 87.4 |
| documents_100k | 47.7 |
| size_1KB | 67.5 |
| size_100KB | 72.5 |
| size_10MB | 68.7 |
| twitter | 123 |
| citm_catalog | 248 |
| canada | 125 |
| twitterescaped | 88.1 |
| gsoc-2018 | 169 |
| poet | 154 |
| lottie | 51.6 |
| github_events | 130 |

### `write`: write a tree compactly

| MB/s | ours:fields-tree |
| --- | --: |
| strings_plain | 366 |
| strings_escapes | 110 |
| strings_unicode_escapes | 893 |
| strings_non_ascii | 354 |
| texts_lines | 213 |
| texts_french | 359 |
| texts_short | 281 |
| whitespace | 1708 |
| small_containers | 88.3 |
| array_flat | 213 |
| object_flat | 368 |
| records | 238 |
| nested_100 | 94.8 |
| integers | 129 |
| decimals_17 | 178 |
| exponents | 78.8 |
| orders | 256 |
| products | 256 |
| events | 268 |
| documents_100k | 199 |
| size_1KB | 278 |
| size_100KB | 243 |
| size_10MB | 237 |
| twitter | 436 |
| citm_catalog | 948 |
| canada | 184 |
| twitterescaped | 389 |
| gsoc-2018 | 266 |
| poet | 373 |
| lottie | 178 |
| github_events | 380 |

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

|  | ours:fields-tree |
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

| bytes per byte | ours:fields-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.18 |
| texts_french | 3.18 |
| texts_short | 5.28 |
| whitespace | 5.28 |
| small_containers | 20.0 |
| array_flat | 12.6 |
| object_flat | 12.7 |
| records | 10.5 |
| nested_100 | 23.1 |
| integers | 16.8 |
| decimals_17 | 6.33 |
| exponents | 9.47 |
| orders | 7.38 |
| products | 6.32 |
| events | 7.41 |
| size_10MB | 6.93 |
| twitter | 3.42 |
| citm_catalog | 2.47 |
| canada | 7.48 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:fields-tree |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.05 |
| texts_lines | 1.04 |
| texts_french | 1.03 |
| texts_short | 1.05 |
| whitespace | 1.23 |
| small_containers | 1.08 |
| array_flat | 1.14 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.09 |
| integers | 1.13 |
| decimals_17 | 1.11 |
| exponents | 1.10 |
| orders | 1.08 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.00 |
| size_1KB | 3.02 |
| size_100KB | 1.49 |
| size_10MB | 1.06 |
| twitter | 1.01 |
| citm_catalog | 1.06 |
| canada | 1.14 |
| twitterescaped | 0.996 |
| gsoc-2018 | 1.07 |
| poet | 1.04 |
| lottie | 1.08 |
| github_events | 1.89 |

### Instructions for each byte of text

|  | ours:fields-tree |
| --- | --: |
| strings_plain, read | 37.8 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 77.8 |
| strings_escapes, write | 48.0 |
| strings_unicode_escapes, read | 68.2 |
| strings_unicode_escapes, write | 9.47 |
| strings_non_ascii, read | 45.5 |
| strings_non_ascii, write | 23.3 |
| texts_lines, read | 69.2 |
| texts_lines, write | 51.0 |
| texts_french, read | 39.3 |
| texts_french, write | 23.3 |
| texts_short, read | 74.1 |
| texts_short, write | 27.1 |
| whitespace, read | 16.4 |
| whitespace, write | 3.15 |
| small_containers, read | 228 |
| small_containers, write | 77.6 |
| array_flat, read | 54.9 |
| array_flat, write | 21.6 |
| object_flat, read | 240 |
| object_flat, write | 31.7 |
| records, read | 108 |
| records, write | 36.3 |
| nested_100, read | 292 |
| nested_100, write | 69.5 |
| integers, read | 131 |
| integers, write | 54.1 |
| decimals_17, read | 60.7 |
| decimals_17, write | 45.2 |
| exponents, read | 86.0 |
| exponents, write | 95.9 |
| orders, read | 93.4 |
| orders, write | 33.6 |
| products, read | 87.3 |
| products, write | 33.8 |
| events, read | 86.8 |
| events, write | 31.8 |
| documents_100k, read | 144 |
| documents_100k, write | 42.2 |
| size_1KB, read | 118 |
| size_1KB, write | 38.3 |
| size_100KB, read | 107 |
| size_100KB, write | 36.4 |
| size_10MB, read | 108 |
| size_10MB, write | 36.3 |
| twitter, read | 62.2 |
| twitter, write | 22.1 |
| citm_catalog, read | 38.4 |
| citm_catalog, write | 11.4 |
| canada, read | 72.3 |
| canada, write | 49.5 |
| twitterescaped, read | 82.4 |
| twitterescaped, write | 24.8 |
| gsoc-2018, read | 62.1 |
| gsoc-2018, write | 40.8 |
| poet, read | 58.7 |
| poet, write | 23.2 |
| lottie, read | 154 |
| lottie, write | 52.7 |
| github_events, read | 62.1 |
| github_events, write | 24.5 |

### Cycles for each byte of text

|  | ours:fields-tree |
| --- | --: |
| strings_plain, read | 6.48 |
| strings_plain, write | 5.72 |
| strings_escapes, read | 34.6 |
| strings_escapes, write | 18.9 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 2.35 |
| strings_non_ascii, read | 11.0 |
| strings_non_ascii, write | 5.92 |
| texts_lines, read | 15.2 |
| texts_lines, write | 9.84 |
| texts_french, read | 14.9 |
| texts_french, write | 5.82 |
| texts_short, read | 20.7 |
| texts_short, write | 7.46 |
| whitespace, read | 5.48 |
| whitespace, write | 1.21 |
| small_containers, read | 72.9 |
| small_containers, write | 23.5 |
| array_flat, read | 23.7 |
| array_flat, write | 9.71 |
| object_flat, read | 94.9 |
| object_flat, write | 5.64 |
| records, read | 29.7 |
| records, write | 8.77 |
| nested_100, read | 68.5 |
| nested_100, write | 22.4 |
| integers, read | 33.6 |
| integers, write | 15.9 |
| decimals_17, read | 14.3 |
| decimals_17, write | 11.9 |
| exponents, read | 25.0 |
| exponents, write | 26.2 |
| orders, read | 26.7 |
| orders, write | 8.18 |
| products, read | 24.5 |
| products, write | 8.11 |
| events, read | 23.8 |
| events, write | 7.82 |
| documents_100k, read | 43.8 |
| documents_100k, write | 10.4 |
| size_1KB, read | 31.0 |
| size_1KB, write | 7.34 |
| size_100KB, read | 29.0 |
| size_100KB, write | 8.41 |
| size_10MB, read | 30.2 |
| size_10MB, write | 8.90 |
| twitter, read | 17.1 |
| twitter, write | 4.87 |
| citm_catalog, read | 8.28 |
| citm_catalog, write | 2.19 |
| canada, read | 16.6 |
| canada, write | 11.1 |
| twitterescaped, read | 23.8 |
| twitterescaped, write | 5.39 |
| gsoc-2018, read | 12.2 |
| gsoc-2018, write | 7.83 |
| poet, read | 13.6 |
| poet, write | 5.55 |
| lottie, read | 40.5 |
| lottie, write | 12.1 |
| github_events, read | 16.2 |
| github_events, write | 5.51 |
