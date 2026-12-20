# Benchmark results: final-2-half-index-tree (final run)

Started 2026-12-20T17:23:26+01:00, finished 2026-12-20T17:29:37+01:00. Suite at commit `780f92a1d00d85ab`.

Measured by:

```
bench/bench.py run --final --name final-2-half-index-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:half-index-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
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
* Frequency while measuring: 2082 to 2100 MHz, median 2100. Temperature: 24 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:half-index-tree | leanprover/lean4:v4.37.0 | `9d112f69f2` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:half-index-tree |
| --- | --: |
| strings_plain | 301 |
| strings_escapes | 58.6 |
| strings_unicode_escapes | 90.6 |
| strings_non_ascii | 186 |
| texts_lines | 143 |
| texts_french | 140 |
| texts_short | 101 |
| whitespace | 414 |
| small_containers | 29.5 |
| array_flat | 96.0 |
| object_flat | 22.4 |
| records | 71.9 |
| nested_100 | 31.2 |
| integers | 64.7 |
| decimals_17 | 160 |
| exponents | 89.3 |
| orders | 78.1 |
| products | 86.5 |
| events | 89.2 |
| documents_100k | 47.7 |
| size_1KB | 68.4 |
| size_100KB | 73.2 |
| size_10MB | 69.9 |
| twitter | 133 |
| citm_catalog | 267 |
| canada | 130 |
| twitterescaped | 97.5 |
| gsoc-2018 | 170 |
| poet | 163 |
| lottie | 53.2 |
| github_events | 137 |

### `write`: write a tree compactly

| MB/s | ours:half-index-tree |
| --- | --: |
| strings_plain | 370 |
| strings_escapes | 108 |
| strings_unicode_escapes | 901 |
| strings_non_ascii | 357 |
| texts_lines | 208 |
| texts_french | 362 |
| texts_short | 276 |
| whitespace | 1706 |
| small_containers | 88.2 |
| array_flat | 212 |
| object_flat | 337 |
| records | 232 |
| nested_100 | 94.2 |
| integers | 134 |
| decimals_17 | 180 |
| exponents | 81.1 |
| orders | 249 |
| products | 252 |
| events | 262 |
| documents_100k | 197 |
| size_1KB | 265 |
| size_100KB | 241 |
| size_10MB | 231 |
| twitter | 427 |
| citm_catalog | 921 |
| canada | 185 |
| twitterescaped | 379 |
| gsoc-2018 | 265 |
| poet | 367 |
| lottie | 178 |
| github_events | 372 |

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

|  | ours:half-index-tree |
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

| bytes per byte | ours:half-index-tree |
| --- | --: |
| strings_plain | 2.16 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.18 |
| texts_french | 3.18 |
| texts_short | 5.31 |
| whitespace | 5.28 |
| small_containers | 16.8 |
| array_flat | 10.5 |
| object_flat | 11.6 |
| records | 9.47 |
| nested_100 | 21.0 |
| integers | 14.7 |
| decimals_17 | 5.28 |
| exponents | 8.46 |
| orders | 6.33 |
| products | 5.28 |
| events | 6.33 |
| size_10MB | 5.88 |
| twitter | 3.42 |
| citm_catalog | 2.50 |
| canada | 6.55 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.01 |

### The first call of `read` in a process, in times of a later one

|  | ours:half-index-tree |
| --- | --: |
| strings_plain | 1.05 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.05 |
| texts_french | 1.04 |
| texts_short | 1.07 |
| whitespace | 1.24 |
| small_containers | 1.08 |
| array_flat | 1.12 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.10 |
| exponents | 1.09 |
| orders | 1.06 |
| products | 1.05 |
| events | 1.07 |
| documents_100k | 1.01 |
| size_1KB | 2.99 |
| size_100KB | 1.49 |
| size_10MB | 1.05 |
| twitter | 1.07 |
| citm_catalog | 1.07 |
| canada | 1.12 |
| twitterescaped | 1.08 |
| gsoc-2018 | 1.08 |
| poet | 1.07 |
| lottie | 1.09 |
| github_events | 1.30 |

### Instructions for each byte of text

|  | ours:half-index-tree |
| --- | --: |
| strings_plain, read | 37.8 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 77.8 |
| strings_escapes, write | 48.0 |
| strings_unicode_escapes, read | 68.1 |
| strings_unicode_escapes, write | 9.47 |
| strings_non_ascii, read | 45.4 |
| strings_non_ascii, write | 23.3 |
| texts_lines, read | 69.2 |
| texts_lines, write | 51.0 |
| texts_french, read | 39.2 |
| texts_french, write | 23.3 |
| texts_short, read | 72.6 |
| texts_short, write | 27.1 |
| whitespace, read | 14.6 |
| whitespace, write | 3.15 |
| small_containers, read | 227 |
| small_containers, write | 77.6 |
| array_flat, read | 47.2 |
| array_flat, write | 21.6 |
| object_flat, read | 241 |
| object_flat, write | 31.7 |
| records, read | 107 |
| records, write | 36.3 |
| nested_100, read | 294 |
| nested_100, write | 69.5 |
| integers, read | 128 |
| integers, write | 54.1 |
| decimals_17, read | 57.4 |
| decimals_17, write | 45.2 |
| exponents, read | 84.4 |
| exponents, write | 95.9 |
| orders, read | 93.4 |
| orders, write | 33.6 |
| products, read | 87.2 |
| products, write | 33.8 |
| events, read | 87.0 |
| events, write | 31.8 |
| documents_100k, read | 143 |
| documents_100k, write | 42.2 |
| size_1KB, read | 118 |
| size_1KB, write | 38.3 |
| size_100KB, read | 106 |
| size_100KB, write | 36.4 |
| size_10MB, read | 108 |
| size_10MB, write | 36.3 |
| twitter, read | 60.0 |
| twitter, write | 22.1 |
| citm_catalog, read | 36.6 |
| citm_catalog, write | 11.4 |
| canada, read | 71.7 |
| canada, write | 49.5 |
| twitterescaped, read | 79.9 |
| twitterescaped, write | 24.8 |
| gsoc-2018, read | 61.6 |
| gsoc-2018, write | 40.8 |
| poet, read | 58.0 |
| poet, write | 23.2 |
| lottie, read | 153 |
| lottie, write | 52.7 |
| github_events, read | 60.5 |
| github_events, write | 24.5 |

### Cycles for each byte of text

|  | ours:half-index-tree |
| --- | --: |
| strings_plain, read | 7.42 |
| strings_plain, write | 5.64 |
| strings_escapes, read | 36.8 |
| strings_escapes, write | 19.1 |
| strings_unicode_escapes, read | 23.3 |
| strings_unicode_escapes, write | 2.34 |
| strings_non_ascii, read | 11.2 |
| strings_non_ascii, write | 5.91 |
| texts_lines, read | 14.7 |
| texts_lines, write | 10.0 |
| texts_french, read | 15.1 |
| texts_french, write | 5.83 |
| texts_short, read | 21.0 |
| texts_short, write | 7.62 |
| whitespace, read | 5.09 |
| whitespace, write | 1.23 |
| small_containers, read | 71.2 |
| small_containers, write | 24.6 |
| array_flat, read | 21.7 |
| array_flat, write | 9.73 |
| object_flat, read | 93.0 |
| object_flat, write | 6.20 |
| records, read | 29.2 |
| records, write | 9.08 |
| nested_100, read | 67.9 |
| nested_100, write | 22.2 |
| integers, read | 32.4 |
| integers, write | 15.3 |
| decimals_17, read | 13.1 |
| decimals_17, write | 12.3 |
| exponents, read | 23.5 |
| exponents, write | 25.2 |
| orders, read | 27.1 |
| orders, write | 8.36 |
| products, read | 24.1 |
| products, write | 8.26 |
| events, read | 23.6 |
| events, write | 7.93 |
| documents_100k, read | 44.3 |
| documents_100k, write | 10.6 |
| size_1KB, read | 30.7 |
| size_1KB, write | 8.02 |
| size_100KB, read | 28.8 |
| size_100KB, write | 8.50 |
| size_10MB, read | 29.8 |
| size_10MB, write | 9.14 |
| twitter, read | 15.8 |
| twitter, write | 5.14 |
| citm_catalog, read | 7.78 |
| citm_catalog, write | 2.32 |
| canada, read | 16.1 |
| canada, write | 12.0 |
| twitterescaped, read | 19.7 |
| twitterescaped, write | 5.53 |
| gsoc-2018, read | 12.2 |
| gsoc-2018, write | 7.99 |
| poet, read | 13.0 |
| poet, write | 5.67 |
| lottie, read | 39.9 |
| lottie, write | 11.8 |
| github_events, read | 15.4 |
| github_events, write | 5.64 |
