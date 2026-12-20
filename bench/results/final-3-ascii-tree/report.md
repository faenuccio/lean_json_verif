# Benchmark results: final-3-ascii-tree (final run)

Started 2026-12-20T20:34:44+01:00, finished 2026-12-20T20:40:53+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-ascii-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:ascii-tree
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
* Frequency while measuring: 2081 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:ascii-tree | leanprover/lean4:v4.37.0 | `fafd05a983` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:ascii-tree |
| --- | --: |
| strings_plain | 611 |
| strings_escapes | 62.9 |
| strings_unicode_escapes | 90.1 |
| strings_non_ascii | 179 |
| texts_lines | 182 |
| texts_french | 139 |
| texts_short | 132 |
| whitespace | 410 |
| small_containers | 29.6 |
| array_flat | 96.2 |
| object_flat | 22.9 |
| records | 75.2 |
| nested_100 | 31.0 |
| integers | 65.1 |
| decimals_17 | 161 |
| exponents | 89.5 |
| orders | 81.5 |
| products | 90.9 |
| events | 96.7 |
| documents_100k | 50.7 |
| size_1KB | 71.1 |
| size_100KB | 77.0 |
| size_10MB | 72.9 |
| twitter | 139 |
| citm_catalog | 266 |
| canada | 131 |
| twitterescaped | 101 |
| gsoc-2018 | 208 |
| poet | 167 |
| lottie | 54.6 |
| github_events | 163 |

### `write`: write a tree compactly

| MB/s | ours:ascii-tree |
| --- | --: |
| strings_plain | 369 |
| strings_escapes | 107 |
| strings_unicode_escapes | 906 |
| strings_non_ascii | 363 |
| texts_lines | 209 |
| texts_french | 365 |
| texts_short | 275 |
| whitespace | 1701 |
| small_containers | 87.8 |
| array_flat | 212 |
| object_flat | 334 |
| records | 234 |
| nested_100 | 94.1 |
| integers | 134 |
| decimals_17 | 172 |
| exponents | 78.8 |
| orders | 249 |
| products | 252 |
| events | 265 |
| documents_100k | 197 |
| size_1KB | 264 |
| size_100KB | 241 |
| size_10MB | 232 |
| twitter | 426 |
| citm_catalog | 914 |
| canada | 180 |
| twitterescaped | 380 |
| gsoc-2018 | 264 |
| poet | 367 |
| lottie | 179 |
| github_events | 373 |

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

|  | ours:ascii-tree |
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

| bytes per byte | ours:ascii-tree |
| --- | --: |
| strings_plain | 3.18 |
| strings_escapes | 3.19 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.19 |
| texts_lines | 3.19 |
| texts_french | 3.18 |
| texts_short | 5.31 |
| whitespace | 5.28 |
| small_containers | 16.8 |
| array_flat | 10.5 |
| object_flat | 11.6 |
| records | 9.47 |
| nested_100 | 21.0 |
| integers | 14.7 |
| decimals_17 | 5.29 |
| exponents | 8.43 |
| orders | 7.41 |
| products | 5.28 |
| events | 6.33 |
| size_10MB | 5.88 |
| twitter | 6.79 |
| citm_catalog | 2.47 |
| canada | 8.43 |
| twitterescaped | 7.59 |
| gsoc-2018 | 3.18 |
| poet | 3.01 |

### The first call of `read` in a process, in times of a later one

|  | ours:ascii-tree |
| --- | --: |
| strings_plain | 1.20 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.05 |
| texts_lines | 1.06 |
| texts_french | 1.05 |
| texts_short | 1.08 |
| whitespace | 1.23 |
| small_containers | 1.08 |
| array_flat | 1.13 |
| object_flat | 1.03 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.12 |
| exponents | 1.10 |
| orders | 1.08 |
| products | 1.06 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 3.12 |
| size_100KB | 1.53 |
| size_10MB | 1.05 |
| twitter | 1.13 |
| citm_catalog | 1.05 |
| canada | 1.14 |
| twitterescaped | 1.14 |
| gsoc-2018 | 1.09 |
| poet | 1.07 |
| lottie | 1.09 |
| github_events | 1.36 |

### Instructions for each byte of text

|  | ours:ascii-tree |
| --- | --: |
| strings_plain, read | 20.1 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 63.7 |
| strings_escapes, write | 48.0 |
| strings_unicode_escapes, read | 68.3 |
| strings_unicode_escapes, write | 9.47 |
| strings_non_ascii, read | 45.8 |
| strings_non_ascii, write | 23.3 |
| texts_lines, read | 52.0 |
| texts_lines, write | 51.0 |
| texts_french, read | 39.6 |
| texts_french, write | 23.3 |
| texts_short, read | 58.3 |
| texts_short, write | 27.1 |
| whitespace, read | 14.6 |
| whitespace, write | 3.15 |
| small_containers, read | 227 |
| small_containers, write | 77.6 |
| array_flat, read | 47.2 |
| array_flat, write | 21.6 |
| object_flat, read | 230 |
| object_flat, write | 31.7 |
| records, read | 104 |
| records, write | 36.3 |
| nested_100, read | 294 |
| nested_100, write | 69.5 |
| integers, read | 128 |
| integers, write | 54.1 |
| decimals_17, read | 57.4 |
| decimals_17, write | 45.2 |
| exponents, read | 84.4 |
| exponents, write | 95.9 |
| orders, read | 89.1 |
| orders, write | 33.6 |
| products, read | 82.9 |
| products, write | 33.8 |
| events, read | 80.9 |
| events, write | 31.8 |
| documents_100k, read | 136 |
| documents_100k, write | 42.2 |
| size_1KB, read | 114 |
| size_1KB, write | 38.3 |
| size_100KB, read | 103 |
| size_100KB, write | 36.4 |
| size_10MB, read | 104 |
| size_10MB, write | 36.3 |
| twitter, read | 57.1 |
| twitter, write | 22.1 |
| citm_catalog, read | 36.4 |
| citm_catalog, write | 11.4 |
| canada, read | 71.7 |
| canada, write | 49.5 |
| twitterescaped, read | 76.6 |
| twitterescaped, write | 24.8 |
| gsoc-2018, read | 50.6 |
| gsoc-2018, write | 40.8 |
| poet, read | 57.0 |
| poet, write | 23.2 |
| lottie, read | 151 |
| lottie, write | 52.7 |
| github_events, read | 50.1 |
| github_events, write | 24.5 |

### Cycles for each byte of text

|  | ours:ascii-tree |
| --- | --: |
| strings_plain, read | 3.42 |
| strings_plain, write | 5.69 |
| strings_escapes, read | 33.2 |
| strings_escapes, write | 17.7 |
| strings_unicode_escapes, read | 23.2 |
| strings_unicode_escapes, write | 2.35 |
| strings_non_ascii, read | 11.6 |
| strings_non_ascii, write | 5.88 |
| texts_lines, read | 11.5 |
| texts_lines, write | 9.83 |
| texts_french, read | 15.0 |
| texts_french, write | 5.72 |
| texts_short, read | 15.8 |
| texts_short, write | 7.60 |
| whitespace, read | 5.20 |
| whitespace, write | 1.23 |
| small_containers, read | 72.8 |
| small_containers, write | 23.7 |
| array_flat, read | 21.4 |
| array_flat, write | 9.82 |
| object_flat, read | 91.6 |
| object_flat, write | 6.20 |
| records, read | 27.7 |
| records, write | 9.03 |
| nested_100, read | 67.3 |
| nested_100, write | 21.9 |
| integers, read | 29.2 |
| integers, write | 15.7 |
| decimals_17, read | 13.1 |
| decimals_17, write | 12.4 |
| exponents, read | 23.4 |
| exponents, write | 26.3 |
| orders, read | 24.6 |
| orders, write | 8.50 |
| products, read | 22.9 |
| products, write | 8.32 |
| events, read | 21.6 |
| events, write | 7.84 |
| documents_100k, read | 41.8 |
| documents_100k, write | 10.5 |
| size_1KB, read | 29.7 |
| size_1KB, write | 8.15 |
| size_100KB, read | 27.2 |
| size_100KB, write | 8.63 |
| size_10MB, read | 28.3 |
| size_10MB, write | 8.92 |
| twitter, read | 15.0 |
| twitter, write | 4.93 |
| citm_catalog, read | 7.92 |
| citm_catalog, write | 2.27 |
| canada, read | 15.9 |
| canada, write | 11.6 |
| twitterescaped, read | 20.6 |
| twitterescaped, write | 5.48 |
| gsoc-2018, read | 9.99 |
| gsoc-2018, write | 7.93 |
| poet, read | 12.6 |
| poet, write | 5.81 |
| lottie, read | 38.5 |
| lottie, write | 11.8 |
| github_events, read | 12.9 |
| github_events, write | 5.61 |
