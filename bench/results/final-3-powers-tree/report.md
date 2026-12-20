# Benchmark results: final-3-powers-tree (final run)

Started 2026-12-20T19:23:12+01:00, finished 2026-12-20T19:29:32+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-powers-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:powers-tree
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
* Other programs kept 0.0 processors busy (median; at most 0.1).
* Frequency while measuring: 2086 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:powers-tree | leanprover/lean4:v4.37.0 | `9aa4b083c3` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:powers-tree |
| --- | --: |
| strings_plain | 321 |
| strings_escapes | 59.7 |
| strings_unicode_escapes | 91.2 |
| strings_non_ascii | 186 |
| texts_lines | 143 |
| texts_french | 138 |
| texts_short | 99.2 |
| whitespace | 336 |
| small_containers | 25.7 |
| array_flat | 88.8 |
| object_flat | 22.5 |
| records | 72.4 |
| nested_100 | 30.5 |
| integers | 63.9 |
| decimals_17 | 152 |
| exponents | 87.5 |
| orders | 77.7 |
| products | 87.0 |
| events | 88.3 |
| documents_100k | 48.3 |
| size_1KB | 65.9 |
| size_100KB | 73.1 |
| size_10MB | 70.4 |
| twitter | 121 |
| citm_catalog | 237 |
| canada | 130 |
| twitterescaped | 87.8 |
| gsoc-2018 | 170 |
| poet | 154 |
| lottie | 49.2 |
| github_events | 127 |

### `write`: write a tree compactly

| MB/s | ours:powers-tree |
| --- | --: |
| strings_plain | 373 |
| strings_escapes | 106 |
| strings_unicode_escapes | 887 |
| strings_non_ascii | 355 |
| texts_lines | 203 |
| texts_french | 360 |
| texts_short | 242 |
| whitespace | 998 |
| small_containers | 45.5 |
| array_flat | 138 |
| object_flat | 253 |
| records | 141 |
| nested_100 | 61.2 |
| integers | 65.1 |
| decimals_17 | 132 |
| exponents | 53.1 |
| orders | 175 |
| products | 183 |
| events | 199 |
| documents_100k | 131 |
| size_1KB | 144 |
| size_100KB | 144 |
| size_10MB | 141 |
| twitter | 342 |
| citm_catalog | 522 |
| canada | 144 |
| twitterescaped | 303 |
| gsoc-2018 | 260 |
| poet | 359 |
| lottie | 81.2 |
| github_events | 320 |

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

|  | ours:powers-tree |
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

| bytes per byte | ours:powers-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.19 |
| texts_lines | 3.19 |
| texts_french | 3.18 |
| texts_short | 5.28 |
| whitespace | 4.23 |
| small_containers | 25.2 |
| array_flat | 10.5 |
| object_flat | 12.7 |
| records | 10.5 |
| nested_100 | 23.1 |
| integers | 16.8 |
| decimals_17 | 6.33 |
| exponents | 9.47 |
| orders | 7.37 |
| products | 6.33 |
| events | 7.37 |
| size_10MB | 6.93 |
| twitter | 3.42 |
| citm_catalog | 2.52 |
| canada | 7.49 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:powers-tree |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.06 |
| texts_lines | 1.04 |
| texts_french | 1.06 |
| texts_short | 1.06 |
| whitespace | 1.16 |
| small_containers | 1.08 |
| array_flat | 1.12 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.15 |
| decimals_17 | 1.12 |
| exponents | 1.10 |
| orders | 1.08 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.84 |
| size_100KB | 1.49 |
| size_10MB | 1.06 |
| twitter | 1.00 |
| citm_catalog | 1.06 |
| canada | 1.14 |
| twitterescaped | 0.996 |
| gsoc-2018 | 1.08 |
| poet | 1.04 |
| lottie | 1.08 |
| github_events | 1.87 |

### Instructions for each byte of text

|  | ours:powers-tree |
| --- | --: |
| strings_plain, read | 37.8 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 77.8 |
| strings_escapes, write | 48.3 |
| strings_unicode_escapes, read | 68.1 |
| strings_unicode_escapes, write | 9.64 |
| strings_non_ascii, read | 45.5 |
| strings_non_ascii, write | 23.5 |
| texts_lines, read | 69.2 |
| texts_lines, write | 51.1 |
| texts_french, read | 39.2 |
| texts_french, write | 23.5 |
| texts_short, read | 72.8 |
| texts_short, write | 32.2 |
| whitespace, read | 18.9 |
| whitespace, write | 6.60 |
| small_containers, read | 263 |
| small_containers, write | 164 |
| array_flat, read | 63.9 |
| array_flat, write | 45.3 |
| object_flat, read | 239 |
| object_flat, write | 42.2 |
| records, read | 107 |
| records, write | 58.8 |
| nested_100, read | 290 |
| nested_100, write | 163 |
| integers, read | 131 |
| integers, write | 118 |
| decimals_17, read | 60.4 |
| decimals_17, write | 58.6 |
| exponents, read | 85.4 |
| exponents, write | 142 |
| orders, read | 93.8 |
| orders, write | 49.6 |
| products, read | 87.2 |
| products, write | 47.9 |
| events, read | 85.9 |
| events, write | 44.7 |
| documents_100k, read | 143 |
| documents_100k, write | 62.5 |
| size_1KB, read | 120 |
| size_1KB, write | 60.9 |
| size_100KB, read | 107 |
| size_100KB, write | 59.3 |
| size_10MB, read | 107 |
| size_10MB, write | 59.1 |
| twitter, read | 62.7 |
| twitter, write | 27.6 |
| citm_catalog, read | 38.2 |
| citm_catalog, write | 17.9 |
| canada, read | 71.8 |
| canada, write | 60.4 |
| twitterescaped, read | 83.1 |
| twitterescaped, write | 31.0 |
| gsoc-2018, read | 61.9 |
| gsoc-2018, write | 42.3 |
| poet, read | 58.4 |
| poet, write | 25.7 |
| lottie, read | 163 |
| lottie, write | 105 |
| github_events, read | 61.9 |
| github_events, write | 29.1 |

### Cycles for each byte of text

|  | ours:powers-tree |
| --- | --: |
| strings_plain, read | 6.55 |
| strings_plain, write | 5.63 |
| strings_escapes, read | 35.3 |
| strings_escapes, write | 19.6 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 2.35 |
| strings_non_ascii, read | 11.2 |
| strings_non_ascii, write | 5.79 |
| texts_lines, read | 14.5 |
| texts_lines, write | 10.2 |
| texts_french, read | 15.1 |
| texts_french, write | 5.81 |
| texts_short, read | 21.1 |
| texts_short, write | 8.58 |
| whitespace, read | 6.22 |
| whitespace, write | 2.09 |
| small_containers, read | 81.8 |
| small_containers, write | 45.7 |
| array_flat, read | 24.7 |
| array_flat, write | 15.6 |
| object_flat, read | 91.9 |
| object_flat, write | 8.23 |
| records, read | 29.1 |
| records, write | 15.0 |
| nested_100, read | 68.5 |
| nested_100, write | 34.8 |
| integers, read | 32.3 |
| integers, write | 31.5 |
| decimals_17, read | 13.7 |
| decimals_17, write | 15.8 |
| exponents, read | 24.2 |
| exponents, write | 39.4 |
| orders, read | 27.0 |
| orders, write | 12.0 |
| products, read | 23.8 |
| products, write | 11.4 |
| events, read | 23.6 |
| events, write | 10.1 |
| documents_100k, read | 43.4 |
| documents_100k, write | 16.9 |
| size_1KB, read | 31.5 |
| size_1KB, write | 14.4 |
| size_100KB, read | 28.7 |
| size_100KB, write | 14.7 |
| size_10MB, read | 29.6 |
| size_10MB, write | 14.9 |
| twitter, read | 17.3 |
| twitter, write | 6.11 |
| citm_catalog, read | 7.69 |
| citm_catalog, write | 4.01 |
| canada, read | 15.0 |
| canada, write | 14.4 |
| twitterescaped, read | 23.7 |
| twitterescaped, write | 6.90 |
| gsoc-2018, read | 12.4 |
| gsoc-2018, write | 8.01 |
| poet, read | 13.5 |
| poet, write | 5.86 |
| lottie, read | 42.4 |
| lottie, write | 25.7 |
| github_events, read | 16.3 |
| github_events, write | 6.51 |
