# Benchmark results: final-3-small-values-tree (final run)

Started 2026-12-20T19:32:16+01:00, finished 2026-12-20T19:38:35+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-small-values-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:small-values-tree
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
* Frequency while measuring: 2082 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:small-values-tree | leanprover/lean4:v4.37.0 | `92ca5be181` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:small-values-tree |
| --- | --: |
| strings_plain | 322 |
| strings_escapes | 59.6 |
| strings_unicode_escapes | 91.1 |
| strings_non_ascii | 185 |
| texts_lines | 142 |
| texts_french | 138 |
| texts_short | 98.6 |
| whitespace | 380 |
| small_containers | 28.8 |
| array_flat | 86.2 |
| object_flat | 22.4 |
| records | 71.0 |
| nested_100 | 29.7 |
| integers | 62.4 |
| decimals_17 | 150 |
| exponents | 86.8 |
| orders | 77.9 |
| products | 85.7 |
| events | 87.4 |
| documents_100k | 48.0 |
| size_1KB | 68.0 |
| size_100KB | 72.3 |
| size_10MB | 68.9 |
| twitter | 122 |
| citm_catalog | 232 |
| canada | 127 |
| twitterescaped | 87.9 |
| gsoc-2018 | 169 |
| poet | 154 |
| lottie | 51.4 |
| github_events | 127 |

### `write`: write a tree compactly

| MB/s | ours:small-values-tree |
| --- | --: |
| strings_plain | 368 |
| strings_escapes | 107 |
| strings_unicode_escapes | 877 |
| strings_non_ascii | 351 |
| texts_lines | 208 |
| texts_french | 356 |
| texts_short | 238 |
| whitespace | 991 |
| small_containers | 46.5 |
| array_flat | 129 |
| object_flat | 235 |
| records | 138 |
| nested_100 | 58.7 |
| integers | 64.4 |
| decimals_17 | 129 |
| exponents | 51.9 |
| orders | 168 |
| products | 175 |
| events | 184 |
| documents_100k | 128 |
| size_1KB | 144 |
| size_100KB | 142 |
| size_10MB | 137 |
| twitter | 322 |
| citm_catalog | 512 |
| canada | 145 |
| twitterescaped | 287 |
| gsoc-2018 | 255 |
| poet | 334 |
| lottie | 79.9 |
| github_events | 308 |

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

|  | ours:small-values-tree |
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

| bytes per byte | ours:small-values-tree |
| --- | --: |
| strings_plain | 2.16 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.18 |
| texts_french | 3.19 |
| texts_short | 5.29 |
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
| products | 6.33 |
| events | 7.37 |
| size_10MB | 6.93 |
| twitter | 3.42 |
| citm_catalog | 2.48 |
| canada | 7.49 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:small-values-tree |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.04 |
| texts_french | 1.04 |
| texts_short | 1.06 |
| whitespace | 1.23 |
| small_containers | 1.08 |
| array_flat | 1.14 |
| object_flat | 1.03 |
| records | 1.10 |
| nested_100 | 1.09 |
| integers | 1.15 |
| decimals_17 | 1.11 |
| exponents | 1.11 |
| orders | 1.07 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.93 |
| size_100KB | 1.50 |
| size_10MB | 1.06 |
| twitter | 1.01 |
| citm_catalog | 1.06 |
| canada | 1.13 |
| twitterescaped | 0.996 |
| gsoc-2018 | 1.07 |
| poet | 1.04 |
| lottie | 1.08 |
| github_events | 1.88 |

### Instructions for each byte of text

|  | ours:small-values-tree |
| --- | --: |
| strings_plain, read | 37.8 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 77.8 |
| strings_escapes, write | 48.3 |
| strings_unicode_escapes, read | 68.2 |
| strings_unicode_escapes, write | 9.64 |
| strings_non_ascii, read | 45.5 |
| strings_non_ascii, write | 23.5 |
| texts_lines, read | 69.2 |
| texts_lines, write | 51.1 |
| texts_french, read | 39.3 |
| texts_french, write | 23.5 |
| texts_short, read | 74.0 |
| texts_short, write | 32.2 |
| whitespace, read | 16.5 |
| whitespace, write | 6.60 |
| small_containers, read | 227 |
| small_containers, write | 164 |
| array_flat, read | 55.2 |
| array_flat, write | 45.3 |
| object_flat, read | 240 |
| object_flat, write | 42.2 |
| records, read | 107 |
| records, write | 58.8 |
| nested_100, read | 290 |
| nested_100, write | 163 |
| integers, read | 131 |
| integers, write | 118 |
| decimals_17, read | 60.6 |
| decimals_17, write | 58.6 |
| exponents, read | 85.9 |
| exponents, write | 142 |
| orders, read | 92.9 |
| orders, write | 49.6 |
| products, read | 86.8 |
| products, write | 47.9 |
| events, read | 86.3 |
| events, write | 44.7 |
| documents_100k, read | 143 |
| documents_100k, write | 62.5 |
| size_1KB, read | 117 |
| size_1KB, write | 60.9 |
| size_100KB, read | 106 |
| size_100KB, write | 59.3 |
| size_10MB, read | 107 |
| size_10MB, write | 59.1 |
| twitter, read | 62.0 |
| twitter, write | 27.6 |
| citm_catalog, read | 38.2 |
| citm_catalog, write | 17.9 |
| canada, read | 72.1 |
| canada, write | 60.4 |
| twitterescaped, read | 82.2 |
| twitterescaped, write | 31.0 |
| gsoc-2018, read | 62.0 |
| gsoc-2018, write | 42.3 |
| poet, read | 58.6 |
| poet, write | 25.7 |
| lottie, read | 153 |
| lottie, write | 105 |
| github_events, read | 61.9 |
| github_events, write | 29.1 |

### Cycles for each byte of text

|  | ours:small-values-tree |
| --- | --: |
| strings_plain, read | 6.53 |
| strings_plain, write | 5.70 |
| strings_escapes, read | 35.5 |
| strings_escapes, write | 19.4 |
| strings_unicode_escapes, read | 22.9 |
| strings_unicode_escapes, write | 2.46 |
| strings_non_ascii, read | 11.3 |
| strings_non_ascii, write | 5.98 |
| texts_lines, read | 14.9 |
| texts_lines, write | 10.0 |
| texts_french, read | 15.3 |
| texts_french, write | 5.88 |
| texts_short, read | 20.9 |
| texts_short, write | 8.70 |
| whitespace, read | 5.47 |
| whitespace, write | 2.10 |
| small_containers, read | 73.1 |
| small_containers, write | 45.0 |
| array_flat, read | 23.7 |
| array_flat, write | 16.5 |
| object_flat, read | 94.0 |
| object_flat, write | 8.66 |
| records, read | 29.4 |
| records, write | 15.2 |
| nested_100, read | 69.8 |
| nested_100, write | 35.8 |
| integers, read | 33.7 |
| integers, write | 32.2 |
| decimals_17, read | 13.8 |
| decimals_17, write | 16.0 |
| exponents, read | 23.9 |
| exponents, write | 40.3 |
| orders, read | 27.1 |
| orders, write | 12.3 |
| products, read | 24.5 |
| products, write | 12.2 |
| events, read | 23.9 |
| events, write | 11.4 |
| documents_100k, read | 44.9 |
| documents_100k, write | 16.4 |
| size_1KB, read | 30.6 |
| size_1KB, write | 14.3 |
| size_100KB, read | 27.9 |
| size_100KB, write | 14.5 |
| size_10MB, read | 29.8 |
| size_10MB, write | 15.5 |
| twitter, read | 17.1 |
| twitter, write | 6.48 |
| citm_catalog, read | 8.90 |
| citm_catalog, write | 4.08 |
| canada, read | 16.4 |
| canada, write | 13.4 |
| twitterescaped, read | 23.7 |
| twitterescaped, write | 7.30 |
| gsoc-2018, read | 12.4 |
| gsoc-2018, write | 8.19 |
| poet, read | 13.6 |
| poet, write | 6.34 |
| lottie, read | 40.6 |
| lottie, write | 26.0 |
| github_events, read | 16.6 |
| github_events, write | 6.82 |
