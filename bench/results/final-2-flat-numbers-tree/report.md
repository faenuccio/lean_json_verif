# Benchmark results: final-2-flat-numbers-tree (final run)

Started 2026-12-20T17:58:04+01:00, finished 2026-12-20T18:04:03+01:00. Suite at commit `780f92a1d00d85ab`.

Measured by:

```
bench/bench.py run --final --name final-2-flat-numbers-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:flat-numbers-tree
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
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 24 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:flat-numbers-tree | leanprover/lean4:v4.37.0 | `7caeeccbc5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:flat-numbers-tree |
| --- | --: |
| strings_plain | 1386 |
| strings_escapes | 68.7 |
| strings_unicode_escapes | 92.1 |
| strings_non_ascii | 208 |
| texts_lines | 220 |
| texts_french | 153 |
| texts_short | 183 |
| whitespace | 815 |
| small_containers | 50.1 |
| array_flat | 197 |
| object_flat | 24.4 |
| records | 122 |
| nested_100 | 48.5 |
| integers | 89.9 |
| decimals_17 | 241 |
| exponents | 115 |
| orders | 109 |
| products | 131 |
| events | 143 |
| documents_100k | 65.3 |
| size_1KB | 110 |
| size_100KB | 128 |
| size_10MB | 118 |
| twitter | 229 |
| citm_catalog | 509 |
| canada | 203 |
| twitterescaped | 138 |
| gsoc-2018 | 264 |
| poet | 222 |
| lottie | 85.4 |
| github_events | 226 |

### `write`: write a tree compactly

| MB/s | ours:flat-numbers-tree |
| --- | --: |
| strings_plain | 4784 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7877 |
| strings_non_ascii | 2961 |
| texts_lines | 203 |
| texts_french | 3387 |
| texts_short | 502 |
| whitespace | 1705 |
| small_containers | 88.0 |
| array_flat | 214 |
| object_flat | 516 |
| records | 276 |
| nested_100 | 95.2 |
| integers | 161 |
| decimals_17 | 233 |
| exponents | 82.9 |
| orders | 331 |
| products | 347 |
| events | 398 |
| documents_100k | 224 |
| size_1KB | 322 |
| size_100KB | 291 |
| size_10MB | 273 |
| twitter | 768 |
| citm_catalog | 1174 |
| canada | 246 |
| twitterescaped | 681 |
| gsoc-2018 | 610 |
| poet | 1744 |
| lottie | 208 |
| github_events | 801 |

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

|  | ours:flat-numbers-tree |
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

| bytes per byte | ours:flat-numbers-tree |
| --- | --: |
| strings_plain | 0.0328 |
| strings_escapes | 1.08 |
| strings_unicode_escapes | 1.08 |
| strings_non_ascii | 1.08 |
| texts_lines | 1.08 |
| texts_french | 1.08 |
| texts_short | 3.18 |
| whitespace | 3.18 |
| small_containers | 8.42 |
| array_flat | 6.33 |
| object_flat | 8.47 |
| records | 6.33 |
| nested_100 | 14.7 |
| integers | 7.37 |
| decimals_17 | 3.18 |
| exponents | 4.23 |
| orders | 3.18 |
| products | 3.18 |
| events | 3.18 |
| size_10MB | 3.99 |
| twitter | 0.104 |
| citm_catalog | 1.25 |
| canada | 4.69 |
| twitterescaped | 0.117 |
| gsoc-2018 | 1.91 |
| poet | 2.41 |

### The first call of `read` in a process, in times of a later one

|  | ours:flat-numbers-tree |
| --- | --: |
| strings_plain | 1.02 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.04 |
| texts_lines | 1.04 |
| texts_french | 1.03 |
| texts_short | 1.08 |
| whitespace | 1.36 |
| small_containers | 1.07 |
| array_flat | 1.17 |
| object_flat | 1.03 |
| records | 1.12 |
| nested_100 | 1.10 |
| integers | 1.10 |
| decimals_17 | 1.12 |
| exponents | 1.07 |
| orders | 1.06 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.00 |
| size_1KB | 3.66 |
| size_100KB | 1.10 |
| size_10MB | 1.06 |
| twitter | 1.10 |
| citm_catalog | 1.06 |
| canada | 1.15 |
| twitterescaped | 1.08 |
| gsoc-2018 | 1.08 |
| poet | 1.08 |
| lottie | 1.16 |
| github_events | 1.46 |

### Instructions for each byte of text

|  | ours:flat-numbers-tree |
| --- | --: |
| strings_plain, read | 10.2 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 62.3 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.2 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 39.1 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 43.7 |
| texts_lines, write | 52.5 |
| texts_french, read | 33.3 |
| texts_french, write | 1.65 |
| texts_short, read | 42.7 |
| texts_short, write | 11.0 |
| whitespace, read | 7.02 |
| whitespace, write | 3.18 |
| small_containers, read | 137 |
| small_containers, write | 77.2 |
| array_flat, read | 28.1 |
| array_flat, write | 21.6 |
| object_flat, read | 208 |
| object_flat, write | 22.1 |
| records, read | 68.2 |
| records, write | 29.9 |
| nested_100, read | 201 |
| nested_100, write | 67.7 |
| integers, read | 88.8 |
| integers, write | 48.8 |
| decimals_17, read | 40.2 |
| decimals_17, write | 42.5 |
| exponents, read | 64.9 |
| exponents, write | 94.8 |
| orders, read | 63.8 |
| orders, write | 24.0 |
| products, read | 57.2 |
| products, write | 24.7 |
| events, read | 55.1 |
| events, write | 21.8 |
| documents_100k, read | 112 |
| documents_100k, write | 35.8 |
| size_1KB, read | 79.7 |
| size_1KB, write | 32.3 |
| size_100KB, read | 67.3 |
| size_100KB, write | 30.1 |
| size_10MB, read | 68.6 |
| size_10MB, write | 30.0 |
| twitter, read | 38.0 |
| twitter, write | 12.7 |
| citm_catalog, read | 20.7 |
| citm_catalog, write | 9.47 |
| canada, read | 51.0 |
| canada, write | 46.3 |
| twitterescaped, read | 56.0 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 39.8 |
| gsoc-2018, write | 15.3 |
| poet, read | 40.7 |
| poet, write | 4.71 |
| lottie, read | 100 |
| lottie, write | 48.6 |
| github_events, read | 36.5 |
| github_events, write | 13.2 |

### Cycles for each byte of text

|  | ours:flat-numbers-tree |
| --- | --: |
| strings_plain, read | 1.51 |
| strings_plain, write | 0.438 |
| strings_escapes, read | 30.4 |
| strings_escapes, write | 19.0 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 0.269 |
| strings_non_ascii, read | 10.1 |
| strings_non_ascii, write | 0.704 |
| texts_lines, read | 9.51 |
| texts_lines, write | 10.2 |
| texts_french, read | 13.7 |
| texts_french, write | 0.627 |
| texts_short, read | 11.4 |
| texts_short, write | 4.38 |
| whitespace, read | 2.55 |
| whitespace, write | 1.22 |
| small_containers, read | 41.8 |
| small_containers, write | 23.7 |
| array_flat, read | 10.6 |
| array_flat, write | 9.71 |
| object_flat, read | 82.4 |
| object_flat, write | 4.04 |
| records, read | 17.2 |
| records, write | 7.66 |
| nested_100, read | 43.7 |
| nested_100, write | 22.0 |
| integers, read | 23.3 |
| integers, write | 12.8 |
| decimals_17, read | 8.72 |
| decimals_17, write | 8.98 |
| exponents, read | 18.2 |
| exponents, write | 25.1 |
| orders, read | 19.2 |
| orders, write | 6.28 |
| products, read | 16.0 |
| products, write | 6.07 |
| events, read | 14.7 |
| events, write | 5.28 |
| documents_100k, read | 32.9 |
| documents_100k, write | 9.56 |
| size_1KB, read | 19.2 |
| size_1KB, write | 6.61 |
| size_100KB, read | 16.4 |
| size_100KB, write | 7.05 |
| size_10MB, read | 17.3 |
| size_10MB, write | 7.76 |
| twitter, read | 9.13 |
| twitter, write | 2.74 |
| citm_catalog, read | 4.13 |
| citm_catalog, write | 1.79 |
| canada, read | 10.3 |
| canada, write | 8.36 |
| twitterescaped, read | 15.1 |
| twitterescaped, write | 3.05 |
| gsoc-2018, read | 7.86 |
| gsoc-2018, write | 3.42 |
| poet, read | 9.34 |
| poet, write | 1.21 |
| lottie, read | 25.5 |
| lottie, write | 10.0 |
| github_events, read | 9.26 |
| github_events, write | 2.63 |
