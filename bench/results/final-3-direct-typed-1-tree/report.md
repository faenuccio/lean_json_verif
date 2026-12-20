# Benchmark results: final-3-direct-typed-1-tree (final run)

Started 2026-12-20T23:09:04+01:00, finished 2026-12-20T23:14:57+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-direct-typed-1-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:direct-typed-1-tree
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
* Frequency while measuring: 2082 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:direct-typed-1-tree | leanprover/lean4:v4.37.0 | `2065511898` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:direct-typed-1-tree |
| --- | --: |
| strings_plain | 1457 |
| strings_escapes | 68.4 |
| strings_unicode_escapes | 91.6 |
| strings_non_ascii | 367 |
| texts_lines | 220 |
| texts_french | 286 |
| texts_short | 192 |
| whitespace | 828 |
| small_containers | 49.1 |
| array_flat | 200 |
| object_flat | 87.7 |
| records | 125 |
| nested_100 | 47.8 |
| integers | 93.4 |
| decimals_17 | 240 |
| exponents | 114 |
| orders | 117 |
| products | 150 |
| events | 152 |
| documents_100k | 68.3 |
| size_1KB | 117 |
| size_100KB | 131 |
| size_10MB | 120 |
| twitter | 268 |
| citm_catalog | 505 |
| canada | 199 |
| twitterescaped | 146 |
| gsoc-2018 | 280 |
| poet | 385 |
| lottie | 84.5 |
| github_events | 261 |

### `write`: write a tree compactly

| MB/s | ours:direct-typed-1-tree |
| --- | --: |
| strings_plain | 4732 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7869 |
| strings_non_ascii | 2946 |
| texts_lines | 198 |
| texts_french | 3316 |
| texts_short | 503 |
| whitespace | 1670 |
| small_containers | 87.5 |
| array_flat | 204 |
| object_flat | 513 |
| records | 270 |
| nested_100 | 94.1 |
| integers | 159 |
| decimals_17 | 231 |
| exponents | 80.6 |
| orders | 329 |
| products | 351 |
| events | 401 |
| documents_100k | 221 |
| size_1KB | 322 |
| size_100KB | 289 |
| size_10MB | 269 |
| twitter | 753 |
| citm_catalog | 1172 |
| canada | 246 |
| twitterescaped | 668 |
| gsoc-2018 | 608 |
| poet | 1728 |
| lottie | 205 |
| github_events | 792 |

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

|  | ours:direct-typed-1-tree |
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

| bytes per byte | ours:direct-typed-1-tree |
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
| object_flat | 7.41 |
| records | 6.32 |
| nested_100 | 14.7 |
| integers | 7.37 |
| decimals_17 | 3.18 |
| exponents | 4.23 |
| orders | 3.18 |
| products | 3.18 |
| events | 3.18 |
| size_10MB | 3.99 |
| twitter | 3.42 |
| citm_catalog | 1.25 |
| canada | 4.69 |
| twitterescaped | 3.85 |
| gsoc-2018 | 1.91 |
| poet | 2.41 |

### The first call of `read` in a process, in times of a later one

|  | ours:direct-typed-1-tree |
| --- | --: |
| strings_plain | 1.03 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.04 |
| texts_french | 1.06 |
| texts_short | 1.10 |
| whitespace | 1.38 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.10 |
| records | 1.13 |
| nested_100 | 1.09 |
| integers | 1.10 |
| decimals_17 | 1.12 |
| exponents | 1.06 |
| orders | 1.07 |
| products | 1.08 |
| events | 1.09 |
| documents_100k | 1.00 |
| size_1KB | 3.70 |
| size_100KB | 1.10 |
| size_10MB | 1.06 |
| twitter | 1.24 |
| citm_catalog | 1.05 |
| canada | 1.14 |
| twitterescaped | 1.16 |
| gsoc-2018 | 1.09 |
| poet | 1.15 |
| lottie | 1.15 |
| github_events | 1.50 |

### Instructions for each byte of text

|  | ours:direct-typed-1-tree |
| --- | --: |
| strings_plain, read | 9.95 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 62.4 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.2 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 23.2 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 43.7 |
| texts_lines, write | 52.5 |
| texts_french, read | 15.2 |
| texts_french, write | 1.65 |
| texts_short, read | 39.4 |
| texts_short, write | 11.0 |
| whitespace, read | 6.69 |
| whitespace, write | 3.18 |
| small_containers, read | 136 |
| small_containers, write | 77.2 |
| array_flat, read | 27.1 |
| array_flat, write | 21.6 |
| object_flat, read | 96.3 |
| object_flat, write | 22.1 |
| records, read | 65.7 |
| records, write | 29.9 |
| nested_100, read | 200 |
| nested_100, write | 67.7 |
| integers, read | 88.8 |
| integers, write | 48.8 |
| decimals_17, read | 40.3 |
| decimals_17, write | 42.5 |
| exponents, read | 64.9 |
| exponents, write | 94.8 |
| orders, read | 60.6 |
| orders, write | 24.0 |
| products, read | 52.4 |
| products, write | 24.7 |
| events, read | 52.4 |
| events, write | 21.8 |
| documents_100k, read | 107 |
| documents_100k, write | 35.8 |
| size_1KB, read | 72.7 |
| size_1KB, write | 32.3 |
| size_100KB, read | 64.8 |
| size_100KB, write | 30.1 |
| size_10MB, read | 66.1 |
| size_10MB, write | 30.0 |
| twitter, read | 33.5 |
| twitter, write | 12.7 |
| citm_catalog, read | 20.1 |
| citm_catalog, write | 9.47 |
| canada, read | 51.0 |
| canada, write | 46.3 |
| twitterescaped, read | 53.4 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 38.9 |
| gsoc-2018, write | 15.3 |
| poet, read | 27.6 |
| poet, write | 4.71 |
| lottie, read | 98.8 |
| lottie, write | 48.6 |
| github_events, read | 33.6 |
| github_events, write | 13.2 |

### Cycles for each byte of text

|  | ours:direct-typed-1-tree |
| --- | --: |
| strings_plain, read | 1.44 |
| strings_plain, write | 0.442 |
| strings_escapes, read | 30.5 |
| strings_escapes, write | 18.0 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 0.269 |
| strings_non_ascii, read | 5.72 |
| strings_non_ascii, write | 0.715 |
| texts_lines, read | 9.53 |
| texts_lines, write | 10.5 |
| texts_french, read | 7.27 |
| texts_french, write | 0.635 |
| texts_short, read | 10.8 |
| texts_short, write | 4.15 |
| whitespace, read | 2.49 |
| whitespace, write | 1.26 |
| small_containers, read | 42.7 |
| small_containers, write | 24.0 |
| array_flat, read | 10.4 |
| array_flat, write | 10.3 |
| object_flat, read | 24.0 |
| object_flat, write | 4.09 |
| records, read | 16.8 |
| records, write | 7.77 |
| nested_100, read | 43.3 |
| nested_100, write | 22.1 |
| integers, read | 22.3 |
| integers, write | 12.9 |
| decimals_17, read | 8.82 |
| decimals_17, write | 8.95 |
| exponents, read | 18.4 |
| exponents, write | 25.9 |
| orders, read | 18.0 |
| orders, write | 6.32 |
| products, read | 14.1 |
| products, write | 5.88 |
| events, read | 13.9 |
| events, write | 5.20 |
| documents_100k, read | 32.1 |
| documents_100k, write | 9.52 |
| size_1KB, read | 18.0 |
| size_1KB, write | 6.45 |
| size_100KB, read | 15.9 |
| size_100KB, write | 7.26 |
| size_10MB, read | 17.6 |
| size_10MB, write | 7.73 |
| twitter, read | 7.80 |
| twitter, write | 2.79 |
| citm_catalog, read | 4.12 |
| citm_catalog, write | 1.79 |
| canada, read | 10.8 |
| canada, write | 8.43 |
| twitterescaped, read | 14.4 |
| twitterescaped, write | 3.13 |
| gsoc-2018, read | 7.47 |
| gsoc-2018, write | 3.43 |
| poet, read | 5.41 |
| poet, write | 1.19 |
| lottie, read | 24.6 |
| lottie, write | 10.3 |
| github_events, read | 8.03 |
| github_events, write | 2.61 |
