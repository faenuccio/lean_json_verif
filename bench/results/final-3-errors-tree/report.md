# Benchmark results: final-3-errors-tree (final run)

Started 2026-12-20T19:41:19+01:00, finished 2026-12-20T19:47:42+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-errors-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:errors-tree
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
* Frequency while measuring: 2085 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:errors-tree | leanprover/lean4:v4.37.0 | `3e9ac6a33c` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:errors-tree |
| --- | --: |
| strings_plain | 320 |
| strings_escapes | 60.3 |
| strings_unicode_escapes | 90.8 |
| strings_non_ascii | 187 |
| texts_lines | 144 |
| texts_french | 139 |
| texts_short | 101 |
| whitespace | 384 |
| small_containers | 28.8 |
| array_flat | 89.7 |
| object_flat | 22.5 |
| records | 70.7 |
| nested_100 | 30.2 |
| integers | 59.5 |
| decimals_17 | 147 |
| exponents | 82.9 |
| orders | 77.6 |
| products | 85.4 |
| events | 87.6 |
| documents_100k | 48.4 |
| size_1KB | 67.3 |
| size_100KB | 72.0 |
| size_10MB | 68.6 |
| twitter | 124 |
| citm_catalog | 247 |
| canada | 123 |
| twitterescaped | 87.9 |
| gsoc-2018 | 170 |
| poet | 153 |
| lottie | 51.2 |
| github_events | 130 |

### `write`: write a tree compactly

| MB/s | ours:errors-tree |
| --- | --: |
| strings_plain | 370 |
| strings_escapes | 109 |
| strings_unicode_escapes | 885 |
| strings_non_ascii | 353 |
| texts_lines | 212 |
| texts_french | 358 |
| texts_short | 246 |
| whitespace | 993 |
| small_containers | 45.9 |
| array_flat | 131 |
| object_flat | 253 |
| records | 140 |
| nested_100 | 59.1 |
| integers | 64.5 |
| decimals_17 | 130 |
| exponents | 52.9 |
| orders | 173 |
| products | 181 |
| events | 193 |
| documents_100k | 126 |
| size_1KB | 146 |
| size_100KB | 143 |
| size_10MB | 138 |
| twitter | 334 |
| citm_catalog | 524 |
| canada | 142 |
| twitterescaped | 298 |
| gsoc-2018 | 259 |
| poet | 338 |
| lottie | 80.7 |
| github_events | 316 |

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

|  | ours:errors-tree |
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

| bytes per byte | ours:errors-tree |
| --- | --: |
| strings_plain | 2.18 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.19 |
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
| products | 6.32 |
| events | 7.38 |
| size_10MB | 6.93 |
| twitter | 3.42 |
| citm_catalog | 2.47 |
| canada | 7.49 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.61 |

### The first call of `read` in a process, in times of a later one

|  | ours:errors-tree |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.06 |
| texts_lines | 1.04 |
| texts_french | 1.04 |
| texts_short | 1.06 |
| whitespace | 1.23 |
| small_containers | 1.08 |
| array_flat | 1.16 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.07 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.00 |
| size_1KB | 2.90 |
| size_100KB | 1.50 |
| size_10MB | 1.06 |
| twitter | 1.01 |
| citm_catalog | 1.08 |
| canada | 1.13 |
| twitterescaped | 0.999 |
| gsoc-2018 | 1.08 |
| poet | 1.03 |
| lottie | 1.08 |
| github_events | 1.90 |

### Instructions for each byte of text

|  | ours:errors-tree |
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
| texts_short, read | 74.1 |
| texts_short, write | 32.2 |
| whitespace, read | 16.4 |
| whitespace, write | 6.60 |
| small_containers, read | 228 |
| small_containers, write | 164 |
| array_flat, read | 54.9 |
| array_flat, write | 45.3 |
| object_flat, read | 240 |
| object_flat, write | 42.2 |
| records, read | 108 |
| records, write | 58.8 |
| nested_100, read | 292 |
| nested_100, write | 163 |
| integers, read | 131 |
| integers, write | 118 |
| decimals_17, read | 60.7 |
| decimals_17, write | 58.6 |
| exponents, read | 86.0 |
| exponents, write | 142 |
| orders, read | 93.4 |
| orders, write | 49.6 |
| products, read | 87.3 |
| products, write | 47.9 |
| events, read | 86.8 |
| events, write | 44.7 |
| documents_100k, read | 144 |
| documents_100k, write | 62.5 |
| size_1KB, read | 118 |
| size_1KB, write | 60.9 |
| size_100KB, read | 107 |
| size_100KB, write | 59.3 |
| size_10MB, read | 108 |
| size_10MB, write | 59.1 |
| twitter, read | 62.2 |
| twitter, write | 27.6 |
| citm_catalog, read | 38.4 |
| citm_catalog, write | 17.9 |
| canada, read | 72.3 |
| canada, write | 60.4 |
| twitterescaped, read | 82.4 |
| twitterescaped, write | 31.0 |
| gsoc-2018, read | 62.1 |
| gsoc-2018, write | 42.3 |
| poet, read | 58.7 |
| poet, write | 25.7 |
| lottie, read | 154 |
| lottie, write | 105 |
| github_events, read | 62.1 |
| github_events, write | 29.1 |

### Cycles for each byte of text

|  | ours:errors-tree |
| --- | --: |
| strings_plain, read | 6.32 |
| strings_plain, write | 5.69 |
| strings_escapes, read | 35.0 |
| strings_escapes, write | 19.3 |
| strings_unicode_escapes, read | 23.3 |
| strings_unicode_escapes, write | 2.37 |
| strings_non_ascii, read | 11.6 |
| strings_non_ascii, write | 5.90 |
| texts_lines, read | 14.5 |
| texts_lines, write | 9.90 |
| texts_french, read | 14.9 |
| texts_french, write | 5.78 |
| texts_short, read | 20.6 |
| texts_short, write | 8.37 |
| whitespace, read | 5.52 |
| whitespace, write | 2.12 |
| small_containers, read | 72.4 |
| small_containers, write | 46.4 |
| array_flat, read | 23.1 |
| array_flat, write | 16.4 |
| object_flat, read | 92.5 |
| object_flat, write | 8.24 |
| records, read | 29.7 |
| records, write | 15.0 |
| nested_100, read | 69.8 |
| nested_100, write | 34.1 |
| integers, read | 35.1 |
| integers, write | 32.5 |
| decimals_17, read | 14.3 |
| decimals_17, write | 16.4 |
| exponents, read | 23.9 |
| exponents, write | 39.1 |
| orders, read | 26.7 |
| orders, write | 12.0 |
| products, read | 24.4 |
| products, write | 11.6 |
| events, read | 25.7 |
| events, write | 11.1 |
| documents_100k, read | 43.0 |
| documents_100k, write | 16.7 |
| size_1KB, read | 31.5 |
| size_1KB, write | 14.1 |
| size_100KB, read | 29.0 |
| size_100KB, write | 14.6 |
| size_10MB, read | 30.3 |
| size_10MB, write | 14.9 |
| twitter, read | 16.9 |
| twitter, write | 6.32 |
| citm_catalog, read | 8.48 |
| citm_catalog, write | 3.92 |
| canada, read | 16.9 |
| canada, write | 14.9 |
| twitterescaped, read | 23.8 |
| twitterescaped, write | 7.19 |
| gsoc-2018, read | 12.3 |
| gsoc-2018, write | 8.07 |
| poet, read | 13.5 |
| poet, write | 6.22 |
| lottie, read | 41.0 |
| lottie, write | 26.1 |
| github_events, read | 16.0 |
| github_events, write | 6.60 |
