# Benchmark results: final-2-writer-tree (final run)

Started 2026-12-20T17:14:34+01:00, finished 2026-12-20T17:20:46+01:00. Suite at commit `780f92a1d00d85ab`.

Measured by:

```
bench/bench.py run --final --name final-2-writer-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:writer-tree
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
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 24 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:writer-tree | leanprover/lean4:v4.37.0 | `bca59baff1` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:writer-tree |
| --- | --: |
| strings_plain | 321 |
| strings_escapes | 60.1 |
| strings_unicode_escapes | 91.6 |
| strings_non_ascii | 181 |
| texts_lines | 143 |
| texts_french | 140 |
| texts_short | 100 |
| whitespace | 385 |
| small_containers | 28.7 |
| array_flat | 89.6 |
| object_flat | 22.5 |
| records | 70.6 |
| nested_100 | 30.4 |
| integers | 60.1 |
| decimals_17 | 147 |
| exponents | 82.9 |
| orders | 77.8 |
| products | 85.0 |
| events | 87.6 |
| documents_100k | 48.1 |
| size_1KB | 67.4 |
| size_100KB | 72.5 |
| size_10MB | 68.5 |
| twitter | 124 |
| citm_catalog | 249 |
| canada | 124 |
| twitterescaped | 88.5 |
| gsoc-2018 | 169 |
| poet | 154 |
| lottie | 51.4 |
| github_events | 129 |

### `write`: write a tree compactly

| MB/s | ours:writer-tree |
| --- | --: |
| strings_plain | 368 |
| strings_escapes | 112 |
| strings_unicode_escapes | 896 |
| strings_non_ascii | 355 |
| texts_lines | 213 |
| texts_french | 360 |
| texts_short | 280 |
| whitespace | 1714 |
| small_containers | 88.3 |
| array_flat | 213 |
| object_flat | 367 |
| records | 238 |
| nested_100 | 95.2 |
| integers | 129 |
| decimals_17 | 181 |
| exponents | 78.5 |
| orders | 258 |
| products | 260 |
| events | 271 |
| documents_100k | 199 |
| size_1KB | 276 |
| size_100KB | 242 |
| size_10MB | 236 |
| twitter | 445 |
| citm_catalog | 951 |
| canada | 185 |
| twitterescaped | 394 |
| gsoc-2018 | 266 |
| poet | 372 |
| lottie | 180 |
| github_events | 381 |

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

|  | ours:writer-tree |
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

| bytes per byte | ours:writer-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.22 |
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
| decimals_17 | 6.32 |
| exponents | 9.47 |
| orders | 7.38 |
| products | 6.32 |
| events | 7.37 |
| size_10MB | 6.93 |
| twitter | 3.45 |
| citm_catalog | 2.48 |
| canada | 7.49 |
| twitterescaped | 3.87 |
| gsoc-2018 | 3.17 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:writer-tree |
| --- | --: |
| strings_plain | 1.05 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.04 |
| texts_french | 1.06 |
| texts_short | 1.06 |
| whitespace | 1.23 |
| small_containers | 1.08 |
| array_flat | 1.14 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.09 |
| integers | 1.13 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.08 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.89 |
| size_100KB | 1.49 |
| size_10MB | 1.06 |
| twitter | 1.01 |
| citm_catalog | 1.07 |
| canada | 1.14 |
| twitterescaped | 0.998 |
| gsoc-2018 | 1.08 |
| poet | 1.04 |
| lottie | 1.08 |
| github_events | 1.90 |

### Instructions for each byte of text

|  | ours:writer-tree |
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

|  | ours:writer-tree |
| --- | --: |
| strings_plain, read | 6.39 |
| strings_plain, write | 5.67 |
| strings_escapes, read | 34.8 |
| strings_escapes, write | 18.5 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 2.33 |
| strings_non_ascii, read | 11.5 |
| strings_non_ascii, write | 5.86 |
| texts_lines, read | 14.8 |
| texts_lines, write | 9.88 |
| texts_french, read | 15.2 |
| texts_french, write | 5.84 |
| texts_short, read | 21.0 |
| texts_short, write | 7.54 |
| whitespace, read | 5.43 |
| whitespace, write | 1.21 |
| small_containers, read | 80.5 |
| small_containers, write | 24.1 |
| array_flat, read | 23.1 |
| array_flat, write | 9.71 |
| object_flat, read | 93.0 |
| object_flat, write | 5.68 |
| records, read | 29.8 |
| records, write | 8.60 |
| nested_100, read | 67.4 |
| nested_100, write | 21.8 |
| integers, read | 34.4 |
| integers, write | 15.1 |
| decimals_17, read | 14.9 |
| decimals_17, write | 11.4 |
| exponents, read | 25.1 |
| exponents, write | 26.7 |
| orders, read | 26.8 |
| orders, write | 8.12 |
| products, read | 24.7 |
| products, write | 8.12 |
| events, read | 23.9 |
| events, write | 7.52 |
| documents_100k, read | 44.2 |
| documents_100k, write | 13.0 |
| size_1KB, read | 31.4 |
| size_1KB, write | 7.67 |
| size_100KB, read | 28.7 |
| size_100KB, write | 8.50 |
| size_10MB, read | 30.4 |
| size_10MB, write | 8.85 |
| twitter, read | 16.8 |
| twitter, write | 4.83 |
| citm_catalog, read | 8.46 |
| citm_catalog, write | 2.16 |
| canada, read | 17.3 |
| canada, write | 10.8 |
| twitterescaped, read | 23.6 |
| twitterescaped, write | 5.44 |
| gsoc-2018, read | 12.4 |
| gsoc-2018, write | 7.82 |
| poet, read | 13.8 |
| poet, write | 5.62 |
| lottie, read | 40.6 |
| lottie, write | 11.6 |
| github_events, read | 16.1 |
| github_events, write | 5.50 |
