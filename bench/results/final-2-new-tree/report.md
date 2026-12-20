# Benchmark results: final-2-new-tree (final run)

Started 2026-12-20T17:03:32+01:00, finished 2026-12-20T17:10:00+01:00. Suite at commit `780f92a1d00d85ab`.

Measured by:

```
bench/bench.py run --final --name final-2-new-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:new-tree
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
* Frequency while measuring: 2087 to 2100 MHz, median 2100. Temperature: 24 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:new-tree |
| --- | --: |
| strings_plain | 318 |
| strings_escapes | 59.8 |
| strings_unicode_escapes | 91.1 |
| strings_non_ascii | 186 |
| texts_lines | 143 |
| texts_french | 138 |
| texts_short | 99.4 |
| whitespace | 335 |
| small_containers | 25.6 |
| array_flat | 89.1 |
| object_flat | 22.3 |
| records | 71.9 |
| nested_100 | 30.2 |
| integers | 63.0 |
| decimals_17 | 152 |
| exponents | 86.7 |
| orders | 77.5 |
| products | 86.6 |
| events | 88.3 |
| documents_100k | 47.6 |
| size_1KB | 66.2 |
| size_100KB | 72.4 |
| size_10MB | 69.8 |
| twitter | 121 |
| citm_catalog | 235 |
| canada | 131 |
| twitterescaped | 87.9 |
| gsoc-2018 | 170 |
| poet | 154 |
| lottie | 48.7 |
| github_events | 129 |

### `write`: write a tree compactly

| MB/s | ours:new-tree |
| --- | --: |
| strings_plain | 399 |
| strings_escapes | 106 |
| strings_unicode_escapes | 885 |
| strings_non_ascii | 352 |
| texts_lines | 207 |
| texts_french | 363 |
| texts_short | 246 |
| whitespace | 1024 |
| small_containers | 46.7 |
| array_flat | 140 |
| object_flat | 242 |
| records | 120 |
| nested_100 | 59.2 |
| integers | 66.3 |
| decimals_17 | 47.5 |
| exponents | 32.4 |
| orders | 150 |
| products | 133 |
| events | 166 |
| documents_100k | 111 |
| size_1KB | 122 |
| size_100KB | 121 |
| size_10MB | 119 |
| twitter | 323 |
| citm_catalog | 514 |
| canada | 52.1 |
| twitterescaped | 288 |
| gsoc-2018 | 256 |
| poet | 334 |
| lottie | 62.1 |
| github_events | 312 |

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

|  | ours:new-tree |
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

| bytes per byte | ours:new-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 3.18 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.18 |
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
| products | 6.32 |
| events | 7.37 |
| size_10MB | 7.14 |
| twitter | 3.42 |
| citm_catalog | 2.47 |
| canada | 7.48 |
| twitterescaped | 3.85 |
| gsoc-2018 | 3.17 |
| poet | 3.62 |

### The first call of `read` in a process, in times of a later one

|  | ours:new-tree |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.04 |
| texts_french | 1.04 |
| texts_short | 1.06 |
| whitespace | 1.15 |
| small_containers | 1.08 |
| array_flat | 1.11 |
| object_flat | 1.03 |
| records | 1.11 |
| nested_100 | 1.09 |
| integers | 1.14 |
| decimals_17 | 1.12 |
| exponents | 1.10 |
| orders | 1.08 |
| products | 1.07 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.92 |
| size_100KB | 1.48 |
| size_10MB | 1.06 |
| twitter | 1.01 |
| citm_catalog | 1.06 |
| canada | 1.14 |
| twitterescaped | 0.999 |
| gsoc-2018 | 1.08 |
| poet | 1.04 |
| lottie | 1.08 |
| github_events | 1.88 |

### Instructions for each byte of text

|  | ours:new-tree |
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
| whitespace, write | 6.74 |
| small_containers, read | 263 |
| small_containers, write | 167 |
| array_flat, read | 63.9 |
| array_flat, write | 45.3 |
| object_flat, read | 239 |
| object_flat, write | 42.1 |
| records, read | 107 |
| records, write | 67.3 |
| nested_100, read | 290 |
| nested_100, write | 163 |
| integers, read | 131 |
| integers, write | 121 |
| decimals_17, read | 60.3 |
| decimals_17, write | 170 |
| exponents, read | 85.2 |
| exponents, write | 235 |
| orders, read | 93.7 |
| orders, write | 55.7 |
| products, read | 87.2 |
| products, write | 62.1 |
| events, read | 85.9 |
| events, write | 50.2 |
| documents_100k, read | 143 |
| documents_100k, write | 70.9 |
| size_1KB, read | 120 |
| size_1KB, write | 70.0 |
| size_100KB, read | 107 |
| size_100KB, write | 67.9 |
| size_10MB, read | 107 |
| size_10MB, write | 67.6 |
| twitter, read | 62.7 |
| twitter, write | 27.6 |
| citm_catalog, read | 38.2 |
| citm_catalog, write | 18.0 |
| canada, read | 71.7 |
| canada, write | 166 |
| twitterescaped, read | 83.0 |
| twitterescaped, write | 31.0 |
| gsoc-2018, read | 61.9 |
| gsoc-2018, write | 42.2 |
| poet, read | 58.4 |
| poet, write | 25.7 |
| lottie, read | 162 |
| lottie, write | 132 |
| github_events, read | 61.9 |
| github_events, write | 29.2 |

### Cycles for each byte of text

|  | ours:new-tree |
| --- | --: |
| strings_plain, read | 6.64 |
| strings_plain, write | 5.23 |
| strings_escapes, read | 34.8 |
| strings_escapes, write | 19.6 |
| strings_unicode_escapes, read | 22.9 |
| strings_unicode_escapes, write | 2.36 |
| strings_non_ascii, read | 11.3 |
| strings_non_ascii, write | 5.94 |
| texts_lines, read | 14.8 |
| texts_lines, write | 10.1 |
| texts_french, read | 15.1 |
| texts_french, write | 5.82 |
| texts_short, read | 20.7 |
| texts_short, write | 8.57 |
| whitespace, read | 6.24 |
| whitespace, write | 2.05 |
| small_containers, read | 82.1 |
| small_containers, write | 44.8 |
| array_flat, read | 23.7 |
| array_flat, write | 13.3 |
| object_flat, read | 94.0 |
| object_flat, write | 8.62 |
| records, read | 29.3 |
| records, write | 17.4 |
| nested_100, read | 68.6 |
| nested_100, write | 34.8 |
| integers, read | 33.2 |
| integers, write | 30.8 |
| decimals_17, read | 13.7 |
| decimals_17, write | 43.8 |
| exponents, read | 25.6 |
| exponents, write | 64.8 |
| orders, read | 27.1 |
| orders, write | 14.1 |
| products, read | 24.1 |
| products, write | 15.7 |
| events, read | 23.5 |
| events, write | 12.7 |
| documents_100k, read | 44.2 |
| documents_100k, write | 18.7 |
| size_1KB, read | 31.6 |
| size_1KB, write | 17.1 |
| size_100KB, read | 28.9 |
| size_100KB, write | 17.1 |
| size_10MB, read | 29.7 |
| size_10MB, write | 17.4 |
| twitter, read | 17.3 |
| twitter, write | 6.46 |
| citm_catalog, read | 8.87 |
| citm_catalog, write | 4.11 |
| canada, read | 15.9 |
| canada, write | 40.4 |
| twitterescaped, read | 23.8 |
| twitterescaped, write | 7.21 |
| gsoc-2018, read | 12.1 |
| gsoc-2018, write | 8.11 |
| poet, read | 13.7 |
| poet, write | 6.26 |
| lottie, read | 42.9 |
| lottie, write | 32.9 |
| github_events, read | 16.3 |
| github_events, write | 6.73 |
