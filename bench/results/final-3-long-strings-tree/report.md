# Benchmark results: final-3-long-strings-tree (final run)

Started 2026-12-20T20:43:30+01:00, finished 2026-12-20T20:49:43+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-long-strings-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:long-strings-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 246 MB.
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
| ours:long-strings-tree | leanprover/lean4:v4.37.0 | `8c0d9d141f` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:long-strings-tree |
| --- | --: |
| strings_plain | 610 |
| strings_escapes | 62.6 |
| strings_unicode_escapes | 90.8 |
| strings_non_ascii | 181 |
| texts_lines | 183 |
| texts_french | 139 |
| texts_short | 131 |
| whitespace | 421 |
| small_containers | 29.7 |
| array_flat | 96.4 |
| object_flat | 23.0 |
| records | 75.5 |
| nested_100 | 31.0 |
| integers | 65.0 |
| decimals_17 | 160 |
| exponents | 89.8 |
| orders | 81.5 |
| products | 91.1 |
| events | 96.7 |
| documents_100k | 51.2 |
| size_1KB | 71.2 |
| size_100KB | 77.4 |
| size_10MB | 73.0 |
| twitter | 140 |
| citm_catalog | 267 |
| canada | 130 |
| twitterescaped | 102 |
| gsoc-2018 | 208 |
| poet | 167 |
| lottie | 54.5 |
| github_events | 163 |

### `write`: write a tree compactly

| MB/s | ours:long-strings-tree |
| --- | --: |
| strings_plain | 4772 |
| strings_escapes | 112 |
| strings_unicode_escapes | 7899 |
| strings_non_ascii | 2959 |
| texts_lines | 215 |
| texts_french | 3428 |
| texts_short | 487 |
| whitespace | 1688 |
| small_containers | 88.4 |
| array_flat | 204 |
| object_flat | 504 |
| records | 264 |
| nested_100 | 94.0 |
| integers | 133 |
| decimals_17 | 163 |
| exponents | 79.2 |
| orders | 320 |
| products | 328 |
| events | 365 |
| documents_100k | 216 |
| size_1KB | 313 |
| size_100KB | 274 |
| size_10MB | 263 |
| twitter | 752 |
| citm_catalog | 1080 |
| canada | 179 |
| twitterescaped | 667 |
| gsoc-2018 | 358 |
| poet | 1705 |
| lottie | 190 |
| github_events | 807 |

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

|  | ours:long-strings-tree |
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

| bytes per byte | ours:long-strings-tree |
| --- | --: |
| strings_plain | 2.14 |
| strings_escapes | 2.14 |
| strings_unicode_escapes | 2.14 |
| strings_non_ascii | 2.13 |
| texts_lines | 2.16 |
| texts_french | 2.14 |
| texts_short | 4.24 |
| whitespace | 4.24 |
| small_containers | 15.8 |
| array_flat | 9.50 |
| object_flat | 10.6 |
| records | 8.43 |
| nested_100 | 20.0 |
| integers | 13.7 |
| decimals_17 | 4.23 |
| exponents | 7.38 |
| orders | 6.33 |
| products | 4.23 |
| events | 5.29 |
| size_10MB | 5.88 |
| twitter | 6.78 |
| citm_catalog | 2.47 |
| canada | 8.43 |
| twitterescaped | 7.57 |
| gsoc-2018 | 3.18 |
| poet | 3.01 |

### The first call of `read` in a process, in times of a later one

|  | ours:long-strings-tree |
| --- | --: |
| strings_plain | 1.20 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.06 |
| texts_lines | 1.06 |
| texts_french | 1.05 |
| texts_short | 1.09 |
| whitespace | 1.28 |
| small_containers | 1.07 |
| array_flat | 1.12 |
| object_flat | 1.03 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.08 |
| products | 1.06 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.96 |
| size_100KB | 1.29 |
| size_10MB | 1.05 |
| twitter | 1.14 |
| citm_catalog | 1.07 |
| canada | 1.15 |
| twitterescaped | 1.14 |
| gsoc-2018 | 1.10 |
| poet | 1.07 |
| lottie | 1.09 |
| github_events | 1.38 |

### Instructions for each byte of text

|  | ours:long-strings-tree |
| --- | --: |
| strings_plain, read | 20.1 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 63.7 |
| strings_escapes, write | 48.8 |
| strings_unicode_escapes, read | 68.3 |
| strings_unicode_escapes, write | 0.852 |
| strings_non_ascii, read | 45.8 |
| strings_non_ascii, write | 1.66 |
| texts_lines, read | 52.0 |
| texts_lines, write | 50.9 |
| texts_french, read | 39.6 |
| texts_french, write | 1.64 |
| texts_short, read | 58.3 |
| texts_short, write | 10.8 |
| whitespace, read | 14.6 |
| whitespace, write | 3.15 |
| small_containers, read | 227 |
| small_containers, write | 76.2 |
| array_flat, read | 47.2 |
| array_flat, write | 21.6 |
| object_flat, read | 230 |
| object_flat, write | 21.6 |
| records, read | 104 |
| records, write | 30.0 |
| nested_100, read | 294 |
| nested_100, write | 67.0 |
| integers, read | 128 |
| integers, write | 54.1 |
| decimals_17, read | 57.4 |
| decimals_17, write | 45.2 |
| exponents, read | 84.4 |
| exponents, write | 95.9 |
| orders, read | 89.1 |
| orders, write | 23.7 |
| products, read | 82.9 |
| products, write | 24.7 |
| events, read | 80.9 |
| events, write | 21.6 |
| documents_100k, read | 136 |
| documents_100k, write | 35.9 |
| size_1KB, read | 114 |
| size_1KB, write | 31.9 |
| size_100KB, read | 103 |
| size_100KB, write | 29.9 |
| size_10MB, read | 104 |
| size_10MB, write | 29.9 |
| twitter, read | 57.1 |
| twitter, write | 12.7 |
| citm_catalog, read | 36.4 |
| citm_catalog, write | 9.52 |
| canada, read | 71.7 |
| canada, write | 49.5 |
| twitterescaped, read | 76.6 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 50.6 |
| gsoc-2018, write | 32.4 |
| poet, read | 57.0 |
| poet, write | 4.62 |
| lottie, read | 151 |
| lottie, write | 48.3 |
| github_events, read | 50.1 |
| github_events, write | 12.9 |

### Cycles for each byte of text

|  | ours:long-strings-tree |
| --- | --: |
| strings_plain, read | 3.43 |
| strings_plain, write | 0.440 |
| strings_escapes, read | 33.3 |
| strings_escapes, write | 18.6 |
| strings_unicode_escapes, read | 22.9 |
| strings_unicode_escapes, write | 0.266 |
| strings_non_ascii, read | 11.6 |
| strings_non_ascii, write | 0.709 |
| texts_lines, read | 11.4 |
| texts_lines, write | 9.76 |
| texts_french, read | 15.2 |
| texts_french, write | 0.618 |
| texts_short, read | 15.9 |
| texts_short, write | 4.25 |
| whitespace, read | 4.88 |
| whitespace, write | 1.24 |
| small_containers, read | 72.1 |
| small_containers, write | 23.4 |
| array_flat, read | 21.8 |
| array_flat, write | 10.2 |
| object_flat, read | 90.8 |
| object_flat, write | 4.16 |
| records, read | 27.6 |
| records, write | 8.00 |
| nested_100, read | 67.9 |
| nested_100, write | 22.1 |
| integers, read | 31.7 |
| integers, write | 15.5 |
| decimals_17, read | 13.1 |
| decimals_17, write | 14.0 |
| exponents, read | 23.1 |
| exponents, write | 26.3 |
| orders, read | 25.6 |
| orders, write | 6.47 |
| products, read | 22.9 |
| products, write | 6.40 |
| events, read | 21.6 |
| events, write | 5.67 |
| documents_100k, read | 41.0 |
| documents_100k, write | 9.48 |
| size_1KB, read | 32.3 |
| size_1KB, write | 6.70 |
| size_100KB, read | 27.3 |
| size_100KB, write | 7.81 |
| size_10MB, read | 28.2 |
| size_10MB, write | 7.88 |
| twitter, read | 14.9 |
| twitter, write | 2.77 |
| citm_catalog, read | 7.81 |
| citm_catalog, write | 1.92 |
| canada, read | 16.3 |
| canada, write | 11.3 |
| twitterescaped, read | 20.4 |
| twitterescaped, write | 3.16 |
| gsoc-2018, read | 10.0 |
| gsoc-2018, write | 5.75 |
| poet, read | 12.6 |
| poet, write | 1.20 |
| lottie, read | 36.7 |
| lottie, write | 10.9 |
| github_events, read | 12.9 |
| github_events, write | 2.63 |
