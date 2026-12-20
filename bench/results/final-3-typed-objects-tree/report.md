# Benchmark results: final-3-typed-objects-tree (final run)

Started 2026-12-20T21:35:50+01:00, finished 2026-12-20T21:42:00+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-typed-objects-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:typed-objects-tree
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
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:typed-objects-tree | leanprover/lean4:v4.37.0 | `9ef4678de9` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:typed-objects-tree |
| --- | --: |
| strings_plain | 1303 |
| strings_escapes | 68.7 |
| strings_unicode_escapes | 91.6 |
| strings_non_ascii | 191 |
| texts_lines | 217 |
| texts_french | 152 |
| texts_short | 150 |
| whitespace | 578 |
| small_containers | 30.6 |
| array_flat | 110 |
| object_flat | 23.6 |
| records | 84.7 |
| nested_100 | 33.4 |
| integers | 66.8 |
| decimals_17 | 171 |
| exponents | 88.6 |
| orders | 90.9 |
| products | 100 |
| events | 107 |
| documents_100k | 53.5 |
| size_1KB | 77.7 |
| size_100KB | 87.6 |
| size_10MB | 81.8 |
| twitter | 160 |
| citm_catalog | 317 |
| canada | 143 |
| twitterescaped | 111 |
| gsoc-2018 | 252 |
| poet | 177 |
| lottie | 58.7 |
| github_events | 196 |

### `write`: write a tree compactly

| MB/s | ours:typed-objects-tree |
| --- | --: |
| strings_plain | 4723 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7896 |
| strings_non_ascii | 2939 |
| texts_lines | 199 |
| texts_french | 3318 |
| texts_short | 504 |
| whitespace | 1685 |
| small_containers | 88.6 |
| array_flat | 202 |
| object_flat | 505 |
| records | 263 |
| nested_100 | 94.1 |
| integers | 134 |
| decimals_17 | 181 |
| exponents | 75.8 |
| orders | 322 |
| products | 327 |
| events | 358 |
| documents_100k | 213 |
| size_1KB | 312 |
| size_100KB | 280 |
| size_10MB | 262 |
| twitter | 737 |
| citm_catalog | 1088 |
| canada | 187 |
| twitterescaped | 656 |
| gsoc-2018 | 606 |
| poet | 1709 |
| lottie | 192 |
| github_events | 785 |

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

|  | ours:typed-objects-tree |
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

| bytes per byte | ours:typed-objects-tree |
| --- | --: |
| strings_plain | 2.16 |
| strings_escapes | 2.16 |
| strings_unicode_escapes | 2.16 |
| strings_non_ascii | 2.13 |
| texts_lines | 2.13 |
| texts_french | 2.13 |
| texts_short | 4.23 |
| whitespace | 4.26 |
| small_containers | 15.8 |
| array_flat | 9.50 |
| object_flat | 10.6 |
| records | 8.43 |
| nested_100 | 20.0 |
| integers | 13.7 |
| decimals_17 | 4.26 |
| exponents | 7.37 |
| orders | 6.33 |
| products | 4.23 |
| events | 5.31 |
| size_10MB | 5.89 |
| twitter | 6.85 |
| citm_catalog | 2.50 |
| canada | 8.42 |
| twitterescaped | 7.57 |
| gsoc-2018 | 3.17 |
| poet | 3.02 |

### The first call of `read` in a process, in times of a later one

|  | ours:typed-objects-tree |
| --- | --: |
| strings_plain | 1.43 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.05 |
| texts_lines | 1.07 |
| texts_french | 1.05 |
| texts_short | 1.10 |
| whitespace | 1.35 |
| small_containers | 1.07 |
| array_flat | 1.14 |
| object_flat | 1.04 |
| records | 1.11 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.09 |
| products | 1.07 |
| events | 1.09 |
| documents_100k | 1.01 |
| size_1KB | 3.21 |
| size_100KB | 1.33 |
| size_10MB | 1.06 |
| twitter | 1.16 |
| citm_catalog | 1.08 |
| canada | 1.17 |
| twitterescaped | 1.16 |
| gsoc-2018 | 1.11 |
| poet | 1.08 |
| lottie | 1.10 |
| github_events | 1.45 |

### Instructions for each byte of text

|  | ours:typed-objects-tree |
| --- | --: |
| strings_plain, read | 10.3 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 62.8 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.5 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 43.8 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 43.9 |
| texts_lines, write | 52.5 |
| texts_french, read | 33.6 |
| texts_french, write | 1.65 |
| texts_short, read | 51.7 |
| texts_short, write | 11.0 |
| whitespace, read | 9.19 |
| whitespace, write | 3.15 |
| small_containers, read | 226 |
| small_containers, write | 76.6 |
| array_flat, read | 39.8 |
| array_flat, write | 21.6 |
| object_flat, read | 225 |
| object_flat, write | 22.1 |
| records, read | 101 |
| records, write | 30.5 |
| nested_100, read | 291 |
| nested_100, write | 67.7 |
| integers, read | 128 |
| integers, write | 54.1 |
| decimals_17, read | 53.3 |
| decimals_17, write | 45.2 |
| exponents, read | 85.0 |
| exponents, write | 95.9 |
| orders, read | 85.6 |
| orders, write | 24.1 |
| products, read | 79.3 |
| products, write | 25.0 |
| events, read | 76.6 |
| events, write | 22.0 |
| documents_100k, read | 134 |
| documents_100k, write | 36.4 |
| size_1KB, read | 112 |
| size_1KB, write | 32.4 |
| size_100KB, read | 100 |
| size_100KB, write | 30.4 |
| size_10MB, read | 102 |
| size_10MB, write | 30.4 |
| twitter, read | 53.1 |
| twitter, write | 12.7 |
| citm_catalog, read | 32.3 |
| citm_catalog, write | 9.60 |
| canada, read | 67.7 |
| canada, write | 49.5 |
| twitterescaped, read | 72.4 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 42.4 |
| gsoc-2018, write | 15.3 |
| poet, read | 54.6 |
| poet, write | 4.71 |
| lottie, read | 148 |
| lottie, write | 48.9 |
| github_events, read | 44.5 |
| github_events, write | 13.2 |

### Cycles for each byte of text

|  | ours:typed-objects-tree |
| --- | --: |
| strings_plain, read | 1.60 |
| strings_plain, write | 0.446 |
| strings_escapes, read | 30.6 |
| strings_escapes, write | 20.2 |
| strings_unicode_escapes, read | 22.7 |
| strings_unicode_escapes, write | 0.265 |
| strings_non_ascii, read | 10.9 |
| strings_non_ascii, write | 0.720 |
| texts_lines, read | 9.62 |
| texts_lines, write | 10.4 |
| texts_french, read | 13.7 |
| texts_french, write | 0.634 |
| texts_short, read | 14.0 |
| texts_short, write | 4.22 |
| whitespace, read | 3.64 |
| whitespace, write | 1.22 |
| small_containers, read | 68.1 |
| small_containers, write | 23.5 |
| array_flat, read | 18.8 |
| array_flat, write | 10.2 |
| object_flat, read | 89.6 |
| object_flat, write | 4.14 |
| records, read | 24.7 |
| records, write | 8.01 |
| nested_100, read | 63.3 |
| nested_100, write | 22.1 |
| integers, read | 31.2 |
| integers, write | 15.3 |
| decimals_17, read | 12.2 |
| decimals_17, write | 11.3 |
| exponents, read | 23.4 |
| exponents, write | 27.1 |
| orders, read | 23.1 |
| orders, write | 6.46 |
| products, read | 20.7 |
| products, write | 6.44 |
| events, read | 19.6 |
| events, write | 5.89 |
| documents_100k, read | 40.6 |
| documents_100k, write | 9.86 |
| size_1KB, read | 26.7 |
| size_1KB, write | 6.75 |
| size_100KB, read | 24.0 |
| size_100KB, write | 7.52 |
| size_10MB, read | 25.4 |
| size_10MB, write | 7.89 |
| twitter, read | 13.1 |
| twitter, write | 2.84 |
| citm_catalog, read | 6.64 |
| citm_catalog, write | 1.91 |
| canada, read | 14.5 |
| canada, write | 9.74 |
| twitterescaped, read | 18.8 |
| twitterescaped, write | 3.21 |
| gsoc-2018, read | 8.35 |
| gsoc-2018, write | 3.45 |
| poet, read | 11.8 |
| poet, write | 1.22 |
| lottie, read | 35.8 |
| lottie, write | 11.0 |
| github_events, read | 10.7 |
| github_events, write | 2.71 |
