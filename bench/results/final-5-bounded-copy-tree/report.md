# Benchmark results: final-5-bounded-copy-tree (final run)

Started 2026-12-31T11:17:14+01:00, finished 2026-12-31T11:23:07+01:00. Suite at commit `78e73c555bafeb9e`.

Measured by:

```
bench/bench.py run --final --name final-5-bounded-copy-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:bounded-copy-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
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
* Frequency while measuring: 2086 to 2100 MHz, median 2100. Temperature: 22 to 25 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:bounded-copy-tree | leanprover/lean4:v4.37.0 | `c2723741b5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:bounded-copy-tree |
| --- | --: |
| strings_plain | 6360 |
| strings_escapes | 75.2 |
| strings_unicode_escapes | 137 |
| strings_non_ascii | 2246 |
| texts_lines | 328 |
| texts_french | 2336 |
| texts_short | 285 |
| whitespace | 823 |
| small_containers | 48.6 |
| array_flat | 192 |
| object_flat | 139 |
| records | 155 |
| nested_100 | 48.6 |
| integers | 93.1 |
| decimals_17 | 224 |
| exponents | 113 |
| orders | 144 |
| products | 189 |
| events | 190 |
| documents_100k | 85.7 |
| size_1KB | 147 |
| size_100KB | 162 |
| size_10MB | 149 |
| twitter | 413 |
| citm_catalog | 550 |
| canada | 193 |
| twitterescaped | 215 |
| gsoc-2018 | 562 |
| poet | 785 |
| lottie | 90.6 |
| github_events | 380 |

### `write`: write a tree compactly

| MB/s | ours:bounded-copy-tree |
| --- | --: |
| strings_plain | 5065 |
| strings_escapes | 182 |
| strings_unicode_escapes | 7919 |
| strings_non_ascii | 3029 |
| texts_lines | 666 |
| texts_french | 3536 |
| texts_short | 502 |
| whitespace | 1701 |
| small_containers | 87.6 |
| array_flat | 212 |
| object_flat | 514 |
| records | 275 |
| nested_100 | 94.2 |
| integers | 161 |
| decimals_17 | 458 |
| exponents | 84.7 |
| orders | 345 |
| products | 387 |
| events | 449 |
| documents_100k | 220 |
| size_1KB | 317 |
| size_100KB | 289 |
| size_10MB | 275 |
| twitter | 1009 |
| citm_catalog | 1311 |
| canada | 431 |
| twitterescaped | 890 |
| gsoc-2018 | 1371 |
| poet | 1751 |
| lottie | 205 |
| github_events | 1149 |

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

|  | ours:bounded-copy-tree |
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

| bytes per byte | ours:bounded-copy-tree |
| --- | --: |
| strings_plain | 1.08 |
| strings_escapes | 1.08 |
| strings_unicode_escapes | 1.08 |
| strings_non_ascii | 1.08 |
| texts_lines | 1.08 |
| texts_french | 1.08 |
| texts_short | 3.18 |
| whitespace | 3.18 |
| small_containers | 8.42 |
| array_flat | 6.32 |
| object_flat | 7.41 |
| records | 6.32 |
| nested_100 | 14.7 |
| integers | 7.37 |
| decimals_17 | 3.18 |
| exponents | 4.23 |
| orders | 3.18 |
| products | 3.18 |
| events | 5.28 |
| size_10MB | 3.99 |
| twitter | 3.42 |
| citm_catalog | 0.0379 |
| canada | 4.69 |
| twitterescaped | 3.85 |
| gsoc-2018 | 1.91 |
| poet | 3.60 |

### The first call of `read` in a process, in times of a later one

|  | ours:bounded-copy-tree |
| --- | --: |
| strings_plain | 2.03 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.39 |
| texts_lines | 1.07 |
| texts_french | 1.41 |
| texts_short | 1.14 |
| whitespace | 1.38 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.15 |
| records | 1.15 |
| nested_100 | 1.09 |
| integers | 1.10 |
| decimals_17 | 1.11 |
| exponents | 1.07 |
| orders | 1.08 |
| products | 1.10 |
| events | 1.17 |
| documents_100k | 1.00 |
| size_1KB | 4.78 |
| size_100KB | 1.12 |
| size_10MB | 1.07 |
| twitter | 1.35 |
| citm_catalog | 1.05 |
| canada | 1.14 |
| twitterescaped | 1.24 |
| gsoc-2018 | 1.18 |
| poet | 1.36 |
| lottie | 1.16 |
| github_events | 1.81 |

### Instructions for each byte of text

|  | ours:bounded-copy-tree |
| --- | --: |
| strings_plain, read | 1.53 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 52.4 |
| strings_escapes, write | 24.3 |
| strings_unicode_escapes, read | 42.5 |
| strings_unicode_escapes, write | 0.851 |
| strings_non_ascii, read | 3.09 |
| strings_non_ascii, write | 1.66 |
| texts_lines, read | 18.4 |
| texts_lines, write | 7.09 |
| texts_french, read | 2.94 |
| texts_french, write | 1.64 |
| texts_short, read | 24.8 |
| texts_short, write | 10.7 |
| whitespace, read | 6.86 |
| whitespace, write | 3.17 |
| small_containers, read | 135 |
| small_containers, write | 76.4 |
| array_flat, read | 27.2 |
| array_flat, write | 21.6 |
| object_flat, read | 68.7 |
| object_flat, write | 21.5 |
| records, read | 54.3 |
| records, write | 29.4 |
| nested_100, read | 199 |
| nested_100, write | 66.8 |
| integers, read | 87.3 |
| integers, write | 48.5 |
| decimals_17, read | 39.9 |
| decimals_17, write | 19.9 |
| exponents, read | 64.2 |
| exponents, write | 95.0 |
| orders, read | 48.0 |
| orders, write | 22.2 |
| products, read | 40.7 |
| products, write | 21.5 |
| events, read | 41.0 |
| events, write | 19.1 |
| documents_100k, read | 87.4 |
| documents_100k, write | 35.3 |
| size_1KB, read | 60.6 |
| size_1KB, write | 31.7 |
| size_100KB, read | 53.4 |
| size_100KB, write | 29.5 |
| size_10MB, read | 54.6 |
| size_10MB, write | 29.4 |
| twitter, read | 21.2 |
| twitter, write | 9.78 |
| citm_catalog, read | 17.9 |
| citm_catalog, write | 8.14 |
| canada, read | 50.5 |
| canada, write | 25.2 |
| twitterescaped, read | 35.3 |
| twitterescaped, write | 11.0 |
| gsoc-2018, read | 13.5 |
| gsoc-2018, write | 5.00 |
| poet, read | 11.5 |
| poet, write | 4.61 |
| lottie, read | 93.7 |
| lottie, write | 47.4 |
| github_events, read | 22.8 |
| github_events, write | 8.77 |

### Cycles for each byte of text

|  | ours:bounded-copy-tree |
| --- | --: |
| strings_plain, read | 0.331 |
| strings_plain, write | 0.373 |
| strings_escapes, read | 27.9 |
| strings_escapes, write | 11.5 |
| strings_unicode_escapes, read | 15.2 |
| strings_unicode_escapes, write | 0.264 |
| strings_non_ascii, read | 0.933 |
| strings_non_ascii, write | 0.686 |
| texts_lines, read | 6.36 |
| texts_lines, write | 3.15 |
| texts_french, read | 0.896 |
| texts_french, write | 0.594 |
| texts_short, read | 7.36 |
| texts_short, write | 4.13 |
| whitespace, read | 2.53 |
| whitespace, write | 1.24 |
| small_containers, read | 43.1 |
| small_containers, write | 23.8 |
| array_flat, read | 10.8 |
| array_flat, write | 9.83 |
| object_flat, read | 14.9 |
| object_flat, write | 3.97 |
| records, read | 13.7 |
| records, write | 7.54 |
| nested_100, read | 42.9 |
| nested_100, write | 22.2 |
| integers, read | 22.5 |
| integers, write | 14.9 |
| decimals_17, read | 9.42 |
| decimals_17, write | 4.57 |
| exponents, read | 18.6 |
| exponents, write | 24.3 |
| orders, read | 14.4 |
| orders, write | 6.07 |
| products, read | 11.1 |
| products, write | 5.35 |
| events, read | 11.0 |
| events, write | 4.66 |
| documents_100k, read | 24.5 |
| documents_100k, write | 9.51 |
| size_1KB, read | 13.9 |
| size_1KB, write | 6.61 |
| size_100KB, read | 12.8 |
| size_100KB, write | 7.21 |
| size_10MB, read | 13.9 |
| size_10MB, write | 7.71 |
| twitter, read | 5.11 |
| twitter, write | 2.08 |
| citm_catalog, read | 3.78 |
| citm_catalog, write | 1.27 |
| canada, read | 10.9 |
| canada, write | 4.87 |
| twitterescaped, read | 9.80 |
| twitterescaped, write | 2.37 |
| gsoc-2018, read | 3.73 |
| gsoc-2018, write | 1.54 |
| poet, read | 2.68 |
| poet, write | 1.19 |
| lottie, read | 23.0 |
| lottie, write | 9.98 |
| github_events, read | 5.48 |
| github_events, write | 1.82 |
