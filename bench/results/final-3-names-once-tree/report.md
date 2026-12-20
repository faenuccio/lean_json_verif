# Benchmark results: final-3-names-once-tree (final run)

Started 2026-12-20T22:43:56+01:00, finished 2026-12-20T22:49:51+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-names-once-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:names-once-tree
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
* Frequency while measuring: 2080 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:names-once-tree | leanprover/lean4:v4.37.0 | `6907290ac9` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:names-once-tree |
| --- | --: |
| strings_plain | 1460 |
| strings_escapes | 68.8 |
| strings_unicode_escapes | 91.8 |
| strings_non_ascii | 368 |
| texts_lines | 220 |
| texts_french | 285 |
| texts_short | 191 |
| whitespace | 816 |
| small_containers | 49.3 |
| array_flat | 198 |
| object_flat | 88.1 |
| records | 127 |
| nested_100 | 48.6 |
| integers | 96.0 |
| decimals_17 | 236 |
| exponents | 117 |
| orders | 118 |
| products | 150 |
| events | 151 |
| documents_100k | 67.8 |
| size_1KB | 119 |
| size_100KB | 131 |
| size_10MB | 122 |
| twitter | 264 |
| citm_catalog | 502 |
| canada | 201 |
| twitterescaped | 147 |
| gsoc-2018 | 279 |
| poet | 382 |
| lottie | 86.1 |
| github_events | 257 |

### `write`: write a tree compactly

| MB/s | ours:names-once-tree |
| --- | --: |
| strings_plain | 4759 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7892 |
| strings_non_ascii | 2977 |
| texts_lines | 199 |
| texts_french | 3366 |
| texts_short | 507 |
| whitespace | 1677 |
| small_containers | 87.5 |
| array_flat | 206 |
| object_flat | 499 |
| records | 270 |
| nested_100 | 94.3 |
| integers | 159 |
| decimals_17 | 231 |
| exponents | 81.4 |
| orders | 329 |
| products | 348 |
| events | 399 |
| documents_100k | 220 |
| size_1KB | 321 |
| size_100KB | 287 |
| size_10MB | 268 |
| twitter | 752 |
| citm_catalog | 1170 |
| canada | 245 |
| twitterescaped | 667 |
| gsoc-2018 | 612 |
| poet | 1743 |
| lottie | 205 |
| github_events | 784 |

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

|  | ours:names-once-tree |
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

| bytes per byte | ours:names-once-tree |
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
| records | 6.33 |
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

|  | ours:names-once-tree |
| --- | --: |
| strings_plain | 1.02 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.04 |
| texts_french | 1.06 |
| texts_short | 1.09 |
| whitespace | 1.39 |
| small_containers | 1.06 |
| array_flat | 1.18 |
| object_flat | 1.09 |
| records | 1.13 |
| nested_100 | 1.09 |
| integers | 1.10 |
| decimals_17 | 1.11 |
| exponents | 1.07 |
| orders | 1.07 |
| products | 1.08 |
| events | 1.09 |
| documents_100k | 1.00 |
| size_1KB | 3.76 |
| size_100KB | 1.10 |
| size_10MB | 1.05 |
| twitter | 1.24 |
| citm_catalog | 1.05 |
| canada | 1.14 |
| twitterescaped | 1.16 |
| gsoc-2018 | 1.09 |
| poet | 1.15 |
| lottie | 1.16 |
| github_events | 1.50 |

### Instructions for each byte of text

|  | ours:names-once-tree |
| --- | --: |
| strings_plain, read | 9.96 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 62.4 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.2 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 23.2 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 43.7 |
| texts_lines, write | 52.5 |
| texts_french, read | 15.3 |
| texts_french, write | 1.65 |
| texts_short, read | 39.8 |
| texts_short, write | 11.0 |
| whitespace, read | 7.07 |
| whitespace, write | 3.18 |
| small_containers, read | 137 |
| small_containers, write | 77.2 |
| array_flat, read | 27.5 |
| array_flat, write | 21.6 |
| object_flat, read | 97.1 |
| object_flat, write | 22.1 |
| records, read | 65.8 |
| records, write | 29.9 |
| nested_100, read | 199 |
| nested_100, write | 67.7 |
| integers, read | 87.9 |
| integers, write | 48.8 |
| decimals_17, read | 40.1 |
| decimals_17, write | 42.5 |
| exponents, read | 64.8 |
| exponents, write | 94.8 |
| orders, read | 60.6 |
| orders, write | 24.0 |
| products, read | 52.5 |
| products, write | 24.7 |
| events, read | 52.4 |
| events, write | 21.8 |
| documents_100k, read | 107 |
| documents_100k, write | 35.8 |
| size_1KB, read | 72.9 |
| size_1KB, write | 32.3 |
| size_100KB, read | 65.0 |
| size_100KB, write | 30.1 |
| size_10MB, read | 66.2 |
| size_10MB, write | 30.0 |
| twitter, read | 34.1 |
| twitter, write | 12.7 |
| citm_catalog, read | 20.6 |
| citm_catalog, write | 9.47 |
| canada, read | 51.0 |
| canada, write | 46.3 |
| twitterescaped, read | 53.5 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 39.1 |
| gsoc-2018, write | 15.3 |
| poet, read | 27.9 |
| poet, write | 4.71 |
| lottie, read | 99.0 |
| lottie, write | 48.6 |
| github_events, read | 34.1 |
| github_events, write | 13.2 |

### Cycles for each byte of text

|  | ours:names-once-tree |
| --- | --: |
| strings_plain, read | 1.43 |
| strings_plain, write | 0.443 |
| strings_escapes, read | 30.4 |
| strings_escapes, write | 19.9 |
| strings_unicode_escapes, read | 22.8 |
| strings_unicode_escapes, write | 0.275 |
| strings_non_ascii, read | 5.74 |
| strings_non_ascii, write | 0.706 |
| texts_lines, read | 9.58 |
| texts_lines, write | 10.6 |
| texts_french, read | 7.34 |
| texts_french, write | 0.623 |
| texts_short, read | 11.0 |
| texts_short, write | 4.12 |
| whitespace, read | 2.61 |
| whitespace, write | 1.27 |
| small_containers, read | 42.3 |
| small_containers, write | 23.9 |
| array_flat, read | 10.5 |
| array_flat, write | 10.1 |
| object_flat, read | 23.6 |
| object_flat, write | 4.15 |
| records, read | 16.6 |
| records, write | 7.74 |
| nested_100, read | 43.6 |
| nested_100, write | 21.7 |
| integers, read | 22.6 |
| integers, write | 13.1 |
| decimals_17, read | 8.84 |
| decimals_17, write | 9.09 |
| exponents, read | 18.1 |
| exponents, write | 25.7 |
| orders, read | 17.9 |
| orders, write | 6.40 |
| products, read | 14.1 |
| products, write | 6.03 |
| events, read | 13.9 |
| events, write | 5.21 |
| documents_100k, read | 30.8 |
| documents_100k, write | 9.39 |
| size_1KB, read | 17.6 |
| size_1KB, write | 6.28 |
| size_100KB, read | 16.0 |
| size_100KB, write | 7.28 |
| size_10MB, read | 17.1 |
| size_10MB, write | 7.93 |
| twitter, read | 7.96 |
| twitter, write | 2.78 |
| citm_catalog, read | 4.16 |
| citm_catalog, write | 1.79 |
| canada, read | 10.4 |
| canada, write | 8.90 |
| twitterescaped, read | 14.2 |
| twitterescaped, write | 3.11 |
| gsoc-2018, read | 7.44 |
| gsoc-2018, write | 3.41 |
| poet, read | 4.71 |
| poet, write | 1.20 |
| lottie, read | 24.3 |
| lottie, write | 10.2 |
| github_events, read | 8.19 |
| github_events, write | 2.67 |
