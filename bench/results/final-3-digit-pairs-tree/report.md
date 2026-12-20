# Benchmark results: final-3-digit-pairs-tree (final run)

Started 2026-12-20T22:10:12+01:00, finished 2026-12-20T22:16:19+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-digit-pairs-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:digit-pairs-tree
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
* Frequency while measuring: 2083 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:digit-pairs-tree | leanprover/lean4:v4.37.0 | `8f3d5d47ac` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:digit-pairs-tree |
| --- | --: |
| strings_plain | 1305 |
| strings_escapes | 68.8 |
| strings_unicode_escapes | 91.7 |
| strings_non_ascii | 207 |
| texts_lines | 218 |
| texts_french | 152 |
| texts_short | 155 |
| whitespace | 580 |
| small_containers | 30.7 |
| array_flat | 110 |
| object_flat | 24.0 |
| records | 88.0 |
| nested_100 | 33.6 |
| integers | 67.2 |
| decimals_17 | 172 |
| exponents | 87.8 |
| orders | 93.4 |
| products | 105 |
| events | 111 |
| documents_100k | 55.0 |
| size_1KB | 80.6 |
| size_100KB | 90.9 |
| size_10MB | 85.1 |
| twitter | 165 |
| citm_catalog | 326 |
| canada | 146 |
| twitterescaped | 112 |
| gsoc-2018 | 255 |
| poet | 202 |
| lottie | 60.5 |
| github_events | 200 |

### `write`: write a tree compactly

| MB/s | ours:digit-pairs-tree |
| --- | --: |
| strings_plain | 4758 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7911 |
| strings_non_ascii | 2926 |
| texts_lines | 199 |
| texts_french | 3362 |
| texts_short | 508 |
| whitespace | 1708 |
| small_containers | 88.5 |
| array_flat | 210 |
| object_flat | 523 |
| records | 271 |
| nested_100 | 95.4 |
| integers | 150 |
| decimals_17 | 224 |
| exponents | 81.6 |
| orders | 328 |
| products | 347 |
| events | 400 |
| documents_100k | 221 |
| size_1KB | 329 |
| size_100KB | 280 |
| size_10MB | 268 |
| twitter | 751 |
| citm_catalog | 1160 |
| canada | 245 |
| twitterescaped | 666 |
| gsoc-2018 | 613 |
| poet | 1728 |
| lottie | 203 |
| github_events | 794 |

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

|  | ours:digit-pairs-tree |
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

| bytes per byte | ours:digit-pairs-tree |
| --- | --: |
| strings_plain | 2.14 |
| strings_escapes | 2.16 |
| strings_unicode_escapes | 2.16 |
| strings_non_ascii | 2.14 |
| texts_lines | 2.16 |
| texts_french | 2.13 |
| texts_short | 4.24 |
| whitespace | 4.26 |
| small_containers | 15.8 |
| array_flat | 9.49 |
| object_flat | 10.6 |
| records | 8.46 |
| nested_100 | 20.0 |
| integers | 13.7 |
| decimals_17 | 4.26 |
| exponents | 7.41 |
| orders | 6.33 |
| products | 4.26 |
| events | 5.31 |
| size_10MB | 5.89 |
| twitter | 6.78 |
| citm_catalog | 2.47 |
| canada | 8.45 |
| twitterescaped | 7.69 |
| gsoc-2018 | 3.18 |
| poet | 3.01 |

### The first call of `read` in a process, in times of a later one

|  | ours:digit-pairs-tree |
| --- | --: |
| strings_plain | 1.44 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.08 |
| texts_lines | 1.07 |
| texts_french | 1.04 |
| texts_short | 1.09 |
| whitespace | 1.36 |
| small_containers | 1.08 |
| array_flat | 1.14 |
| object_flat | 1.03 |
| records | 1.11 |
| nested_100 | 1.08 |
| integers | 1.13 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.09 |
| products | 1.07 |
| events | 1.09 |
| documents_100k | 1.01 |
| size_1KB | 3.04 |
| size_100KB | 1.35 |
| size_10MB | 1.06 |
| twitter | 1.16 |
| citm_catalog | 1.08 |
| canada | 1.17 |
| twitterescaped | 1.16 |
| gsoc-2018 | 1.11 |
| poet | 1.09 |
| lottie | 1.11 |
| github_events | 1.45 |

### Instructions for each byte of text

|  | ours:digit-pairs-tree |
| --- | --: |
| strings_plain, read | 10.3 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 62.7 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.5 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 39.4 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 43.9 |
| texts_lines, write | 52.5 |
| texts_french, read | 33.6 |
| texts_french, write | 1.65 |
| texts_short, read | 50.8 |
| texts_short, write | 11.0 |
| whitespace, read | 9.19 |
| whitespace, write | 3.15 |
| small_containers, read | 224 |
| small_containers, write | 76.6 |
| array_flat, read | 39.8 |
| array_flat, write | 21.6 |
| object_flat, read | 219 |
| object_flat, write | 22.1 |
| records, read | 94.8 |
| records, write | 29.9 |
| nested_100, read | 287 |
| nested_100, write | 67.7 |
| integers, read | 128 |
| integers, write | 48.1 |
| decimals_17, read | 53.3 |
| decimals_17, write | 42.4 |
| exponents, read | 85.0 |
| exponents, write | 94.5 |
| orders, read | 80.5 |
| orders, write | 24.0 |
| products, read | 74.7 |
| products, write | 24.6 |
| events, read | 73.0 |
| events, write | 21.8 |
| documents_100k, read | 129 |
| documents_100k, write | 35.8 |
| size_1KB, read | 105 |
| size_1KB, write | 32.2 |
| size_100KB, read | 93.8 |
| size_100KB, write | 30.1 |
| size_10MB, read | 95.3 |
| size_10MB, write | 30.0 |
| twitter, read | 49.9 |
| twitter, write | 12.7 |
| citm_catalog, read | 31.1 |
| citm_catalog, write | 9.44 |
| canada, read | 67.7 |
| canada, write | 46.2 |
| twitterescaped, read | 70.8 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 41.9 |
| gsoc-2018, write | 15.3 |
| poet, read | 45.0 |
| poet, write | 4.71 |
| lottie, read | 145 |
| lottie, write | 48.3 |
| github_events, read | 43.1 |
| github_events, write | 13.1 |

### Cycles for each byte of text

|  | ours:digit-pairs-tree |
| --- | --: |
| strings_plain, read | 1.60 |
| strings_plain, write | 0.439 |
| strings_escapes, read | 30.1 |
| strings_escapes, write | 19.8 |
| strings_unicode_escapes, read | 24.7 |
| strings_unicode_escapes, write | 0.268 |
| strings_non_ascii, read | 10.2 |
| strings_non_ascii, write | 0.718 |
| texts_lines, read | 9.66 |
| texts_lines, write | 10.5 |
| texts_french, read | 13.6 |
| texts_french, write | 0.628 |
| texts_short, read | 13.5 |
| texts_short, write | 4.10 |
| whitespace, read | 3.63 |
| whitespace, write | 1.14 |
| small_containers, read | 68.3 |
| small_containers, write | 22.1 |
| array_flat, read | 18.8 |
| array_flat, write | 9.82 |
| object_flat, read | 87.2 |
| object_flat, write | 3.99 |
| records, read | 23.7 |
| records, write | 7.69 |
| nested_100, read | 62.3 |
| nested_100, write | 21.8 |
| integers, read | 31.7 |
| integers, write | 13.9 |
| decimals_17, read | 12.1 |
| decimals_17, write | 8.92 |
| exponents, read | 24.2 |
| exponents, write | 25.5 |
| orders, read | 23.1 |
| orders, write | 6.38 |
| products, read | 20.0 |
| products, write | 6.03 |
| events, read | 18.9 |
| events, write | 6.54 |
| documents_100k, read | 38.4 |
| documents_100k, write | 9.45 |
| size_1KB, read | 25.7 |
| size_1KB, write | 6.35 |
| size_100KB, read | 23.0 |
| size_100KB, write | 7.46 |
| size_10MB, read | 24.3 |
| size_10MB, write | 7.89 |
| twitter, read | 12.7 |
| twitter, write | 2.78 |
| citm_catalog, read | 6.46 |
| citm_catalog, write | 1.82 |
| canada, read | 13.9 |
| canada, write | 8.44 |
| twitterescaped, read | 17.7 |
| twitterescaped, write | 3.14 |
| gsoc-2018, read | 8.25 |
| gsoc-2018, write | 3.41 |
| poet, read | 10.3 |
| poet, write | 1.19 |
| lottie, read | 34.6 |
| lottie, write | 10.3 |
| github_events, read | 10.5 |
| github_events, write | 2.65 |
