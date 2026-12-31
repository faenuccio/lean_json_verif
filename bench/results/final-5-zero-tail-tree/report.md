# Benchmark results: final-5-zero-tail-tree (final run)

Started 2026-12-31T12:22:24+01:00, finished 2026-12-31T12:28:11+01:00. Suite at commit `78e73c555bafeb9e`.

Measured by:

```
bench/bench.py run --final --name final-5-zero-tail-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:zero-tail-tree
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
| ours:zero-tail-tree | leanprover/lean4:v4.37.0 | `4431b45451` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:zero-tail-tree |
| --- | --: |
| strings_plain | 6381 |
| strings_escapes | 75.0 |
| strings_unicode_escapes | 138 |
| strings_non_ascii | 2253 |
| texts_lines | 328 |
| texts_french | 2339 |
| texts_short | 287 |
| whitespace | 829 |
| small_containers | 49.8 |
| array_flat | 195 |
| object_flat | 139 |
| records | 160 |
| nested_100 | 47.7 |
| integers | 107 |
| decimals_17 | 254 |
| exponents | 122 |
| orders | 146 |
| products | 195 |
| events | 195 |
| documents_100k | 85.6 |
| size_1KB | 151 |
| size_100KB | 167 |
| size_10MB | 154 |
| twitter | 415 |
| citm_catalog | 613 |
| canada | 219 |
| twitterescaped | 214 |
| gsoc-2018 | 563 |
| poet | 788 |
| lottie | 93.4 |
| github_events | 385 |

### `write`: write a tree compactly

| MB/s | ours:zero-tail-tree |
| --- | --: |
| strings_plain | 4934 |
| strings_escapes | 181 |
| strings_unicode_escapes | 7793 |
| strings_non_ascii | 2956 |
| texts_lines | 637 |
| texts_french | 3312 |
| texts_short | 701 |
| whitespace | 2256 |
| small_containers | 99.0 |
| array_flat | 278 |
| object_flat | 705 |
| records | 392 |
| nested_100 | 102 |
| integers | 221 |
| decimals_17 | 529 |
| exponents | 289 |
| orders | 449 |
| products | 533 |
| events | 574 |
| documents_100k | 303 |
| size_1KB | 411 |
| size_100KB | 418 |
| size_10MB | 388 |
| twitter | 1241 |
| citm_catalog | 1464 |
| canada | 461 |
| twitterescaped | 1102 |
| gsoc-2018 | 1505 |
| poet | 1778 |
| lottie | 244 |
| github_events | 1312 |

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

|  | ours:zero-tail-tree |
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

| bytes per byte | ours:zero-tail-tree |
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
| array_flat | 6.33 |
| object_flat | 7.42 |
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

|  | ours:zero-tail-tree |
| --- | --: |
| strings_plain | 2.03 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.39 |
| texts_lines | 1.07 |
| texts_french | 1.41 |
| texts_short | 1.14 |
| whitespace | 1.39 |
| small_containers | 1.07 |
| array_flat | 1.17 |
| object_flat | 1.15 |
| records | 1.16 |
| nested_100 | 1.09 |
| integers | 1.11 |
| decimals_17 | 1.12 |
| exponents | 1.07 |
| orders | 1.08 |
| products | 1.10 |
| events | 1.16 |
| documents_100k | 1.00 |
| size_1KB | 4.71 |
| size_100KB | 1.15 |
| size_10MB | 1.07 |
| twitter | 1.35 |
| citm_catalog | 1.07 |
| canada | 1.15 |
| twitterescaped | 1.23 |
| gsoc-2018 | 1.18 |
| poet | 1.37 |
| lottie | 1.16 |
| github_events | 1.85 |

### Instructions for each byte of text

|  | ours:zero-tail-tree |
| --- | --: |
| strings_plain, read | 1.53 |
| strings_plain, write | 1.28 |
| strings_escapes, read | 52.4 |
| strings_escapes, write | 24.1 |
| strings_unicode_escapes, read | 42.5 |
| strings_unicode_escapes, write | 0.889 |
| strings_non_ascii, read | 3.08 |
| strings_non_ascii, write | 1.71 |
| texts_lines, read | 18.4 |
| texts_lines, write | 7.15 |
| texts_french, read | 2.94 |
| texts_french, write | 1.69 |
| texts_short, read | 24.8 |
| texts_short, write | 9.02 |
| whitespace, read | 7.04 |
| whitespace, write | 1.37 |
| small_containers, read | 136 |
| small_containers, write | 72.0 |
| array_flat, read | 26.9 |
| array_flat, write | 8.52 |
| object_flat, read | 69.3 |
| object_flat, write | 16.9 |
| records, read | 53.9 |
| records, write | 23.3 |
| nested_100, read | 199 |
| nested_100, write | 64.6 |
| integers, read | 76.1 |
| integers, write | 21.3 |
| decimals_17, read | 38.3 |
| decimals_17, write | 12.5 |
| exponents, read | 65.4 |
| exponents, write | 18.1 |
| orders, read | 48.0 |
| orders, write | 18.0 |
| products, read | 40.4 |
| products, write | 15.7 |
| events, read | 40.5 |
| events, write | 16.0 |
| documents_100k, read | 87.3 |
| documents_100k, write | 28.7 |
| size_1KB, read | 60.9 |
| size_1KB, write | 25.8 |
| size_100KB, read | 53.6 |
| size_100KB, write | 23.6 |
| size_10MB, read | 54.2 |
| size_10MB, write | 23.4 |
| twitter, read | 21.7 |
| twitter, write | 8.04 |
| citm_catalog, read | 17.7 |
| citm_catalog, write | 7.45 |
| canada, read | 49.2 |
| canada, write | 22.0 |
| twitterescaped, read | 35.4 |
| twitterescaped, write | 9.03 |
| gsoc-2018, read | 13.6 |
| gsoc-2018, write | 4.84 |
| poet, read | 11.6 |
| poet, write | 4.68 |
| lottie, read | 93.9 |
| lottie, write | 42.5 |
| github_events, read | 23.1 |
| github_events, write | 8.20 |

### Cycles for each byte of text

|  | ours:zero-tail-tree |
| --- | --: |
| strings_plain, read | 0.330 |
| strings_plain, write | 0.419 |
| strings_escapes, read | 27.8 |
| strings_escapes, write | 11.7 |
| strings_unicode_escapes, read | 15.2 |
| strings_unicode_escapes, write | 0.269 |
| strings_non_ascii, read | 0.929 |
| strings_non_ascii, write | 0.709 |
| texts_lines, read | 6.42 |
| texts_lines, write | 3.30 |
| texts_french, read | 0.897 |
| texts_french, write | 0.633 |
| texts_short, read | 7.43 |
| texts_short, write | 2.97 |
| whitespace, read | 2.53 |
| whitespace, write | 0.936 |
| small_containers, read | 42.1 |
| small_containers, write | 21.3 |
| array_flat, read | 10.6 |
| array_flat, write | 7.50 |
| object_flat, read | 14.9 |
| object_flat, write | 2.91 |
| records, read | 13.1 |
| records, write | 5.31 |
| nested_100, read | 43.9 |
| nested_100, write | 20.3 |
| integers, read | 19.1 |
| integers, write | 9.50 |
| decimals_17, read | 8.27 |
| decimals_17, write | 3.96 |
| exponents, read | 17.2 |
| exponents, write | 7.27 |
| orders, read | 14.6 |
| orders, write | 4.63 |
| products, read | 11.0 |
| products, write | 3.92 |
| events, read | 10.8 |
| events, write | 3.62 |
| documents_100k, read | 23.6 |
| documents_100k, write | 6.91 |
| size_1KB, read | 14.3 |
| size_1KB, write | 5.05 |
| size_100KB, read | 12.5 |
| size_100KB, write | 4.99 |
| size_10MB, read | 13.5 |
| size_10MB, write | 5.39 |
| twitter, read | 5.11 |
| twitter, write | 1.67 |
| citm_catalog, read | 3.43 |
| citm_catalog, write | 1.43 |
| canada, read | 9.62 |
| canada, write | 4.57 |
| twitterescaped, read | 9.75 |
| twitterescaped, write | 1.92 |
| gsoc-2018, read | 3.67 |
| gsoc-2018, write | 1.38 |
| poet, read | 2.63 |
| poet, write | 1.18 |
| lottie, read | 22.2 |
| lottie, write | 8.54 |
| github_events, read | 5.34 |
| github_events, write | 1.61 |
