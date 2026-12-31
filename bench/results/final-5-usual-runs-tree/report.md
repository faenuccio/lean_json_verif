# Benchmark results: final-5-usual-runs-tree (final run)

Started 2026-12-31T12:54:49+01:00, finished 2026-12-31T13:00:35+01:00. Suite at commit `78e73c555bafeb9e`.

Measured by:

```
bench/bench.py run --final --name final-5-usual-runs-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:usual-runs-tree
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
* Other programs kept 0.0 processors busy (median; at most 0.5).
* Frequency while measuring: 2087 to 2100 MHz, median 2100. Temperature: 22 to 25 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:usual-runs-tree | leanprover/lean4:v4.37.0 | `228cd35248` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:usual-runs-tree |
| --- | --: |
| strings_plain | 6094 |
| strings_escapes | 75.1 |
| strings_unicode_escapes | 136 |
| strings_non_ascii | 2249 |
| texts_lines | 329 |
| texts_french | 2336 |
| texts_short | 284 |
| whitespace | 827 |
| small_containers | 50.1 |
| array_flat | 195 |
| object_flat | 139 |
| records | 160 |
| nested_100 | 48.2 |
| integers | 107 |
| decimals_17 | 254 |
| exponents | 121 |
| orders | 146 |
| products | 195 |
| events | 194 |
| documents_100k | 85.8 |
| size_1KB | 151 |
| size_100KB | 167 |
| size_10MB | 154 |
| twitter | 417 |
| citm_catalog | 609 |
| canada | 220 |
| twitterescaped | 215 |
| gsoc-2018 | 559 |
| poet | 774 |
| lottie | 93.4 |
| github_events | 384 |

### `write`: write a tree compactly

| MB/s | ours:usual-runs-tree |
| --- | --: |
| strings_plain | 4869 |
| strings_escapes | 182 |
| strings_unicode_escapes | 8757 |
| strings_non_ascii | 3652 |
| texts_lines | 643 |
| texts_french | 3640 |
| texts_short | 731 |
| whitespace | 2278 |
| small_containers | 100 |
| array_flat | 299 |
| object_flat | 740 |
| records | 400 |
| nested_100 | 101 |
| integers | 228 |
| decimals_17 | 535 |
| exponents | 293 |
| orders | 461 |
| products | 558 |
| events | 597 |
| documents_100k | 302 |
| size_1KB | 416 |
| size_100KB | 416 |
| size_10MB | 393 |
| twitter | 1402 |
| citm_catalog | 1490 |
| canada | 477 |
| twitterescaped | 1246 |
| gsoc-2018 | 1450 |
| poet | 1763 |
| lottie | 252 |
| github_events | 1334 |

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

|  | ours:usual-runs-tree |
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

| bytes per byte | ours:usual-runs-tree |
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

|  | ours:usual-runs-tree |
| --- | --: |
| strings_plain | 1.96 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.03 |
| strings_non_ascii | 1.38 |
| texts_lines | 1.07 |
| texts_french | 1.42 |
| texts_short | 1.14 |
| whitespace | 1.38 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.15 |
| records | 1.15 |
| nested_100 | 1.10 |
| integers | 1.11 |
| decimals_17 | 1.12 |
| exponents | 1.07 |
| orders | 1.08 |
| products | 1.10 |
| events | 1.16 |
| documents_100k | 1.000 |
| size_1KB | 4.79 |
| size_100KB | 1.14 |
| size_10MB | 1.07 |
| twitter | 1.35 |
| citm_catalog | 1.07 |
| canada | 1.15 |
| twitterescaped | 1.23 |
| gsoc-2018 | 1.18 |
| poet | 1.37 |
| lottie | 1.16 |
| github_events | 1.80 |

### Instructions for each byte of text

|  | ours:usual-runs-tree |
| --- | --: |
| strings_plain, read | 1.53 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 52.4 |
| strings_escapes, write | 24.1 |
| strings_unicode_escapes, read | 42.5 |
| strings_unicode_escapes, write | 0.887 |
| strings_non_ascii, read | 3.08 |
| strings_non_ascii, write | 1.70 |
| texts_lines, read | 18.4 |
| texts_lines, write | 7.14 |
| texts_french, read | 2.94 |
| texts_french, write | 1.67 |
| texts_short, read | 24.8 |
| texts_short, write | 8.97 |
| whitespace, read | 7.04 |
| whitespace, write | 1.38 |
| small_containers, read | 136 |
| small_containers, write | 71.9 |
| array_flat, read | 26.9 |
| array_flat, write | 8.57 |
| object_flat, read | 69.3 |
| object_flat, write | 16.8 |
| records, read | 53.9 |
| records, write | 23.3 |
| nested_100, read | 199 |
| nested_100, write | 64.6 |
| integers, read | 76.1 |
| integers, write | 20.9 |
| decimals_17, read | 38.3 |
| decimals_17, write | 12.9 |
| exponents, read | 65.4 |
| exponents, write | 18.7 |
| orders, read | 48.0 |
| orders, write | 18.0 |
| products, read | 40.4 |
| products, write | 15.7 |
| events, read | 40.5 |
| events, write | 15.9 |
| documents_100k, read | 87.3 |
| documents_100k, write | 28.8 |
| size_1KB, read | 60.9 |
| size_1KB, write | 25.9 |
| size_100KB, read | 53.6 |
| size_100KB, write | 23.6 |
| size_10MB, read | 54.2 |
| size_10MB, write | 23.4 |
| twitter, read | 21.7 |
| twitter, write | 7.99 |
| citm_catalog, read | 17.7 |
| citm_catalog, write | 7.45 |
| canada, read | 49.2 |
| canada, write | 22.3 |
| twitterescaped, read | 35.4 |
| twitterescaped, write | 8.97 |
| gsoc-2018, read | 13.6 |
| gsoc-2018, write | 4.83 |
| poet, read | 11.6 |
| poet, write | 4.66 |
| lottie, read | 93.9 |
| lottie, write | 42.5 |
| github_events, read | 23.1 |
| github_events, write | 8.17 |

### Cycles for each byte of text

|  | ours:usual-runs-tree |
| --- | --: |
| strings_plain, read | 0.346 |
| strings_plain, write | 0.427 |
| strings_escapes, read | 33.4 |
| strings_escapes, write | 11.5 |
| strings_unicode_escapes, read | 15.4 |
| strings_unicode_escapes, write | 0.239 |
| strings_non_ascii, read | 0.931 |
| strings_non_ascii, write | 0.580 |
| texts_lines, read | 6.74 |
| texts_lines, write | 3.25 |
| texts_french, read | 0.891 |
| texts_french, write | 0.565 |
| texts_short, read | 7.49 |
| texts_short, write | 2.85 |
| whitespace, read | 2.51 |
| whitespace, write | 0.926 |
| small_containers, read | 42.3 |
| small_containers, write | 17.4 |
| array_flat, read | 10.7 |
| array_flat, write | 7.12 |
| object_flat, read | 15.3 |
| object_flat, write | 2.85 |
| records, read | 13.1 |
| records, write | 5.19 |
| nested_100, read | 43.1 |
| nested_100, write | 20.6 |
| integers, read | 19.6 |
| integers, write | 9.20 |
| decimals_17, read | 8.23 |
| decimals_17, write | 3.94 |
| exponents, read | 17.3 |
| exponents, write | 7.14 |
| orders, read | 14.4 |
| orders, write | 4.52 |
| products, read | 10.8 |
| products, write | 3.74 |
| events, read | 10.9 |
| events, write | 3.50 |
| documents_100k, read | 24.4 |
| documents_100k, write | 6.92 |
| size_1KB, read | 14.6 |
| size_1KB, write | 4.92 |
| size_100KB, read | 12.5 |
| size_100KB, write | 5.06 |
| size_10MB, read | 13.7 |
| size_10MB, write | 5.31 |
| twitter, read | 4.99 |
| twitter, write | 1.49 |
| citm_catalog, read | 3.41 |
| citm_catalog, write | 1.40 |
| canada, read | 9.47 |
| canada, write | 4.40 |
| twitterescaped, read | 9.74 |
| twitterescaped, write | 1.67 |
| gsoc-2018, read | 3.73 |
| gsoc-2018, write | 1.45 |
| poet, read | 2.70 |
| poet, write | 1.19 |
| lottie, read | 22.2 |
| lottie, write | 8.26 |
| github_events, read | 5.39 |
| github_events, write | 1.58 |
