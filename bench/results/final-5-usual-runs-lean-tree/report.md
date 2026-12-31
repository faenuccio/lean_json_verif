# Benchmark results: final-5-usual-runs-lean-tree (final run)

Started 2026-12-31T13:02:51+01:00, finished 2026-12-31T13:08:46+01:00. Suite at commit `78e73c555bafeb9e`.

Measured by:

```
bench/bench.py run --final --name final-5-usual-runs-lean-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:usual-runs-lean-tree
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
* Other programs kept 0.0 processors busy (median; at most 0.3).
* Frequency while measuring: 2083 to 2100 MHz, median 2100. Temperature: 22 to 25 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:usual-runs-lean-tree | leanprover/lean4:v4.37.0 | `228cd35248` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:usual-runs-lean-tree |
| --- | --: |
| strings_plain | 1460 |
| strings_escapes | 66.3 |
| strings_unicode_escapes | 89.6 |
| strings_non_ascii | 364 |
| texts_lines | 277 |
| texts_french | 286 |
| texts_short | 192 |
| whitespace | 816 |
| small_containers | 50.2 |
| array_flat | 197 |
| object_flat | 87.7 |
| records | 130 |
| nested_100 | 49.5 |
| integers | 106 |
| decimals_17 | 254 |
| exponents | 122 |
| orders | 120 |
| products | 155 |
| events | 156 |
| documents_100k | 69.2 |
| size_1KB | 120 |
| size_100KB | 134 |
| size_10MB | 125 |
| twitter | 275 |
| citm_catalog | 551 |
| canada | 223 |
| twitterescaped | 146 |
| gsoc-2018 | 366 |
| poet | 380 |
| lottie | 88.0 |
| github_events | 271 |

### `write`: write a tree compactly

| MB/s | ours:usual-runs-lean-tree |
| --- | --: |
| strings_plain | 4791 |
| strings_escapes | 105 |
| strings_unicode_escapes | 7846 |
| strings_non_ascii | 2958 |
| texts_lines | 203 |
| texts_french | 3404 |
| texts_short | 506 |
| whitespace | 1830 |
| small_containers | 93.1 |
| array_flat | 214 |
| object_flat | 520 |
| records | 276 |
| nested_100 | 94.8 |
| integers | 192 |
| decimals_17 | 278 |
| exponents | 84.0 |
| orders | 336 |
| products | 370 |
| events | 418 |
| documents_100k | 221 |
| size_1KB | 321 |
| size_100KB | 294 |
| size_10MB | 276 |
| twitter | 780 |
| citm_catalog | 1300 |
| canada | 284 |
| twitterescaped | 693 |
| gsoc-2018 | 609 |
| poet | 1733 |
| lottie | 220 |
| github_events | 801 |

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

|  | ours:usual-runs-lean-tree |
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

| bytes per byte | ours:usual-runs-lean-tree |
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

|  | ours:usual-runs-lean-tree |
| --- | --: |
| strings_plain | 1.24 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.08 |
| texts_french | 1.06 |
| texts_short | 1.09 |
| whitespace | 1.37 |
| small_containers | 1.06 |
| array_flat | 1.17 |
| object_flat | 1.09 |
| records | 1.13 |
| nested_100 | 1.10 |
| integers | 1.11 |
| decimals_17 | 1.12 |
| exponents | 1.08 |
| orders | 1.07 |
| products | 1.08 |
| events | 1.14 |
| documents_100k | 1.00 |
| size_1KB | 3.62 |
| size_100KB | 1.11 |
| size_10MB | 1.06 |
| twitter | 1.24 |
| citm_catalog | 1.04 |
| canada | 1.15 |
| twitterescaped | 1.15 |
| gsoc-2018 | 1.12 |
| poet | 1.18 |
| lottie | 1.15 |
| github_events | 1.53 |

### Instructions for each byte of text

|  | ours:usual-runs-lean-tree |
| --- | --: |
| strings_plain, read | 9.96 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 64.0 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 69.1 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 23.2 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 27.4 |
| texts_lines, write | 52.5 |
| texts_french, read | 15.2 |
| texts_french, write | 1.65 |
| texts_short, read | 39.6 |
| texts_short, write | 11.0 |
| whitespace, read | 7.04 |
| whitespace, write | 2.71 |
| small_containers, read | 137 |
| small_containers, write | 68.4 |
| array_flat, read | 26.9 |
| array_flat, write | 21.6 |
| object_flat, read | 96.9 |
| object_flat, write | 22.1 |
| records, read | 65.3 |
| records, write | 29.4 |
| nested_100, read | 201 |
| nested_100, write | 67.6 |
| integers, read | 76.1 |
| integers, write | 38.4 |
| decimals_17, read | 38.3 |
| decimals_17, write | 35.8 |
| exponents, read | 65.4 |
| exponents, write | 95.3 |
| orders, read | 60.2 |
| orders, write | 23.4 |
| products, read | 51.8 |
| products, write | 23.6 |
| events, read | 51.8 |
| events, write | 20.9 |
| documents_100k, read | 107 |
| documents_100k, write | 35.3 |
| size_1KB, read | 72.9 |
| size_1KB, write | 31.7 |
| size_100KB, read | 65.0 |
| size_100KB, write | 29.6 |
| size_10MB, read | 65.7 |
| size_10MB, write | 29.5 |
| twitter, read | 33.0 |
| twitter, write | 12.5 |
| citm_catalog, read | 20.1 |
| citm_catalog, write | 8.54 |
| canada, read | 49.2 |
| canada, write | 40.6 |
| twitterescaped, read | 54.0 |
| twitterescaped, write | 14.0 |
| gsoc-2018, read | 25.9 |
| gsoc-2018, write | 15.3 |
| poet, read | 27.9 |
| poet, write | 4.71 |
| lottie, read | 98.7 |
| lottie, write | 44.9 |
| github_events, read | 32.4 |
| github_events, write | 13.0 |

### Cycles for each byte of text

|  | ours:usual-runs-lean-tree |
| --- | --: |
| strings_plain, read | 1.43 |
| strings_plain, write | 0.437 |
| strings_escapes, read | 31.5 |
| strings_escapes, write | 20.1 |
| strings_unicode_escapes, read | 23.3 |
| strings_unicode_escapes, write | 0.265 |
| strings_non_ascii, read | 5.68 |
| strings_non_ascii, write | 0.703 |
| texts_lines, read | 7.49 |
| texts_lines, write | 10.3 |
| texts_french, read | 7.30 |
| texts_french, write | 0.617 |
| texts_short, read | 10.8 |
| texts_short, write | 4.19 |
| whitespace, read | 2.58 |
| whitespace, write | 1.14 |
| small_containers, read | 42.1 |
| small_containers, write | 22.5 |
| array_flat, read | 10.5 |
| array_flat, write | 9.67 |
| object_flat, read | 24.0 |
| object_flat, write | 4.02 |
| records, read | 16.1 |
| records, write | 7.69 |
| nested_100, read | 42.1 |
| nested_100, write | 22.2 |
| integers, read | 19.8 |
| integers, write | 10.9 |
| decimals_17, read | 8.28 |
| decimals_17, write | 7.63 |
| exponents, read | 17.3 |
| exponents, write | 25.0 |
| orders, read | 17.5 |
| orders, write | 6.28 |
| products, read | 13.5 |
| products, write | 5.67 |
| events, read | 13.3 |
| events, write | 5.05 |
| documents_100k, read | 29.3 |
| documents_100k, write | 9.36 |
| size_1KB, read | 17.8 |
| size_1KB, write | 6.61 |
| size_100KB, read | 15.7 |
| size_100KB, write | 7.07 |
| size_10MB, read | 16.9 |
| size_10MB, write | 7.64 |
| twitter, read | 7.63 |
| twitter, write | 2.66 |
| citm_catalog, read | 3.80 |
| citm_catalog, write | 1.60 |
| canada, read | 9.41 |
| canada, write | 7.47 |
| twitterescaped, read | 14.5 |
| twitterescaped, write | 3.01 |
| gsoc-2018, read | 5.72 |
| gsoc-2018, write | 3.43 |
| poet, read | 5.48 |
| poet, write | 1.21 |
| lottie, read | 23.8 |
| lottie, write | 9.29 |
| github_events, read | 7.70 |
| github_events, write | 2.62 |
