# Benchmark results: final-3-floats-tree (final run)

Started 2026-12-20T20:17:01+01:00, finished 2026-12-20T20:23:14+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-floats-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:floats-tree
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 246 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 31 texts equal; 31 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.3% typically; more than 5 % for 0 of 62 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 62.
* Processes measured: 310; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.1).
* Frequency while measuring: 2084 to 2100 MHz, median 2100. Temperature: 25 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:floats-tree | leanprover/lean4:v4.37.0 | `841a57e614` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:floats-tree |
| --- | --: |
| strings_plain | 304 |
| strings_escapes | 58.8 |
| strings_unicode_escapes | 90.5 |
| strings_non_ascii | 186 |
| texts_lines | 143 |
| texts_french | 140 |
| texts_short | 100 |
| whitespace | 414 |
| small_containers | 29.8 |
| array_flat | 96.7 |
| object_flat | 22.5 |
| records | 72.0 |
| nested_100 | 31.3 |
| integers | 64.7 |
| decimals_17 | 159 |
| exponents | 87.7 |
| orders | 78.0 |
| products | 86.3 |
| events | 89.2 |
| documents_100k | 48.4 |
| size_1KB | 69.1 |
| size_100KB | 73.5 |
| size_10MB | 69.8 |
| twitter | 133 |
| citm_catalog | 266 |
| canada | 131 |
| twitterescaped | 97.4 |
| gsoc-2018 | 171 |
| poet | 163 |
| lottie | 53.5 |
| github_events | 136 |

### `write`: write a tree compactly

| MB/s | ours:floats-tree |
| --- | --: |
| strings_plain | 414 |
| strings_escapes | 112 |
| strings_unicode_escapes | 955 |
| strings_non_ascii | 391 |
| texts_lines | 214 |
| texts_french | 396 |
| texts_short | 286 |
| whitespace | 1680 |
| small_containers | 87.3 |
| array_flat | 205 |
| object_flat | 343 |
| records | 227 |
| nested_100 | 93.2 |
| integers | 133 |
| decimals_17 | 166 |
| exponents | 79.5 |
| orders | 250 |
| products | 252 |
| events | 256 |
| documents_100k | 191 |
| size_1KB | 257 |
| size_100KB | 235 |
| size_10MB | 227 |
| twitter | 417 |
| citm_catalog | 933 |
| canada | 181 |
| twitterescaped | 371 |
| gsoc-2018 | 268 |
| poet | 370 |
| lottie | 176 |
| github_events | 382 |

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

|  | ours:floats-tree |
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

| bytes per byte | ours:floats-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 2.13 |
| strings_unicode_escapes | 2.13 |
| strings_non_ascii | 2.13 |
| texts_lines | 2.13 |
| texts_french | 2.13 |
| texts_short | 4.23 |
| whitespace | 4.23 |
| small_containers | 15.8 |
| array_flat | 9.47 |
| object_flat | 10.6 |
| records | 8.43 |
| nested_100 | 20.0 |
| integers | 13.7 |
| decimals_17 | 4.23 |
| exponents | 7.37 |
| orders | 6.33 |
| products | 4.23 |
| events | 5.28 |
| size_10MB | 5.88 |
| twitter | 6.75 |
| citm_catalog | 2.47 |
| canada | 8.42 |
| twitterescaped | 7.57 |
| gsoc-2018 | 3.17 |
| poet | 3.00 |

### The first call of `read` in a process, in times of a later one

|  | ours:floats-tree |
| --- | --: |
| strings_plain | 1.08 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.06 |
| texts_lines | 1.05 |
| texts_french | 1.05 |
| texts_short | 1.07 |
| whitespace | 1.24 |
| small_containers | 1.08 |
| array_flat | 1.13 |
| object_flat | 1.04 |
| records | 1.09 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.11 |
| exponents | 1.10 |
| orders | 1.07 |
| products | 1.06 |
| events | 1.07 |
| documents_100k | 1.01 |
| size_1KB | 2.91 |
| size_100KB | 1.28 |
| size_10MB | 1.05 |
| twitter | 1.13 |
| citm_catalog | 1.06 |
| canada | 1.16 |
| twitterescaped | 1.13 |
| gsoc-2018 | 1.08 |
| poet | 1.07 |
| lottie | 1.09 |
| github_events | 1.30 |

### Instructions for each byte of text

|  | ours:floats-tree |
| --- | --: |
| strings_plain, read | 37.8 |
| strings_plain, write | 23.2 |
| strings_escapes, read | 77.8 |
| strings_escapes, write | 48.0 |
| strings_unicode_escapes, read | 68.1 |
| strings_unicode_escapes, write | 9.47 |
| strings_non_ascii, read | 45.4 |
| strings_non_ascii, write | 23.3 |
| texts_lines, read | 69.2 |
| texts_lines, write | 51.0 |
| texts_french, read | 39.2 |
| texts_french, write | 23.3 |
| texts_short, read | 72.6 |
| texts_short, write | 27.1 |
| whitespace, read | 14.6 |
| whitespace, write | 3.15 |
| small_containers, read | 227 |
| small_containers, write | 77.6 |
| array_flat, read | 47.2 |
| array_flat, write | 21.6 |
| object_flat, read | 241 |
| object_flat, write | 31.7 |
| records, read | 107 |
| records, write | 36.3 |
| nested_100, read | 294 |
| nested_100, write | 69.5 |
| integers, read | 128 |
| integers, write | 54.1 |
| decimals_17, read | 57.4 |
| decimals_17, write | 45.2 |
| exponents, read | 84.4 |
| exponents, write | 95.9 |
| orders, read | 93.4 |
| orders, write | 33.6 |
| products, read | 87.2 |
| products, write | 33.8 |
| events, read | 87.0 |
| events, write | 31.8 |
| documents_100k, read | 143 |
| documents_100k, write | 42.2 |
| size_1KB, read | 118 |
| size_1KB, write | 38.3 |
| size_100KB, read | 106 |
| size_100KB, write | 36.4 |
| size_10MB, read | 108 |
| size_10MB, write | 36.3 |
| twitter, read | 60.0 |
| twitter, write | 22.1 |
| citm_catalog, read | 36.6 |
| citm_catalog, write | 11.4 |
| canada, read | 71.7 |
| canada, write | 49.5 |
| twitterescaped, read | 79.9 |
| twitterescaped, write | 24.8 |
| gsoc-2018, read | 61.6 |
| gsoc-2018, write | 40.8 |
| poet, read | 58.0 |
| poet, write | 23.2 |
| lottie, read | 153 |
| lottie, write | 52.7 |
| github_events, read | 60.5 |
| github_events, write | 24.5 |

### Cycles for each byte of text

|  | ours:floats-tree |
| --- | --: |
| strings_plain, read | 6.92 |
| strings_plain, write | 5.09 |
| strings_escapes, read | 34.9 |
| strings_escapes, write | 18.6 |
| strings_unicode_escapes, read | 23.0 |
| strings_unicode_escapes, write | 2.22 |
| strings_non_ascii, read | 11.2 |
| strings_non_ascii, write | 5.41 |
| texts_lines, read | 14.9 |
| texts_lines, write | 9.79 |
| texts_french, read | 14.9 |
| texts_french, write | 5.22 |
| texts_short, read | 21.1 |
| texts_short, write | 7.31 |
| whitespace, read | 5.12 |
| whitespace, write | 1.24 |
| small_containers, read | 72.8 |
| small_containers, write | 24.2 |
| array_flat, read | 21.7 |
| array_flat, write | 11.1 |
| object_flat, read | 92.0 |
| object_flat, write | 6.06 |
| records, read | 29.1 |
| records, write | 9.03 |
| nested_100, read | 68.1 |
| nested_100, write | 22.2 |
| integers, read | 36.7 |
| integers, write | 15.5 |
| decimals_17, read | 13.2 |
| decimals_17, write | 11.2 |
| exponents, read | 24.0 |
| exponents, write | 26.2 |
| orders, read | 26.6 |
| orders, write | 8.43 |
| products, read | 25.6 |
| products, write | 8.29 |
| events, read | 23.8 |
| events, write | 8.18 |
| documents_100k, read | 41.3 |
| documents_100k, write | 10.9 |
| size_1KB, read | 30.8 |
| size_1KB, write | 8.06 |
| size_100KB, read | 28.7 |
| size_100KB, write | 9.06 |
| size_10MB, read | 29.9 |
| size_10MB, write | 9.14 |
| twitter, read | 15.8 |
| twitter, write | 5.04 |
| citm_catalog, read | 7.88 |
| citm_catalog, write | 2.26 |
| canada, read | 15.8 |
| canada, write | 11.8 |
| twitterescaped, read | 21.4 |
| twitterescaped, write | 5.59 |
| gsoc-2018, read | 11.8 |
| gsoc-2018, write | 7.64 |
| poet, read | 12.9 |
| poet, write | 5.63 |
| lottie, read | 38.9 |
| lottie, write | 12.0 |
| github_events, read | 15.2 |
| github_events, write | 5.44 |
