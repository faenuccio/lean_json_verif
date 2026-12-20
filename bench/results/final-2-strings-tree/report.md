# Benchmark results: final-2-strings-tree (final run)

Started 2026-12-20T17:32:13+01:00, finished 2026-12-20T17:38:27+01:00. Suite at commit `780f92a1d00d85ab`.

Measured by:

```
bench/bench.py run --final --name final-2-strings-tree --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write --libraries ours:strings-tree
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
* Frequency while measuring: 2085 to 2100 MHz, median 2100. Temperature: 24 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:strings-tree | leanprover/lean4:v4.37.0 | `b22bebed22` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:strings-tree |
| --- | --: |
| strings_plain | 1163 |
| strings_escapes | 65.4 |
| strings_unicode_escapes | 91.6 |
| strings_non_ascii | 190 |
| texts_lines | 187 |
| texts_french | 133 |
| texts_short | 131 |
| whitespace | 417 |
| small_containers | 29.6 |
| array_flat | 98.7 |
| object_flat | 23.3 |
| records | 76.7 |
| nested_100 | 31.8 |
| integers | 65.1 |
| decimals_17 | 158 |
| exponents | 87.9 |
| orders | 82.9 |
| products | 92.0 |
| events | 98.2 |
| documents_100k | 51.2 |
| size_1KB | 71.8 |
| size_100KB | 78.0 |
| size_10MB | 74.3 |
| twitter | 143 |
| citm_catalog | 272 |
| canada | 130 |
| twitterescaped | 104 |
| gsoc-2018 | 229 |
| poet | 173 |
| lottie | 54.3 |
| github_events | 169 |

### `write`: write a tree compactly

| MB/s | ours:strings-tree |
| --- | --: |
| strings_plain | 4719 |
| strings_escapes | 109 |
| strings_unicode_escapes | 7776 |
| strings_non_ascii | 2970 |
| texts_lines | 208 |
| texts_french | 3426 |
| texts_short | 500 |
| whitespace | 1690 |
| small_containers | 87.9 |
| array_flat | 205 |
| object_flat | 500 |
| records | 262 |
| nested_100 | 93.8 |
| integers | 133 |
| decimals_17 | 161 |
| exponents | 79.6 |
| orders | 320 |
| products | 324 |
| events | 360 |
| documents_100k | 214 |
| size_1KB | 307 |
| size_100KB | 278 |
| size_10MB | 261 |
| twitter | 750 |
| citm_catalog | 1072 |
| canada | 181 |
| twitterescaped | 666 |
| gsoc-2018 | 614 |
| poet | 1696 |
| lottie | 189 |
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

|  | ours:strings-tree |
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

| bytes per byte | ours:strings-tree |
| --- | --: |
| strings_plain | 2.13 |
| strings_escapes | 2.16 |
| strings_unicode_escapes | 2.16 |
| strings_non_ascii | 2.13 |
| texts_lines | 2.13 |
| texts_french | 2.16 |
| texts_short | 4.23 |
| whitespace | 4.24 |
| small_containers | 15.8 |
| array_flat | 9.48 |
| object_flat | 10.6 |
| records | 8.44 |
| nested_100 | 20.0 |
| integers | 13.7 |
| decimals_17 | 4.24 |
| exponents | 7.38 |
| orders | 6.33 |
| products | 4.24 |
| events | 5.29 |
| size_10MB | 5.88 |
| twitter | 6.85 |
| citm_catalog | 2.48 |
| canada | 8.43 |
| twitterescaped | 7.60 |
| gsoc-2018 | 3.18 |
| poet | 3.01 |

### The first call of `read` in a process, in times of a later one

|  | ours:strings-tree |
| --- | --: |
| strings_plain | 1.37 |
| strings_escapes | 1.02 |
| strings_unicode_escapes | 1.04 |
| strings_non_ascii | 1.07 |
| texts_lines | 1.05 |
| texts_french | 1.04 |
| texts_short | 1.09 |
| whitespace | 1.26 |
| small_containers | 1.07 |
| array_flat | 1.14 |
| object_flat | 1.04 |
| records | 1.10 |
| nested_100 | 1.08 |
| integers | 1.12 |
| decimals_17 | 1.11 |
| exponents | 1.09 |
| orders | 1.08 |
| products | 1.06 |
| events | 1.08 |
| documents_100k | 1.01 |
| size_1KB | 2.94 |
| size_100KB | 1.30 |
| size_10MB | 1.05 |
| twitter | 1.13 |
| citm_catalog | 1.07 |
| canada | 1.15 |
| twitterescaped | 1.14 |
| gsoc-2018 | 1.11 |
| poet | 1.08 |
| lottie | 1.09 |
| github_events | 1.36 |

### Instructions for each byte of text

|  | ours:strings-tree |
| --- | --: |
| strings_plain, read | 11.6 |
| strings_plain, write | 1.27 |
| strings_escapes, read | 63.7 |
| strings_escapes, write | 50.4 |
| strings_unicode_escapes, read | 67.5 |
| strings_unicode_escapes, write | 0.859 |
| strings_non_ascii, read | 44.2 |
| strings_non_ascii, write | 1.67 |
| texts_lines, read | 47.4 |
| texts_lines, write | 52.5 |
| texts_french, read | 37.5 |
| texts_french, write | 1.65 |
| texts_short, read | 56.6 |
| texts_short, write | 11.0 |
| whitespace, read | 14.6 |
| whitespace, write | 3.15 |
| small_containers, read | 228 |
| small_containers, write | 76.6 |
| array_flat, read | 47.2 |
| array_flat, write | 21.6 |
| object_flat, read | 230 |
| object_flat, write | 22.1 |
| records, read | 103 |
| records, write | 30.5 |
| nested_100, read | 295 |
| nested_100, write | 67.7 |
| integers, read | 129 |
| integers, write | 54.1 |
| decimals_17, read | 57.6 |
| decimals_17, write | 45.2 |
| exponents, read | 84.7 |
| exponents, write | 95.9 |
| orders, read | 88.4 |
| orders, write | 24.1 |
| products, read | 82.3 |
| products, write | 25.0 |
| events, read | 80.3 |
| events, write | 22.0 |
| documents_100k, read | 136 |
| documents_100k, write | 36.4 |
| size_1KB, read | 114 |
| size_1KB, write | 32.4 |
| size_100KB, read | 102 |
| size_100KB, write | 30.4 |
| size_10MB, read | 104 |
| size_10MB, write | 30.4 |
| twitter, read | 55.9 |
| twitter, write | 12.7 |
| citm_catalog, read | 36.4 |
| citm_catalog, write | 9.60 |
| canada, read | 71.9 |
| canada, write | 49.5 |
| twitterescaped, read | 75.4 |
| twitterescaped, write | 14.3 |
| gsoc-2018, read | 44.4 |
| gsoc-2018, write | 15.3 |
| poet, read | 54.8 |
| poet, write | 4.71 |
| lottie, read | 151 |
| lottie, write | 48.9 |
| github_events, read | 47.0 |
| github_events, write | 13.2 |

### Cycles for each byte of text

|  | ours:strings-tree |
| --- | --: |
| strings_plain, read | 1.81 |
| strings_plain, write | 0.439 |
| strings_escapes, read | 31.6 |
| strings_escapes, write | 19.5 |
| strings_unicode_escapes, read | 22.6 |
| strings_unicode_escapes, write | 0.269 |
| strings_non_ascii, read | 10.9 |
| strings_non_ascii, write | 0.709 |
| texts_lines, read | 11.2 |
| texts_lines, write | 9.97 |
| texts_french, read | 15.4 |
| texts_french, write | 0.612 |
| texts_short, read | 15.7 |
| texts_short, write | 4.21 |
| whitespace, read | 5.08 |
| whitespace, write | 1.23 |
| small_containers, read | 71.0 |
| small_containers, write | 23.9 |
| array_flat, read | 21.3 |
| array_flat, write | 10.1 |
| object_flat, read | 89.8 |
| object_flat, write | 4.20 |
| records, read | 27.1 |
| records, write | 8.08 |
| nested_100, read | 66.3 |
| nested_100, write | 22.1 |
| integers, read | 31.7 |
| integers, write | 15.6 |
| decimals_17, read | 12.9 |
| decimals_17, write | 13.7 |
| exponents, read | 23.8 |
| exponents, write | 26.2 |
| orders, read | 25.0 |
| orders, write | 6.47 |
| products, read | 22.7 |
| products, write | 6.35 |
| events, read | 21.3 |
| events, write | 5.76 |
| documents_100k, read | 41.7 |
| documents_100k, write | 9.75 |
| size_1KB, read | 29.2 |
| size_1KB, write | 6.85 |
| size_100KB, read | 27.0 |
| size_100KB, write | 7.44 |
| size_10MB, read | 27.9 |
| size_10MB, write | 7.94 |
| twitter, read | 14.6 |
| twitter, write | 2.77 |
| citm_catalog, read | 7.65 |
| citm_catalog, write | 1.94 |
| canada, read | 16.1 |
| canada, write | 10.9 |
| twitterescaped, read | 20.1 |
| twitterescaped, write | 3.13 |
| gsoc-2018, read | 9.06 |
| gsoc-2018, write | 3.39 |
| poet, read | 12.0 |
| poet, write | 1.24 |
| lottie, read | 39.0 |
| lottie, write | 11.3 |
| github_events, read | 12.4 |
| github_events, write | 2.61 |
