# Benchmark results: final-3-before-utf8-fix (final run)

Started 2026-12-20T18:57:50+01:00, finished 2026-12-20T19:12:15+01:00. Suite at commit `18b77ad16749cee5`.

Measured by:

```
bench/bench.py run --final --name final-3-before-utf8-fix --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries ours:before-utf8-fix
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 248 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 38 texts equal; 41 texts and trees equal after rounding to the nearest; 1 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 2 wrong.
  * ours:before-utf8-fix, WRONG: products (write-typed), events (write-typed)
  * ours:before-utf8-fix, rounded otherwise: canada (write-typed)
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 82 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 82.
* Processes measured: 410; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.3).
* Frequency while measuring: 2085 to 2100 MHz, median 2100. Temperature: 25 to 29 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:before-utf8-fix | leanprover/lean4:v4.37.0-rc1 | `8e495aa0ae` | Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release) | lake build (release: -O3, no -march) |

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

| MB/s | ours:before-utf8-fix |
| --- | --: |
| strings_plain | 137 |
| strings_escapes | 57.5 |
| strings_unicode_escapes | 46.4 |
| strings_non_ascii | 115 |
| texts_lines | 119 |
| texts_french | 86.1 |
| texts_short | 85.4 |
| whitespace | 150 |
| small_containers | 25.0 |
| array_flat | 51.8 |
| object_flat | 18.6 |
| records | 43.2 |
| nested_100 | 30.5 |
| integers | 42.7 |
| decimals_17 | 18.8 |
| exponents | 16.5 |
| orders | 47.6 |
| products | 37.9 |
| events | 47.3 |
| documents_100k | 41.0 |
| size_1KB | 43.0 |
| size_100KB | 44.0 |
| size_10MB | 41.6 |
| twitter | 72.1 |
| citm_catalog | 117 |
| canada | 19.5 |
| twitterescaped | 51.7 |
| gsoc-2018 | 113 |
| poet | 117 |
| lottie | 28.9 |
| github_events | 83.0 |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-utf8-fix |
| --- | --: |
| texts_short | 79.5 |
| records | 36.5 |
| orders | 40.1 |
| products | 28.7 |
| events | 37.5 |
| documents_100k | 33.7 |
| size_1KB | 35.7 |
| size_100KB | 36.8 |
| size_10MB | 35.5 |
| canada | 6.74 |

### `write`: write a tree compactly

| MB/s | ours:before-utf8-fix |
| --- | --: |
| strings_plain | 424 |
| strings_escapes | 85.3 |
| strings_unicode_escapes | 335 |
| strings_non_ascii | 179 |
| texts_lines | 123 |
| texts_french | 115 |
| texts_short | 147 |
| whitespace | 393 |
| small_containers | 23.7 |
| array_flat | 51.1 |
| object_flat | 71.9 |
| records | 58.2 |
| nested_100 | 33.1 |
| integers | 24.8 |
| decimals_17 | 32.2 |
| exponents | 0.261 |
| orders | 73.7 |
| products | 69.1 |
| events | 92.5 |
| documents_100k | 50.9 |
| size_1KB | 56.5 |
| size_100KB | 58.7 |
| size_10MB | 57.3 |
| twitter | 195 |
| citm_catalog | 273 |
| canada | 33.2 |
| twitterescaped | 174 |
| gsoc-2018 | 151 |
| poet | 236 |
| lottie | 31.2 |
| github_events | 207 |

### `write-typed`: write a value of a given type

| MB/s | ours:before-utf8-fix |
| --- | --: |
| texts_short | 128 |
| records | 30.5 |
| orders | 38.8 |
| products | 34.0 |
| events | 54.4 |
| documents_100k | 27.8 |
| size_1KB | 28.9 |
| size_100KB | 30.3 |
| size_10MB | 29.5 |
| canada | 18.9 |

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

|  | ours:before-utf8-fix |
| --- | --: |
| strings_plain | 1.00 |
| strings_escapes | 1.27 |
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
| exponents | 8.49 |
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

| bytes per byte | ours:before-utf8-fix |
| --- | --: |
| strings_plain | 4.22 |
| strings_escapes | 3.15 |
| strings_unicode_escapes | 3.18 |
| strings_non_ascii | 3.18 |
| texts_lines | 3.15 |
| texts_french | 4.19 |
| texts_short | 6.29 |
| whitespace | 5.28 |
| small_containers | 22.1 |
| array_flat | 6.29 |
| object_flat | 10.6 |
| records | 11.5 |
| nested_100 | 25.2 |
| integers | 10.5 |
| decimals_17 | 7.94 |
| exponents | 12.3 |
| orders | 9.44 |
| products | 8.59 |
| events | 9.69 |
| size_10MB | 10.5 |
| twitter | 3.35 |
| citm_catalog | 3.65 |
| canada | 10.9 |
| twitterescaped | 3.87 |
| gsoc-2018 | 3.17 |
| poet | 4.18 |

### The first call of `read` in a process, in times of a later one

|  | ours:before-utf8-fix |
| --- | --: |
| strings_plain | 1.06 |
| strings_escapes | 1.03 |
| strings_unicode_escapes | 1.02 |
| strings_non_ascii | 1.05 |
| texts_lines | 1.04 |
| texts_french | 1.05 |
| texts_short | 1.07 |
| whitespace | 1.11 |
| small_containers | 1.06 |
| array_flat | 1.07 |
| object_flat | 1.03 |
| records | 1.07 |
| nested_100 | 1.08 |
| integers | 1.08 |
| decimals_17 | 1.02 |
| exponents | 1.06 |
| orders | 1.07 |
| products | 1.05 |
| events | 1.07 |
| documents_100k | 1.01 |
| size_1KB | 2.09 |
| size_100KB | 1.04 |
| size_10MB | 1.04 |
| twitter | 1.06 |
| citm_catalog | 1.07 |
| canada | 1.04 |
| twitterescaped | 1.06 |
| gsoc-2018 | 1.06 |
| poet | 1.08 |
| lottie | 1.07 |
| github_events | 1.12 |

### Instructions for each byte of text

|  | ours:before-utf8-fix |
| --- | --: |
| strings_plain, read | 100 |
| strings_plain, write | 16.6 |
| strings_escapes, read | 117 |
| strings_escapes, write | 63.9 |
| strings_unicode_escapes, read | 170 |
| strings_unicode_escapes, write | 17.8 |
| strings_non_ascii, read | 79.0 |
| strings_non_ascii, write | 48.8 |
| texts_lines, read | 103 |
| texts_lines, write | 57.0 |
| texts_french, read | 99.1 |
| texts_french, write | 57.2 |
| texts_short, read | 123 |
| texts_short, read-typed | 128 |
| texts_short, write | 51.8 |
| texts_short, write-typed | 56.4 |
| whitespace, read | 67.4 |
| whitespace, write | 18.4 |
| small_containers, read | 285 |
| small_containers, write | 326 |
| array_flat, read | 185 |
| array_flat, write | 146 |
| object_flat, read | 285 |
| object_flat, write | 77.7 |
| records, read | 191 |
| records, read-typed | 223 |
| records, write | 127 |
| records, write-typed | 226 |
| nested_100, read | 234 |
| nested_100, write | 272 |
| integers, read | 225 |
| integers, write | 232 |
| decimals_17, read | 450 |
| decimals_17, write | 229 |
| exponents, read | 464 |
| exponents, write | 34296 |
| orders, read | 170 |
| orders, read-typed | 197 |
| orders, write | 99.4 |
| orders, write-typed | 176 |
| products, read | 210 |
| products, read-typed | 270 |
| products, write | 105 |
| products, write-typed | 207 |
| events, read | 174 |
| events, read-typed | 214 |
| events, write | 82.0 |
| events, write-typed | 128 |
| documents_100k, read | 193 |
| documents_100k, read-typed | 223 |
| documents_100k, write | 137 |
| documents_100k, write-typed | 234 |
| size_1KB, read | 195 |
| size_1KB, read-typed | 228 |
| size_1KB, write | 134 |
| size_1KB, write-typed | 238 |
| size_100KB, read | 191 |
| size_100KB, read-typed | 224 |
| size_100KB, write | 129 |
| size_100KB, write-typed | 229 |
| size_10MB, read | 192 |
| size_10MB, read-typed | 224 |
| size_10MB, write | 128 |
| size_10MB, write-typed | 227 |
| twitter, read | 119 |
| twitter, write | 42.5 |
| citm_catalog, read | 84.2 |
| citm_catalog, write | 29.9 |
| canada, read | 439 |
| canada, read-typed | 1254 |
| canada, write | 230 |
| canada, write-typed | 392 |
| twitterescaped, read | 164 |
| twitterescaped, write | 47.7 |
| gsoc-2018, read | 105 |
| gsoc-2018, write | 47.7 |
| poet, read | 84.1 |
| poet, write | 47.0 |
| lottie, read | 269 |
| lottie, write | 238 |
| github_events, read | 116 |
| github_events, write | 38.6 |

### Cycles for each byte of text

|  | ours:before-utf8-fix |
| --- | --: |
| strings_plain, read | 14.9 |
| strings_plain, write | 5.00 |
| strings_escapes, read | 36.2 |
| strings_escapes, write | 24.3 |
| strings_unicode_escapes, read | 44.7 |
| strings_unicode_escapes, write | 6.43 |
| strings_non_ascii, read | 18.2 |
| strings_non_ascii, write | 11.7 |
| texts_lines, read | 17.4 |
| texts_lines, write | 17.1 |
| texts_french, read | 24.2 |
| texts_french, write | 17.8 |
| texts_short, read | 24.8 |
| texts_short, read-typed | 26.8 |
| texts_short, write | 14.1 |
| texts_short, write-typed | 15.7 |
| whitespace, read | 13.3 |
| whitespace, write | 5.04 |
| small_containers, read | 82.9 |
| small_containers, write | 87.8 |
| array_flat, read | 40.0 |
| array_flat, write | 68.5 |
| object_flat, read | 112 |
| object_flat, write | 28.7 |
| records, read | 48.3 |
| records, read-typed | 57.0 |
| records, write | 36.1 |
| records, write-typed | 68.8 |
| nested_100, read | 68.4 |
| nested_100, write | 63.6 |
| integers, read | 49.0 |
| integers, write | 83.0 |
| decimals_17, read | 110 |
| decimals_17, write | 63.7 |
| exponents, read | 127 |
| exponents, write | 7974 |
| orders, read | 43.8 |
| orders, read-typed | 52.7 |
| orders, write | 28.5 |
| orders, write-typed | 53.3 |
| products, read | 56.1 |
| products, read-typed | 72.2 |
| products, write | 30.2 |
| products, write-typed | 61.8 |
| events, read | 44.6 |
| events, read-typed | 57.1 |
| events, write | 22.6 |
| events, write-typed | 38.3 |
| documents_100k, read | 51.1 |
| documents_100k, read-typed | 61.9 |
| documents_100k, write | 40.9 |
| documents_100k, write-typed | 75.9 |
| size_1KB, read | 48.8 |
| size_1KB, read-typed | 58.1 |
| size_1KB, write | 37.2 |
| size_1KB, write-typed | 72.7 |
| size_100KB, read | 50.8 |
| size_100KB, read-typed | 56.7 |
| size_100KB, write | 35.6 |
| size_100KB, write-typed | 69.0 |
| size_10MB, read | 49.8 |
| size_10MB, read-typed | 58.5 |
| size_10MB, write | 35.1 |
| size_10MB, write-typed | 70.7 |
| twitter, read | 29.4 |
| twitter, write | 10.9 |
| citm_catalog, read | 17.8 |
| citm_catalog, write | 7.88 |
| canada, read | 108 |
| canada, read-typed | 307 |
| canada, write | 62.9 |
| canada, write-typed | 86.7 |
| twitterescaped, read | 40.8 |
| twitterescaped, write | 12.0 |
| gsoc-2018, read | 18.6 |
| gsoc-2018, write | 13.8 |
| poet, read | 17.9 |
| poet, write | 8.94 |
| lottie, read | 73.7 |
| lottie, write | 66.3 |
| github_events, read | 25.4 |
| github_events, write | 10.0 |
