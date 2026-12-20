# Benchmark results: final-1-later (final run)

Started 2026-12-20T15:45:10+01:00, finished 2026-12-20T16:33:25+01:00. Suite at commit `e018732a4d11c148`.

Measured by:

```
bench/bench.py run --final --name final-1-later --rounds 5 --cpu 2 --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB --tasks read write read-typed write-typed --libraries yojson node jackson
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 248 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 89 texts equal; 147 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
  * yojson, DIGITS LOST, though it should keep them: twitter (write), twitterescaped (write)
* Standard deviation between rounds, relative to the mean: 0.4% typically; more than 5 % for 25 of 236 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 3 of 246 (jackson: 3).
* Processes measured: 1190; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.3).
* Frequency while measuring: 2082 to 2100 MHz, median 2100. Temperature: 24 to 27 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| yojson | yojson 3.0.0, ppx_deriving_yojson 3.10.0 |  | ocamlopt 5.3.0 with flambda | ocamlopt -O3; yojson built by opam with flambda; the C stub with the flags of ocamlopt |
| node | 26.15.1 |  | Node v26.15.1 | --expose-gc |
| jackson | 3.3.1 (jackson-core-3.3.1.jar, jackson-databind-3.3.1.jar, jackson-annotations-2.23.jar) |  | javac 25.0.5.1; OpenJDK Runtime Environment Temurin-25.0.5.1+2 (build 25.0.5.1+2-LTS) | javac --release 25; java -XX:CompressedClassSpaceSize=256m, otherwise its defaults |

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

| MB/s | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 247 | 1302 | 426 | 1181 | 17.2 |
| strings_escapes | 55.0 | 90.1 | 77.5 | 123 | 12.9 |
| strings_unicode_escapes | 70.0 | 134 | 114 | 469 | 16.5 |
| strings_non_ascii | 221 | 432 | 211 | 296 | 12.3 |
| texts_lines | 165 | 447 | 257 | 684 | 16.0 |
| texts_french | 220 | 485 | 279 | 432 | 15.0 |
| texts_short | 73.5 | 370 | 148 | 322 | 12.3 |
| whitespace | 99.7 | 741 | 490 | 646 | 15.2 |
| small_containers | 12.4 | 30.3 | 17.2 | 17.5 p | 5.88 |
| array_flat | 32.1 | 265 | 164 | 192 | 13.2 |
| object_flat | 47.9 | 93.8 ~ | 57.4 | 19.1 | 5.04 |
| records | 35.0 r | 153 r | 79.7 | 103 r ~ | 6.97 |
| nested_100 | 15.2 | 31.7 | 20.2 | 14.6 p | 5.64 |
| integers | 27.7 | 245 | 179 | 98.4 | 9.38 |
| decimals_17 | 37.9 r | 284 r | 218 | 191 r | 6.51 |
| exponents | 19.3 r | 155 r | 124 | 107 r | 6.41 |
| orders | 43.7 r | 141 r | 74.3 | 91.6 r ~ | 6.79 |
| products | 44.9 r | 182 r | 84.6 | 70.4 r ~ | 6.21 |
| events | 48.6 r | 160 r | 84.0 | 81.9 r ~ | 6.53 |
| documents_100k | 51.7 r | 98.0 r | 76.2 | 131 r | 10.8 |
| size_1KB | 51.1 r | 158 r | 11.4 | 72.7 r ~ | 0.0125 |
| size_100KB | 43.4 r | 155 r | 103 | 112 r ~ | 0.745 |
| size_10MB | 33.6 r | 122 r | 82.9 | 51.7 r ~ p | 17.1 |
| twitter | 94.1 | 316 | 167 | 118 ~ | 3.67 |
| citm_catalog | 78.1 | 393 | 206 | 537 | 9.09 |
| canada | 34.3 r | 229 r | 109 | 123 r | 6.20 |
| twitterescaped | 73.6 | 255 | 170 | 110 ~ | 3.28 |
| gsoc-2018 | 148 | 574 | 265 | 674 | 11.5 |
| poet | 133 | 452 | 228 | 334 | 15.6 |
| lottie | 21.6 r | 92.8 r | 49.8 | 52.3 r ~ | 1.32 |
| github_events | 111 | 457 | 103 | 510 ~ | 0.688 |

### `read-typed`: read into a given type, and free it

| MB/s | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: |
| texts_short | 61.5 |  |  | 337 | 16.0 |
| records | 30.7 | 130 | 55.4 | 81.7 ~ | 4.92 |
| orders | 37.5 |  |  | 111 ~ | 4.34 |
| products | 39.1 |  |  | 47.4 | 4.94 |
| events | 44.9 |  |  | 26.8 | 3.27 |
| documents_100k | 49.6 | 92.2 | 69.5 | 100 | 7.58 |
| size_1KB | 48.9 | 150 | 2.54 | 125 ~ | 0.0106 |
| size_100KB | 37.3 | 148 | 36.6 | 130 ~ | 0.498 |
| size_10MB | 30.1 | 129 | 73.9 | 76.2 | 9.54 |
| canada | 31.6 |  |  | 170 ~ | 7.20 |

### `write`: write a tree compactly

| MB/s | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: |
| strings_plain | 191 | 2837 | 645 | 876 | 31.8 |
| strings_escapes | 76.1 | 185 | 156 | 211 | 27.9 |
| strings_unicode_escapes | 934 | 417 | 351 | 569 ~ | 35.9 |
| strings_non_ascii | 320 | 583 | 439 | 499 | 24.6 |
| texts_lines | 165 | 896 | 438 | 429 | 18.6 |
| texts_french | 180 | 1211 | 541 | 361 | 19.5 |
| texts_short | 205 | 561 | 262 | 353 | 24.3 |
| whitespace | 1257 | 2742 | 2064 | 1826 | 38.4 |
| small_containers | 75.3 | 92.0 | 87.5 | 109 | 10.3 |
| array_flat | 147 | 328 | 244 | 223 | 31.0 |
| object_flat | 188 | 64.3 | 53.3 | 217 | 13.3 |
| records | 61.9 r | 340 r | 255 | 241 r | 11.1 |
| nested_100 | 62.9 | 79.0 | 75.0 | 30.0 ~ | 7.87 |
| integers | 97.4 | 280 | 222 | 272 | 25.3 |
| decimals_17 | 14.7 r | 336 r | 260 | 147 r ~ | 12.1 |
| exponents | 7.25 r | 188 r | 161 | 91.5 r | 12.0 |
| orders | 73.4 r | 339 r | 203 | 211 r | 11.0 |
| products | 52.8 r | 458 r | 293 | 253 r | 10.8 |
| events | 96.8 r | 370 r | 220 | 294 r ~ | 11.4 |
| documents_100k | 66.2 r | 207 r | 115 | 153 r | 12.5 |
| size_1KB | 68.0 r | 402 r | 10.9 | 312 r ~ | 0.0477 |
| size_100KB | 62.4 r | 355 r | 205 | 275 r | 1.74 |
| size_10MB | 57.2 r | 340 r | 274 | 229 r | 23.3 |
| twitter | 271 | 749 | 290 | 649 | 9.60 |
| citm_catalog | 542 | 866 | 478 | 1072 | 16.0 |
| canada | 15.9 r | 283 r | 227 | 157 r | 12.1 |
| twitterescaped | 242 | 665 | 191 | 577 | 8.41 |
| gsoc-2018 | 186 | 389 | 240 | 607 | 18.2 |
| poet | 319 | 933 | 575 | 575 | 28.0 |
| lottie | 31.3 r | 217 r | 155 | 152 r | 2.27 |
| github_events | 292 | 1273 | 287 | 551 ~ | 2.11 |

### `write-typed`: write a value of a given type

| MB/s | yojson | node | node, cold first call | jackson | jackson, cold first call |
| --- | --: | --: | --: | --: | --: |
| texts_short | 113 |  |  | 360 | 26.2 |
| records | 37.1 | 233 | 174 | 232 | 9.01 |
| orders | 48.7 |  |  | 245 | 8.52 |
| products | 40.4 |  |  | 244 | 9.15 |
| events | 64.6 |  |  | 142 ~ | 8.20 |
| documents_100k | 63.9 | 125 | 84.3 | 153 | 13.1 |
| size_1KB | 64.9 | 243 | 9.49 | 292 ~ | 0.0557 |
| size_100KB | 44.6 | 233 | 144 | 247 | 1.41 |
| size_10MB | 37.2 | 223 | 188 | 219 | 20.6 |
| canada | 14.5 |  |  | 163 | 12.1 |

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

|  | yojson | node | jackson |
| --- | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 |
| strings_escapes | 0.98 | 0.98 | 0.98 |
| strings_unicode_escapes | 0.40 | 0.40 | 0.40 |
| strings_non_ascii | 1.00 | 1.00 | 1.00 |
| texts_lines | 1.00 | 1.00 | 1.00 |
| texts_french | 1.00 | 1.00 | 1.00 |
| texts_short | 1.00 | 1.00 | 1.00 |
| whitespace | 0.09 | 0.09 | 0.09 |
| small_containers | 1.00 | 1.00 | 1.00 |
| array_flat | 1.00 | 1.00 | 1.00 |
| object_flat | 1.00 | 1.00 | 1.00 |
| records | 1.01 | 1.00 | 1.00 |
| nested_100 | 1.00 | 1.00 | 1.00 |
| integers | 1.00 | 1.00 | 1.00 |
| decimals_17 | 0.96 | 0.96 | 0.96 |
| exponents | 1.15 | 1.05 | 0.99 |
| orders | 1.00 | 1.00 | 1.00 |
| products | 1.01 | 1.00 | 1.00 |
| events | 1.00 | 1.00 | 1.00 |
| documents_100k | 1.01 | 0.99 | 0.99 |
| size_1KB | 1.01 | 1.00 | 1.00 |
| size_100KB | 1.01 | 1.00 | 1.00 |
| size_10MB | 1.01 | 1.00 | 1.00 |
| twitter | 0.74 | 0.74 | 0.74 |
| citm_catalog | 0.29 | 0.29 | 0.29 |
| canada | 0.94 | 0.93 | 0.93 |
| twitterescaped | 0.83 | 0.83 | 0.83 |
| gsoc-2018 | 0.92 | 0.92 | 0.92 |
| poet | 0.94 | 0.94 | 0.94 |
| lottie | 1.01 | 1.00 | 1.00 |
| github_events | 0.82 | 0.82 | 0.82 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | yojson | node | jackson |
| --- | --: | --: | --: |
| strings_plain | 1.55 | 2.62 | 2.62 |
| strings_escapes | 1.60 | 2.51 | 2.62 |
| strings_unicode_escapes | 1.04 | 1.99 | 2.63 |
| strings_non_ascii | 1.71 | 4.09 | 3.70 |
| texts_lines | 1.79 | 2.67 | 2.64 |
| texts_french | 1.73 | 3.57 | 2.58 |
| texts_short | 5.21 | 4.70 | 9.87 |
| whitespace | 1.60 | 1.60 | 2.74 |
| small_containers | 23.3 | 24.9 | 24.6 |
| array_flat | 9.25 | 6.24 | 6.88 |
| object_flat | 6.69 | 10.1 | 15.5 |
| records | 7.62 | 4.97 | 10.6 |
| nested_100 | 18.2 | 17.4 | 39.5 |
| integers | 13.9 | 4.28 | 9.05 |
| decimals_17 | 5.15 | 2.32 | 7.50 |
| exponents | 9.15 | 3.60 | 8.67 |
| orders | 5.63 | 5.72 | 10.9 |
| products | 5.60 | 5.61 | 9.45 |
| events | 5.76 | 5.82 | 10.9 |
| size_10MB | 7.91 | 4.66 | 7.05 |
| twitter | 1.25 | 4.77 | 12.0 |
| citm_catalog | 2.47 | 3.85 | 4.86 |
| canada | 5.26 | 4.71 | 7.65 |
| twitterescaped | 1.26 | 2.13 | 13.3 |
| gsoc-2018 | 2.08 | 3.19 | 5.51 |
| poet | 2.77 | 3.11 | 5.47 |

### The first call of `read` in a process, in times of a later one

|  | yojson | node | jackson |
| --- | --: | --: | --: |
| strings_plain | 1.19 | 3.05 | 68.4 |
| strings_escapes | 1.05 | 1.16 | 9.46 |
| strings_unicode_escapes | 1.04 | 1.17 | 28.5 |
| strings_non_ascii | 1.14 | 2.05 | 24.1 |
| texts_lines | 1.11 | 1.73 | 42.6 |
| texts_french | 1.14 | 1.74 | 28.3 |
| texts_short | 1.12 | 2.50 | 26.3 |
| whitespace | 1.04 | 1.48 | 42.5 |
| small_containers | 1.10 | 1.76 | 2.98 |
| array_flat | 1.12 | 1.62 | 14.5 |
| object_flat | 1.07 | 1.63 | 3.78 |
| records | 1.10 | 1.92 | 14.7 |
| nested_100 | 1.13 | 1.58 | 2.58 |
| integers | 1.13 | 1.37 | 10.4 |
| decimals_17 | 1.05 | 1.31 | 29.1 |
| exponents | 1.04 | 1.25 | 16.7 |
| orders | 1.06 | 1.91 | 13.5 |
| products | 1.05 | 2.14 | 14.1 |
| events | 1.07 | 1.91 | 12.5 |
| documents_100k | 1.01 | 1.29 | 12.1 |
| size_1KB | 1.66 | 13.9 | 5364 |
| size_100KB | 0.873 | 1.51 | 167 |
| size_10MB | 1.05 | 1.48 | 3.37 |
| twitter | 0.988 | 1.90 | 34.4 |
| citm_catalog | 1.06 | 1.91 | 58.9 |
| canada | 1.03 | 2.10 | 19.7 |
| twitterescaped | 0.982 | 1.50 | 34.6 |
| gsoc-2018 | 1.08 | 2.17 | 58.7 |
| poet | 1.13 | 1.98 | 20.9 |
| lottie | 1.07 | 1.86 | 39.6 |
| github_events | 1.06 | 4.41 | 698 |

### Instructions for each byte of text

|  | yojson | node | jackson |
| --- | --: | --: | --: |
| strings_plain, read | 37.6 | 5.12 | 12.9 |
| strings_plain, write | 29.5 | 2.18 | 10.8 |
| strings_escapes, read | 95.9 | 22.4 | 41.7 |
| strings_escapes, write | 56.8 | 17.4 | 21.0 |
| strings_unicode_escapes, read | 86.6 | 30.8 | 26.4 |
| strings_unicode_escapes, write | 12.1 | 9.06 | 8.75 |
| strings_non_ascii, read | 40.5 | 9.09 | 31.6 |
| strings_non_ascii, write | 29.5 | 12.7 | 18.8 |
| texts_lines, read | 47.8 | 9.96 | 18.5 |
| texts_lines, write | 33.7 | 5.13 | 17.3 |
| texts_french, read | 40.5 | 15.3 | 18.1 |
| texts_french, write | 30.2 | 3.32 | 19.2 |
| texts_short, read | 105 | 21.4 | 32.2 |
| texts_short, read-typed | 127 |  | 42.5 |
| texts_short, write | 40.9 | 8.07 | 10.9 |
| texts_short, write-typed | 74.9 |  | 1.09 |
| whitespace, read | 57.1 | 7.71 | 15.3 |
| whitespace, write | 4.05 | 1.35 | 2.76 |
| small_containers, read | 537 | 241 | 685 |
| small_containers, write | 77.7 | 53.5 | 73.9 |
| array_flat, read | 214 | 13.5 | 34.6 |
| array_flat, write | 39.2 | 9.79 | 14.7 |
| object_flat, read | 184 | 98.2 | 381 |
| object_flat, write | 53.8 | 63.7 | 33.0 |
| records, read | 217 | 50.0 | 177 |
| records, read-typed | 244 | 53.9 | 165 |
| records, write | 115 | 18.6 | 60.4 |
| records, write-typed | 189 | 32.8 | 99.0 |
| nested_100, read | 454 | 223 | 670 |
| nested_100, write | 62.6 | 57.1 | 343 |
| integers, read | 292 | 26.1 | 60.8 |
| integers, write | 73.5 | 22.8 | 33.9 |
| decimals_17, read | 186 | 35.1 | 98.2 |
| decimals_17, write | 435 | 17.5 | 83.5 |
| exponents, read | 349 | 59.6 | 118 |
| exponents, write | 880 | 31.9 | 69.4 |
| orders, read | 167 | 56.5 | 135 |
| orders, read-typed | 179 |  | 46.5 |
| orders, write | 92.0 | 18.0 | 53.3 |
| orders, write-typed | 141 |  | 77.8 |
| products, read | 165 | 49.5 | 125 |
| products, read-typed | 179 |  | 304 |
| products, write | 128 | 13.3 | 67.7 |
| products, write-typed | 170 |  | 86.0 |
| events, read | 149 | 54.1 | 122 |
| events, read-typed | 161 |  | 390 |
| events, write | 74.2 | 17.5 | 33.3 |
| events, write-typed | 113 |  | 88.6 |
| documents_100k, read | 136 | 74.1 | 177 |
| documents_100k, read-typed | 140 | 74.4 | 116 |
| documents_100k, write | 104 | 33.6 | 145 |
| documents_100k, write-typed | 106 | 60.4 | 13.1 |
| size_1KB, read | 138 | 57.1 | 177 |
| size_1KB, read-typed | 143 | 60.3 | 282 |
| size_1KB, write | 110 | 20.4 | 77.0 |
| size_1KB, write-typed | 112 | 37.7 | 77.6 |
| size_100KB, read | 168 | 52.0 | 142 |
| size_100KB, read-typed | 189 | 55.6 | 509 |
| size_100KB, write | 113 | 18.5 | 65.7 |
| size_100KB, write-typed | 121 | 33.8 | 73.9 |
| size_10MB, read | 225 | 60.6 | 216 |
| size_10MB, read-typed | 248 | 56.0 | 106 |
| size_10MB, write | 127 | 18.0 | 53.6 |
| size_10MB, write-typed | 187 | 33.9 | 46.2 |
| twitter, read | 78.2 | 26.2 | 78.7 |
| twitter, write | 30.4 | 9.80 | 32.4 |
| citm_catalog, read | 83.5 | 25.2 | 61.5 |
| citm_catalog, write | 16.4 | 11.1 | 12.0 |
| canada, read | 204 | 54.2 | 235 |
| canada, read-typed | 222 |  | 134 |
| canada, write | 403 | 26.2 | 52.1 |
| canada, write-typed | 448 |  | 126 |
| twitterescaped, read | 95.5 | 29.4 | 91.8 |
| twitterescaped, write | 34.2 | 11.0 | 24.9 |
| gsoc-2018, read | 54.5 | 13.9 | 26.7 |
| gsoc-2018, write | 31.7 | 15.4 | -5.37 |
| poet, read | 62.0 | 15.3 | 55.0 |
| poet, write | 32.9 | 9.53 | 44.3 |
| lottie, read | 310 | 93.0 | 203 |
| lottie, write | 210 | 30.8 | 87.3 |
| github_events, read | 67.9 | 19.3 | 53.9 |
| github_events, write | 31.5 | 6.11 | 21.5 |

### Cycles for each byte of text

|  | yojson | node | jackson |
| --- | --: | --: | --: |
| strings_plain, read | 8.47 | 1.73 | 2.42 |
| strings_plain, write | 10.9 | 0.680 | 2.56 |
| strings_escapes, read | 38.2 | 23.3 | 19.9 |
| strings_escapes, write | 27.8 | 11.6 | 11.2 |
| strings_unicode_escapes, read | 30.2 | 16.2 | 5.82 |
| strings_unicode_escapes, write | 2.24 | 5.16 | 3.88 |
| strings_non_ascii, read | 9.45 | 5.21 | 5.05 |
| strings_non_ascii, write | 6.51 | 3.60 | 6.80 |
| texts_lines, read | 12.7 | 4.99 | 6.05 |
| texts_lines, write | 12.6 | 2.72 | 4.47 |
| texts_french, read | 9.49 | 4.66 | 5.47 |
| texts_french, write | 11.7 | 1.67 | 4.92 |
| texts_short, read | 28.7 | 6.70 | 8.43 |
| texts_short, read-typed | 34.1 |  | 13.0 |
| texts_short, write | 10.2 | 3.58 | 4.76 |
| texts_short, write-typed | 18.8 |  | -0.0989 |
| whitespace, read | 21.1 | 3.16 | 3.98 |
| whitespace, write | 1.67 | 0.768 | 1.40 |
| small_containers, read | 170 | 74.5 | 221 |
| small_containers, write | 27.7 | 22.8 | 23.2 |
| array_flat, read | 66.9 | 8.01 | 11.3 |
| array_flat, write | 14.7 | 6.69 | 5.16 |
| object_flat, read | 44.0 | 29.1 | 180 |
| object_flat, write | 12.6 | 31.1 | 14.7 |
| records, read | 61.5 | 12.1 | 55.2 |
| records, read-typed | 66.8 | 14.9 | 72.5 |
| records, write | 34.3 | 5.83 | 20.2 |
| records, write-typed | 56.1 | 9.01 | 36.5 |
| nested_100, read | 130 | 65.8 | 226 |
| nested_100, write | 30.6 | 28.2 | 141 |
| integers, read | 75.1 | 9.06 | 15.1 |
| integers, write | 21.3 | 7.48 | 10.8 |
| decimals_17, read | 53.5 | 7.32 | 29.0 |
| decimals_17, write | 142 | 6.11 | 32.1 |
| exponents, read | 107 | 13.6 | 28.1 |
| exponents, write | 286 | 10.7 | 13.9 |
| orders, read | 48.2 | 15.5 | 48.7 |
| orders, read-typed | 53.1 |  | 11.8 |
| orders, write | 28.8 | 6.08 | 18.9 |
| orders, write-typed | 42.2 |  | 30.6 |
| products, read | 47.2 | 12.4 | 45.9 |
| products, read-typed | 52.6 |  | 127 |
| products, write | 39.9 | 4.54 | 23.9 |
| products, write-typed | 54.2 |  | 35.0 |
| events, read | 42.9 | 13.8 | 38.5 |
| events, read-typed | 46.1 |  | 131 |
| events, write | 22.0 | 5.67 | 14.9 |
| events, write-typed | 32.1 |  | 35.1 |
| documents_100k, read | 41.5 | 20.9 | 72.4 |
| documents_100k, read-typed | 43.0 | 21.9 | 36.3 |
| documents_100k, write | 31.7 | 9.09 | 58.6 |
| documents_100k, write-typed | 32.2 | 18.2 | 3.83 |
| size_1KB, read | 41.0 | 13.1 | 62.5 |
| size_1KB, read-typed | 43.1 | 14.0 | 110 |
| size_1KB, write | 30.9 | 5.36 | 27.2 |
| size_1KB, write-typed | 31.9 | 9.84 | 31.8 |
| size_100KB, read | 48.9 | 13.0 | 47.9 |
| size_100KB, read-typed | 55.4 | 14.9 | 223 |
| size_100KB, write | 33.7 | 6.13 | 25.8 |
| size_100KB, write-typed | 36.4 | 9.14 | 27.1 |
| size_10MB, read | 63.4 | 16.8 | 70.2 |
| size_10MB, read-typed | 71.2 | 15.2 | 29.9 |
| size_10MB, write | 36.8 | 6.36 | 18.2 |
| size_10MB, write-typed | 55.8 | 9.49 | 14.1 |
| twitter, read | 23.0 | 6.38 | 27.1 |
| twitter, write | 7.98 | 2.69 | 10.6 |
| citm_catalog, read | 27.5 | 5.72 | 16.1 |
| citm_catalog, write | 3.87 | 2.38 | 4.39 |
| canada, read | 60.8 | 11.3 | 92.6 |
| canada, read-typed | 66.1 |  | 27.6 |
| canada, write | 132 | 9.41 | 18.5 |
| canada, write-typed | 144 |  | 42.7 |
| twitterescaped, read | 29.3 | 8.27 | 29.7 |
| twitterescaped, write | 9.06 | 3.07 | 9.52 |
| gsoc-2018, read | 14.3 | 4.41 | 7.17 |
| gsoc-2018, write | 11.0 | 4.41 | -10.6 |
| poet, read | 15.7 | 4.99 | 14.3 |
| poet, write | 6.44 | 2.16 | 11.7 |
| lottie, read | 95.1 | 20.1 | 55.5 |
| lottie, write | 66.2 | 9.80 | 27.1 |
| github_events, read | 18.8 | 4.34 | 17.8 |
| github_events, write | 7.11 | 1.54 | 7.64 |
