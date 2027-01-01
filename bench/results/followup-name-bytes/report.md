# Benchmark results: followup-name-bytes (final run)

Started 2027-01-01T14:18:47+01:00, finished 2027-01-01T14:55:08+01:00. Suite at commit `1588a9648897eb06`.

Measured by:

```
bench/bench.py run --final --name followup-name-bytes --libraries 'ours:before-name-bytes-*' 'ours:before-name-bytes-lean-*' 'ours:name-bytes-*' 'ours:name-bytes-lean-*' --points typed records documents_100k lines_1KB size_1KB size_100KB size_10MB canada texts_short twitter citm_catalog --tasks read read-typed lookup
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 10 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 218 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 0 texts equal; 212 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2 % typically; more than 5 % for 0 of 212 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 256.
* Processes measured: 2164. The harness measures a disturbed process again, up to 5 more times, and keeps only its last try: 51 were measured again (ours:before-name-bytes-document: 14, ours:name-bytes-lean-document: 8, ours:before-name-bytes-tree: 7, ours:before-name-bytes-lean-document: 6, ours:name-bytes-tree: 5, and 3 more libraries), and the try kept is undisturbed for all of them.
* Other programs kept 0.0 processors busy (median; at most 0.4).
* Frequency while measuring: 2099 to 2100 MHz, median 2100. Temperature: 25 to 28 °C.

## Libraries

| library | version | commit |
| --- | --: | --: |
| ours:before-name-bytes-tree | leanprover/lean4:v4.37.0 | `9e7db3e1db` |
| ours:before-name-bytes-document | leanprover/lean4:v4.37.0 | `9e7db3e1db` |
| ours:before-name-bytes-lean-tree | leanprover/lean4:v4.37.0 | `9e7db3e1db` |
| ours:before-name-bytes-lean-document | leanprover/lean4:v4.37.0 | `9e7db3e1db` |
| ours:name-bytes-tree | leanprover/lean4:v4.37.0 | `4c896c771a` |
| ours:name-bytes-document | leanprover/lean4:v4.37.0 | `4c896c771a` |
| ours:name-bytes-lean-tree | leanprover/lean4:v4.37.0 | `4c896c771a` |
| ours:name-bytes-lean-document | leanprover/lean4:v4.37.0 | `4c896c771a` |

All built by Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release), with lake build (release: -O3, no -march).

## Speed

In MB (10^6 bytes) of *input text* per second, for writing too. More is better. The libraries do not
all do the same work, so the marks and the second table of each task keep them apart by what they do with numbers:

* no mark: the numbers of this input are held exactly;
* `r`: some are rounded, each to the nearest 64-bit floating-point number; `R`: rounded, and in this run not always to the nearest;
* `t`: some are kept as text and not converted, work which is left to the user. In `read-use` they are converted, to 64 bits.

`read` does not touch the result, so a library that leaves work for later looks fast in it; **compare designs
by `read-use`**. Writing to a longer text is more work: see the lengths of the outputs below.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for the marks and the second table of each task: `twitter` contains a single decimal.

In the second table every ratio is of *times*, first named ÷ second named: below 1 the first named is faster. The first columns are each later step
(or mode) of our library ÷ the first one. `(t)` after the name of ours: its numbers are not converted in this task, so a comparison
with a library that converts them flatters ours.

`~`: the standard deviation between the rounds is over 5 %. `p`: the process got so many new pages of memory from the system that they
took more than 5 % of the time (about 0.8 µs each). `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `read`: read into a generic tree, and free it

| MB/s | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 284 | 1155 | 193 | 758 | 288 | 1159 | 191 | 746 |
| records | 161 | 489 t | 130 | 377 t | 163 | 487 t | 129 | 367 t |
| orders | 146 | 617 t | 120 | 469 t | 148 | 616 t | 120 | 460 t |
| products | 195 | 692 t | 155 | 580 t | 197 | 692 t | 156 | 563 t |
| events | 195 | 776 t | 157 | 567 t | 200 | 775 t | 156 | 562 t |
| documents_100k | 86.3 | 289 t | 69.4 | 235 t | 92.7 | 290 t | 72.6 | 227 t |
| lines_1KB | 133 | 432 t | 110 | 321 t | 136 | 430 t | 112 | 312 t |
| size_1KB | 151 | 536 t | 119 | 340 t | 156 | 534 t | 122 | 326 t |
| size_100KB | 167 | 501 t | 134 | 366 t | 169 | 500 t | 134 | 356 t |
| size_10MB | 154 | 481 t | 125 | 375 t | 156 | 480 t | 124 | 365 t |
| twitter | 410 | 1412 t | 275 | 810 t | 418 | 1417 t | 275 | 796 t |
| citm_catalog | 594 | 1352 t | 552 | 1063 t | 630 | 1353 t | 546 | 1055 t |
| canada | 221 | 891 t | 223 | 611 t | 214 | 891 t | 219 | 580 t |

| `read`, time | before-name-bytes-document (t) ÷ before-name-bytes-tree | before-name-bytes-lean-tree ÷ before-name-bytes-tree | before-name-bytes-lean-document (t) ÷ before-name-bytes-tree | name-bytes-tree ÷ before-name-bytes-tree | name-bytes-document (t) ÷ before-name-bytes-tree | name-bytes-lean-tree ÷ before-name-bytes-tree | name-bytes-lean-document (t) ÷ before-name-bytes-tree |
| --- | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 0.246 | 1.474 | 0.375 | 0.987 | 0.245 | 1.489 | 0.381 |
| records | 0.329 | 1.237 | 0.427 | 0.990 | 0.330 | 1.246 | 0.438 |
| orders | 0.237 | 1.218 | 0.312 | 0.987 | 0.237 | 1.216 | 0.318 |
| products | 0.282 | 1.258 | 0.336 | 0.992 | 0.282 | 1.254 | 0.347 |
| events | 0.251 | 1.241 | 0.343 | 0.973 | 0.251 | 1.251 | 0.347 |
| documents_100k | 0.298 | 1.243 | 0.367 | 0.931 | 0.297 | 1.189 | 0.380 |
| lines_1KB | 0.308 | 1.211 | 0.415 | 0.978 | 0.310 | 1.192 | 0.428 |
| size_1KB | 0.281 | 1.262 | 0.443 | 0.969 | 0.282 | 1.237 | 0.463 |
| size_100KB | 0.335 | 1.251 | 0.458 | 0.993 | 0.335 | 1.249 | 0.471 |
| size_10MB | 0.321 | 1.235 | 0.412 | 0.989 | 0.322 | 1.242 | 0.423 |
| twitter | 0.290 | 1.491 | 0.506 | 0.981 | 0.289 | 1.490 | 0.515 |
| citm_catalog | 0.439 | 1.076 | 0.559 | 0.943 | 0.439 | 1.089 | 0.563 |
| canada | 0.248 | 0.992 | 0.362 | 1.032 | 0.248 | 1.011 | 0.382 |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-name-bytes-document | ours:before-name-bytes-lean-document | ours:name-bytes-document | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: |
| texts_short | 328 | 210 | 328 | 208 |
| records | 235 | 169 | 270 | 183 |
| orders | 147 | 113 | 147 | 112 |
| products | 172 | 128 | 173 | 128 |
| events | 195 | 142 | 195 | 142 |
| documents_100k | 170 | 137 | 218 | 165 |
| lines_1KB | 222 | 161 | 260 | 178 |
| size_1KB | 285 | 184 | 341 | 208 |
| size_100KB | 250 | 176 | 292 | 191 |
| size_10MB | 232 | 166 | 266 | 179 |
| canada | 244 | 196 | 242 | 193 |

| `read-typed`, time | before-name-bytes-lean-document ÷ before-name-bytes-document | name-bytes-document ÷ before-name-bytes-document | name-bytes-lean-document ÷ before-name-bytes-document |
| --- | --: | --: | --: |
| texts_short | 1.563 | 1.000 | 1.577 |
| records | 1.394 | 0.870 | 1.287 |
| orders | 1.306 | 0.997 | 1.316 |
| products | 1.345 | 0.996 | 1.348 |
| events | 1.377 | 1.003 | 1.372 |
| documents_100k | 1.246 | 0.781 | 1.032 |
| lines_1KB | 1.379 | 0.854 | 1.249 |
| size_1KB | 1.546 | 0.834 | 1.372 |
| size_100KB | 1.425 | 0.857 | 1.309 |
| size_10MB | 1.401 | 0.872 | 1.295 |
| canada | 1.248 | 1.011 | 1.269 |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 161 | 478 | 130 | 371 | 162 | 477 | 129 | 361 |
| documents_100k | 80.7 | 156 | 65.2 | 126 | 86.5 | 157 | 68.8 | 123 |
| lines_1KB | 130 | 360 | 108 | 271 | 132 | 361 | 109 | 264 |
| size_1KB | 145 | 432 | 116 | 286 | 151 | 434 | 118 | 275 |
| size_100KB | 167 | 500 | 134 | 364 | 169 | 499 | 134 | 354 |
| size_10MB | 155 | 480 | 125 | 375 | 156 | 480 | 124 | 365 |
| twitter | 409 | 1410 | 275 | 810 | 417 | 1414 | 275 | 799 |
| citm_catalog | 594 | 1351 | 552 | 1067 | 629 | 1351 | 545 | 1055 |

| `lookup`, time | before-name-bytes-document ÷ before-name-bytes-tree | before-name-bytes-lean-tree ÷ before-name-bytes-tree | before-name-bytes-lean-document ÷ before-name-bytes-tree | name-bytes-tree ÷ before-name-bytes-tree | name-bytes-document ÷ before-name-bytes-tree | name-bytes-lean-tree ÷ before-name-bytes-tree | name-bytes-lean-document ÷ before-name-bytes-tree |
| --- | --: | --: | --: | --: | --: | --: | --: |
| records | 0.336 | 1.237 | 0.433 | 0.991 | 0.337 | 1.245 | 0.445 |
| documents_100k | 0.519 | 1.239 | 0.639 | 0.933 | 0.513 | 1.174 | 0.654 |
| lines_1KB | 0.360 | 1.206 | 0.478 | 0.981 | 0.359 | 1.192 | 0.492 |
| size_1KB | 0.337 | 1.251 | 0.508 | 0.964 | 0.335 | 1.233 | 0.529 |
| size_100KB | 0.334 | 1.249 | 0.458 | 0.990 | 0.334 | 1.246 | 0.472 |
| size_10MB | 0.322 | 1.236 | 0.412 | 0.989 | 0.322 | 1.244 | 0.423 |
| twitter | 0.290 | 1.487 | 0.505 | 0.979 | 0.289 | 1.487 | 0.511 |
| citm_catalog | 0.440 | 1.077 | 0.557 | 0.944 | 0.440 | 1.089 | 0.563 |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| orders | 16,012 | 0 | 13,206 |
| products | 20,174 | 0 | 21,877 |
| events | 15,579 | 0 | 5,571 |
| documents_100k | 103,973 | 0 | 96,027 |
| lines_1KB | 43,921 | 0 | 40,563 |
| size_1KB | 11 | 0 | 11 |
| size_100KB | 1,027 | 0 | 951 |
| size_10MB | 101,870 | 0 | 93,590 |
| twitter | 2,108 | 0 | 1 |
| citm_catalog | 14,392 | 0 | 0 |
| canada | 208 | 0 | 110,918 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 3.18 | 0.389 | 3.18 | 1.12 | 3.18 | 0.389 | 3.18 | 1.12 |
| records | 6.33 | 3.21 | 6.33 | 1.11 | 6.33 | 3.21 | 6.33 | 1.11 |
| orders | 3.18 | 1.95 | 3.18 | 1.11 | 3.18 | 1.95 | 3.18 | 1.11 |
| products | 3.18 | 1.86 | 3.18 | 1.11 | 3.18 | 1.86 | 3.18 | 1.12 |
| events | 5.28 | 1.82 | 5.28 | 1.11 | 5.28 | 1.81 | 5.28 | 1.12 |
| size_10MB | 3.99 | 2.53 | 3.99 | 1.27 | 3.99 | 2.53 | 3.99 | 1.27 |
| twitter | 3.42 | 0.564 | 3.42 | 3.53 | 3.42 | 0.564 | 3.42 | 3.53 |
| citm_catalog | 0.0379 | 0.375 | 0.0379 | 1.29 | 0.0379 | 0.375 | 0.0439 | 1.29 |
| canada | 4.69 | 1.59 | 4.69 | 0.990 | 4.69 | 1.59 | 4.69 | 0.993 |

### The first call of `read` in a process, in times of a later one

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1.13 | 1.19 | 1.10 | 1.13 | 1.14 | 1.20 | 1.09 | 1.12 |
| records | 1.16 | 1.40 | 1.13 | 1.06 | 1.16 | 1.41 | 1.13 | 1.06 |
| orders | 1.08 | 1.37 | 1.07 | 1.08 | 1.08 | 1.37 | 1.07 | 1.08 |
| products | 1.10 | 1.38 | 1.08 | 1.11 | 1.10 | 1.38 | 1.08 | 1.10 |
| events | 1.16 | 1.41 | 1.13 | 1.10 | 1.17 | 1.41 | 1.14 | 1.09 |
| documents_100k | 1.00 | 0.996 | 1.00 | 1.00 | 1.00 | 0.997 | 1.00 | 1.00 |
| lines_1KB | 1.01 | 1.01 | 1.01 | 1.00 | 1.01 | 1.00 | 1.01 | 1.00 |
| size_1KB | 4.76 | 11.2 | 3.58 | 6.27 | 4.76 | 11.0 | 3.55 | 5.81 |
| size_100KB | 1.15 | 1.45 | 1.11 | 1.09 | 1.12 | 1.45 | 1.10 | 1.08 |
| size_10MB | 1.07 | 1.23 | 1.06 | 1.07 | 1.07 | 1.23 | 1.06 | 1.06 |
| twitter | 1.34 | 1.44 | 1.24 | 1.50 | 1.35 | 1.43 | 1.24 | 1.48 |
| citm_catalog | 1.05 | 1.22 | 1.05 | 1.21 | 1.05 | 1.23 | 1.06 | 1.20 |
| canada | 1.16 | 1.38 | 1.15 | 1.10 | 1.16 | 1.37 | 1.15 | 1.12 |

### Instructions for each byte of text

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short, read | 24.8 | 5.60 | 39.6 | 11.6 | 24.6 | 5.60 | 39.7 | 11.6 |
| texts_short, read-typed |  | 17.9 |  | 32.8 |  | 17.9 |  | 32.8 |
| records, read | 53.9 | 16.0 | 65.2 | 23.2 | 53.4 | 16.0 | 65.5 | 23.1 |
| records, read-typed |  | 32.1 |  | 45.3 |  | 27.5 |  | 40.6 |
| records, lookup | 53.9 | 16.3 | 65.2 | 23.5 | 53.4 | 16.3 | 65.6 | 23.5 |
| orders, read | 48.0 | 12.4 | 60.2 | 18.0 | 47.6 | 12.4 | 60.6 | 18.0 |
| orders, read-typed |  | 52.9 |  | 71.1 |  | 52.9 |  | 71.1 |
| products, read | 40.4 | 11.5 | 51.8 | 15.7 | 40.2 | 11.5 | 52.2 | 15.8 |
| products, read-typed |  | 46.8 |  | 64.5 |  | 46.8 |  | 64.5 |
| events, read | 40.5 | 10.6 | 51.8 | 16.3 | 40.2 | 10.6 | 52.0 | 16.2 |
| events, read-typed |  | 43.5 |  | 60.1 |  | 43.4 |  | 60.0 |
| documents_100k, read | 87.2 | 26.6 | 107 | 31.9 | 83.6 | 26.6 | 103 | 31.9 |
| documents_100k, read-typed |  | 39.3 |  | 51.7 |  | 31.2 |  | 43.7 |
| documents_100k, lookup | 91.4 | 50.3 | 111 | 58.8 | 87.8 | 50.3 | 108 | 58.8 |
| lines_1KB, read | 60.2 | 17.8 | 72.6 | 25.3 | 59.4 | 17.8 | 72.5 | 25.3 |
| lines_1KB, read-typed |  | 33.3 |  | 46.7 |  | 28.2 |  | 41.6 |
| lines_1KB, lookup | 61.2 | 21.2 | 73.5 | 29.0 | 60.4 | 21.2 | 73.5 | 29.0 |
| size_1KB, read | 60.8 | 18.3 | 72.9 | 25.9 | 60.0 | 18.3 | 72.9 | 25.8 |
| size_1KB, read-typed |  | 33.5 |  | 46.7 |  | 28.3 |  | 41.4 |
| size_1KB, lookup | 61.8 | 21.8 | 73.9 | 29.6 | 61.0 | 21.8 | 73.9 | 29.6 |
| size_100KB, read | 53.6 | 16.3 | 65.0 | 23.5 | 53.1 | 16.3 | 65.3 | 23.5 |
| size_100KB, read-typed |  | 32.1 |  | 45.3 |  | 27.4 |  | 40.6 |
| size_100KB, lookup | 53.6 | 16.3 | 65.0 | 23.6 | 53.2 | 16.3 | 65.3 | 23.6 |
| size_10MB, read | 54.2 | 16.1 | 65.6 | 23.3 | 53.7 | 16.1 | 65.9 | 23.3 |
| size_10MB, read-typed |  | 32.3 |  | 45.5 |  | 27.6 |  | 40.8 |
| size_10MB, lookup | 54.2 | 16.1 | 65.6 | 23.3 | 53.7 | 16.1 | 65.9 | 23.3 |
| twitter, read | 21.7 | 7.60 | 33.0 | 13.9 | 21.3 | 7.60 | 32.9 | 13.8 |
| twitter, lookup | 21.7 | 7.61 | 33.0 | 13.9 | 21.3 | 7.61 | 32.9 | 13.8 |
| citm_catalog, read | 17.7 | 6.89 | 20.1 | 10.7 | 17.3 | 6.89 | 19.8 | 10.6 |
| citm_catalog, lookup | 17.7 | 6.89 | 20.1 | 10.7 | 17.3 | 6.89 | 19.8 | 10.6 |
| canada, read | 49.1 | 11.4 | 49.1 | 15.7 | 49.6 | 11.4 | 49.9 | 16.2 |
| canada, read-typed |  | 33.1 |  | 51.8 |  | 33.6 |  | 52.3 |

### Cycles for each byte of text

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short, read | 7.47 | 1.80 | 10.9 | 2.79 | 7.37 | 1.81 | 11.0 | 2.82 |
| texts_short, read-typed |  | 6.41 |  | 10.0 |  | 6.43 |  | 10.1 |
| records, read | 11.5 | 4.26 | 16.3 | 5.53 | 13.0 | 4.29 | 16.3 | 5.65 |
| records, read-typed |  | 8.72 |  | 12.4 |  | 7.73 |  | 11.4 |
| records, lookup | 13.0 | 4.39 | 16.2 | 5.65 | 12.9 | 4.39 | 16.3 | 5.83 |
| orders, read | 14.2 | 3.40 | 17.5 | 4.49 | 14.2 | 3.40 | 17.5 | 4.55 |
| orders, read-typed |  | 14.2 |  | 18.6 |  | 14.2 |  | 18.7 |
| products, read | 10.7 | 3.03 | 13.5 | 3.59 | 10.6 | 3.02 | 13.7 | 3.73 |
| products, read-typed |  | 12.2 |  | 16.5 |  | 12.1 |  | 17.0 |
| events, read | 10.8 | 2.70 | 13.4 | 3.68 | 10.5 | 2.70 | 13.4 | 3.73 |
| events, read-typed |  | 10.7 |  | 14.8 |  | 10.8 |  | 14.7 |
| documents_100k, read | 24.3 | 7.24 | 30.4 | 8.79 | 22.3 | 7.29 | 29.2 | 9.35 |
| documents_100k, read-typed |  | 11.8 |  | 15.7 |  | 9.99 |  | 12.9 |
| documents_100k, lookup | 25.8 | 13.5 | 32.1 | 16.5 | 24.1 | 13.3 | 30.5 | 16.7 |
| lines_1KB, read | 15.8 | 4.83 | 19.2 | 6.50 | 15.4 | 4.87 | 18.9 | 6.68 |
| lines_1KB, read-typed |  | 9.47 |  | 13.0 |  | 8.06 |  | 10.2 |
| lines_1KB, lookup | 16.2 | 5.79 | 20.7 | 7.68 | 15.8 | 6.20 | 19.3 | 7.94 |
| size_1KB, read | 13.8 | 3.91 | 17.6 | 8.61 | 13.4 | 3.89 | 17.2 | 6.41 |
| size_1KB, read-typed |  | 7.37 |  | 11.3 |  | 6.07 |  | 10.1 |
| size_1KB, lookup | 14.6 | 4.85 | 17.8 | 7.35 | 14.0 | 4.83 | 17.8 | 7.58 |
| size_100KB, read | 12.5 | 4.18 | 15.8 | 5.72 | 12.5 | 4.18 | 15.7 | 5.88 |
| size_100KB, read-typed |  | 8.38 |  | 12.0 |  | 7.17 |  | 10.9 |
| size_100KB, lookup | 12.5 | 4.20 | 15.6 | 5.73 | 12.3 | 4.21 | 15.6 | 5.89 |
| size_10MB, read | 13.6 | 4.36 | 16.8 | 5.58 | 13.4 | 4.34 | 17.0 | 5.80 |
| size_10MB, read-typed |  | 9.13 |  | 12.7 |  | 7.87 |  | 11.6 |
| size_10MB, lookup | 13.5 | 4.38 | 16.7 | 5.60 | 13.4 | 4.36 | 16.8 | 5.78 |
| twitter, read | 5.17 | 1.48 | 7.64 | 2.57 | 5.06 | 1.48 | 7.63 | 2.63 |
| twitter, lookup | 5.13 | 1.48 | 7.68 | 2.58 | 5.17 | 1.48 | 7.56 | 2.60 |
| citm_catalog, read | 3.54 | 1.55 | 3.84 | 1.97 | 3.32 | 1.55 | 3.89 | 2.03 |
| citm_catalog, lookup | 3.53 | 1.55 | 3.82 | 1.95 | 3.36 | 1.56 | 3.85 | 1.99 |
| canada, read | 9.49 | 2.32 | 9.44 | 3.46 | 9.79 | 2.35 | 9.55 | 3.76 |
| canada, read-typed |  | 8.58 |  | 10.6 |  | 8.63 |  | 10.9 |
