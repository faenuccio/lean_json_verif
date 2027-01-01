# Benchmark results: followup-number-scan (final run)

Started 2027-01-01T21:42:18+01:00, finished 2027-01-01T22:36:42+01:00. Suite at commit `0a0bf07901c1564a`.

Measured by:

```
bench/bench.py run --final --name followup-number-scan --libraries 'ours:before-name-bytes-*' 'ours:before-name-bytes-lean-*' 'ours:name-bytes-*' 'ours:name-bytes-lean-*' 'ours:number-scan-once-*' 'ours:number-scan-once-lean-*' --points typed records documents_100k lines_1KB size_1KB size_100KB size_10MB canada texts_short twitter citm_catalog --tasks read read-typed lookup
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.122+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 10 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 220 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 0 texts equal; 318 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2 % typically; more than 5 % for 1 of 318 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 384.
* Processes measured: 3246. The harness measures a disturbed process again, up to 5 more times, and keeps only its last try: 82 were measured again (ours:number-scan-once-lean-document: 12, ours:number-scan-once-document: 10, ours:name-bytes-lean-document: 9, ours:number-scan-once-tree: 9, ours:before-name-bytes-tree: 8, and 6 more libraries), and the try kept is undisturbed for all of them.
* Other programs kept 0.0 processors busy (median; at most 0.3).
* Frequency while measuring: 2099 to 2100 MHz, median 2100. Temperature: 25 to 30 °C.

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
| ours:number-scan-once-tree | leanprover/lean4:v4.37.0 | `0a0bf07901` |
| ours:number-scan-once-document | leanprover/lean4:v4.37.0 | `0a0bf07901` |
| ours:number-scan-once-lean-tree | leanprover/lean4:v4.37.0 | `0a0bf07901` |
| ours:number-scan-once-lean-document | leanprover/lean4:v4.37.0 | `0a0bf07901` |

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

| MB/s | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 284 | 1155 | 192 | 758 | 288 | 1159 | 190 | 746 | 286 | 1168 | 189 | 750 |
| records | 161 | 489 t | 130 | 377 t | 163 | 488 t | 129 | 367 t | 160 | 495 t | 130 | 365 t |
| orders | 146 | 617 t | 120 | 469 t | 148 | 617 t | 120 | 460 t | 147 | 621 t | 119 | 451 t |
| products | 195 | 692 t | 155 | 581 t | 197 | 692 t | 156 | 562 t | 196 | 695 t | 153 | 559 t |
| events | 195 | 776 t | 157 | 566 t | 200 | 776 t | 156 | 562 t | 198 | 783 t | 155 | 550 t |
| documents_100k | 86.2 | 290 t | 69.4 | 235 t | 92.6 | 290 t | 72.5 | 227 t | 93.3 | 295 t | 73.0 | 227 t |
| lines_1KB | 133 | 432 t | 110 | 321 t | 136 | 430 t | 112 | 312 t | 134 | 441 t | 112 | 309 t |
| size_1KB | 151 | 536 t | 119 | 340 t | 155 | 534 t | 122 | 326 t | 153 | 535 t | 123 | 324 t ~ |
| size_100KB | 168 | 500 t | 134 | 365 t | 169 | 500 t | 134 | 355 t | 166 | 506 t | 134 | 352 t |
| size_10MB | 155 | 480 t | 125 | 375 t | 156 | 480 t | 124 | 365 t | 154 | 487 t | 125 | 362 t |
| twitter | 409 | 1413 t | 275 | 811 t | 418 | 1416 t | 275 | 796 t | 412 | 1427 t | 274 | 791 t |
| citm_catalog | 594 | 1352 t | 551 | 1063 t | 630 | 1354 t | 546 | 1052 t | 605 | 1342 t | 544 | 1023 t |
| canada | 221 | 891 t | 223 | 612 t | 215 | 891 t | 218 | 579 t | 219 | 893 t | 219 | 657 t |

| `read`, time | before-name-bytes-document (t) ÷ before-name-bytes-tree | before-name-bytes-lean-tree ÷ before-name-bytes-tree | before-name-bytes-lean-document (t) ÷ before-name-bytes-tree | name-bytes-tree ÷ before-name-bytes-tree | name-bytes-document (t) ÷ before-name-bytes-tree | name-bytes-lean-tree ÷ before-name-bytes-tree | name-bytes-lean-document (t) ÷ before-name-bytes-tree | number-scan-once-tree ÷ before-name-bytes-tree | number-scan-once-document (t) ÷ before-name-bytes-tree | number-scan-once-lean-tree ÷ before-name-bytes-tree | number-scan-once-lean-document (t) ÷ before-name-bytes-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 0.246 | 1.478 | 0.375 | 0.989 | 0.245 | 1.493 | 0.381 | 0.994 | 0.244 | 1.503 | 0.379 |
| records | 0.329 | 1.236 | 0.426 | 0.988 | 0.329 | 1.245 | 0.437 | 1.003 | 0.324 | 1.232 | 0.440 |
| orders | 0.237 | 1.218 | 0.312 | 0.987 | 0.237 | 1.217 | 0.318 | 0.996 | 0.236 | 1.226 | 0.325 |
| products | 0.282 | 1.257 | 0.336 | 0.991 | 0.282 | 1.255 | 0.348 | 0.998 | 0.281 | 1.273 | 0.349 |
| events | 0.251 | 1.242 | 0.344 | 0.975 | 0.252 | 1.253 | 0.347 | 0.985 | 0.249 | 1.258 | 0.355 |
| documents_100k | 0.297 | 1.242 | 0.367 | 0.931 | 0.297 | 1.188 | 0.379 | 0.924 | 0.292 | 1.181 | 0.380 |
| lines_1KB | 0.308 | 1.210 | 0.415 | 0.978 | 0.310 | 1.193 | 0.427 | 0.996 | 0.302 | 1.194 | 0.431 |
| size_1KB | 0.281 | 1.262 | 0.443 | 0.972 | 0.282 | 1.238 | 0.462 | 0.988 | 0.281 | 1.230 | 0.465 |
| size_100KB | 0.335 | 1.254 | 0.459 | 0.993 | 0.335 | 1.251 | 0.472 | 1.008 | 0.331 | 1.251 | 0.477 |
| size_10MB | 0.322 | 1.237 | 0.412 | 0.992 | 0.322 | 1.245 | 0.423 | 1.005 | 0.318 | 1.236 | 0.427 |
| twitter | 0.290 | 1.489 | 0.505 | 0.978 | 0.289 | 1.487 | 0.514 | 0.993 | 0.287 | 1.493 | 0.517 |
| citm_catalog | 0.440 | 1.078 | 0.559 | 0.943 | 0.439 | 1.089 | 0.565 | 0.982 | 0.443 | 1.094 | 0.581 |
| canada | 0.248 | 0.993 | 0.362 | 1.032 | 0.248 | 1.014 | 0.382 | 1.009 | 0.248 | 1.010 | 0.337 |

### `read-typed`: read into a given type, and free it

| MB/s | ours:before-name-bytes-document | ours:before-name-bytes-lean-document | ours:name-bytes-document | ours:name-bytes-lean-document | ours:number-scan-once-document | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: |
| texts_short | 328 | 210 | 328 | 208 | 331 | 208 |
| records | 235 | 169 | 270 | 183 | 270 | 182 |
| orders | 147 | 113 | 147 | 112 | 145 | 110 |
| products | 172 | 128 | 173 | 127 | 171 | 126 |
| events | 195 | 142 | 195 | 142 | 192 | 141 |
| documents_100k | 170 | 137 | 219 | 165 | 221 | 166 |
| lines_1KB | 222 | 161 | 261 | 178 | 259 | 178 |
| size_1KB | 284 | 184 | 341 | 207 | 345 | 206 |
| size_100KB | 251 | 176 | 292 | 191 | 291 | 190 |
| size_10MB | 233 | 165 | 266 | 179 | 266 | 178 |
| canada | 244 | 196 | 242 | 193 | 240 | 195 |

| `read-typed`, time | before-name-bytes-lean-document ÷ before-name-bytes-document | name-bytes-document ÷ before-name-bytes-document | name-bytes-lean-document ÷ before-name-bytes-document | number-scan-once-document ÷ before-name-bytes-document | number-scan-once-lean-document ÷ before-name-bytes-document |
| --- | --: | --: | --: | --: | --: |
| texts_short | 1.563 | 1.000 | 1.578 | 0.992 | 1.575 |
| records | 1.394 | 0.870 | 1.287 | 0.872 | 1.294 |
| orders | 1.305 | 0.998 | 1.315 | 1.011 | 1.330 |
| products | 1.345 | 0.996 | 1.349 | 1.008 | 1.366 |
| events | 1.378 | 1.003 | 1.372 | 1.017 | 1.383 |
| documents_100k | 1.242 | 0.777 | 1.029 | 0.768 | 1.025 |
| lines_1KB | 1.375 | 0.852 | 1.248 | 0.857 | 1.249 |
| size_1KB | 1.547 | 0.834 | 1.371 | 0.824 | 1.381 |
| size_100KB | 1.427 | 0.858 | 1.310 | 0.860 | 1.321 |
| size_10MB | 1.409 | 0.874 | 1.298 | 0.876 | 1.306 |
| canada | 1.248 | 1.010 | 1.268 | 1.017 | 1.252 |

### `lookup`: from the text, get one string at a known place

| MB/s | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 161 | 478 | 130 | 371 | 162 | 477 | 129 | 361 | 160 | 484 | 130 | 359 |
| documents_100k | 80.7 | 155 | 65.1 | 126 | 86.5 | 157 | 68.7 | 123 | 86.5 | 162 | 68.2 | 121 |
| lines_1KB | 130 | 360 | 107 | 271 | 132 | 361 | 109 | 264 | 130 | 368 | 109 | 262 |
| size_1KB | 145 | 432 | 116 | 287 | 151 | 433 | 118 | 275 | 147 | 437 | 119 | 273 |
| size_100KB | 167 | 500 | 134 | 364 | 169 | 499 | 134 | 354 | 166 | 505 | 134 | 351 |
| size_10MB | 154 | 480 | 125 | 375 | 156 | 479 | 124 | 366 | 154 | 487 | 125 | 363 |
| twitter | 409 | 1412 | 275 | 811 | 417 | 1414 | 275 | 798 | 411 | 1425 | 273 | 790 |
| citm_catalog | 595 | 1350 | 551 | 1066 | 631 | 1351 | 546 | 1055 | 605 | 1341 | 543 | 1023 |

| `lookup`, time | before-name-bytes-document ÷ before-name-bytes-tree | before-name-bytes-lean-tree ÷ before-name-bytes-tree | before-name-bytes-lean-document ÷ before-name-bytes-tree | name-bytes-tree ÷ before-name-bytes-tree | name-bytes-document ÷ before-name-bytes-tree | name-bytes-lean-tree ÷ before-name-bytes-tree | name-bytes-lean-document ÷ before-name-bytes-tree | number-scan-once-tree ÷ before-name-bytes-tree | number-scan-once-document ÷ before-name-bytes-tree | number-scan-once-lean-tree ÷ before-name-bytes-tree | number-scan-once-lean-document ÷ before-name-bytes-tree |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| records | 0.336 | 1.236 | 0.433 | 0.990 | 0.337 | 1.244 | 0.444 | 1.004 | 0.332 | 1.233 | 0.447 |
| documents_100k | 0.519 | 1.240 | 0.639 | 0.933 | 0.513 | 1.175 | 0.654 | 0.933 | 0.499 | 1.183 | 0.669 |
| lines_1KB | 0.361 | 1.209 | 0.479 | 0.983 | 0.359 | 1.193 | 0.492 | 0.999 | 0.353 | 1.192 | 0.496 |
| size_1KB | 0.336 | 1.248 | 0.506 | 0.964 | 0.335 | 1.229 | 0.527 | 0.984 | 0.332 | 1.223 | 0.532 |
| size_100KB | 0.334 | 1.251 | 0.459 | 0.991 | 0.335 | 1.246 | 0.472 | 1.007 | 0.331 | 1.248 | 0.475 |
| size_10MB | 0.322 | 1.236 | 0.412 | 0.989 | 0.322 | 1.244 | 0.422 | 1.004 | 0.317 | 1.234 | 0.426 |
| twitter | 0.290 | 1.489 | 0.504 | 0.980 | 0.289 | 1.489 | 0.512 | 0.994 | 0.287 | 1.496 | 0.518 |
| citm_catalog | 0.440 | 1.079 | 0.558 | 0.943 | 0.440 | 1.090 | 0.564 | 0.982 | 0.443 | 1.095 | 0.581 |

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

| bytes per byte | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 3.18 | 0.389 | 3.18 | 1.11 | 3.18 | 0.389 | 3.18 | 1.12 | 3.18 | 0.389 | 3.18 | 1.12 |
| records | 6.32 | 3.21 | 6.33 | 1.11 | 6.33 | 3.21 | 6.33 | 1.11 | 6.33 | 3.21 | 6.32 | 1.11 |
| orders | 3.18 | 1.95 | 3.18 | 1.11 | 3.18 | 1.95 | 3.18 | 1.12 | 3.18 | 1.95 | 3.18 | 1.11 |
| products | 3.18 | 1.86 | 3.18 | 1.11 | 3.18 | 1.86 | 3.18 | 1.12 | 3.18 | 1.86 | 3.18 | 1.11 |
| events | 5.28 | 1.81 | 5.28 | 1.11 | 5.28 | 1.81 | 5.28 | 1.12 | 5.28 | 1.81 | 5.28 | 1.11 |
| size_10MB | 3.99 | 2.53 | 3.99 | 1.27 | 3.99 | 2.53 | 3.99 | 1.27 | 3.99 | 2.53 | 3.99 | 1.27 |
| twitter | 3.42 | 0.564 | 3.42 | 3.53 | 3.42 | 0.564 | 3.43 | 3.53 | 3.42 | 0.564 | 3.42 | 3.53 |
| citm_catalog | 0.0379 | 0.375 | 0.0379 | 1.29 | 0.0379 | 0.375 | 0.0379 | 1.30 | 0.0379 | 0.375 | 0.0379 | 1.29 |
| canada | 4.69 | 1.59 | 4.69 | 0.990 | 4.69 | 1.59 | 4.69 | 0.990 | 4.69 | 1.59 | 4.69 | 0.990 |

### The first call of `read` in a process, in times of a later one

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short | 1.14 | 1.19 | 1.09 | 1.12 | 1.14 | 1.20 | 1.09 | 1.12 | 1.14 | 1.19 | 1.09 | 1.13 |
| records | 1.16 | 1.41 | 1.13 | 1.07 | 1.16 | 1.41 | 1.13 | 1.06 | 1.16 | 1.41 | 1.14 | 1.06 |
| orders | 1.08 | 1.38 | 1.07 | 1.09 | 1.08 | 1.38 | 1.07 | 1.09 | 1.08 | 1.37 | 1.06 | 1.09 |
| products | 1.10 | 1.38 | 1.08 | 1.11 | 1.10 | 1.39 | 1.08 | 1.10 | 1.10 | 1.38 | 1.08 | 1.11 |
| events | 1.17 | 1.41 | 1.14 | 1.10 | 1.17 | 1.42 | 1.14 | 1.10 | 1.17 | 1.41 | 1.14 | 1.10 |
| documents_100k | 1.00 | 0.999 | 1.00 | 1.00 | 1.00 | 0.997 | 1.00 | 1.00 | 1.01 | 0.999 | 1.00 | 1.00 |
| lines_1KB | 1.01 | 1.00 | 1.01 | 1.01 | 1.01 | 1.00 | 1.01 | 1.00 | 1.01 | 1.00 | 1.01 | 1.00 |
| size_1KB | 4.73 | 11.1 | 3.66 | 6.19 | 4.70 | 11.1 | 3.54 | 5.86 | 4.75 | 11.0 | 3.55 | 5.92 |
| size_100KB | 1.14 | 1.44 | 1.10 | 1.09 | 1.13 | 1.46 | 1.10 | 1.07 | 1.13 | 1.45 | 1.10 | 1.09 |
| size_10MB | 1.07 | 1.23 | 1.06 | 1.07 | 1.07 | 1.23 | 1.05 | 1.07 | 1.07 | 1.24 | 1.05 | 1.06 |
| twitter | 1.35 | 1.44 | 1.24 | 1.50 | 1.35 | 1.43 | 1.24 | 1.47 | 1.34 | 1.43 | 1.24 | 1.46 |
| citm_catalog | 1.05 | 1.21 | 1.05 | 1.20 | 1.05 | 1.22 | 1.05 | 1.19 | 1.06 | 1.21 | 1.04 | 1.19 |
| canada | 1.16 | 1.38 | 1.15 | 1.10 | 1.15 | 1.38 | 1.15 | 1.15 | 1.15 | 1.37 | 1.15 | 1.13 |

### Instructions for each byte of text

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short, read | 24.8 | 5.60 | 39.6 | 11.6 | 24.6 | 5.60 | 39.7 | 11.6 | 25.0 | 5.60 | 39.4 | 11.5 |
| texts_short, read-typed |  | 17.9 |  | 32.8 |  | 17.9 |  | 32.8 |  | 17.9 |  | 32.8 |
| records, read | 53.9 | 16.0 | 65.2 | 23.2 | 53.4 | 16.0 | 65.5 | 23.1 | 54.3 | 16.0 | 64.5 | 22.7 |
| records, read-typed |  | 32.1 |  | 45.3 |  | 27.5 |  | 40.6 |  | 27.6 |  | 40.6 |
| records, lookup | 53.9 | 16.3 | 65.2 | 23.5 | 53.4 | 16.3 | 65.5 | 23.5 | 54.3 | 16.3 | 64.5 | 23.0 |
| orders, read | 48.0 | 12.4 | 60.2 | 18.0 | 47.6 | 12.4 | 60.6 | 18.0 | 48.2 | 12.4 | 59.8 | 17.7 |
| orders, read-typed |  | 52.9 |  | 71.1 |  | 52.9 |  | 71.1 |  | 52.9 |  | 70.9 |
| products, read | 40.4 | 11.5 | 51.8 | 15.7 | 40.2 | 11.5 | 52.2 | 15.8 | 40.6 | 11.5 | 51.3 | 15.4 |
| products, read-typed |  | 46.8 |  | 64.5 |  | 46.8 |  | 64.5 |  | 46.8 |  | 64.2 |
| events, read | 40.5 | 10.6 | 51.8 | 16.3 | 40.2 | 10.6 | 52.0 | 16.2 | 40.7 | 10.6 | 51.4 | 16.0 |
| events, read-typed |  | 43.5 |  | 60.1 |  | 43.4 |  | 60.0 |  | 43.4 |  | 59.8 |
| documents_100k, read | 87.2 | 26.6 | 107 | 31.9 | 83.6 | 26.6 | 103 | 31.9 | 84.2 | 26.6 | 103 | 31.5 |
| documents_100k, read-typed |  | 39.3 |  | 51.7 |  | 31.2 |  | 43.7 |  | 31.2 |  | 43.7 |
| documents_100k, lookup | 91.4 | 50.3 | 111 | 58.8 | 87.8 | 50.3 | 108 | 58.8 | 88.4 | 50.3 | 107 | 58.4 |
| lines_1KB, read | 60.2 | 17.8 | 72.6 | 25.3 | 59.4 | 17.8 | 72.5 | 25.3 | 60.3 | 17.8 | 71.4 | 24.8 |
| lines_1KB, read-typed |  | 33.3 |  | 46.7 |  | 28.2 |  | 41.6 |  | 28.3 |  | 41.6 |
| lines_1KB, lookup | 61.2 | 21.2 | 73.5 | 29.0 | 60.4 | 21.2 | 73.5 | 29.0 | 61.3 | 21.2 | 72.4 | 28.6 |
| size_1KB, read | 60.8 | 18.3 | 72.9 | 25.9 | 60.0 | 18.3 | 72.9 | 25.8 | 61.0 | 18.3 | 71.7 | 25.4 |
| size_1KB, read-typed |  | 33.5 |  | 46.7 |  | 28.3 |  | 41.4 |  | 28.3 |  | 41.4 |
| size_1KB, lookup | 61.8 | 21.8 | 73.9 | 29.6 | 61.0 | 21.8 | 73.9 | 29.6 | 62.0 | 21.8 | 72.7 | 29.1 |
| size_100KB, read | 53.6 | 16.3 | 65.0 | 23.5 | 53.1 | 16.3 | 65.3 | 23.5 | 54.1 | 16.3 | 64.2 | 23.1 |
| size_100KB, read-typed |  | 32.1 |  | 45.3 |  | 27.4 |  | 40.6 |  | 27.4 |  | 40.6 |
| size_100KB, lookup | 53.6 | 16.3 | 65.0 | 23.6 | 53.2 | 16.3 | 65.3 | 23.6 | 54.1 | 16.3 | 64.2 | 23.1 |
| size_10MB, read | 54.2 | 16.1 | 65.6 | 23.3 | 53.7 | 16.1 | 65.9 | 23.3 | 54.6 | 16.1 | 64.8 | 22.8 |
| size_10MB, read-typed |  | 32.3 |  | 45.5 |  | 27.6 |  | 40.8 |  | 27.7 |  | 40.9 |
| size_10MB, lookup | 54.2 | 16.1 | 65.6 | 23.3 | 53.7 | 16.1 | 65.9 | 23.3 | 54.6 | 16.1 | 64.9 | 22.8 |
| twitter, read | 21.7 | 7.60 | 33.0 | 13.9 | 21.3 | 7.60 | 32.9 | 13.8 | 21.7 | 7.60 | 32.4 | 13.8 |
| twitter, lookup | 21.7 | 7.61 | 33.0 | 13.9 | 21.3 | 7.61 | 32.9 | 13.8 | 21.7 | 7.61 | 32.4 | 13.8 |
| citm_catalog, read | 17.7 | 6.89 | 20.1 | 10.7 | 17.3 | 6.89 | 19.8 | 10.6 | 17.7 | 6.89 | 19.6 | 10.5 |
| citm_catalog, lookup | 17.7 | 6.89 | 20.1 | 10.7 | 17.3 | 6.89 | 19.8 | 10.6 | 17.7 | 6.89 | 19.6 | 10.5 |
| canada, read | 49.1 | 11.4 | 49.1 | 15.7 | 49.6 | 11.4 | 49.9 | 16.2 | 49.9 | 11.4 | 49.1 | 15.2 |
| canada, read-typed |  | 33.1 |  | 51.8 |  | 33.6 |  | 52.3 |  | 33.2 |  | 51.9 |

### Cycles for each byte of text

|  | ours:before-name-bytes-tree | ours:before-name-bytes-document | ours:before-name-bytes-lean-tree | ours:before-name-bytes-lean-document | ours:name-bytes-tree | ours:name-bytes-document | ours:name-bytes-lean-tree | ours:name-bytes-lean-document | ours:number-scan-once-tree | ours:number-scan-once-document | ours:number-scan-once-lean-tree | ours:number-scan-once-lean-document |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| texts_short, read | 7.33 | 1.82 | 10.8 | 2.75 | 7.26 | 1.82 | 11.1 | 2.82 | 7.35 | 1.80 | 11.0 | 2.81 |
| texts_short, read-typed |  | 6.35 |  | 10.0 |  | 6.29 |  | 10.1 |  | 6.34 |  | 10.6 |
| records, read | 13.0 | 4.18 | 16.1 | 5.57 | 12.9 | 4.28 | 16.2 | 5.63 | 13.1 | 4.22 | 16.1 | 5.74 |
| records, read-typed |  | 8.89 |  | 12.4 |  | 7.71 |  | 11.5 |  | 7.78 |  | 11.6 |
| records, lookup | 13.0 | 4.42 | 18.7 | 5.64 | 13.0 | 4.38 | 16.3 | 5.80 | 13.2 | 4.30 | 16.1 | 5.83 |
| orders, read | 14.3 | 3.39 | 17.6 | 4.44 | 14.2 | 3.40 | 17.4 | 4.57 | 14.2 | 3.38 | 17.7 | 4.63 |
| orders, read-typed |  | 14.3 |  | 18.5 |  | 14.2 |  | 18.9 |  | 14.5 |  | 19.0 |
| products, read | 10.7 | 3.02 | 13.5 | 3.60 | 10.7 | 3.03 | 13.4 | 3.74 | 10.7 | 3.01 | 13.8 | 3.74 |
| products, read-typed |  | 12.2 |  | 13.8 |  | 12.1 |  | 16.4 |  | 12.2 |  | 16.7 |
| events, read | 10.8 | 2.73 | 13.3 | 3.70 | 10.5 | 2.70 | 13.5 | 3.68 | 10.7 | 2.66 | 13.6 | 3.82 |
| events, read-typed |  | 10.8 |  | 14.7 |  | 10.8 |  | 14.9 |  | 10.9 |  | 14.8 |
| documents_100k, read | 24.3 | 7.29 | 30.6 | 8.95 | 22.3 | 7.11 | 27.9 | 9.19 | 22.3 | 7.09 | 28.5 | 9.16 |
| documents_100k, read-typed |  | 11.4 |  | 15.4 |  | 9.59 |  | 12.8 |  | 9.69 |  | 12.7 |
| documents_100k, lookup | 26.0 | 13.5 | 32.4 | 16.6 | 24.3 | 13.3 | 29.3 | 17.3 | 24.2 | 13.1 | 30.9 | 17.1 |
| lines_1KB, read | 15.9 | 4.83 | 19.4 | 6.52 | 15.5 | 4.83 | 18.8 | 6.73 | 16.6 | 4.77 | 19.0 | 6.72 |
| lines_1KB, read-typed |  | 9.73 |  | 13.2 |  | 8.26 |  | 11.8 |  | 8.17 |  | 11.8 |
| lines_1KB, lookup | 16.0 | 5.81 | 19.6 | 7.86 | 16.1 | 5.76 | 18.9 | 8.39 | 16.2 | 6.13 | 18.9 | 8.04 |
| size_1KB, read | 13.9 | 3.87 | 17.8 | 5.95 | 13.6 | 3.95 | 17.1 | 5.13 | 13.4 | 3.92 | 17.4 | 6.50 |
| size_1KB, read-typed |  | 7.37 |  | 11.5 |  | 6.15 |  | 10.3 |  | 6.05 |  | 10.2 |
| size_1KB, lookup | 14.6 | 4.83 | 18.1 | 7.26 | 13.9 | 4.81 | 18.3 | 7.63 | 14.1 | 4.83 | 17.8 | 7.64 |
| size_100KB, read | 12.6 | 4.17 | 15.8 | 5.74 | 12.4 | 4.18 | 15.7 | 5.87 | 12.5 | 4.13 | 15.6 | 5.97 |
| size_100KB, read-typed |  | 8.42 |  | 12.1 |  | 7.21 |  | 10.8 |  | 7.23 |  | 11.0 |
| size_100KB, lookup | 12.5 | 4.22 | 15.6 | 5.73 | 12.4 | 4.21 | 15.7 | 5.87 | 12.7 | 4.15 | 15.7 | 6.00 |
| size_10MB, read | 13.6 | 4.34 | 16.7 | 5.55 | 13.4 | 4.38 | 16.9 | 5.70 | 13.7 | 4.30 | 16.6 | 5.72 |
| size_10MB, read-typed |  | 8.97 |  | 12.8 |  | 7.66 |  | 11.8 |  | 7.88 |  | 11.7 |
| size_10MB, lookup | 13.6 | 4.36 | 16.7 | 5.57 | 13.4 | 4.40 | 16.8 | 5.37 | 13.6 | 4.29 | 16.8 | 5.74 |
| twitter, read | 5.15 | 1.50 | 7.63 | 2.27 | 5.02 | 1.48 | 7.62 | 2.62 | 5.06 | 1.47 | 7.59 | 2.66 |
| twitter, lookup | 5.14 | 1.49 | 7.60 | 2.59 | 5.00 | 1.48 | 7.54 | 2.64 | 5.12 | 1.46 | 7.59 | 2.64 |
| citm_catalog, read | 3.60 | 1.56 | 3.80 | 1.94 | 3.34 | 1.55 | 3.86 | 1.99 | 3.50 | 1.56 | 3.89 | 2.06 |
| citm_catalog, lookup | 3.51 | 1.55 | 3.88 | 1.99 | 3.34 | 1.55 | 3.85 | 1.99 | 3.44 | 1.42 | 3.86 | 2.04 |
| canada, read | 9.56 | 2.34 | 9.44 | 3.46 | 9.80 | 2.35 | 9.69 | 3.66 | 9.70 | 2.34 | 9.58 | 3.17 |
| canada, read-typed |  | 8.56 |  | 10.2 |  | 8.60 |  | 10.9 |  | 8.72 |  | 10.8 |
