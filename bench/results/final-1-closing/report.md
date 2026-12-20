# Benchmark results: final-1-closing (final run)

Started 2026-12-20T16:33:26+01:00, finished 2026-12-20T16:36:40+01:00. Suite at commit `e018732a4d11c148`.

Measured by:

```
bench/bench.py run --final --name final-1-closing --rounds 5 --cpu 2 --points strings_plain records twitter size_10MB --tasks read write --libraries lean-core serde yyjson simdjson
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor performance; turbo off; base frequency 2100 MHz, highest 2100 MHz.
* 5 processes for each result, 10 samples in each, of at least 50 ms; limits 4 GB and 600 s. The suite itself used at most 210 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: counted.
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 16 texts equal; 16 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.2% typically; more than 5 % for 0 of 32 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 32.
* Processes measured: 160; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 2088 to 2100 MHz, median 2100. Temperature: 24 to 26 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| simdjson | 5.4.1 | `e1aec421bd` | g++ (Debian 14.2.0-19) 14.2.0 | -O3 -DNDEBUG -march=native -pthread -DSIMDJSON_EXCEPTIONS=1 |
| yyjson | 0.13.0 | `6447536015` | gcc (Debian 14.2.0-19) 14.2.0 (the library); g++ (Debian 14.2.0-19) 14.2.0 (the driver) | -O3 -DNDEBUG -march=native -pthread |
| serde | 1.0.157 |  | rustc 1.100.1 (20ddd0171 2026-11-25) | --release (opt-level 3, lto, codegen-units 1) -C target-cpu=native |
| lean-core | leanprover/lean4:v4.37.0 |  | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

| MB/s | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain | 5168 | 1781 | 3181 | 138 |
| records | 723 r | 555 r | 87.3 r | 41.3 |
| size_10MB | 717 r | 567 r | 84.9 r | 40.1 |
| twitter | 2305 | 1622 | 146 | 67.9 |

### `write`: write a tree compactly

| MB/s | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain | 3890 | 12884 | 1938 | 422 |
| records | 486 r | 690 r | 393 r | 57.9 |
| size_10MB | 454 r | 693 r | 382 r | 57.8 |
| twitter | 2055 | 3418 | 987 | 200 |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| size_10MB | 101,870 | 0 | 93,590 |
| twitter | 2,108 | 0 | 1 |

### Length of the output of `write`, for each byte of input

|  | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain | 1.00 | 1.00 | 1.00 | 1.00 |
| records | 1.00 | 1.00 | 1.00 | 1.00 |
| size_10MB | 1.00 | 1.00 | 1.00 | 1.00 |
| twitter | 0.74 | 0.74 | 0.74 | 0.74 |

### Memory used by `read`, in bytes for each byte of text

| bytes per byte | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain | 1.16 | 1.11 | 1.09 | 4.23 |
| records | 5.10 | 3.39 | 10.5 | 11.6 |
| size_10MB | 3.74 | 3.40 | 10.5 | 10.5 |
| twitter | 1.97 | 2.04 | 4.40 | 3.45 |

### The first call of `read` in a process, in times of a later one

|  | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain | 3.18 | 1.83 | 2.28 | 1.06 |
| records | 1.85 | 1.61 | 1.44 | 1.07 |
| size_10MB | 1.47 | 1.28 | 1.44 | 1.04 |
| twitter | 2.95 | 2.76 | 1.13 | 1.06 |

### Instructions for each byte of text

|  | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain, read | 1.78 | 4.02 | 3.07 | 100 |
| strings_plain, write | 0.565 | 0.340 | 8.15 | 16.6 |
| records, read | 10.9 | 9.03 | 93.1 | 197 |
| records, write | 15.6 | 9.23 | 18.1 | 127 |
| size_10MB, read | 10.9 | 9.03 | 93.6 | 197 |
| size_10MB, write | 15.6 | 9.23 | 18.1 | 128 |
| twitter, read | 4.36 | 4.54 | 37.6 | 124 |
| twitter, write | 4.63 | 3.12 | 8.58 | 39.7 |

### Cycles for each byte of text

|  | simdjson | yyjson | serde | lean-core |
| --- | --: | --: | --: | --: |
| strings_plain, read | 0.405 | 1.18 | 0.643 | 14.9 |
| strings_plain, write | 0.541 | 0.162 | 1.11 | 4.94 |
| records, read | 2.87 | 3.69 | 23.7 | 50.7 |
| records, write | 4.32 | 3.03 | 5.35 | 36.3 |
| size_10MB, read | 2.90 | 3.64 | 22.4 | 53.7 |
| size_10MB, write | 4.60 | 3.03 | 5.58 | 35.9 |
| twitter, read | 0.919 | 1.28 | 14.0 | 30.9 |
| twitter, write | 1.01 | 0.606 | 2.09 | 10.4 |
