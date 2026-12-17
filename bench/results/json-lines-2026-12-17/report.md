# Benchmark results: json-lines-2026-12-17 (rough run, for orientation only)

Started 2026-12-17T01:55:03+01:00, finished 2026-12-17T01:55:15+01:00. Suite at commit `5e811611a5a31a0a`.

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 211 MB.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 0 texts equal; 2 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 0 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.5% typically; more than 5 % for 0 of 8 results.
* Processes measured: 24; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.0 processors busy (median; at most 0.2).
* Frequency while measuring: 4767 to 4800 MHz, median 4790. Temperature: 34 to 59 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:new-document | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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
group is, and which it is. Where no number matters (`validate`, `lookup`) or the type decides (`read-typed`, `write-typed`)
there is one column, `fastest : ...`.

Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for this: `twitter` contains a single decimal.

`~`: the standard deviation between the rounds is over 5 %. `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.

### `read`: read into a generic tree, and free it

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 362 t |
| lines_1KB | 424 t |

### `line-reader`: JSON Lines from a file: `LineReader` gets blocks of 64 KB; every document is freed

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 226 |
| lines_1KB | 288 |

### `fold-lines`: JSON Lines from a file: `Doc.foldLines`, which reads byte by byte to give each line at once

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 34.6 |
| lines_1KB | 37.9 |

### `fold-lines-blocks`: JSON Lines from a file: `Doc.foldLines` with `blocks := true`, which reads blocks of 64 KB

| MB/s | ours:new-document |
| --- | --: |
| documents_100k | 222 |
| lines_1KB | 288 |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| documents_100k | 103,973 | 0 | 96,027 |
| lines_1KB | 43,921 | 0 | 40,563 |

### The first call of `read` in a process, in times of a later one

|  | ours:new-document |
| --- | --: |
| documents_100k | 1.01 |
| lines_1KB | 1.00 |
