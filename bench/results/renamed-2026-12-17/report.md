# Benchmark results: renamed-2026-12-17 (rough run, for orientation only)

Started 2026-12-17T05:48:18+01:00, finished 2026-12-17T05:48:42+01:00. Suite at commit `ee7816ec46275762`.

Measured by:

```
bench/bench.py run --name renamed-2026-12-17 --repeats 3 --points records twitter canada --tasks read-use read-typed write write-typed --libraries 'ours:new-*' 'ours:renamed-*'
```

* 12th Gen Intel(R) Core(TM) i7-12700, 32.6 GB, Debian GNU/Linux 13 (trixie), Linux 6.12.118+deb13-amd64; processor 2.
* Governor powersave; turbo on; base frequency 2100 MHz, highest 4800 MHz.
* 3 processes for each result, 5 samples in each, of at least 5 ms; limits 4 GB and 30 s. The suite itself used at most 153 MB.
* The allocator of the C library keeps free memory (`glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824`), see README.md.
* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all.
* Cycles and instructions: not available (perf_event_paranoid is 3).
* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: 8 texts equal; 6 texts and trees equal after rounding to the nearest; 0 with numbers rounded otherwise; 12 results of `read-use` equal, where numbers are not compared; 0 wrong.
* Standard deviation between rounds, relative to the mean: 0.7% typically; more than 5 % for 0 of 26 results.
* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): 0 of 40.
* Processes measured: 92; 0 disturbed, also when repeated (no causes).
* Other programs kept 0.1 processors busy (median; at most 0.8).
* Frequency while measuring: 4594 to 4800 MHz, median 4795. Temperature: 51 to 80 °C.

## Libraries

| library | version | commit | compiler | built with |
| --- | --: | --: | --: | --: |
| ours:new-tree | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:new-document | leanprover/lean4:v4.37.0 | `2bf5f23bb4` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:renamed-tree | leanprover/lean4:v4.37.0 | `d9cacd17a5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |
| ours:renamed-document | leanprover/lean4:v4.37.0 | `d9cacd17a5` | Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release) | lake build (release: -O3, no -march) |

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

### `read-use`: read into a generic tree, use every value (strings decoded, numbers converted), and free it

| MB/s | ours:new-tree | ours:new-document | ours:renamed-tree | ours:renamed-document |
| --- | --: | --: | --: | --: |
| records | 151 | 134 | 146 | 133 |
| twitter | 270 | 264 | 269 | 265 |
| canada | 258 | 299 | 260 | 300 |

| `read-use` | new-document : new-tree | renamed-tree : new-tree | renamed-document : new-tree | renamed-document : core | exact : renamed-document | rounding : renamed-document | text : renamed-document |
| --- | --: | --: | --: | --: | --: | --: | --: |
| records | 0.887 | 0.967 | 0.879 |  |  |  |  |
| twitter | 0.976 | 0.996 | 0.978 |  |  |  |  |
| canada | 1.16 | 1.01 | 1.16 |  |  |  |  |

### `read-typed`: read into a given type, and free it

| MB/s | ours:new-document | ours:renamed-document |
| --- | --: | --: |
| records | 139 | 136 |
| canada | 57.3 | 60.1 |

| `read-typed` | renamed-document : new-document | renamed-document : core | fastest : renamed-document |
| --- | --: | --: | --: |
| records | 0.978 |  |  |
| canada | 1.05 |  |  |

### `write`: write a tree compactly

| MB/s | ours:new-tree | ours:renamed-tree |
| --- | --: | --: |
| records | 270 | 268 |
| twitter | 767 | 767 |
| canada | 112 | 116 |

| `write` | renamed-tree : new-tree | renamed-tree : core | exact : renamed-tree | rounding : renamed-tree | text : renamed-tree |
| --- | --: | --: | --: | --: | --: |
| records | 0.993 |  |  |  |  |
| twitter | 1.00 |  |  |  |  |
| canada | 1.03 |  |  |  |  |

### `write-typed`: write a value of a given type

| MB/s | ours:new-document | ours:renamed-document |
| --- | --: | --: |
| records | 43.3 | 43.4 |
| canada | 7.19 | 7.20 |

| `write-typed` | renamed-document : new-document | renamed-document : core | fastest : renamed-document |
| --- | --: | --: | --: |
| records | 1.00 |  |  |
| canada | 1.00 |  |  |

### Numbers in each input (in its first 20 MB)

|  | integers of 64 bits, and decimals equal to a 64-bit number | longer integers | other decimals |
| --- | --: | --: | --: |
| records | 20,230 | 0 | 18,680 |
| twitter | 2,108 | 0 | 1 |
| canada | 208 | 0 | 110,918 |

### Length of the output of `write`, for each byte of input

|  | ours:new-tree | ours:new-document | ours:renamed-tree | ours:renamed-document |
| --- | --: | --: | --: | --: |
| records | 1.00 |  | 1.00 |  |
| twitter | 0.74 |  | 0.74 |  |
| canada | 1.00 |  | 1.00 |  |
