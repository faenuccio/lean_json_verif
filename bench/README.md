# Benchmarks

How fast our library for JSON (JavaScript Object Notation) is, and how much memory it needs. The suite measures it, at any commit of this repository, beside Lean core's `Lean.Json` and the
libraries most used elsewhere: simdjson, yyjson, RapidJSON and nlohmann/json (C and C++), serde_json
(Rust) and Python's `json`. No Lean package of the repository depends on this directory.

## Use

```sh
bench/bench.py fetch       # download the pinned libraries and data files
bench/bench.py build       # build all drivers, and our library at each step of steps.toml
bench/bench.py run         # a rough run of the main points on one core, about 35 minutes
bench/bench.py memory --name my-memory      # the memory of every operation, about 5 minutes
bench/bench.py cores --name my-cores        # 1, 2, 4 and 8 cores, about 10 minutes
bench/bench.py report bench/results/NAME    # write the report again, and draw the charts
```

`run` writes `results/NAME/results.jsonl.gz` (the raw data, one line of JSON for each process) and `results/NAME/report.md`. An earlier run of the same
name is kept unless `--replace` is given; only one command at a time can use the suite. To measure only
what a change is about:

```sh
bench/bench.py run --name long-strings --points strings_plain twitter --tasks read \
  --libraries 'ours:*' lean-core simdjson
```

`bench.py list` lists the points, tasks, libraries and steps, and `bench.py features` tests what each
library does not do ([`results/features.md`](results/features.md)).

Needed: Linux, Python 3.11 or later, gcc and g++ with C++20, cargo 1.88 or later, [uv](https://docs.astral.sh/uv/), elan, git
and rsync. Everything downloaded, built or generated is in `cache/`, which git ignores and which may be
deleted; it takes about 1 GB.

**Limit the memory of the whole suite.** Some inputs are there to show how a library fails, and a machine that runs out of memory stops other
programs. With systemd, this puts everything into a group that may use 6 GB (gigabytes), which is enough for all the commands above:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=1G bench/bench.py run
```

Beyond the limit the system stops a process of the group (exit code 137). Beside this, the suite gives each measured process a limit of its own.

## Steps of our library

[`steps.toml`](steps.toml) lists the states of our library that are measured, each with a commit and a name.
`build` takes the library out of that commit and compiles it, with the toolchain it had then, beside a
small adapter from `drivers/lean/`. So at the end every step can be measured again, on one day and
under the same conditions. To add a step, add an entry; with `commit = "."` the files are taken as
they are now, for trying out a change before it is committed. A step includes the effect of the Lean
version that it uses. A library that can be used in several ways has a step with `modes`, and each mode is measured
as a library of its own: `ours:new-tree` reads into a tree (`Json`), and `ours:new-document` into an indexed text (`Doc`), whose values are computed
when they are asked for; the latter also stands for reading and writing typed data.

A step also says in which directory of the repository the library was at that commit, and the name of its Lean package. So commits from before and after a
renaming can be measured with the same adapter: `build` writes the file `Measured.lean`, which imports the library under the name of the step, and
the adapter imports that.

When the interface of the library changes, add a directory in `drivers/lean/` with a file `Adapter.lean`, which imports `Harness` and `Measured` and
defines the `Library` described in `drivers/lean/Harness.lean`. The steps before keep the old adapter.

## What is measured

Libraries differ in what they are good at, so there is a *point* for each possible strength, with an
input that isolates it.

| Group | Points |
|---|---|
| scanning | `strings_plain`, `strings_escapes`, `strings_unicode_escapes`, `strings_non_ascii`, `whitespace` |
| structure | `small_containers`, `array_flat`, `object_flat` (100 000 names), `records` (the same names again and again), `nested_100` |
| numbers | `integers`, `decimals_17`, `exponents`, `integers_20_to_40` (digits), `decimals_1000` (digits) |
| size | `documents_100k`, `documents_1M` (documents of 100 bytes, one call each); `size_1KB` to `size_1GB` of the same data |
| whole | `twitter`, `citm_catalog`, `canada`, `twitterescaped`, `gsoc-2018`, `poet`, `lottie`, `github_events` |

The generated inputs are about 2 MB each, made with a fixed seed. The files of the last group come from
[nativejson-benchmark](https://github.com/miloyip/nativejson-benchmark) and
[yyjson_benchmark](https://github.com/ibireme/yyjson_benchmark). A rough run leaves some points out;
`size_1GB` is generated when it is needed and deleted afterwards.

On each point, the tasks that make sense: `validate`, `read` (into a generic tree), `read-use` (read,
then use every value), `read-typed`, `lookup` (one string, from the text), `write`, `write-indented`,
`write-typed`, and `update` (read, replace one string, write). A library without a function for a task has an empty place in the tables.

Three tasks are about *JSON Lines*, files with one document on each line, and only for our library: `line-reader`, `fold-lines` and `fold-lines-blocks`. They open
the file, read it to its end, and free every document at once. The points are `documents_100k` (100 bytes on each line) and `lines_1KB`.

*Adversarial inputs* are a separate part: numbers with up to a million digits, enormous exponents, deep
nesting, repeated names, names that collide in Lean's hash function, and texts that are rejected. For every kind of text there
is one that lacks its last byte (`cut_*`) and one whose last byte is wrong (`wrong_*`), as the search for the reason of an error may
take longer than reading. For the steps of our library that have options, the task `read-with` measures correct texts that an option
refuses because of something at their end: a repeated name, a lone surrogate, or a limit. A growth of 1.2 or more is in bold.
There the growth of the time matters, and how a library fails. A rough run has one process for each, a final run five. Invalid
texts must be rejected, and what is written is compared with the input; trees that are only read are not checked here.

## Method

**One process for each measurement.** A driver ([`drivers/README.md`](drivers/README.md)) reads the file,
prepares, makes one call, and then takes several samples, each a batch of calls that lasts at least
5 ms (final runs: 50 ms). The result is the median over the samples and then over several
processes. A process may use 4 GB of memory (address space; `--memory-gb` changes it) and a limited time, so a crash or an endless
computation harms nothing and is recorded as a result. The results are written
after every point. A few libraries reach the limit of memory on purpose: 100 000 arrays in each other, written with indentation, are
many gigabytes of spaces. `size_1GB` needs a higher limit for most libraries. To keep the rest of the machine safe, limit the whole suite too, see [Use](#use).
The stack is 8 MiB, as usual on Linux; a Lean program
has 1 GiB by default, and has it here too, except for the adversarial inputs and the table of features, where
all have 8 MiB.

**Compare designs by `read-use`.** `read` does not touch what it read, so a library that puts work off, such as
decoding strings or converting numbers, looks fast in it. `read-use` visits every value of the tree, has every name and
string decoded and every number converted to the type in which the library lets one compute, and adds up the length and
the last byte of each string and the bits of each number, so that nothing can be left out. The type is a 64-bit integer or
floating-point number for most libraries, which also holds for those that keep numbers as text; `Int` and `Decimal` for
`python-exact`; and the exact `JsonNumber` for ours and Lean core. Both tasks are measured, as their difference shows what was put off.

**The same input.** Every library gets the same bytes and starts from them: where a library wants a
decoded string, as ours and Lean core do today, decoding is inside the measured time. Reading includes freeing what was
read. Written text is in memory in UTF-8 (Unicode Transformation Format, 8 bits), the usual form of text as bytes. The throughput is always the size of the *input* divided by the time, also
for writing, since the libraries write texts of different lengths; the report has a table of these.

**Not the same work.** Most libraries round decimals to 64 bits, some keep numbers as text without converting them, and ours
keeps them exactly. The report marks each result accordingly, and compares ours separately with the fastest library of each
of the three kinds. The kind depends on the input: `twitter` has a single decimal and no integer beyond 64 bits, so there nearly all libraries do the same work.

**Checked results.** In the first round each driver computes a digest of what it read, which is compared
with Python's, and each written text is read by Python and compared with the input, with exact numbers. The digest
contains the numbers rounded to 64 bits, so it does not show that a library read them exactly; the text it writes does. Differences are
in the report. This is done up to 20 MB.

**Each library as its users have it.** Default modes; the modes that do more, or keep numbers exactly,
are measured under names of their own:

| | |
|---|---|
| `simdjson-bigint` | keeps integers beyond 64 bits, as text; simdjson rejects them by default |
| `yyjson-raw` | keeps every number as text |
| `rapidjson-length` | gets the text with its length. The others get it with a zero at the end, for which RapidJSON scans strings 16 bytes at a time; its source says that this should be faster, but it is slower for some inputs. In both modes a zero byte inside the text counts as its end |
| `rapidjson-strict` | rounds numbers to the nearest, and checks UTF-8; by default RapidJSON does neither |
| `serde-roundtrip` | feature `float_roundtrip`: rounds to the nearest, which serde_json does not always do by default |
| `serde-exact` | feature `arbitrary_precision`: keeps every number as text |
| `python-exact` | reads decimals as `decimal.Decimal`; has no function to write them |

 C, C++ and Rust are
compiled with full optimisation for this processor; Lean as `lake build` does it, which is for any x86-64 processor.
simdjson reads typed data and looks up members with its On-Demand interface, which does not check the parts it passes
over, and keeps its memory between calls, as it recommends. For `lookup`, the others build their tree.

**One quiet core.** All speeds are those of one core, unless a table says otherwise. The process is pinned to one thread of a performance core (the i7-12700 has eight of them, the
logical processors 0 to 15, and four efficiency cores, 16 to 19). The suite picks a core that is
idle and that was throttled little since the machine was started, never that of processor 0. It keeps itself
on the efficiency cores, and records whether the other thread of the core was busy, which it cannot prevent.

**Libraries take turns**, in another order each time, and not all samples of one after the other, so that
a slow change of temperature or frequency touches all alike. The orders are the same in every run.

**Build notes.** Beside each driver, `build` writes a file with the version, commit, compiler and flags, the state of the suite and
checksums of the driver and its sources. A run takes these from there, and refuses a driver that does not match its note. When the
compiler, the flags or a source changed, `build` builds the driver again.

**Disturbances.** While a process runs, the suite looks every 10 ms at the frequency of its core; before and after, it reads
the temperature, the throttle counters and the load of every processor. A process is marked as disturbed when

| | |
|---|---|
| throttled | a throttle counter of the core or of the whole processor rose. These count only overheating: a processor that slows down because it takes too much power does not count it |
| slow clock | the frequency (the median while it ran) was more than 5 % below the fixed one, or with turbo below the highest that this run has seen. This shows the power limit too |
| sibling busy | the other thread of the core was busy for more than 10 % of the time |
| others busy | other programs kept more than 2 processors busy (final runs: 0.5); they share the last-level cache, the memory and the power |
| waited | the process was without the processor for more than 5 % of its time (and 5 ms), most likely because another one had it |

A process of less than about 50 ms, as for small adversarial inputs, is too short for the frequency to be judged; the load is taken over at least 0.3 s. A rough run measures a disturbed process once more. A final run does so up to five times, waiting first until the processor is below
60 °C. The report leaves disturbed rounds out where there are others, and marks a result with `!` where there are none. A final run in
which a process stayed disturbed, that was interrupted, or during which the settings of the machine changed is **not complete**, and its
report begins with that. A process takes a fraction of a second, so it, and not the single sample, is what is discarded.

**A run in blocks.** To leave the machine to others in between, measure different points under different names, and join them with `bench.py merge`.

**Cycles and instructions** vary far less than time. They need access to the processor's counters, which
Debian refuses by default (`perf_event_paranoid` is 3; 2 is enough). Where it is allowed, the suite compares a process
that makes 2N calls in one sample with one that makes N, and divides the difference by N. Otherwise these
tables are left out.

### A final run on one core

For publication. The two scripts change settings of the machine, so they need root access; the suite
itself never asks for it.

```sh
sudo bench/scripts/final-on.sh      # turbo off, governor `performance`, counters allowed
bench/bench.py run --final
sudo bench/scripts/final-off.sh     # the former settings
```

With turbo off the performance cores stay at 2.1 GHz, which the processor can hold without
throttling. The run refuses to start when turbo is on, when the governor is another one, or when other programs
are busy. It includes all points, with ten processes for each result, and takes many hours; it may
be divided with `--points` and `--name`.

A low, fixed frequency is not neutral. Memory does not slow down with the processor, so it looks faster
in comparison, and code limited by memory gains against code limited by computation. Therefore
every report states the frequency, and a second run with `--final --turbo`, in which throttled processes are
marked and repeated in the same way, may be shown beside the first.

## Memory

```sh
systemd-run --user --scope -p MemoryMax=6G bench/bench.py memory --name my-memory
```

writes `results/my-memory/memory.md`. It takes about 5 minutes, needs no quiet machine, and runs three processes at a time (`--parallel`).

**What is done.** Every operation of every library is done once, in a process of its own, on texts of 1, 4 and 16 MB (megabytes) with one kind of content each:
integers, long decimals, short and long strings, small objects, records, one large object, deep nesting. Before, the same is done on a small text, so that the program
itself is in memory already. The memory before the operation is subtracted, with the text that is read or the tree that is written.

**What the numbers mean.** Each cell has three, in bytes for each byte of text, so that 8 means: a text of 10 MB needs 80 MB.

| | |
|---|---|
| peak | the most memory that the process had during the operation. A machine must have at least this much left |
| kept | what the result takes as long as it is used, after everything else was given back |
| allocated | what the library has asked for, as its allocator counts it (an allocator is the part of a language that hands out memory). Space that was asked for and never touched counts here, and costs nothing |

A document of our library (`ours:new-document`) refers to its text, so for what it keeps add 1. yyjson, simdjson and serde_json copy what they need of the text.
For many small texts the last table gives absolute figures.

**How precise.** The system counts in pages of 4 kB (kilobytes). An array that takes exactly 4.80 MB is shown as 4.97 MB, so differences below 5 % mean nothing. Linux can use
pages of 2 MB as well; the suite turns this off, as small results would seem to need up to twice as much. Programs outside the suite may therefore need a little more.

The tables of `bench.py run` have a column of memory as well; it is coarser, and only for `read`.

## Several cores

```sh
systemd-run --user --scope -p MemoryMax=6G bench/bench.py cores --name my-cores
```

writes `results/my-cores/cores.md`. It takes about 10 minutes, and the machine must have nothing else to do. To divide it, give `--ways own`, then `--add --ways shared lines`.

**What is done.** One process runs 1, 2, 4 and 8 threads, each on a fast core of its own, in three ways:

| | |
|---|---|
| own | each thread reads its own copy of the text, or uses and writes its own tree. This is the best case: the threads share only the processor and its memory |
| shared | all threads read the same text, or use or write the same tree. Lean counts how often each object is referred to. If several threads can see an object, each change of this count has to be agreed on between the cores, which takes time |
| lines | one large file with a document on each line, divided among the threads |

**What the numbers mean.** The first is the speed with one core, in MB of text each second. Then come the factors with 2, 4 and 8 cores: the best possible are about 2, 4 and 7.5, as the
processor lowers its frequency when more cores work (the last table shows it). In brackets is the processor time for each byte with 8 cores, compared with one: 1.07 is usual, and
much more means that the threads hinder each other. "Unlimited cores" is the best of the numbers of cores that were measured, not a calculation.

**One document on several cores.** According to their documentation (checked on 2026-12-16), yyjson, serde_json and Python's `json` do not read a single document with several cores:
yyjson says only that threads may share a document that is not changed, and the other two do not mention threads. simdjson uses at most one thread more, for a stream of
many documents (`parse_many`), which the suite does not measure. Our library does not do it either.

## Results so far

* [`results/rough-2026-12-16-full`](results/rough-2026-12-16-full/report.md): a **rough** run of the main points, for orientation only. Other
  programs were running. Every fifth process stayed disturbed although it was measured twice; 91 of 2208 results have no undisturbed round and
  are marked `!`, most of them in `records` (`read-use`) and `strings_unicode_escapes` (`read`). It ran in a group with a limit of 6 GB.
  Against an earlier, unfinished run of the same programs outside of such a group, the median difference is 0.1 %, so the group does not disturb.
* [`results/reference-2026-12-17`](results/reference-2026-12-17/report.md): the new library (step `new`) against `baseline`, Lean core, yyjson, simdjson,
  serde_json and python-exact, on one core. The machine had no other work, and none of 3825 processes was disturbed, but the processor was free to raise its frequency (turbo), so the run is called rough. This is the
  reference for work on performance, until the final run with a fixed frequency.
* [`results/json-lines-2026-12-17`](results/json-lines-2026-12-17/report.md): reading JSON Lines from a file, with the new library. `Doc.foldLines` reads byte by byte by default,
  so that each line is handed on at once; with `blocks := true` it is 6 to 8 times as fast, and as fast as `LineReader`.
* [`results/memory-2026-12-17`](results/memory-2026-12-17/memory.md): the memory of every operation.
* [`results/cores-2026-12-17`](results/cores-2026-12-17/cores.md): 1, 2, 4 and 8 cores. None of 1288 processes was disturbed.
* [`results/features.md`](results/features.md): what each library does not do.

What the first of these runs shows, for the step `baseline` and `read-use`:

* Our library is as fast as Lean core: between 0.97 and 1.08 times, and 1.20 times on `object_flat`.
* Where the input has decimals that a 64-bit number does not hold, the fastest library that keeps them exactly is at most 1.5 times as fast as ours; the fastest that
  rounds them is 12 to 34 times as fast. Long numbers are an exception: there exact libraries are 10 times (`integers_20_to_40`) and 54 times (`decimals_1000`) as fast,
  and the fastest that round them 60 and 840 times.
* On the other inputs, where no digit can be lost, the fastest library is 5 to 64 times as fast.
* Keeping numbers as text is cheap only until they are used: on `canada`, `yyjson-raw` falls from 1695 MB/s in `read` to 235 in `read-use`.

The charts are not in git; `bench.py report` draws them.

**Beside the numbers of the authors**, in MB/s, on other machines:

| | published | here | |
|---|--:|--:|---|
| simdjson, `twitter`, read | 5110 (typed, part of the file) | 5218 (tree) | [its README](https://github.com/simdjson/simdjson): Intel Xeon Gold 6548N (Emerald Rapids), gcc 16.2 |
| yyjson, `twitter`, read | 1720 | 1774 | [its README](https://github.com/ibireme/yyjson), AMD EPYC 7R32, 2020 |
| yyjson, `twitter`, write | 1420 | 7742 | the same. Today's version notes while reading which strings need no escape, and copies them |
| serde_json, `canada`, `citm_catalog`, `twitter`, read | 320, 420, 300 | 326, 657, 339 | [json-benchmark](https://github.com/serde-rs/json-benchmark), i7-6600U (2015), with the allocator jemalloc; here that of the C library. That may explain a part, but only a part, of why a much newer processor gains so little; we have not looked for the rest |
| RapidJSON, the same files, read | 390, 890, 440 | 872, 1643, 734; with a length 797, 1761, 863 | the same, gcc 10 |

## Limits

* The same source code can differ in speed between two programs, by where the compiler puts it. `serde` and `serde-roundtrip` write `twitter` by the same
  code, at 2808 and 2232 MB/s in this run, and the other way round in an earlier one.
* `size_1KB` and other small inputs are read again and again, so the branch predictor learns them by heart. A program that reads
  many different small documents is slower; `documents_100k` shows that.
* One machine, one compiler for each language, one allocator (the default of each).
* Rough runs are made while other programs are running. Differences below 10 % mean nothing in them.
* The last-level cache, the memory and the power limit are shared with all other programs, whatever the core.
* A driver is written as the documentation of its library suggests, not by its authors.
* Python's times include its interpreter, for the typed tasks especially.
* The memory of `read` is the growth of the resident memory during the first call. It is coarse for small inputs.
* The counters of cycles and instructions were not yet tried: until now nobody has run the script as root.
