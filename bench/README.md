# Benchmarks

How fast our library for JSON (JavaScript Object Notation) is, and how much memory it needs. The suite measures it, at any commit of this repository, beside Lean core's `Lean.Json` and the
libraries most used elsewhere: simdjson, yyjson, RapidJSON and nlohmann/json (C and C++), serde_json
(Rust) and Python's `json`. Three more, yojson (OCaml), Node and Jackson (Java), have drivers that are measured only when they are named, see
[Three more drivers](#three-more-drivers). No Lean package of the repository depends on this directory.

## Use

```sh
bench/bench.py fetch       # download the pinned libraries and data files
bench/bench.py build       # build all drivers, and our library at each step of steps.toml
bench/bench.py build --pass 3   # build everything that pass 3 of passes.toml measures
bench/bench.py check streaming vector-routines   # on any system: each driver once on small points; the results must agree
bench/bench.py run         # a rough run of the main points on one core; several hours with all steps
bench/bench.py pass 1      # a pass of the final measurement, in chunks that can be stopped and continued, see "A final run in passes"
bench/bench.py memory --name my-memory      # the memory of every operation, about 5 minutes
bench/bench.py cores --name my-cores        # 1, 2, 4 and 8 cores, about 25 minutes
bench/bench.py report bench/results/NAME    # write the report again, and draw the charts
bench/bench.py speed       # draw speed.png, speed.gif, time.png and time.gif, see "Results so far"
bench/bench.py fuzzed master my-branch      # experimental: two builds on random documents, see "Random documents"
bench/bench.py test        # the tests of the suite itself, in seconds; they measure nothing, see "Linux and elsewhere"
```

`run` writes `results/NAME/results.jsonl.gz` (the raw data, one line of JSON for each process) and `results/NAME/report.md`. The report says with which command it was made. An earlier run of the same
name is kept unless `--replace` is given, also by `memory`, `cores` and `merge`; an interrupted run says that it is not complete; only one command at a time can use the suite. To measure only
what a change is about:

```sh
bench/bench.py run --name long-strings --points strings_plain twitter --tasks read \
  --libraries 'ours:*' lean-core simdjson
```

The time of a run grows with the number of libraries, and every step of ours counts as one for each of its modes. To compare the library
before the performance stage and after it with the other libraries, which takes about an hour:

```sh
bench/bench.py run --name then-and-now \
  --libraries 'ours:renamed-*' 'ours:strings-*' lean-core serde simdjson yyjson rapidjson nlohmann python
```

`bench.py list` lists the points, tasks, libraries and steps, and `bench.py features` tests what each
library does not do ([`results/features.md`](results/features.md)); `bench.py features LIBRARY...` only prints the table of those named.

Needed: Python 3.11 or later, gcc and g++ (or clang) with C++20, cargo 1.88 or later, [uv](https://docs.astral.sh/uv/), elan, git
and rsync; and for measuring, Linux (see [Linux and elsewhere](#linux-and-elsewhere)). Everything downloaded, built or generated is in `cache/`, which git ignores and which may be
deleted; it takes about 1 GB, and 200 MB more for each step of our library.

**Limit the memory of the whole suite.** Some inputs are there to show how a library fails, and a machine that runs out of memory stops other
programs. With systemd, this puts everything into a group that may use 6 GB (gigabytes), which is enough for all the commands above:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=1G bench/bench.py run
```

Beyond the limit the system stops a process of the group (exit code 137). Beside this, the suite gives each measured process a limit of its own.

### Linux and elsewhere

Measuring precisely needs Linux. The suite keeps each process on a core of its own, reads the frequency, the temperature and the load of the
processors from `/sys` and `/proc`, counts cycles and instructions with `perf_event_open`, and limits the memory of each process; the drivers read
their own memory from `/proc/self`. On macOS, and on any other system, the rest of the suite works:

* `fetch`, `build`, `list`, `features`, `report` and `speed`.
* `check`, which measures nothing. It builds what is missing or out of date (with `--no-build` it only uses what is built), then runs each driver
  once on a few small generated points (`small_containers`, the strings with escapes, the numbers, `records`, `orders` and `lines_1KB`; `--points`
  for others), for every task that it has. Every point is valid input, so the steps and modes of our library must accept it, and agree in the digest, the
  length of what they write and its bytes. Where they are split evenly, `check` names both sides and takes neither as right. Other libraries named
  beside them must give the same digest, apart from the numbers, which they may round, or reject the input (a library may have limits). A task
  that writes must leave a file, and what it wrote must be the input, as in a run. `check` prints a table. If a driver fails or a result differs,
  if nothing at all is compared, or if a driver named never answers `ok`, it lists the problems and ends with exit code 1. Without names it checks the last two steps of `steps.toml`. Before a final run,
  `bench/bench.py check streaming vector-routines` shows, on any machine, that the drivers of these steps build and give the same results.
  Two more things fail it. A digest compared with nothing: one driver alone is refused at once, and a digest that only one driver gave for a
  point and task is a problem (`ALONE`); name another step, mode or library, such as `python`. There is no stored reference digest: Python's
  driver is the independent one. A lost task (`LOST`): one that a driver was expected to answer but gave no result or `unsupported` for. Expected
  are `read`, `read-use` and `lookup` from every step of ours (its harness always has them), a task that another step of ours from the same
  adapter and mode answers, and a task that the same driver answers on another point of the same kind. A pattern of `--points` or `--tasks`
  that selects nothing is refused. `check --self-test` builds and runs nothing: it plants each of these cases in fake drivers
  (`suite/selfcheck.py`) and fails if one is not caught; the workflow runs it before `check`.
* `test`, the tests of the suite itself, in `tests/`, with the standard library's `unittest` (`python -m unittest discover -s bench/tests -t bench`
  does the same; `bench.py test test_check` runs one module). They check that the setup of the benchmarks is sound, and measure nothing:
  every step of `steps.toml` names a commit of the history, with valid options and the files that `build` takes from it; every pass of
  `passes.toml` names what exists, and the runs that `pass --dry-run` prints parse; everything that `sources.toml` downloads has a commit or a
  checksum, and so has every crate of `Cargo.lock`; `list` works. The statistics (medians and spreads over rounds, growth, drift, the
  comparison of layouts), the rules for a disturbed process and its repetition, and the agreement rules of `check` are tested against answers
  worked out by hand. `report`, `merge` and `speed` run on a few KB of results cut from `results/final-5` (`tests/fixtures/`). Last, a tiny
  real run: one process of each library in `BENCH_TEST_RUN` (default the pinned Python) on `small_containers`, one round of one sample, and
  the fields of its results and its report. The charts need uv; without it, or without the pinned Python, those tests are skipped and say so.
* `run` without `--final`: a rough run in which nothing is pinned or limited, and the peak memory is that of the whole process (`getrusage`).
  Its report says at the top, in bold, that it comes from an uncontrolled machine, and `merge` never joins it with runs from Linux.

Only on Linux: `run --final` and `run --cpu`, `pass`, `memory`, `cores`, `placement`, `fuzzed`, `floors/run.sh` and `scripts/final-on.sh`.
Elsewhere they stop at once, with `needs Linux:` and the reason. Every difference is behind a test of the system (`LINUX` in `suite/common.py`,
`#ifdef __APPLE__` or `__linux__` in C, `cfg(target_os)` in Rust), so on Linux the suite does what it did. On macOS the Lean drivers are built from
a copy of `drivers/lean/Harness.lean` without its reads of `/proc` (`WITHOUT_PROC` in `suite/build.py`), and their fields of memory are 0; on
Linux the harness is copied as it is. The drivers in C and C++, serde_json's and Python's work on macOS too (RapidJSON with NEON on an ARM
processor). Node and the JDK of Jackson are pinned for Linux on x86-64, and yojson's driver reads `/proc/self/status`, so these three stay with
Linux.

### The workflow: a check of the setup, not a measurement

The workflow `.github/workflows/bench.yml` ("Benchmark setup check") checks that the suite works: that the drivers build, run and agree.
It measures nothing; no time it sees is kept or compared, and a hosted runner could not give one worth keeping. It runs when something in
`bench/` other than `bench/results/`, or in `json_lib/`, changes, and every Monday:

* `bench.py test`, after a lint of the code of the suite (`ruff`, pinned).
* `bench.py affected` decides which drivers the change can break, and prints each with the reason (`suite/affected.py`): a driver's own
  files select it, the files shared by a language select all of it, a pin in `sources.toml` selects its library, a new or changed step in
  `steps.toml` selects that step, a file of `drivers/lean/` selects one step of each adapter and toolchain that uses it, and `json_lib/`
  selects the library as it is in this checkout. The code that `check`, `fetch` and the tiny run use, `bench.py` and the workflow select
  every language.
  Weekly, after a push to master that affects a driver, and on demand, everything is selected: every driver of every language, one step of
  each adapter and toolchain, the latest step in both builds, and the library in this checkout with Lean core.
* For each language or step a job of its own builds what was selected, runs `check` on it beside Python's driver, and
  beside Lean core for a step of ours or yyjson and simdjson for another language, so that every typed task has two drivers, then a tiny run of each driver through the timing harness. `check current current-lean` takes the library as it is in this
  checkout, in both builds, with the adapter `strict`: the names `current` and `current-lean` stand for that, and for no step of `steps.toml`.

A pull request is checked on Linux only; on master, weekly and on demand also on macOS (the drivers in C and C++, serde_json, Python, the
latest step and the library in this checkout), where a job that fails does not fail the run, since a hosted macOS runner is often not available; a job cancelled while it waits for a runner still marks the run as cancelled or failed. Run
`check` on a Mac before merging a change to the suite that may behave differently there. Builds are cached by what they are made from, and those in C, C++
and Rust also by the processor, for which they are built (`-march=native`); they are saved only on master; the suite rebuilds whatever is out of date, as it does anywhere.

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
defines the `Library` described in `drivers/lean/Harness.lean`. The steps before keep the old adapter: `v1`, `v2` and `v3` (before `Doc.parse` took a `String`, #98) are the earlier ones, `new` fits the steps from #98 to the strict defaults, and `strict` fits the interface now.

The library refuses repeated names, unknown members and `null` for an absent `Option` by default since the strict defaults. The
charts keep measuring what the earlier steps did: `strict` reads with `repeatedNames := .keepLast`, and gives the types of the
benchmark `@[json_allow_unknown, json_null_as_none]`, since the data has `"email": null` and the like. The default that refuses repeated
names is measured separately, with the option `names=reject`. The list has 67 steps; steps 35 to 47 (#90 to #122, and the same version all in Lean) were added after the measurements of #60 to #86 below, for the final run.

A step with `pure = true` is built all in Lean, without the routines in C that the library has from #122 on (see "The routines in C" in
[`json_lib/README.md`](../json_lib/README.md)). `build` passes the option `pure` to the library through the requirement in the lakefile of the driver
package of that step, and has Lake read its options again (`-R`), as Lake keeps the setting it was configured with. Every other step is built with the
option that puts the routines in C in, in the same way: the library is all in Lean by default since the routines in C became an opt-in fast mode (#193), and
the option puts them in, as they were by default from #122 until then. It is `cRoutines` for a revision whose lakefile reads it (`get_config? cRoutines`,
#249 on) and `fast` for older ones, as `suite/build.py` decides. A lakefile from before ignores an option it does not know, so every step in `steps.toml`, old or new, is
built as it was measured. Every step has a directory of its
own, so `c-routines` and `c-routines-lean` are the same commit built in two ways, as are `yyjson-routines`, `vector-routines`, `streaming`, `bounded-copy`, `fast-opt-in`, `number-scan`, `scalar-runs`, `zero-tail`, `room-jump` and `usual-runs` with `-lean`, and the drivers can be compared: the first has the
symbols `json_lib_slice`, `json_lib_extract`, `json_lib_push_digits` and `json_lib_push_point` (`nm`), the second none. `build` checks this
with `nm` for `json_lib_slice` after building each step, and stops if a driver has it and should not, or lacks it and should (the library at that
commit has it in `c/routines.c` and the step is not pure): so a wrong choice between `cRoutines` and `fast` cannot be measured unnoticed. The
note of the driver says what was found (`routines_in_c`); without `nm` the check is skipped, and says so. `speed` draws the steps with `pure` as
the solid line of ours, the default build since #193: from each of them on it shows that version all in Lean; the other steps, from the step of the routines on, are a second line, dashed,
the build with the routines in C (the default before #193, opt-in on later revisions); before the step of the routines the two are one version and one line. `fuzzed` and `placement` take
`REVISION:pure` for a revision built so, for instance `bench.py fuzzed 147f3b6 147f3b6:pure`.

## What is measured

Libraries differ in what they are good at, so there is a *point* for each possible strength, with an
input that isolates it.

| Group | Points |
|---|---|
| scanning | `strings_plain`, `strings_escapes`, `strings_unicode_escapes`, `strings_non_ascii`, `texts_lines`, `texts_french`, `texts_short`, `whitespace` |
| structure | `small_containers`, `array_flat`, `object_flat` (100 000 names), `records` (the same names again and again), `nested_100` |
| numbers | `integers`, `decimals_17`, `exponents`, `integers_20_to_40` (digits), `decimals_1000` (digits), `prices` (two decimals, half ending in 0) |
| typed | `orders` (types in each other, optional fields), `products` (25 fields of mixed kinds), `events` (a type with alternatives) |
| size | `documents_100k`, `documents_1M` (documents of 100 bytes, one call each); `size_1KB` to `size_1GB` of the same data |
| whole | `twitter`, `citm_catalog`, `canada`, `twitterescaped`, `gsoc-2018`, `poet`, `lottie`, `github_events` |

The generated inputs are about 2 MB each, made with a fixed seed. The three `texts_*` are there because no other point
consists mainly of ordinary text: lines of the usual length, accents between ASCII letters, short strings of different lengths.
Twice a change looked good, or nearly as good, on the other points and made such text slower. `prices` holds 250 000 prices
from `0.00` to `9999.99`; the fraction of half of them ends in 0 (`12.50`), which the tree reader of #195 scanned twice (#209),
and which #213 makes in one pass. A rough run leaves it out unless it is named, as in `--points prices`, or its group is, as in
`--points numbers`. The files of the last group come from
[nativejson-benchmark](https://github.com/miloyip/nativejson-benchmark) and
[yyjson_benchmark](https://github.com/ibireme/yyjson_benchmark). A rough run leaves some points out;
`size_1GB` is generated when it is needed and deleted afterwards.

On each point, the tasks that make sense: `validate`, `read` (into a generic tree), `read-use` (read,
then use every value), `read-typed`, `lookup` (one string, from the text), `write`, `write-indented`,
`write-typed`, and `update` (read, replace one string, write). A library without a function for a task has an empty place in the tables.

### Typed data

The typed tasks read a text directly into given types, and write values of these types. They are measured on `orders`, `products` and `events`, on arrays and documents of one small
record (`records`, `documents_*`, `lines_1KB`, `size_*`), on lists of numbers in lists (`canada`) and on a list of strings (`texts_short`). In the three points of the group `typed`
one object in ten has its fields in another order, or a field that the type does not have.

Some optional fields are left out when there is no value, and others are `null`, always the same way for one field, so that the text written can be compared with the input.
In Lean a field is left out if its name ends with a question mark (`phone? : Option String`), with `deriving` of Lean core and of our library; in Rust with `skip_serializing_if`.

A value of a type with alternatives is an object with one member, whose name says which alternative it is: `{"view":{"page":"/a",…}}`. An alternative without content is
only its name, `"logout"`, and one with a single content that has no name stands for itself, `{"comment":"…"}`. Our `deriving` and that of Lean core write and read just this form, and
it is the default of serde ("externally tagged"). In C and C++ there is no usual form, and the program is written by hand for any. Forms with the name in a field beside the
others, `{"type":"view","page":"/a"}`, need an attribute in serde, and neither `deriving` in Lean has them.

Every library but the three in the last item refuses a required field that is missing and a value of a wrong type, passes over unknown fields, and stores everything in memory of its own. These differences remain:

* Lean core refuses an alternative in which an optional field is missing; the others take it as absent. So in `events` it is always there, and may be `null`.
* simdjson does not look at what it passes over, so it does not notice every error in the text; it also does not decode escapes in names before it compares them.
* yyjson and Lean core read a tree first, and fill the types from it; ours goes through an index of the text. simdjson and serde_json need neither.
* Integers: those of Lean (`Nat`, `Int`) have any size, and our library and Lean core also take `1e2` for one, and ours takes `1.0` too; the others have 64 bits and take only digits.
* Lean core writes six decimals of a `Float`, and so did our earlier library. Where the input has more, its text is not equal to it, and the report says `WRONG`.
* serde_json does not always round a decimal to the nearest 64-bit number, unless it is told to; `serde-roundtrip` in the table of the libraries does.
* serde_json and Lean core also take `{"logout":null}` for `"logout"`, and Lean core takes `{"logout":{}}` too.
* simdjson keeps its memory from one call to the next, as it recommends; the others ask for theirs at every call.
* A name that is there twice is an error for serde_json and Lean core, and not for the others. The inputs have none.
* For `records` and `canada` the driver of RapidJSON checks strings only: it takes another number or boolean that is missing or of a wrong type, and does not check that arrays are arrays. That of nlohmann/json takes `1.5` and `-1` for a natural number, refuses a missing `email`, and takes a point of three numbers. The driver of Python, which reads `records` only, checks the names of the fields and no types.

RapidJSON, nlohmann/json and Python are not compared on `orders`, `products`, `events`, nor on typed `texts_short`.

Three tasks are about *JSON Lines*, files with one document on each line, and only for our library: `line-reader`, `fold-lines` and `fold-lines-blocks`. They open
the file, read it to its end, and free every document at once. The suite checks that they found every document. The points are `documents_100k` (100 bytes on each line) and `lines_1KB`.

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

**Freed memory is kept.** A program that frees a large block can give it back to the system, or keep it for the next time. A new page from the
system (4 kilobytes) costs about 0.8 µs, as it has to be filled with zeros. By default the C library gives blocks above a certain size back at once, so yyjson would
get 230 new pages for each reading of `twitter`, and half of its time would go into that. Lean's allocator keeps memory, and so does a program that reads
many texts in threads other than its first. So the suite sets the limits of the C library (`trim_threshold` and `mmap_threshold` of `GLIBC_TUNABLES`) to 1 GiB for all measured programs, and the
C library keeps what it has. This changes nothing for our library and Lean core. With the default, on texts of about 0.5 MB and more, several of the others are slower, by a factor of up to 2.4:

| | by default | memory kept |
|---|--:|--:|
| yyjson, `twitter`, read | 357 µs | 171 µs |
| simdjson, `twitter`, write | 321 µs | 133 µs |
| serde_json, `canada`, read | 6.8 ms | 4.8 ms |
| RapidJSON, `size_10MB`, read | 25.2 ms | 18.8 ms |
| nlohmann/json, `canada`, write | 6.6 ms | 5.3 ms |

A program that reads one large text, once, pays for the pages; the table of first calls in the report shows that. Python has an allocator of its own for small objects, which the setting does not
reach: it still gives memory back. To find such a case, every driver counts its new pages, and the report marks a result with `p` if they took
more than 5 % of the time. `memory` keeps the default, because there the question is what a user's program needs.

**The same input.** Every library gets the same bytes and starts from them: where a library wants a
decoded string, as ours and Lean core do today, decoding is inside the measured time. Reading includes freeing what was
read. Written text is in memory in UTF-8 (Unicode Transformation Format, 8 bits), the usual form of text as bytes. The throughput is always the size of the *input* divided by the time, also
for writing, since the libraries write texts of different lengths; the report has a table of these.

**Not the same work.** Most libraries round decimals to 64 bits, some keep numbers as text without converting them, and ours
keeps them exactly. The report marks each result accordingly, and compares ours separately with the fastest library of each
of the three kinds. The kind depends on the input: `twitter` has a single decimal and no integer beyond 64 bits, so there nearly all libraries do the same work.

**Checked results.** In the first round each driver computes a digest of what it read, which is compared
with Python's (for `orders`, `products`, `events` and typed `texts_short` with one that the suite computes from the input), and each written text is read by Python and compared with the input, with exact numbers. The digest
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
| others busy | other programs kept more than 2 processors busy (final runs: 0.5; `cores`: 1); they share the last-level cache, the memory and the power |
| waited | the process was without the processor for more than 5 % of its time (and 5 ms), most likely because another one had it |

A process of less than about 50 ms, as for small adversarial inputs, is too short for the frequency to be judged; the load is taken over at least 0.3 s. A rough run measures a disturbed process once more. A final run does so up to five times, waiting first until the processor is below
60 °C. The report leaves disturbed rounds out where there are others, and marks a result with `!` where there are none. A final run in
which a process stayed disturbed, that was interrupted, or during which the settings of the machine changed is **not complete**, and its
report begins with that. A process takes a fraction of a second, so it, and not the single sample, is what is discarded.

**A run in blocks.** To leave the machine to others in between, measure different points under different names, and join them with `bench.py merge`. It
refuses runs of another kind, of other versions, or under other settings of the machine.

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

### A final run in passes

The final measurement is divided into passes, from coarse to fine, so that at any stop there is a chart of everything that was measured: [`passes.toml`](passes.toml) says
what each pass measures, and `bench.py pass N` runs it. The tests are the same in every pass, so that the results can be joined (`bench.py merge`). **After each pass the measuring stops**: its
results are committed and the committed charts redrawn first, and only then the next pass runs.

Each pass is a list of chunks, each `bench.py run --final --name final-N-CHUNK` on the same core (the one of the first chunk). The tests are those of the charts (the points of `passes.toml`, and the tasks `read`, `write`, `read-typed`
and `write-typed`), five processes for each result. The times below are estimated from the suite's own numbers: 0.85 s for a process (at least 0.5 s: ten samples of 50 ms, and the pause and the checks between processes), and
0.6 s for the two processes that count cycles and instructions for each result.

| pass | chunks | processes | about |
|---|---|--:|--:|
| 1 | `latest`: `c-routines` and `c-routines-lean` (the latest version, with and without the routines in C), both modes, beside Lean core, serde_json, yyjson, simdjson, Python's `json`, RapidJSON and nlohmann/json, all tasks; then `later`: yojson, Node and Jackson, all tasks; then `closing` | 5,500 | about 2 to 2.5 h |
| 2 | the milestones 1 to 11, our library only: `baseline`, `new`, `writer`, `half-index`, `strings`, `index-16`, `direct`, `flat-numbers`, `name-hashes`, `direct-typed-2`, `zmij-floats` | 4,500 | 75 min, 7 min for each |
| 3 | the other 34 steps | 14,000 | about 4 h |
| 4 | the steps since pass 3, our library only: `yyjson-routines` (#133) and `vector-routines` (#134, the last version of the final measurement), each with the routines in C and all in Lean (`-lean`) | 1,700 | about 35 to 40 min, 9 for each |
| 5 | the steps since pass 4, our library only, until then measured only in focused runs: `streaming` (#153 to #182), `bounded-copy` (#192), `fast-opt-in` (#191 and #193), `number-scan` (#195 and #200), `scalar-runs` (#199), `zero-tail` (#213), `room-jump` (#215) and `usual-runs` (#234, the library on master), each with the routines in C and all in Lean (`-lean`); done in #251 | 6,560 | about 2.2 to 2.5 h, 9 for each |

The milestones are 1 the earlier library, UTF-8 corrected; 2 the new library (#28); 3 #34, the writer; 4 #39, the index of half the size; 5 #51, strings eight bytes at a time; 6 #61, texts indexed 16 bytes at a time; 7 #65,
trees read straight from the text; 8 #74, numbers one object in the tree; 9 #85, a table of hash values of names; 10 #107, derived structures read straight from the text; 11 #113, floats written with a table of powers of ten; the 12th is the latest version of pass 1, `c-routines`. Pass 4 adds the two steps that followed, #133 and #134. Pass 5 adds the steps that came after pass 4 and were until then measured only in focused runs, each also with `-lean`, joined with `final-4` as `final-5` (#251). They are `streaming` and `streaming-lean` (#153 to #182), and the steps of the focused run of #191, #195, #200 and #199: `bounded-copy` (c272374, #192, the version before #191), `fast-opt-in` (400e52d: #191, integers below 2^63 written at once, and #193, the routines in C opt-in), `number-scan` (e2b9de9: #195, the numbers of a tree in one pass, and #200) and `scalar-runs` (4daac34: #199, runs of scalars written by one call to C, in the fast mode only), each also with `-lean`. Then `zero-tail` (4431b45: #213, numbers whose digits end in 0 finished without falling back), `room-jump` (f924e34: #215, in the fast mode a text that outgrows 64 KiB goes at once to 640 KiB) and `usual-runs` (228cd35: #234, runs of scalars write numbers in the usual form only, a small gain of the writer in the fast mode; the library on master when pass 5 was planned), each also with `-lean`. Each build of a step is 410 processes (82 results, five processes each), about 8 minutes as pass 4 ran them, 9 with the pauses between chunks.
A step with two modes is measured in two chunks: `-tree` for `read` and `write`, `-document` for the typed tasks, which is what the charts draw. Only the first chunk of pass 1 has the four libraries that scale the charts (see
[Results so far](#results-so-far)), so all results are scaled by that one measurement. RapidJSON and nlohmann/json are about 15 minutes of pass 1. The chunk `later` (yojson, Node and Jackson) is roughly 50 to 70 minutes: each process of Node and Jackson warms up for 1 to 5 s before its samples, which the estimate of 0.85 s for a process does not include.

The chunk `closing` (5 min) is the last of pass 1 and is not joined with the others: Lean core, serde_json, yyjson and simdjson again, on `strings_plain`, `records`, `twitter` and `size_10MB` (`read`, `write`). It shows how far the machine
drifted while the pass ran: `results/final-1/drift.md` gives for each library the time of `closing` divided by that of `latest` (1.00 is no drift). A chunk in which processes stayed disturbed after five more tries is finished, is not repeated, and says so in its report.

When a pass is done (also when it was stopped and is run again) the finished chunks are joined into `results/final-N` with those of the earlier pass (`bench.py merge`; the report is there), and `results/final-N/speed.png`, `speed.gif`, `time.png` and `time.gif`
are drawn from it, with the steps all of whose chunks are finished. After pass 1 the charts have only the latest version, both of its lines, a single frame in the animation. The files in `bench/` are not touched until you redraw them. `merge` refuses parts measured under another kernel, processor, governor or turbo setting. After a kernel update, measure one step of an earlier pass again under the new kernel with the same settings, compare it with its earlier results, and only if they agree join the parts with `bench.py merge --other-kernel` by hand; the report then names both kernels (done for pass 4).

**The evening of pass 1.** Everything is built (`bench.py fetch`, then `bench.py build --pass 1` and `bench.py build --pass 2`, which build everything that each pass measures; about 3.5 GB in
`cache/`, 15 minutes with the toolchains) and the checkout is clean at the commit to be measured.

1. Close the editor, the browser and everything else that needs the processor: with more than half a processor busy elsewhere a process counts as disturbed and is measured again, up to five times. A terminal that stays open is enough; `tmux` keeps the run if the connection is lost.
2. `sudo bench/scripts/final-on.sh` turns turbo off, sets the governor and allows the counters.
3. `bench/bench.py pass 1 --final` runs the pass, about 2 to 2.5 hours. Each run is in a group of systemd that may use 6 GB (`--no-limit` for none). It prints the command of every chunk (`--dry-run` only prints them), and at the end what to do next.
4. `sudo bench/scripts/final-off.sh` restores the settings.
5. Look at `bench/results/final-1/report.md`, `drift.md` and the charts, then redraw the committed charts, which is the command that the run prints:
   `bench/bench.py speed bench/results/final-1 --steps c-routines c-routines-lean` (the folder first, since `--steps` takes every name after it; writes `bench/speed.png`, `speed.gif`, `time.png`, `time.gif`).
6. Commit `bench/results/final-1`, its chunks `bench/results/final-1-*` and the charts in a pull request, and have it merged. Only then `final-on.sh` and `bench/bench.py pass 2 --final` (the same for pass 3 and for pass 4, each with its own results and charts in a pull request; pass 4 is `bench/bench.py pass 4 --final --cpu 2`, the core of the first three, and is joined with `final-3`; the redraw command that it prints names every step of the joined results; pass 5 is `bench/bench.py pass 5 --final --cpu 2`, joined with `final-4`, after `bench.py build --pass 5`, and if the kernel changed since pass 4 a step of pass 4 is measured again first, as for pass 4). Build what a pass needs between passes, never during one: `bench.py build --pass 3`.

If a run stops (Ctrl-C, a crash, a restart of the machine), run the same command again: chunks that are finished are not measured again, the one that was stopped is measured again from its start (at most 70 minutes for
`latest`, 7 for a milestone, 5 for `closing`), and the rest follows. After a restart of the machine, run `final-on.sh` first: runs under other settings cannot be joined. `--only CHUNK...` measures only these chunks, and `--again` measures finished ones again.
The chunk `later` of pass 1 measures yojson, Node and Jackson (see [Three more drivers](#three-more-drivers)); their drivers must be built first (`bench.py fetch yojson node jackson`, then `bench.py build yojson node jackson`). Ten processes for each result, and the points that
the charts do not draw, are not planned yet.
Without `--final` the same command makes a rough run, `--prefix` another name and `--points` and `--rounds` fewer measurements for a trial; so a trial is `bench/bench.py pass 1 --prefix trial --rounds 1 --points twitter canada records` (a few minutes).

## Memory

```sh
systemd-run --user --scope -p MemoryMax=6G bench/bench.py memory --name my-memory
```

writes `results/my-memory/memory.md`. It takes about 5 minutes, needs no quiet machine, and runs three processes at a time (`--parallel`).

**What is done.** Every operation of every library is done once, in a process of its own, on texts of 1, 4 and 16 MB (megabytes) with one kind of content each:
integers, long decimals, short and long strings, small objects, records, one large object, deep nesting, and the shortest values that there are (`[1,1,…]`, `["","",…]`, `[[],[],…]`), the worst case. Before, the same is done on a small text, so that the program
itself is in memory already. The memory before the operation is subtracted, with the text that is read or the tree that is written.

**What the numbers mean.** Each cell has three, in bytes for each byte of text, so that 8 means: a text of 10 MB needs 80 MB.

| | |
|---|---|
| peak | the most memory that the process had during the operation. A machine must have at least this much left |
| kept | what the result takes as long as it is used, after everything else was given back |
| allocated | what the library has asked for, as its allocator counts it (an allocator is the part of a language that hands out memory). Space that was asked for and never touched counts here, and costs nothing |

A document of our library (`ours:new-document`) refers to its text, so for what it keeps add 1. Beside the text it has two numbers of 8 bytes for every value and every name. The shortest value needs 2 bytes of text with its comma, so
that is at most 8 bytes for each byte, which `[1,1,…]` reaches, and some hundred bytes for each document. yyjson, simdjson and serde_json copy what they need of the text.
For many small texts the last table gives absolute figures.

**How precise.** The system counts in pages of 4 kB (kilobytes). An array that takes exactly 4.80 MB is shown as 4.97 MB, so differences below 5 % mean nothing. Linux can use
pages of 2 MB as well; the suite turns this off, as small results would seem to need up to twice as much. Programs outside the suite may therefore need a little more.

The tables of `bench.py run` have a column of memory as well; it is coarser, and only for `read`.

## Several cores

```sh
systemd-run --user --scope -p MemoryMax=6G bench/bench.py cores --name my-cores
```

writes `results/my-cores/cores.md`. It takes about 25 minutes, and the machine must have nothing else to do. To divide it, give `--ways own`, then `--add --ways shared lines`; what is added
must be of the same programs, and measured in the same way under the same settings. `--add --replace` measures again what is there already.

**What is done.** One process runs 1, 2, 4 and 8 threads, each pinned to a fast core of its own, in three ways. Every measurement is repeated in three processes, and the libraries take turns in
another order each time:

| | |
|---|---|
| own | each thread reads its own copy of the text, or uses and writes its own tree. This is the best case: the threads share only the processor and its memory |
| shared | all threads read the same text, or use or write the same tree. Lean counts how often each object is referred to. If several threads can see an object, each change of this count has to be agreed on between the cores, which takes time |
| lines | one large file with a document on each line, divided among the threads |

**How the time is taken.** Each thread prepares its data, makes as many calls as later in the measurement, and waits for the others. The clock starts when all are ready and stops when the last one has made its calls (at least 5),
before any of them frees its data.

**What the numbers mean.** The first is the speed with one core, in MB of text each second. Then come the factors with 2, 4 and 8 cores: about 2, 3.9 and 7.5 are to be expected, as the
processor lowers its frequency when more cores work (the last table shows it). Our library reaches up to 8.0 when it reads `twitter`, where a core needs
no more processor time for each byte when 8 work than when it works alone; we have not looked for the reason. In brackets is the processor time for each byte with 8 cores, compared with one: 1.07 is usual, and
much more means that the threads hinder each other. A process is measured again if the wall time is more than 15 % above the processor time of each thread:
then threads waited. `!` marks results where that stayed so.
"Unlimited cores" is the best of the numbers of cores that were measured, not a calculation.

**One document on several cores.** According to their documentation (checked on 2026-12-16), yyjson, serde_json and Python's `json` do not read a single document with several cores:
yyjson says only that threads may share a document that is not changed, and the other two do not mention threads. simdjson uses at most one thread more, for a stream of
many documents (`parse_many`), which the suite does not measure. Our library does not do it either.

## Results so far

![The speed of our library beside Lean core, serde_json, yyjson, simdjson and six other libraries in 82 tests](speed.png)

[`speed.gif`](speed.gif) shows the same from step to step. Each test has a scale of its own, 1 being the geometric mean of the two middle ones of the four other libraries (Lean core, serde_json, yyjson and simdjson), so heights can be compared
between libraries, not between tests. Python's `json`, RapidJSON, nlohmann/json, OCaml's yojson, Node and Java's Jackson are drawn on the same scale, but are not among the four, so they move no other line; Python has typed data only for `records`, `documents_100k` and the three sizes, see [Typed data](#typed-data). The scale is logarithmic, so that a factor looks the same in every test. [`time.png`](time.png) and
[`time.gif`](time.gif) show the time on the same scale, 1 divided by the speed, on a linear axis: lower is faster, and the animation shows how
much time the steps saved. Both animations take about 13.5 seconds to reach the last version, hold it for 5 seconds and start again. The measurement is the final one, at a fixed frequency on one core, in five passes joined into [`results/final-5`](results/final-5/report.md): 31,838 processes, five for each result, none disturbed. Pass 1 (2026-12-20) measured 11 milestone steps and the latest version beside the four libraries of the scale and the six others; pass 2 and pass 3 (the same evening) the other steps up to #122; pass 4 (2026-12-23) the steps of #133 and #134, each also built all in Lean; pass 5 (2026-12-31) the eight steps after them, `streaming` to `usual-runs`, each also built all in Lean (6,560 processes). The scale of every pass is that of pass 1. Between pass 3 and pass 4 the kernel was updated (6.12.118 to 6.12.122), so before joining them the latest version of pass 1 was measured again under the new kernel ([`results/final-4-bridge-c-routines-tree`](results/final-4-bridge-c-routines-tree/report.md) and `-document`): over its 82 results new ÷ old time is 1.000 as a geometric mean, 0.977 to 1.016 at the extremes, and `merge --other-kernel` joined them; pass 5 ran under 6.12.122, as pass 4 did, so the report of `final-5` names both kernels. From #122 on, ours has two lines: solid, each version built all in Lean, the default build since #193 (`-K pure=true` before it), and dashed, the same version in the build with the routines in C (the default before #193, opt-in on later revisions). In pass 4 tree reading of number texts is slower than at #122 (`canada` 1.12, `decimals_17` 1.11, `documents_100k` 1.06, `integers` 1.05), but in `bench.py placement` over 7 layouts #122 against #134 these are all within placement (0.90 to 1.13, on both sides of 1), so they come from where the code lies, not from what it does. The steps of the new library before #74 need the
adapter `drivers/lean/v2`, as numbers in the tree changed their form then, and the steps from #74 to #90 need `drivers/lean/v3`, as `Doc.parse` took bytes until #98.
Reading is the task `read`, which does not touch what was read, so work that a library puts off is not counted; see [Method](#method). `integers_20_to_40` is missing because simdjson refuses
such integers; `decimals_1000`, JSON Lines and some sizes were not measured here.

**To be updated with every change that makes the library faster**, after it is merged:

1. Add a step with its commit and a `title` to [`steps.toml`](steps.toml).
2. Measure it together with the four other libraries, on the machine of the earlier runs:

   ```sh
   bench/bench.py build STEP
   bench/bench.py run --name speed-DATE-STEP --libraries 'ours:STEP-*' lean-core serde yyjson simdjson \
     --points scanning structure typed whole integers decimals_17 exponents documents_100k size_1KB size_100KB size_10MB \
     --tasks read write read-typed write-typed
   ```

3. `bench/bench.py speed` draws both pictures from all `results/speed-*`. Commit them with the results.

Every run is scaled by its own measurement of the four libraries, so runs of different days fit together. A test is shown only if all five libraries were measured on it, ours at every step of `steps.toml`.
Python does not change from step to step, so one run with `python` among the libraries is enough; it is drawn where it was measured. So a new step has to be measured on all these points, and a new point at all steps;
the command names the tests that it leaves out, except those that a library refuses. The final measurement replaces the rough one: delete the old `results/speed-*` then, and measure `python` with it.

### con-leche against upstream

![con-leche with a JsonLib reader against con-leche's own reader, trial by trial](con-leche.png)

The checker of Lean exports con-leche, built with a JsonLib reader in eleven controlled trials, against the same checker with its
own reader (upstream) in the same blocks: each point is the median of the ratio of their times in each block, the whiskers its
range (the slow runs that the reports kept included), lower is better, on a log scale, so halving and doubling are the same
distance. The inputs are con-leche's own fixtures `good/init-prelude.ndjson`, `good/perf/grind-ring-5.ndjson` and the control
`good/perf/let-ladder.ndjson`, on one core at a fixed frequency. From #148 on both are diagnostic builds that print the time of
their phases (`-ms`), and their whole-process numbers apply to these builds only. Their front-end times are whole milliseconds, so
the ratio of the let-ladder control (3 to 4 ms) moves in steps of 25 to 33 %. In the last four trials, `-lean` is JsonLib all in
Lean (the default build) and `-C` JsonLib with its routines in C (`cRoutines`); `fits` is the cursor after #237. The sources are
the requests #142, #144, #146, #148, #151, #157, #190, #230 and #239 and their results #143, #145, #147, #149, #152, #158, #194,
#231 and #252 (`results/followup-con-leche-*`). `uv run
bench/con-leche/chart.py` writes [`con-leche/trials.csv`](con-leche/trials.csv) from their raw data and draws the picture.

### The reference run and the first comparison

The results below were measured on 2026-12-17 on a quiet machine, with the new library at commit 2bf5f23 (step `new`) and the earlier one (step `baseline`). The processor was free to raise its
frequency (turbo), so the runs are called rough. They are the reference for work on performance, until the final run with a fixed frequency.
The step `renamed`, the library under its present name, gives the same results; its speed differs by at most 5 % on the three inputs tried, see the small run below.

* [`results/reference-2026-12-17`](results/reference-2026-12-17/report.md): all libraries on one core, measured in blocks. 17 of 10077 processes stayed disturbed.
* [`results/cores-2026-12-17`](results/cores-2026-12-17/cores.md): 1, 2, 4 and 8 cores. 6 of 1932 processes stayed disturbed, because threads waited: those that write
  one large file with `baseline` and Lean core on 8 cores, marked with `!`.
* [`results/memory-2026-12-17`](results/memory-2026-12-17/memory.md): the memory of every operation.
* [`results/json-lines-2026-12-17`](results/json-lines-2026-12-17/report.md): reading JSON Lines from a file, with the new library.
* [`results/renamed-2026-12-17`](results/renamed-2026-12-17/report.md): the steps `new` and `renamed` on `records`, `twitter` and `canada`.
* [`results/features.md`](results/features.md): what each library does not do.

**The new library against the earlier one.** How many times as fast; averages are geometric means over the points. Three points consist of extreme numbers (`exponents`,
`integers_20_to_40`, `decimals_1000`), and the last column leaves them out.

| | average | median | lowest | highest | without extreme numbers |
|---|--:|--:|--:|--:|--:|
| `read`, tree | 2.1 | 1.7 | 1.0 (`nested_100`) | 16 (`decimals_1000`) | 1.8 |
| `read`, document; numbers and strings are not decoded yet | 7.9 | 4.8 | 2.8 (`array_flat`) | 801 (`decimals_1000`) | |
| `read-use`, tree | 2.2 | 1.7 | 1.0 (`strings_escapes`) | 16 (`decimals_1000`) | 1.8 |
| `read-use`, document | 2.4 | 1.7 | 1.0 (`strings_escapes`) | 16 (`decimals_1000`) | |
| `read-typed` | 1.9 | 1.7 | 1.6 (`documents_100k`) | 3.9 (`canada`) | |
| `write` | 2.7 | 2.0 | 0.98 (`strings_plain`) | 125 (`exponents`) | 1.8 |
| `write-indented` | 7.5 | 9.1 | 1.7 (`strings_plain`) | 114 (`exponents`) | 5.9 |
| **`write-typed`** | **0.52** | 0.63 | 0.16 (`canada`) | 0.66 (`size_10MB`) | |
| `update` | 1.7 | 1.8 | 1.4 (`object_flat`) | 2.0 (`citm_catalog`) | |

* **Writing typed data is slower than before**, on all seven points: six at 0.60 to 0.66 of the former speed, and `canada` at 0.16. There the earlier library wrote only six decimals of
  each number, so it did less work. The fastest library is 33 to 207 times as fast as ours in this task.
* Converting a tree to typed data (`fromJson?`) needs more memory than before for every kind of text: for records its peak is 6.6 bytes for each byte of text
  (was 1.1), for integers 6.8 (was 1.2), for short strings 8.1 (was 0.7), for `[1,1,…]` 18 (was 4.0).
* **Threads that write one shared tree can be slower than before**: on `size_100KB` from 4 cores on, see [below](#results-with-several-cores).

**Against other libraries.** How many times as fast as our tree they are:

| | `read-use`: average | lowest to highest | `write`: average | lowest to highest |
|---|--:|---|--:|---|
| yyjson | 6.5 | 2.4 to 43 | 9.6 | 0.59 to 930 |
| simdjson | 7.3 | 2.0 to 48 | 6.5 | 2.1 to 779 |
| serde_json | 2.2 | 0.70 to 37 | 5.0 | 1.4 to 780 |
| RapidJSON | 4.5 | 2.0 to 51 | 3.7 | 1.6 to 293 |
| nlohmann/json | 0.71 | 0.35 to 2.7 | 1.9 | 0.38 to 284 |
| Python | 0.70 | 0.22 to 9.9 | 0.92 | 0.23 to 54 |
| Lean core | 0.45 | 0.06 to 1.0 | 0.37 | 0.01 to 1.0 |

* These libraries except Lean core round most decimals to 64 bits, while ours keeps them exactly. Of the libraries that keep all numbers exactly, ours is the fastest in `read-use` wherever there are such decimals, except for
  `decimals_1000`, where `python-exact` is 3.4 times as fast; for long integers (`integers_20_to_40`) it is 2.4 times as fast.
* On inputs where no digit can be lost, so that all do the same work, the fastest library is 2.9 to 20 times as fast as our document in `read-use`, and 2.3 to 31 times as fast as our tree in `write`.
* Keeping numbers as text is cheap only until they are used: on `canada`, `yyjson-raw` falls from 1758 MB/s in `read` to 236 in `read-use`.

**Memory**, in bytes for each byte of text:

* A document keeps 0 to 3.8 beside the text on ordinary texts, 5 on texts of 1 KB, and 8 at most (`[1,1,…]`, and deep nesting). While it is
  read, deep nesting needs 20.
* A tree keeps 1 to 8 on ordinary texts, and up to 28 (`[1,1,…]`, and deep nesting) or 21 (`["","",…]`). Against before that is less for records (4.5, was 9.3) and decimals (2.9, was 5.4), and more for short values: integers of 6 digits 8.0, was 6.9;
  empty strings 21, was 8; empty arrays 8, was 2.7.
* The peak while reading a tree fell for records (6.8, was 10.3) and decimals (3.7, was 6.8), and rose for integers (10.8, was 8.7), short strings (8.5, was 7.7) and an object with many names (12.7, was 10.5). It rose most for the
  shortest values: `["","",…]` 26.7, was 10.7; `[[],[],…]` 14.4, was 6.8; `[1,1,…]` 36.1, was 26.3.
* Reading `["","",…]` into an array of strings has a peak of 21.4, was 10.7, and keeps 16.0, was 2.7. For the other texts the peak of typed reading fell.

### Results with several cores

With 8 cores and data of their own, our library is 6.3 to 8.0 times as fast as with one in reading and writing; going through the tree of `canada` again and again gives 4.8.
In files with a document on each line it gains 7.1 to 7.5.

**Threads that write one shared tree** gain little on some data. On `size_100KB` the new library is slower than the earlier one from 4 cores on, although it is 2.4 times as fast with one:

| MB/s of all cores together | 1 core | 2 | 4 | 8 |
|---|--:|--:|--:|--:|
| write a shared tree, `size_100KB`, new | 249 | 305 | **350** | **380** |
| the same, earlier | 102 | 199 | 381 | 688 |
| write a shared tree, `twitter`, new | 686 | 1228 | 2142 | 3728 |
| the same, earlier | 360 | 706 | 1421 | 2627 |
| use every value of a shared tree, `size_100KB`, new | 2872 | 5698 | 11175 | 21421 |
| the same, earlier | 420 | 487 | 386 | 754 |

With 8 cores the new library needs 5.0 times the processor time for each byte of `size_100KB` that it needs with one. Going through a shared tree is the opposite case: there the earlier library gains little, and the new one
all that can be expected.

With one core the speeds are those of the reference run within 5 %, except: serde_json reads 5 to 10 % slower, and writes `size_100KB` 5 % and `twitter` 30 % faster; our document reads `canada` 11 % slower, our tree 5 %, and the tree writes
`twitter` 6 % faster. The drivers were built again in between, with changes only in what measures several threads; see [Limits](#limits). Writing a shared tree is up to 25 % slower in Lean than writing one's own, also with one thread.

**JSON Lines.** `Doc.foldLines` reads byte by byte by default, so that each line is handed on at once, at 35 to 38 MB/s. With `blocks := true` it is 6 to 8 times as fast (223 and 287 MB/s), as fast as `LineReader`.

The charts of single points are not in git; `bench.py report` draws them.

**Beside the numbers of the authors**, in MB/s, on other machines:

| | published | here | |
|---|--:|--:|---|
| simdjson, `twitter`, read | 5110 (typed, part of the file) | 5279 (tree) | [its README](https://github.com/simdjson/simdjson): Intel Xeon Gold 6548N (Emerald Rapids), gcc 16.2 |
| yyjson, `twitter`, read | 1720 | 3729 | [its README](https://github.com/ibireme/yyjson), AMD EPYC 7R32, 2020 |
| yyjson, `twitter`, write | 1420 | 7819 | the same. Today's version notes while reading which strings need no escape, and copies them |
| serde_json, `canada`, `citm_catalog`, `twitter`, read | 320, 420, 300 | 464, 639, 332 | [json-benchmark](https://github.com/serde-rs/json-benchmark), i7-6600U (2015), with the allocator jemalloc; here that of the C library, which keeps freed memory. That may explain a part, but only a part, of why a much newer processor gains so little; we have not looked for the rest |
| RapidJSON, the same files, read | 390, 890, 440 | 1045, 2169, 875; with a length 978, 2478, 1202 | the same, gcc 10 |

## Three more drivers

OCaml's yojson, Node's `JSON.parse` and `JSON.stringify`, and Java's Jackson have drivers, first run in December 2026 for their checks and a rough trial. Until the final measurements they are left out of
the defaults: they are not among the libraries of a run, nor in `features`, `memory` and `cores`, unless they are named in full. The speed charts draw them, faded like Python's `json`,
where a run has them.

```sh
bench/bench.py fetch yojson node jackson      # Node, the JDK and Jackson into cache/; OCaml and yojson into a switch of opam in cache/opam
bench/bench.py build yojson node jackson
bench/bench.py features yojson node jackson   # their table of features, printed
bench/bench.py run --name more --libraries yojson node jackson lean-core serde python
```

Name `python` too, or at least three libraries, in a run that checks them: a digest is compared with Python's, or else with the most frequent one.

| | yojson | Node | Jackson |
|---|---|---|---|
| versions ([`sources.toml`](sources.toml)) | yojson 3.0.0 and ppx_deriving_yojson 3.10.0, OCaml 5.3.0 with flambda, from opam, in a switch of their own in `cache/opam` (made once, in about 10 minutes) | Node 26.15.1, the LTS (long-term support) release, downloaded | Jackson 3.3.1, with the annotations 2.23, from Maven Central; the JDK (Java Development Kit) Eclipse Temurin 25.0.5.1+2, the LTS release, downloaded |
| compiled | before, by `ocamlopt -O3`, which with flambda optimizes most, as the manual of OCaml recommends for speed; yojson by opam with the same compiler | V8's compilers, while it runs; the parser and the writer are C++ | `javac --release 25`; HotSpot's compilers, while it runs, with its defaults |
| tree | `Yojson.Safe.t` | the objects and arrays of JavaScript | `JsonNode` |
| `validate` | the lexer passes over the value (`skip_json`) | no such function | the parser goes through the tokens |
| typed data | types whose conversions ppx_deriving_yojson derives, through the tree; the type with alternatives and the map by hand | `records` and `record` only, a class whose fields are checked by hand | data binding into records; the type with alternatives by a reader and a writer of its own |
| numbers | `int` of 63 bits; longer integers kept as text, decimals as `float` | every number a 64-bit floating-point number, so integers beyond 2^53 are rounded too | integers of any size, decimals as `double` |
| several threads | not measured: the driver answers `unsupported` | the same | the same |

Each is used as its documentation shows first. ppx_deriving_yojson is the usual way to read types with yojson; atdgen reads them straight from the text, and is faster, but needs the types in a language of its own. JavaScript has no
types to read into, so the driver of Node, like that of Python, reads only `records`. Jackson 3 rather than 2: it is the present version, which Spring Boot 4 uses, and its defaults are those of
the other libraries here: it passes over unknown fields, and refuses text after the value and `null` for a number. Jackson 2 is still used more.

What differs from the other libraries:

* yojson refuses a field that may be `null` when it is missing, as Lean core does; its natural numbers are `int` of 63 bits. It accepts comments, `NaN`, `Infinity` and control characters in strings,
  does not check UTF-8, and keeps every member of a repeated name. It reads `1e400` as infinity and then refuses to write it. A decimal is written with 16 digits when they give
  it back, not in its shortest form: `0.087` becomes `0.08699999999999999`, which a report counts as digits lost (in `twitter`).
* Jackson's integers are `long`, of 64 bits with a sign, so for the natural numbers of the types it takes `-1` and refuses 2^63 and more. By default (`ALLOW_COERCION_OF_SCALARS` and
  `ACCEPT_FLOAT_AS_INT`, read in the code of 3.3.1) it converts: numbers and booleans to strings, strings to numbers and booleans, integers to booleans, and `1.5` to an integer by
  cutting it. It takes `null` for a string or a list, and a point of three numbers in `canada`. By default it refuses nesting deeper than 500 and numbers longer than 1000
  characters, so some of `decimals_1000` and of the adversarial inputs. It reads an empty text (as a missing value) and one after a byte order mark. It reads `1e400` as infinity
  and writes it as the string `"Infinity"`. `write-indented` is its default style: members on lines of their own, indented by two spaces, ` : ` between a name and its value, and the elements of an array on one line.
* Node decodes the bytes as `buffer.toString()` does, which puts U+FFFD in place of invalid UTF-8 instead of refusing it. A string of JavaScript has at most 2^29 - 24 characters, so
  `size_1GB` fails. Every number is a 64-bit floating-point number: integers beyond 2^53 are rounded, also those of 64 bits that the tables count as exact; a number beyond the range,
  such as `1e400` or an integer of 1000 digits, becomes infinity and is written `null`; `-0.0` is written `0`. Its typed reader takes `1.0` for an `id`, and refuses one of 2^53 or more.
  `JSON.parse` reads any depth, but `JSON.stringify` with indentation runs out of stack beyond about 10 000 levels.
* OCaml 5 runs on a stack of its own, 1 GiB by default, and does not look at the limit of the system. The suite gives it what Lean gets (`OCAMLRUNPARAM`): 1 GiB for the points,
  and the same 8 MiB as all others for the adversarial inputs and the table of features.
* `read-use` adds up the length of each string in the units of JavaScript and Java (UTF-16), not in bytes; the digest that is compared counts bytes, and is not timed.

**Start and warm-up of Node and Java.** Node and the JVM (Java virtual machine) compile code while it runs (just in time). The time of a process includes the start of Node or the JVM,
but nothing of it is measured: as in every driver, the clock runs only around the calls. The first call (`first_ns`, in the table of first calls) is made cold; each table of speed of a report shows it beside Node and Jackson, as
`node, cold first call` and `jackson, cold first call` (the median over the processes), for context only: no other table, chart or scale uses it. Then the driver of Node or Java
makes calls in windows of at least 100 ms, for at least 1 second, until a window is no more than 2 % faster than the best one before, and for at most 5 seconds; only then are the batch
and the samples measured as usual, the batch from the time of a warm call. There is no such warm-up when a call takes more than 2 seconds (there are at most 3 samples then); nor with `xN`,
as then the number of calls must not depend on the time, so the counts of cycles and instructions of Node and Java include cold calls and the work of their compilers; nor for the
adversarial inputs, whose processes may last 10 seconds: there the suite sets `BENCH_WARM_UP=0`, so that Node and Java reach the limit of time at the same sizes as the others. V8's `JSON.parse` and `JSON.stringify` are written in C++, so in Node it is the code of the driver that is compiled, such as the visit of `read-use`; in Java it is
all of Jackson. yojson is compiled before, like the libraries in C, C++ and Rust, and its driver has no warm-up.

The process runs on one logical processor, like all others. The compilers and the garbage collector of V8 and of the JVM run in threads of their own, which then share this processor with the program, and their
time counts. Both are started with their defaults, which on one processor and under the limit of memory of a process (4 GB unless `--memory-gb` says otherwise) are, as printed by
`java -XX:+PrintFlagsFinal` and `v8.getHeapStatistics()` under the same limits: the JVM chooses the collector Serial (with more processors it takes G1) and two threads that compile, with tiers;
its heap starts at 0.5 GB and is at most 2 GB, half of the limit. V8's heap is at most 2 GB as well. yojson keeps the defaults of OCaml's collector.
One setting of the JVM is changed: the limit is one of address space, and beside the heap the JVM reserves 1 GiB for the data of classes, of which 1 MB is used. With it, the
compilers of the JVM could not get memory in the first trial (`records`, `read-typed` and `write-typed` crashed), so it reserves 256 MiB (`-XX:CompressedClassSpaceSize=256m`).

**Checked in December 2026.** A run of all points and adversarial inputs that are not only for final runs, with one process each and no samples (`--rounds 1 --samples 0`), beside serde_json, compared
the digests and the written texts of all three: none is wrong, other than by the behaviour described above (Node and yojson accept invalid UTF-8, yojson a control character; Node
and Jackson write a number beyond the range of 64-bit floating point as `null` and `"Infinity"`). Jackson's limits of nesting and of the length of numbers refuse the larger adversarial
inputs; yojson's stack of 8 MiB there ends at about 10^5 levels when it writes, 10^6 when it reads.

**Still uncertain:**

* whether 1 to 5 seconds of warm-up are enough everywhere: the samples of a run show whether they still fall from one to the next. In the rough trial (4 points, 3 processes
  each) they did not: the first sample was within 1 % of the others in the median process of Node and of Jackson; but in a few processes of Jackson (`records`, `read`) later
  samples were up to 1.8 times slower, collections of garbage most likely;
* how often a collection of garbage falls into a sample: in a rough run a sample lasts 5 ms, in a final one 50 ms, and the result is the median;
* how much memory `size_1GB` needs (`--memory-gb`), and whether the heap of 2 GB that the JVM and V8 take is enough for the other points of a final run;
* the memory: `allocated` is the heap in use after a full collection (V8: `heapUsed` and `external`; the JVM: total less free; OCaml: the live words), and the JVM may keep its heap, so that `kept` is high.

## Random documents (experimental)

Every other input is fixed: the real files, and the generated ones, whose random numbers have a fixed seed. A change can be fitted to
these inputs. Reviews found changes that made every benchmark faster and lost elsewhere: on runs of exactly two plain bytes, on lines
ending in CR LF, on two kinds of short string, and a reservation from a guess that took 2.5 GB for a text of 700 KB. `bench.py fuzzed BASE NEW`
looks for such cases. It is experimental: its distributions and its report may change, and it is neither part of the checks nor of the charts.

It builds our library at two revisions of this repository (commits, branches or tags; by default with the adapter `new`), makes 150 random
documents, and times both builds on each, in turn, on one idle fast core: `Doc.parseBytes`, reading a tree, writing it, and, for typed documents,
typed reading. Each document draws its own shape, so that a run does not repeat one:

* its size, from 200 bytes to 0.6 MB, and its whitespace: none, spaces, indented lines, tabs, CR LF, or any whitespace wherever JSON allows it.
  The size is a target in bytes: a random document has 1 to 1.6 times as much. A typed document has at least one object, and its whitespace comes
  on top, so a small one can have up to 4 times as much;
* the shares of strings, integers, decimals, `true`/`false`/`null` and nested arrays and objects, the depth and the width of the containers;
* the length of the strings and how it varies, escapes, characters of 2, 3 or 4 bytes in UTF-8, alone or in runs;
* the kinds of numbers: small integers, up to 18 digits, around 19 (where 64 bits end), long integers, short decimals, long decimals with exponents;
* how many different names there are (1 to 2000), their length, whether the objects of one array have the same names in the same order, and repeated
  names in one object: without those, a name comes at most once in an object;
* one document in five is typed data of `records`, `orders`, `products` or `events`, with a share of objects whose members are in another order, and of
  objects with a member that the type does not have (never in an object of one member: that is an alternative of a union). New types would need new code in the drivers, so the types are those of the suite.

The report (`cache/fuzzed/SEED-TIME/report.md`, also printed) gives for each task and for each family of documents the median ratio of time and of memory
(new to base), the 5th and 95th percentiles and the worst; the worst documents that lose are measured again, five times, with the seed of each.
It lists the documents on which a build failed: where both failed, the generator is most likely wrong. A process that other work disturbed
is measured again, up to 3 times. The documents are deleted after the run, since each can be made again from its seed; the parameters of each are
in `rows.jsonl.gz`. Each revision is built once, in `cache/build/steps/fuzzed-COMMIT` (about 230 MB); delete those directories when done.
`bench.py fuzzed --document SEED FILE` writes a document again, to keep it as a test. The seed of the run is new each time and printed;
`--seed` repeats a run. A run of 150 documents takes about 2 minutes, once both builds are there; `--documents SEED …` measures chosen documents in place of random ones.

For writing, the memory of the tree counts too: the peak while writing, less the memory before the tree is read, in a process that only reads it.
The growth while writing alone depends on what reading left behind: memory that was freed but stays in the process, which writing uses again.
That made #65 look as if writing needed up to 32 % more memory, while the peak of the process was not higher.

**What it does not do yet.** The families are coarse, a ratio of one document is noisy (the worst ones are measured again for that reason), the memory is
the peak of the first call, which is coarse for small documents (1 MB is added to both before the ratio is taken), and the references are not measured.

## Floors

`floors/` holds, for each main operation of our library (reading a tree, `Doc.parseBytes`, typed reading, writing), a program that does only the work
that cannot be avoided, with everything else prepared before the clock starts; `Floors.lean` says what each one does and why. The time of the library
divided by that of its floor is the room that is left. `floors/run.sh [DATA] [SAMPLES]` builds the programs against `../json_lib` (the working
tree), in its fast mode with the routines in C (`options = { cRoutines = "true" }` in `floors/lakefile.toml`), and measures on one fast core; DATA is by default `cache/data`. The results and what they mean are in
[How far from the floor](../docs/proposals/performance.md#how-far-from-the-floor).

## Where the code lands

Where the linker puts a function can change its time by a third. After #65, writing seemed up to 1.35 times as slow, although #65 did not
touch the writer: the same driver, linked again with 16, 32 or 48 bytes in front of the library, wrote one document in 28.3, 37.7, 28.5 and
37.3 µs. So a change to one function can seem to make another one faster or slower. The idea that the layout of a program biases
measurements, and that it should be varied, is from T. Mytkowicz, A. Diwan, M. Hauswirth and P. F. Sweeney,
["Producing Wrong Data Without Doing Anything Obviously Wrong!"](https://doi.org/10.1145/1508244.1508275), ASPLOS 2009.

```sh
bench/bench.py placement BASE NEW --points records twitter --tasks read write
bench/bench.py placement NEW --files some.json --tasks write         # the spread of one build
bench/bench.py placement NEW --within JsonLib.Names --points size_1KB --tasks read   # also padding in front of Names
bench/bench.py placement OLD NEW --points records --tasks read-with --pointer /names=reject   # options of the task read-with; a rejected text is timed too
```

`bench.py placement` builds each revision (as `bench.py fuzzed` does, in `cache/build/steps/fuzzed-COMMIT`, with the adapter as that
revision has it, so that both sides of a change of the interface can be built). It links each driver again in two kinds of layout:

* 16, 32 and 48 bytes of padding in front of the code of the library (`--shifts`). This moves the whole library against the driver and
  the runtime.
* 1040, 2096 and 3632 bytes in front of each module changed between the two revisions (`--within-shifts`). A change moves the modules
  after the ones it changes against those before them, by as much as their code grew or shrank: #85 added 3.6 KB to `Names`, between the
  scanner and `Direct`. Padding in front of the whole library cannot make that shift. `--within JsonLib.Names JsonLib.Doc` names the
  modules instead (needed with one revision), and `--within` with no module, or `--within-shifts` with no size, leaves this kind out.

The padding is bytes in a section of code that nothing calls; the source code does not change. The padded drivers are kept in the
directory of the build, named after the driver they were linked from, so that the same revision built with another adapter
(`--adapter`) is linked again. Each layout is measured in 3 rounds whose order alternates. With two revisions the command gives, for
each input and task, the times of every layout, the range of the ratios between them, and a verdict. The modules are the same on both sides, and padding goes only in front of those a build has; a module that
only one revision has is padded only in that build.

**The rule.** A loss or a gain in a function that the change does not touch counts as placement, unless it survives both kinds of shift:
the new build is slower (or faster) in every layout than the base in every layout. Padding in front of the library alone is not enough.
The chart run for #87 found `size_1KB` read 1.04 to 1.07 times as slowly after #85, and `exponents` written 1.03 to 1.07 times as
slowly after #63, which does not touch the writer. Over all layouts, #85 against the build before it reads `size_1KB` in 0.96 to 1.02
of the time. #63 writes `exponents` more slowly in every layout with padding in front of the library, 11.0 to 11.2 ms against 11.5 to
11.7 ms. But with padding in front of `Doc`, `Fields` and `FromJson` the build before #63 takes 10.7 to 11.6 ms. More layouts make
the rule stricter, so a small real cost can hide in them: compare also layout by layout (the same padding in both builds). #63
writes `exponents` 1.02 to 1.05 times as slowly in six of the seven layouts and 0.97 in the last; such a case is reported as a
possible loss, not as placement alone. Aligning every function
to 64 bytes does not remove the effect, it only fixes another layout; see E3 in [`docs/proposals/performance.md`](../docs/proposals/performance.md).

## Limits

* The same source code can differ in speed between two programs or processes, by where it and its data lie in memory. `rapidjson` and `rapidjson-length` write `size_1KB` by the same
  code, at 679 and 549 MB/s in this run. serde_json writes `twitter` at 2181 MB/s in the reference run and at 2836 in the run with several cores, and our document reads `canada` at 806 and 716: between them only
  other parts of the drivers changed. So a difference of 10 %, sometimes more, between two builds says nothing yet about a change in a library.
* The C library keeps freed memory here, see [Method](#method). By default it does not, which costs a factor of up to 2.4 on texts of about 0.5 MB and more. Python still gives memory back:
  44 of its results are marked `p`.
* The count of new pages does not tell pages of 2 MB, which Linux uses for large blocks, from those of 4 KB, so for them the cost is estimated too low.
* `size_1KB` and other small inputs are read again and again, so the branch predictor learns them by heart. A program that reads
  many different small documents is slower; `documents_100k` shows that.
* One machine, one compiler for each language, one allocator (that of each language).
* Rough runs are made while other programs are running. Differences below 10 % mean nothing in them.
* The last-level cache, the memory and the power limit are shared with all other programs, whatever the core.
* A driver is written as the documentation of its library suggests, not by its authors.
* Python's times include its interpreter, for the typed tasks especially.
* The memory of `read` is the growth of the resident memory during the first call. It is coarse for small inputs.
* The counters of cycles and instructions were not yet tried: until now nobody has run the script as root.
