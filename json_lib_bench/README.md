# JsonBench

Benchmarks of `JsonLib`'s parser (`Json.parse`) and printers (`Json.compress`, `Json.pretty`),
with core's `Lean.Json` (`Lean.Json.parse`, `Lean.Json.compress`, `Lean.Json.pretty`) on the same
inputs as the baseline. The benchmark is a compiled executable, so the times are those of native
code, not of the interpreter. It requires only `JsonLib` (by path).

The results of a run on the toolchain of this package are in
[`results/results.md`](results/results.md) (raw data in `results/results.csv`) and the nesting
limits in [`results/bisect.md`](results/bisect.md). The groups `nesting` and `exponents` were
measured with the current driver; the other groups come from an earlier run with the same
settings (runtime default stack, 6 GB cap), before the batch size was recalibrated after the
warm-up, which matters only for operations well under a microsecond.

## Fetching the data

```sh
bash json_lib_bench/scripts/fetch_data.sh
```

downloads `canada.json`, `twitter.json` and `citm_catalog.json` from
[nativejson-benchmark](https://github.com/miloyip/nativejson-benchmark) (directory `data/`, at a
pinned commit, checked against SHA-256 checksums) into `json_lib_bench/data/`. That directory is
ignored by git: the repository's code is under the MIT licence, but the data files come from
third parties (Twitter search results, a ticketing catalogue, geographic data) and carry no licence
of their own, so they are not committed. Without them the three file cases are reported as
`missing` and everything else runs; the build does not need them.

## Building and running

Run Lake inside `json_lib_bench/`, so that it uses this package's `lean-toolchain`:

```sh
cd json_lib_bench
lake build --wfail
.lake/build/bin/json_bench --out results                      # the full run, about 40 minutes
.lake/build/bin/json_bench bisect --hi 8192000 --out results  # nesting limits, about 15 minutes
```

The report is printed as Markdown and, with `--out DIR`, written to `DIR/results.md` with the raw
measurements in `DIR/results.csv` (or to `DIR/bisect.md`). Progress goes to standard error.
The committed `results/bisect.md` combines two bisections, each of which overwrites
`DIR/bisect.md`: the one above, with the runtime's default stack, and
`json_bench bisect --stack-kb 8192 --out DIR` with an 8 MiB stack; their tables are placed one
after the other under a short introduction.
`json_bench report A.csv B.csv --out DIR` rebuilds the report from CSV files, a row of a later
file replacing the same measurement in an earlier one, so that a group can be re-measured alone.
`json_bench list` lists the cases; `json_bench child CASE LIB OP RUNS` measures one case and
prints one `RESULT` line, which is what the other commands run for every measurement.

Options (the usage is printed on a wrong argument):

- `--filter S`: only the cases whose name contains `S` or whose group is `S` (repeatable).
- `--lib jsonlib`, `--lib core`: only these libraries (repeatable).
- `--op parse`, `--op compress`, `--op pretty`: only these operations (repeatable).
- `--runs N`: samples per measurement after the warm-up (default 7).
- `--budget SEC`: stop a doubling series for a library and operation once a time exceeds `SEC`
  seconds (default 10).
- `--mem-limit GB`: cap the address space of each child process (default 6; 0: no cap).
- `--stack-kb KB`: the stack of each child's main thread, passed as `LEAN_STACK_SIZE_KB`
  (default 0: the Lean runtime's default, 1 GiB on 64-bit platforms).
- `--data DIR`: where the downloaded files are (default: `data/` of the package, found from the
  executable's path; the directory used is printed).
- `--lo N`, `--hi N`: for `bisect`, the range of depths (default 1000 and 1 024 000).

## How it measures

- **One process per measurement.** The driver runs `json_bench child …` once per case, library
  and operation. A crash (a stack overflow on deep nesting, running out of memory) therefore
  kills only that child, and is reported as `crash` with its cause; it also ends the doubling
  series for that library and operation. Before measuring, the driver runs one trivial child and
  stops with an explanation if it fails.
- **Memory cap.** Each child's address space is capped, with `prlimit --as` (util-linux) or,
  failing that, `ulimit -v` in `sh`, so that a case whose output grows without bound fails in the
  child instead of exhausting the machine. The report states which cap was applied; if none can
  be, the driver refuses to run unless `--mem-limit 0` is given. The cap counts address space,
  not memory in use: the runtime reserves its 1 GiB thread stacks in it (about 3 GB in all), so
  with the default 6 GB cap a child has about 3 GB for its heap. A cap below about 4 GB makes
  every child fail at start unless `--stack-kb` is lowered.
- **Stack.** The Lean runtime runs `main` on a thread whose stack is `LEAN_STACK_SIZE_KB` KiB, or
  1 GiB on 64-bit platforms when the variable is unset (`LEAN_DEFAULT_THREAD_STACK_SIZE` in
  `src/runtime/thread.cpp` of Lean 4, used by `lean_run_main`); `ulimit -s` plays no part. The
  nesting at which a recursive parser or printer overflows depends on this setting, which the
  report records. The default leaves it unset, as for a user's program.
- **Time.** One warm-up call, then (by default) 7 samples; the reported time is the median per
  call. A sample is a batch of calls lasting at least about 10 ms; the batch size is recalibrated
  on untimed batches, so that operations of a fraction of a microsecond are measured above the
  clock's resolution. An operation whose first call takes more than 2 s gets 3 samples, one
  taking more than 10 s none (the first call is reported, marked `1 run`). Each call's result is
  stored in a reference, so that it cannot be dropped, and the operation is called through a
  closure inside a function marked `@[noinline, nospecialize]`, so that the compiler cannot
  hoist or merge the calls.
- **Parse times** include freeing the parsed value, which is discarded after each call, for both
  libraries.
- **Throughput.** MB/s (10^6 bytes per second) of the input for `parse` and of the output for the
  printers.
- **Memory.** The peak resident set size of the child (`VmHWM` in `/proc/self/status`), which
  includes the runtime (about 70 MB), the input text and, for the printers, the value; `(+op)` is
  its growth during the timed calls. Linux only; elsewhere the column is empty.
- **Printers.** The value to print is the library's own parse of the text, except for the deep
  cases, whose values are built directly, so that the printers are measured at depths the parsers
  reject or cannot reach.
- **Growth.** For each doubling series the report gives the slope of log(time) against log(size)
  over the points that succeeded and took at least 1 ms: about 1 for linear time, 2 for quadratic.
- **Nesting limits.** The report gives the deepest success and first failure in the doubling
  series; `json_bench bisect` finds the exact depth by bisection (each probe in its own process,
  one call).

## The cases

- **files**: `canada.json` (2.3 MB, numbers in floating point), `twitter.json` (0.6 MB, strings
  with much non-ASCII text), `citm_catalog.json` (1.7 MB, many small objects).
- **numbers**: `int-N` and `frac-N` for N = 1000 · 2^k digits, k = 0 … 10 (up to 1 024 000):
  arbitrary-precision integers and fractions, that is digit accumulation in the parser and digit
  counting and conversion in the printer.
- **exponents**: `1e4300` and `-1.5e+4300` (JsonLib's cap), `1e4301` (above it), `1e100000` and
  `1e100001` (core's cap), `1e-4300`, `1e-1000000`, `1e-10^18`, an exponent of 10 000 digits, and
  arrays of 10 000 copies of `1e4300` and of `1e-1000000`: the cost of exact large exponents (the
  mantissa is multiplied out) and of huge negative ones.
- **nesting**: `deep-arr-D` (`[[[…]]]`) and `deep-obj-D` (`{"a":{"a":…}}`) for D = 1000 · 2^k,
  k = 0 … 10: the recursion depth of the parsers and of `pretty`, and the size of `pretty`'s
  output.
- **strings**: `str-plain-N` (ASCII), `str-escaped-N` (mostly escapes, including `\u` escapes and
  surrogate pairs) and `str-unicode-N` (raw 1- to 4-byte UTF-8) for N = 10^6 · 2^k characters,
  k = 0 … 4: string scanning, unescaping and escaping.
- **collections**: `obj-members-N` (N distinct keys in scrambled order) and `arr-numbers-N`
  (small integers and decimals) for N = 10^5 · 2^k, k = 0 … 4: insertion into the object's
  balanced tree, array growth, many small numbers.

## Main findings of the baseline run

On the files, JsonLib and core are within about 10 % of each other, with run-to-run noise of a
similar size (the parser and printers share their origin): parsing runs at 45 MB/s on
`canada.json`, 186 MB/s on `twitter.json` and about 300 MB/s on `citm_catalog.json`. The
differences and the bottlenecks:

- **Long numbers are quadratic in both libraries**, when parsing (digits are accumulated one at
  a time into an arbitrary-precision number) and when printing (`Nat.repr`, and for fractions also
  the digit count, which divides by 10 once per digit). A 1 024 000-digit integer takes 39 s to
  parse; a 256 000-digit one 14 s to print.
- **Exponents at the cap are expensive to print**: `1e4300` parses in 3 µs but prints in 4.2 ms,
  so an array of 10 000 copies (70 kB) parses in 33 ms and prints in 42 s. Core accepts exponents
  up to 100 000; `1e100000` prints in 1.8 s.
- **Non-ASCII strings print more slowly with JsonLib than with core**: 2.3–2.7 times for
  `compress` and 1.5–1.8 times for `pretty`. JsonLib's `escapeTable` marks every byte at or
  above 0x80 as needing an escape, so such strings take the character-by-character path although
  nothing is escaped; core's table marks them as clean.
- **On objects with many members JsonLib's parser takes 17–26 % less time than core's**, which
  also checks every key for duplicates; in both, the time per member grows slowly with the size
  (exponent about 1.25).
- **Nesting** (`results/bisect.md`). With the runtime's default 1 GiB stack, JsonLib's parser,
  which has no depth limit, overflows the stack at 7 456 506 nested arrays and 6 710 854 nested
  objects; with `LEAN_STACK_SIZE_KB=8192` (8 MiB) already at 59 130 and 53 216. Core's parser
  rejects more than 10 000 levels. `compress` is iterative and never failed (up to 8 192 000
  levels). `pretty` is recursive: on nested arrays it overflows an 8 MiB stack at 88 690 levels
  but survives 8 192 000 with the default stack; on nested objects its output is quadratic in the
  depth (128 MB at depth 16 000), and it runs out of memory from depth 41 175 under the 6 GB cap
  (about 3 GB of heap beside the reserved stacks), or 58 233 with 8 MiB stacks, in both
  libraries.

## Caveats

- The times are of one machine, which may be running other work; compare JsonLib and core within
  one run rather than across machines, and treat differences of up to about 10 % as noise. The
  ratio column `core ÷ JsonLib` is above 1 where JsonLib is faster.
- Core rejects objects with duplicate keys and JsonLib keeps the last one; the synthetic inputs
  have no duplicates, so both do the same work.
- Core's parser limits nesting to 10 000 levels and exponents to 100 000; JsonLib limits
  exponents to 4300 and nesting not at all.
