# JsonBench

Benchmarks of `JsonLib`'s parser (`Json.parse`) and printers (`Json.compress`, `Json.pretty`),
with core's `Lean.Json` (`Lean.Json.parse`, `Lean.Json.compress`, `Lean.Json.pretty`) on the same
inputs as the baseline. The benchmark is a compiled executable, so the times are those of native
code, not of the interpreter. It requires only `JsonLib` (by path).

The results of a run on the toolchain of this package are in
[`results/results.md`](results/results.md) (raw data in `results/results.csv`) and the nesting
limits in [`results/bisect.md`](results/bisect.md).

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
`missing` and everything else runs.

## Building and running

From this directory (Lake must pick up this package's `lean-toolchain`):

```sh
cd json_lib_bench
lake build --wfail
.lake/build/bin/json_bench --out results          # the full run, under an hour
.lake/build/bin/json_bench bisect --out results   # exact nesting limits, a few minutes
```

The report is printed as Markdown and, with `--out DIR`, written to `DIR/results.md` with the raw
measurements in `DIR/results.csv` (or to `DIR/bisect.md`). Progress goes to standard error.
Options (the usage is printed on an unknown argument):

| option | meaning |
|---|---|
| `--filter S` | only the cases whose name contains `S` or whose group is `S` (repeatable) |
| `--lib jsonlib`, `--lib core` | only one library (repeatable) |
| `--op parse`, `--op compress`, `--op pretty` | only one operation (repeatable) |
| `--runs N` | samples per measurement after the warm-up (default 7) |
| `--budget SEC` | stop a doubling series for a library and operation once a time exceeds `SEC` s (default 10) |
| `--mem-limit GB` | cap the address space of each child process (default 6; 0: no cap) |
| `--data DIR` | where the downloaded files are (default `data`) |

`json_bench list` lists the cases; `json_bench child CASE LIB OP RUNS` measures a single case and
prints one `RESULT` line, which is what the two commands above run for every measurement.

## How it measures

- **One process per measurement.** The driver runs `json_bench child …` once per case, library
  and operation. A crash (a stack overflow on deep nesting, running out of memory) therefore
  kills only that child, and is reported as `crash` with its cause. Each child's address space is
  capped with `prlimit` (util-linux) when available, so that a case whose output grows without
  bound fails in the child instead of exhausting the machine.
- **Time.** One warm-up call, then (by default) 7 samples; the reported time is the median per
  call. A sample is a batch of calls lasting at least about 10 ms, so that operations of a few
  microseconds are measured above the clock's resolution. An operation whose warm-up takes more
  than 2 s gets 3 samples, one taking more than 10 s none (the warm-up is reported, marked
  `1 run`). Each call's result is stored in a reference so that the compiler cannot drop or hoist
  it.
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
  series; `json_bench bisect` finds the exact depth by bisection between 1000 and 1 024 000 (each
  probe in its own process, warm-up only). Stack overflows depend on the stack limit
  (`ulimit -s`), which the report records.

## The cases

| group | cases | what they stress |
|---|---|---|
| files | `canada.json` (2.3 MB), `twitter.json` (0.6 MB), `citm_catalog.json` (1.7 MB) | numbers (floating point), strings with much non-ASCII text, many small objects |
| numbers | `int-N`, `frac-N` for N = 1000 · 2^k digits, k = 0 … 10 (up to 1 024 000) | arbitrary-precision integers and fractions: digit accumulation in the parser, digit counting and conversion in the printer |
| exponents | `1e4300` and `-1.5e+4300` (JsonLib's cap), `1e4301` (above it), `1e100000` and `1e100001` (core's cap), `1e-4300`, `1e-1000000`, `1e-10^18`, an exponent of 10 000 digits, arrays of 10 000 copies of `1e4300` and of `1e-1000000` | the cost of exact large exponents (the mantissa is multiplied out) and of huge negative ones |
| nesting | `deep-arr-D` (`[[[…]]]`), `deep-obj-D` (`{"a":{"a":…}}`) for D = 1000 · 2^k, k = 0 … 10 | recursion depth of the parsers and of `pretty`; size of `pretty`'s output |
| strings | `str-plain-N` (ASCII), `str-escaped-N` (mostly escapes, including `\u` escapes and surrogate pairs), `str-unicode-N` (raw 1- to 4-byte UTF-8) for N = 10^6 · 2^k characters, k = 0 … 4 | string scanning, unescaping and escaping |
| collections | `obj-members-N` (N distinct keys in scrambled order), `arr-numbers-N` (small integers and decimals) for N = 10^5 · 2^k, k = 0 … 4 | object insertion (a balanced tree), array growth, many small numbers |

## Main findings of the baseline run

On the files, JsonLib and core are within a few per cent of each other (the parser and printers
share their origin): parsing runs at 45 MB/s on `canada.json`, 186 MB/s on `twitter.json` and
296 MB/s on `citm_catalog.json`. The differences and the bottlenecks:

- **Long numbers are quadratic in both libraries**, when parsing (digits are accumulated one at
  a time into an arbitrary-precision number) and when printing (`Nat.repr`, and for fractions also
  the digit count, which divides by 10 once per digit). A 1 024 000-digit integer takes 39 s to
  parse; a 256 000-digit one 14 s to print.
- **Exponents at the cap are expensive to print**: `1e4300` parses in 4 µs but prints in 4.3 ms,
  so an array of 10 000 copies (70 kB) parses in 35 ms and prints in 43 s. Core accepts exponents
  up to 100 000; `1e100000` prints in 1.9 s.
- **Non-ASCII strings print 2.3–2.7 times slower with JsonLib than with core.** JsonLib's
  `escapeTable` marks every byte at or above 0x80 as needing an escape, so such strings take the
  character-by-character path although nothing is escaped; core's table marks them as clean.
- **Objects with many members parse 20–35 % faster with JsonLib**, since core also checks every
  key for duplicates; in both, the time per member grows slowly with the size (exponent about 1.25).
- **Nesting.** JsonLib's parser has no depth limit and overflows the stack only at 7 456 506
  nested arrays and 6 710 854 nested objects; core's rejects more than 10 000 levels. `compress`
  is iterative and survives 8 192 000 levels in both. `pretty` on nested objects produces output
  quadratic in the depth (128 MB at depth 16 000) and, under the 6 GB cap, runs out of memory
  from depth 41 175 in both libraries; nested arrays print on one line and stay linear.

## Caveats

- The times are of one machine, which may be running other work; compare JsonLib and core within
  one run rather than across machines. The ratio column `core ÷ JsonLib` is above 1 where JsonLib
  is faster.
- Core rejects objects with duplicate keys and JsonLib keeps the last one; the synthetic inputs
  have no duplicates, so both do the same work.
- Core's parser limits nesting to 10 000 levels and exponents to 100 000; JsonLib limits
  exponents to 4300 and nesting not at all.
