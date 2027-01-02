# The routines in C: what each assumes, and how it is checked

The fast mode of `JsonLib` (`lake -R -K cRoutines=true build`) puts thirteen routines in C, `json_lib/c/routines.c`, in place of
definitions in Lean. No theorem is about the C. Each routine is `@[extern]` on a definition in Lean, and a `@[csimp]` lemma puts
it in place of the function of the library; the theorems are about the definitions. So what is trusted is that each routine gives
what its definition gives, for every input. [What has to be trusted](../../json_lib/README.md#what-has-to-be-trusted) says where
this sits among the other things that are trusted. This file lists, for each routine, what it replaces, what is proved about
that, what the C assumes of its inputs and of Lean's runtime, and how it is checked.

## How they are checked

* **Comparisons** (`json_lib/Routines.lean`, run first by `lake test` in both modes). Each routine is called on chosen and random
  inputs, and its result compared with a second definition written in Lean, or with the definition compiled from Lean, as named in
  the table. Strings are compared with their length and size in the object, which the C sets itself. `string_end`, `index_text`
  and `ofBytes` are compared at every level of vector instructions that the processor has (plain C, SSE2, AVX2), through test
  entry points that take the level as an argument. `slice` and `extract` have none: they share their check of UTF-8 and their
  count of characters with `ofBytes`, which is compared at every level, and are themselves compared at the level of the
  processor. `lake exe growth routines` runs these alone and prints the count of each check.
* **Direct tests at the bounds** (`runBounds` in `Routines.lean`): positions near the largest `USize`, `Nat`s that are not scalars
  (which the C takes as beyond every array), empty and reversed ranges, texts of every length up to 80 that no one else holds, so
  that the end of their room falls at every place of what is written, an escape that makes the room grow in the middle of a string,
  an object with fewer names than values, and arrays long enough for the loops of 32 bytes.
* **Coverage** (`json_lib/scripts/routines_coverage.sh`, CI job `coverage`): the lines and branches of `routines.c` that the
  comparisons run, by the instrumentation of clang (`-fprofile-instr-generate -fcoverage-mapping`, `llvm-cov`).
* **Sanitizers** (`json_lib/scripts/routines_sanitize.sh`, CI job `sanitize`): the comparisons, then the fuzzer, with the
  routines compiled with AddressSanitizer and UndefinedBehaviorSanitizer (`-fno-sanitize-recover=all`) and without `-DNDEBUG`, so
  that the assertions of `lean.h` hold (the kind of each object, the index of each field of a constructor). Lean allocates its
  objects with mimalloc, which AddressSanitizer does not see; so each routine that borrows an array or a string is called on a
  copy of it in memory from `malloc`, of exactly its size (`json_lib/c/guard.c`), and must leave the copy with the one reference
  it had. Any report stops the program and fails the job.
* **A random differential fuzzer** (`lake exe growth fuzz SECONDS SEED`, run by the same script, two minutes in CI): random bytes,
  numbers, strings, texts of JSON with bytes changed, runs of values and positions near and far, for every routine in turn, each
  compared as above: the checks `fuzz slice`, `fuzz extractString`, `fuzz equalFrom`, `fuzz stringEnd`, `fuzz stringEnd at a
  level`, `fuzz pushRun`, `fuzz pushRun owned` and `fuzz scalarEnd`, and for `floatAt`, `floatOf`, `ofBytes`, `pushInteger`,
  `pushPoint`, `pushString` and `indexText` the checks of the comparisons themselves (their names without `fuzz`). It is
  deterministic for a seed. It is not guided by coverage (libFuzzer would need its own `main` and a runtime that the Lean
  toolchain does not have); the coverage above says what the comparisons already reach. The job `base` runs it all in Lean for
  30 seconds too, with positions anywhere below 2^64.
* **Parity of the two builds** (`json_lib/Parity.lean`, run after the comparisons in both modes): vectors whose expected values
  were found outside the library, with Python 3 (`float()`, `float.hex`, `repr`, `decimal`, `json.dumps`) or by exact arithmetic
  on integers: floats read from texts (zeros, underflow to ±0, the subnormals at both ends and the halves around the smallest,
  the boundary of overflow, ties to even at 2^53 and after 54 digits, more than 19 digits), floats and numbers written (the
  thresholds of 20 zeros, the most written in place, of 5000 zeros, the default of `WriteOptions.maxZeros`, and of 10^-6, coefficients at 2^63, exponents at the bounds of a scalar `Int`, the longest number written in
  place), layouts (indents 0, 2 and 4, `asciiOnly`, every escape), errors with their place (where the index hands its stack to
  Lean), and trees read through the index. At the edges: numbers with the value 0 and an exponent (`0e30`), written `0`, and
  1.2e21 written with its 20 zeros; the numbers of ECMAScript, which `writeCanonical` writes in Lean in both builds (no routine
  in C writes them), against the table of RFC 8785, Appendix B, and on either side of the change to an exponent at 21 digits;
  reading floats at 19 and 20 digits, 26 and 27 bytes, exponents of six and seven digits, the ends of the table of powers and
  exponents at ±2^31; errors inside strings (control bytes, escapes, UTF-8 by RFC 3629), numbers and literals, and lone
  surrogates under each `loneSurrogates`. The conventions these rely on are documented (`Position.column`,
  `ParseError.Kind.loneSurrogate`, and how `write` puts numbers, in `json_lib/README.md`). Both builds must give the same
  values, so a change in the C or in the Lean of either cannot hide behind an unchanged theorem. The reference of `pushRun`
  (`runRef`) is written from `toString` and `stringOf`, with no routine in C in it.

The counts below are those of one run of `lake exe growth routines` on arm64 (macOS), where only level 0 exists; on x86-64 with
AVX2 the checks "at a level" run three times as often. In all, 37.5 million comparisons.

## The routines

| routine | replaces (definition in Lean) | proved about the definition | the C assumes | checks (`Routines.lean`, count) |
|---|---|---|---|---|
| `json_lib_slice` | `slice a i j` = `ofBytes (a.extract i j)`, `JsonLib/Internal/Text.lean` | `slice_eq` (`JsonLibVerif/Text.lean`): the bytes of a string of the text give its characters | `a` a byte array, borrowed; `i`, `j` any `USize` (taken up to the size); the bytes any, checked for UTF-8; no alignment (words are read with `memcpy`); allocates the result with `lean_alloc_string` | `slice` 4,965,406 (every range of arrays up to 70 bytes and 2 beyond, invalid UTF-8 at every place), `slice far` 2,783, `slice long` 10 |
| `json_lib_extract` | `extractString a i j h` = `String.fromUTF8 (a.extract i j) h`, same file | the same as `slice` (it is used where the scanner has checked the bytes) | as `slice`, and the bytes are UTF-8 (`h`, which is erased): only the characters are counted, not checked; `i`, `j` are `Nat`, one that is not a scalar is beyond the array | `extractString` 4,462,208, `extractString far` 320 |
| `json_lib_of_bytes` | `ofBytes b`, same file | `ofBytes_eq` (`JsonLibVerif/Text.lean`) | as `slice` for the whole array | `ofBytes` 5,020,676; `ofBytes at a level` 55,270 (an invalid sequence or a character at every place of 32-byte blocks) |
| `json_lib_equal_from` | `equalFrom a i s j`, same file | `equalFrom_iff` (`JsonLibVerif/Text.lean`) | `a` and `s` borrowed; a byte beyond `a` is 0 and positions wrap around as `USize` does; `j` any `Nat` (not a scalar: nothing to compare); the bytes of `s` read only up to its size | `equalFrom` 1,337,311 (names up to 40 bytes at every place, one byte changed, cut by the end, positions that wrap around) |
| `json_lib_push_digits` | `pushInteger out u`, `JsonLib/Internal/Write.lean` | `pushInteger_toList`: the digits of `u` (`Nat.toDigits`) | `out` owned: written in place only if it is not shared and has room, otherwise `lean_string_append` | `pushInteger…` 365,750 each, shared and not; `pushIntegerC owned` 486 |
| `json_lib_push_point` | `pushPoint out u f`, same file | `pushPoint_toList` | as `push_digits`; `f` a small `Nat` (the library gives at most about 25; for a `Nat` that is not a scalar the definition would write at least 2^63 zeros, and the routine, which takes it as `SIZE_MAX - 20`, about 2^64) | `pushPoint…` 365,750 each; `pushPointC owned` 2,916 |
| `json_lib_push_string` | `pushString ascii out s`, same file | `pushString_toList` (`JsonLibVerif/WriteText.lean`) | `out` owned, grown as the runtime grows a string (the old capacity plus the size wanted), and to 640 KiB at once when that is between 64 KiB and 640 KiB (`with_room`, for the allocator of Lean); `s` borrowed and UTF-8, as every `String` is (the characters from U+0080 are decoded without a check) | `pushString…` 292,656 each, shared and not; `pushStringC owned` 972; `pushString growing` |
| `json_lib_scalar_end` | `scalarEnd values n i`, `JsonLib/Internal/Runs.lean` | `scalarEnd_spec` | **the layout of `Json`**: each element is `lean_box(0)` (`null`) or an object whose tag is its constructor, 4 and 5 for `arr` and `obj`; `n`, `i` any `Nat` | `scalarEnd` 12 (the routine itself and `scalarEnd` of the library), `scalarEnd far` 70, `scalarEnd layout` 108 (each constructor by itself), all against `scalarEndRef`, a second definition that the routine does not replace; the layout also through `pushRun` |
| `json_lib_push_run` | `pushRun ascii isObject names values i j out`, same file: numbers in the usual form only (the form of ECMAScript, for `writeCanonical`, is in Lean) | `writePlain_eq` (`JsonLib/Internal/Runs.lean`): the writer with runs writes what `writeNear` writes | **the layout of `Json`**: the tags, `bool` a byte at offset 0 of the scalars, `number` the fields `coeff` and `exp` then `neg` as a byte at `2 * sizeof(void*)`, `str` its string as field 0; a coefficient below 2^63 and an exponent that are scalars (otherwise `pushParts` in Lean); `out` owned, grown as for `push_string`, also to 640 KiB at once beyond 64 KiB (`with_room`); `pushParts` and `allCopied` in Lean take their arguments owned (the routine adds a reference first); `i` and `j` both from 2^63 on (not scalars): the routine returns `out` at once, where the definition would take `j - i` steps; the library never gives such positions | `layout: …` 36 for each constructor, `pushRun` 24, `pushRun shared`/`unshared` 200 each, `pushRun owned` 162, `pushRun bounds`, `far`, `without names`, `pushRun long`; `write, runs` 61,102 and `appendTo, runs` 30,551 random trees against `writeValue` |
| `json_lib_float_at` | `floatAt a i e` = `(number a i e).toFloat`, `JsonLib/Internal/Digits.lean` | `floatOf_eq` (`JsonLibVerif/OfFloat.lean`): `floatOf neg c x` is `(JsonNumber.make neg c x).toFloat`; `toFloat_rounds` (`JsonLibVerif/Float.lean`): that is the nearest float | `a` borrowed; `i`, `e` any `USize` (outside the array, or more than 26 bytes, it calls `floatAt` compiled from Lean, `floatAtLean`, with `a` owned); `high` and `low` are `powersOfTenHigh` and `powersOfTenLow` (Lean passes them), arrays of boxed `UInt64`; `unsigned __int128`; floats as IEEE 754 doubles | `floatAt` 4,015,556 (a million random numbers, every power of ten from 10^-350 to 10^350, half-way cases, edge cases, after a prefix and before a suffix) |
| `json_lib_float_of` | `floatOf neg c x`, `JsonLib/OfFloat.lean` (and so `JsonNumber.toFloat`) | `floatOf_eq` and `toFloat_rounds`, as for `float_at` | `c`, `x` taken as words only if they are scalars, `c` not 0; otherwise `floatOf` compiled from Lean, `floatOfLean`, with `c` and `x` owned | `floatOf` 2,364,292, `toFloat` 2,122,606 |
| `json_lib_string_end` | `stringEnd a i esc`, `JsonLib/Internal/Index.lean` | `stringEnd_eq` (`JsonLibVerif/Source.lean`) | `a` borrowed; `i` any `USize`; the bytes any; the level of vector instructions from CPUID, kept in a variable that several threads may set to the same value | `stringEnd` 781,598 and `stringEnd at a level` 781,598 (from every position, against a copy of the definition that the routine does not replace), `stringEnd far` 50 and 50 |
| `json_lib_index_text` | `indexText a`, same file | `indexText_agrees` (`JsonLibVerif/Index.lean`): the index agrees with the machine | `a` borrowed; texts below 2^38 bytes (otherwise `indexText` in Lean); `malloc`, `realloc` and `free` for its buffers; **the layout of `Stack` and `Indexed`**, which it builds where Lean's `go` takes over (`Stack.array` tag 1 and `Stack.object` tag 2 with the entry as a boxed `Nat` and the rest, `Indexed.complete` tag 0 with one field), and `Mode` passed as a byte in the order `value`, `after`, `name`; the entries below 2^63, so boxed | `indexText` 1,010,989 and `indexText at a level` 1,010,989 (against a copy of `go` with no C in it; the stack of each text that is not JSON is compared) |

All in Lean, `extractString` runs out of memory for every `i` from 2^64 on, and for some `j` from 2^64 on (in the tests: 2^70 for
every array, and 2^64 too for the empty one), in `ByteArray.extract` of Lean core. `slice` does not: its positions are `USize`,
below 2^64. The routines give the empty string, or the bytes to the end. The library never gives such positions; the tests try
those of `extractString` with the routine only, and all others, 2^63, 2^64 - 2 and 2^64 - 1 among them, in both modes.

Besides these, `json_lib_vector_level` and the three test entry points (`json_lib_index_text_at`, `json_lib_string_end_at`,
`json_lib_of_bytes_at`) are called only by `Routines.lean`.

## Coverage

All lines of `routines.c` that can run in a test do, and all branches but those listed here. These figures are for the code
compiled on each machine; on arm64 the code for x86-64 (SSE2 and AVX2) is not compiled.

| machine | lines | branches | functions |
|---|---|---|---|
| arm64 (macOS), level 0 | 843 of 849 (99.3 %) | 728 of 743 (98.0 %) | 63 of 65 |
| x86-64 (CI, `coverage`, clang 21), levels 0 to 2 | 1,049 of 1,053 (99.6 %) | 827 of 845 (97.9 %) | 82 of 82 |

The lines and branches that no test runs:

* where an allocation fails: `grow` and `PUSH_OR` without memory (`open_failed`), and `index_text` when the
  first buffer cannot be had; a test cannot make `malloc` fail. And `grow` with a capacity whose double would not fit in a
  `size_t`: the stack is at most one entry for each byte of a text below 2^38 bytes.
* texts of 2^38 bytes and more, which `index_text` leaves to Lean (`n >= POSITIONS`).
* `with_room` when the capacity plus the size wanted overflows a `size_t` (saturated): sizes are below 2^63.
* in `float_of_word`, `be <= 0`: a power in the tables (`q ≥ -292`) times a word from 1 on is above the smallest normal float, so
  it cannot be reached; and the size of `low` tested apart from that of `high`, which are always equal.
* on arm64, level 1 (`string_end_level1`, `entries_level1`) and `at_most` with a level below the one found: only level 0 exists
  there. On x86-64 they run.
* on x86-64, the ways of `detect_level` that the processor of the machine does not take (no CPUID leaf 7, no AVX, no OSXSAVE, no
  AVX2, no POPCNT, registers not saved by the system): a machine has one set of features.
* closing braces after a `break` or a `return`, which llvm-cov counts as lines (two).

## Sizes and offsets

Each computation in `routines.c` of a size, a capacity or an offset, with the bound that keeps it from wrapping around; the same
bound is a comment beside the code. The routines are for 64-bit targets only (`_Static_assert`), as all of Lean's releases are:
a scalar `Nat` then holds up to 2^63 - 1, and `size_t` has 64 bits. Where a bound is an invariant, an `assert` of `lean.h` checks
it in the build with the sanitizers (`-K sanitize=true`, CI job `sanitize`); the usual builds compile it away.

| where | computation | bound | guard | test |
|---|---|---|---|---|
| `position` | a `Nat` as `size_t` | a scalar is below 2^63; a `Nat` that is not one becomes `SIZE_MAX`, beyond every array | the test `lean_is_scalar` | `slice far`, `extractString far`, `scalarEnd far`, `pushRun far` |
| `json_lib_slice`, `json_lib_extract` | `j - i`, `d + n` | `j` is cut to the size first, and `n > 0` only if `i < j <= size` | the comparisons before the subtraction | `slice`, `slice far`, `extractString far` |
| `make_string` | `n + 1` bytes | `n` is the size of a byte array that exists, below 2^63 | `lean_alloc_string` adds its header with `lean_usize_add_checked` | every check of `slice`, `extractString`, `ofBytes` |
| `json_lib_equal_from` | `n - j`, `size - i`, `i + k` | `j < n` before `n - j`; `size - i` only for `i <= size`; `i + k` wraps at 2^64 on purpose, as `USize` does in the definition | the comparisons | `equalFrom` (positions just below 2^64 that wrap into the array) |
| `push_ascii` | `size + n <= m_capacity` | `n <= 44` (the callers' buffers), `size <= m_capacity` < 2^63 | none needed | `pushInteger…`, `pushPoint…`, `pushIntegerC owned`, `pushPointC owned` |
| `json_lib_push_digits`, `json_lib_push_point` | digits into `buffer[20]`, `buffer[44]` | a `uint64_t` has at most 20 digits; with a point and up to 20 places, at most 22 (`f = 20`: the point, 20 places and `0`) | none needed | every number up to 2^64 - 1 with up to 25 places |
| `with_room` | `extra <= m_capacity - size`, `size + extra`, `m_capacity + want`, the jump from 64 KiB to 640 KiB | `size <= m_capacity` for every string, so the test does not add and a large `extra` cannot pass it; `size + extra` is checked (`lean_usize_add_checked`, which stops the program as Lean does where an addition of sizes overflows); `m_capacity + want` saturates to `want`; the jump only raises a capacity between the two bounds | the form of the test (new), the checked addition (new), the saturation | `pushString growing`, the long strings past 64 KiB and 640 KiB, `pushRun long` |
| `push_string_core` (`ROOM`) | `limit - p` as `size_t`, `p - m_data` | `p <= limit` always: room for `n + 2` bytes is made first, and `ROOM(k)` before each `k` bytes (a run plus 1, or 13 for an escape) | `assert` (new) | `pushString…`, `pushStringC owned` (the end of the room at every place), `pushString growing` |
| `put_number` | at most 40 bytes | a coefficient below 2^63 (19 digits) and an exponent of a scalar `Int`, -2^31 to 20; a larger exponent goes to `pushParts` in Lean | the caller makes 70 bytes of room; `assert` after each value (new) | `parity: number written`: 2^63 - 1 with the exponents 2^31 - 1 and -2^31 and beyond, `-` with 19 digits and 20 zeros |
| `json_lib_push_run` (`LOAD`, `SYNC`, the room of 70) | `limit - p`, `p - (m_data + m_size - 1)` | as in `push_string_core`; at least 70 bytes before a number or a literal | `assert` (new) | `layout: …`, `pushRun…`, `write, runs` |
| `float_of_word` | `324 - q`, `q * 1741647` | `q` from a scalar `Int` (\|q\| <= 2^31) or from 26 bytes with an exponent of six digits (\|q\| < 10^6 + 26); past the test against the size of the tables, `q` is from -292 to 324 | the test `q > 324 \|\| 324 - q >= size` | `floatAt`, `floatOf`, `parity: float …` |
| `string_end` | `2 * (j + 1) + esc` | `j < n` < 2^63, so below 2^64; `lean_usize_to_nat` makes a large `Nat` if it is 2^63 or more | none needed | `stringEnd`, `stringEnd far` |
| `grow` | `2 * cap * 8` bytes | `cap` starts at the larger of 256 and `n / 8 + 64` (entries) or at 64 (open arrays and objects) and doubles when full, so it is at most twice the larger of that start and the entries, each at least one byte of a text below 2^38 bytes: below 2^40 | `cap > SIZE_MAX / 16` gives no memory, and Lean decides (new) | the buffers grow in every long text (`indexText` on texts of 2 MB and more); the guard cannot be reached |
| `index_text` | `n / 8 + 64` words, `n - rs.k`, the capacity of the array | `n < 2^38` (`POSITIONS`, tested first); `rs.k <= n`, as every `k` is a position or the end; the capacity is below 2^39 entries, multiplied by 8 in `lean_alloc_array` with `lean_usize_mul_checked` | `n >= POSITIONS` goes to Lean; `assert(rs.k <= n)` (new) | `indexText` (texts cut at every place, 2^21 and 2^22 bytes) |
| `entries` | the packed entry `8 * j + kind + (length << 41)` | `j < 2^38` and a length below 2^22 (`STRINGS`, `SCALARS`, tested before each push), so below 2^63, a scalar `Nat` | the tests of `STRINGS` and `SCALARS`; `assert` before `lean_box` (new) | `indexText` at the bounds 2^21 and 2^22 |
| `entries` (the stack) | `lean_alloc_ctor(1 + (unsigned)(sp[i] & 1), 2, 0)`, `sp[i] / 2` | the tag is 1 or 2; `sp[i] / 2` is an entry number below 2^38 | none needed | `indexText` on texts that are not JSON (the stack compared), `parity: error` |

The push of the digits after the point for a `Nat` that is not a scalar (`json_lib_push_point` with `f = SIZE_MAX`) would write
about 2^64 zeros, as the definition would write at least 2^63; the library never gives such an `f`.

The memory of `index_text`, in entries `e` and open arrays and objects `d` of a text of `n` bytes: the index of the definition has
`e <= n` and `d <= e` for the index returned, and since entries are only appended, no index on the way is larger (`index_size`,
proved for `indexText`, which the routine computes). The entries are words in a
buffer that starts at the larger of 256 and `n / 8 + 64` words and doubles when full (with `realloc`, so the old and the new
buffer can be held at once: at most three times the words at the moment it grows), and are copied at the end into an array of
`e` words while the buffer is still held. The open arrays and objects are one word each in a second buffer that starts at 64 words
on the machine stack and doubles in the same way; it is freed before the copy. Where the routine stops (a text that is not JSON,
or an entry that does not fit in a word), each open array or object becomes a `Stack` cell of 24 bytes, and the array is made
with room for the entries `go` may still push (`reserved`). So the routine holds at most about 24 bytes for each entry and 24
for each open array or object, and never more than about 48 bytes for each byte of the text; this is read from the code, not
proved, and measured in `json_lib/README.md` ("Options and untrusted input").

## What the checks cannot see

* Lean allocates its objects with mimalloc, whose blocks AddressSanitizer does not see. Under the sanitizers the arrays and
  strings that a routine borrows are copies in memory that it sees, but not the text that a routine writes (`out`): a write past
  its capacity would not be reported. The copies are shallow: the objects inside a borrowed array stay where Lean put them (the
  names of `push_run` in `names`, the strings and numbers of its `values`, the string of each `str`, the boxed `UInt64` of `high`
  and `low` for `float_at`), so a read past the end of one of those would not be reported either. The routines write only after
  `with_room` or the test of `push_ascii` has made the room, and the comparisons check the size and the length of every result.
* The layouts above are not stated by any header: Lean generates none for `Json`, `Stack` or `Indexed`. A change of a declaration
  or of the compiler's rules makes the comparisons fail (each constructor of `Json` is checked by itself in `pushRun`, and the stacks
  of texts that are not JSON are compared), but at compile time only `JSON_OBJ <= LeanMaxCtorTag` and the size of a field are
  checked.
* Memory that runs out in C (`malloc` failing) is left to Lean: `index_text` then calls `indexText` in Lean. A string that cannot
  be allocated stops the program in `lean_alloc_string`, as in Lean.
