# What makes yyjson fast, and what of it fits this library

Status: exploration, 2026-12-22, on master 8d7613c. Trials without proofs, on the branch `trial-yyjson-set` of a scratch clone.
A2, B3 and D were then adopted as routines in C (`json_lib/c/routines.c`; see "The routines in C" in `json_lib/README.md`).
yyjson 0.13 (MIT licence, by Y. Yao) was read in `bench/cache/sources/yyjson`; no code was copied. Vector instructions (SIMD, single
instruction on multiple data) are left to another exploration; this one is about what yyjson does without them.

## 1. The techniques of yyjson

**Values in one pool of 16-byte slots.** A value is a 64-bit tag (type, subtype and, in the upper 56 bits, the length of a string
or the number of elements of a container) and a 64-bit payload (number, pointer to string, or offset). All values of a document
are in one array, in the order of the text, allocated once before reading with `length / 6` slots (`/ 16` if the text is
indented) and grown by half when full. So reading allocates nothing per value: a value is a bump of a pointer and two stores. A
container's elements follow it; while the container is open its payload holds the offset back to its parent, so no stack is
needed, and when it closes the payload becomes the offset to the next sibling, so a reader can skip a container in one step.
Freeing a document is one `free`.

**Strings in place.** The text is copied once into a buffer with 4 zero bytes of padding (or read in place on request), and a
string value points into it. A string without escapes is not copied at all: its end is found and a NUL written over the closing
quote. With escapes, the decoded string is written over the text itself, from the first backslash on, since decoding never makes a
string longer. A string without escapes is marked (`NOESC`), and the writer copies such strings with `memcpy` without looking at
their bytes.

**Character tables and unrolled loops.** Every byte is classified by one lookup in a 256-byte table of flags (ASCII that needs no
care in a string, whitespace, start of a number, …). The string scan is a loop unrolled 16 times by hand with `goto`, so that each
byte costs a load, a lookup and a predictable branch. Runs of 2-, 3- and 4-byte UTF-8 (Unicode Transformation Format, 8 bits)
sequences are checked in loops of their own, by masks on 4 bytes loaded at once, as text that is not ASCII tends to stay in one
script. The padding lets every loop read a few bytes past the end without a bound check.

**Numbers.** Up to 19 digits go into one 64-bit word in a loop unrolled 19 times (`num = c - '0'; if (num <= 9) sig = sig*10 +
num`). An integer is done there. A float whose digits fit in 53 bits and whose power of ten is at most 10^22 is one multiplication
or division of the processor, which rounds correctly (the fast path of Clinger). Otherwise the digits are multiplied by the first
128 bits of the power of ten from a table (as in the method of Eisel and Lemire), which decides the rounding except near half-way;
then a comparison with big integers.

**The writer: one buffer, room asked for once per value.** The output is one `malloc`ed buffer of `values · 18` bytes (from the
pool's size). Before each value the writer checks once that the buffer has room for the longest form of that value (a string of
`n` bytes: `6n + 16`), and then writes with raw stores, without further checks. After each value it writes `,` (or `:` after a
name) unconditionally and overwrites the last one at the end of the container. A stack of open containers lives at the end of the
same buffer.

**Strings written.** Bytes that need an escape are found with a 256-entry table; runs between them are copied 16 or 4 bytes at a
time; each escape comes from a table of two-byte escapes or `\u00XX`. Strings marked `NOESC` skip all this.

**Digits written.** Integers are written by pairs of digits from a 200-byte table, in blocks of 8 digits found by multiplication
instead of division, with the length found first so that digits are stored at their final place. Floats are written by the
Schubfach method (R. Giulietti, 2022), shortest digits, with 128-bit products.

**Names.** A member is found by comparing the length first (it is in the tag) and then the bytes with `memcmp`. An iterator that
starts after the member found last makes reading fields in the order of the text cost one comparison each.

## 2. Our library beside it

Times on one fast core, on master and with the yyjson driver of the suite, in the same conditions (see the table below, "same
conditions"). A profile by samples of the program counter (a signal every few milliseconds of processor time, as `perf` is not
available) gives where our time goes.

* **Trees (`read`).** For each value the tree needs Lean objects: 2 for a string (the constructor and the `String`), 1 for a number
  unless it is between 0 and 511, 3 for an array or object (constructor, array, and the frame of the open container), names shared.
  Counted on the files: 1.0 to 2.0 objects per value (records 1.58, twitter 1.11, citm_catalog 1.66, small_containers 1.43).
  Allocating and freeing them is about a third of the time (records: 34 % of the samples in the allocator and in freeing),
  about 7.5 ns per object. yyjson allocates nothing per value. This part is the price of `Json` as a Lean tree and cannot go;
  the rest can. The profile of the rest on records: the loop of `direct` 31 %, comparing names with the names expected 9 %
  (`equalFrom`, byte by byte), copying strings 7 %, finding the ends of strings 6.5 %.
* **Documents (`Doc.parse`).** The index is one `Array Nat` with an entry for each value; there are no Lean objects per value, as
  in yyjson's pool. Yet it is 2 to 4 times slower than yyjson's whole reading, which also converts numbers and copies strings.
  The profile: the indexer's loop 50 %, the ends of strings 22 %, `Array.push` 7 % and growing the array 10 %. Making the index like
  yyjson's pool (raw words, one bound check per value, offsets to the next sibling) would need a new design of the index and of
  everything built on it; not tried here.
* **Typed reading.** Records: name comparisons 11 %, copying strings 10 %, the ends of strings 9 %, floats 5 %, allocation the rest.
  `canada`: converting digits to floats 62 % (`floatAt` 48 %, `floatOf` 14 %).
* **Writing.** The output is a Lean `String` and every piece goes through `String.push` or `++`, each with its own checks. A
  string goes through `pushString`: a scan of the whole string, then a copy if no byte needs an escape; otherwise character by
  character. twitter: 65 % of the time in writing strings; texts_lines (strings with line breaks): 95 %. Integers: the digits
  of numbers below 10^6 one `push` at a time, and around them the cases of `pushParts` (sign, exponent, zeros), together 70 % of
  writing integers. (Since #191 an integer below 2^63 skips these cases: W6 in [performance.md](performance.md).)

## 3. The ideas mapped to our three forms

| Idea of yyjson | Trees | Documents and typed | Writer | Estimated gain | Cost |
|---|---|---|---|---|---|
| names: length, then compare words, not bytes | names in `direct` | field names, lookups | | 5 to 12 % where there are names | C routine of 30 lines, or 8-byte comparisons in Lean |
| strings written by a table, runs copied, room asked once | | | `pushString` | 2 to 4 times on escapes | C routine of 80 lines |
| digits into one word, exact fast path, 128-bit powers | (`toFloat`) | `floatAt` | | 1.3 to 2 times on floats | C routine of 90 lines and a table of 651 powers |
| integer written with sign and zeros in one call | | | `pushParts` | 10 % on integers | C routine of 15 lines; done in Lean by #191 (W6) |
| pool of values, containers sized at the end | arrays without the frame and with exact size | | | allocation of 1 object per container | rework of `direct` and `DirectProof` |
| index as raw words with sibling offsets | | `Doc.parse` | | up to 2 times on the index | a new index; all proofs about it |
| one buffer with room per value, `NOESC` flag | | | all of it | large | the output is a `String`, which every function returns; no flag in a `String` |

## 4. Trials

See the commits of `trial-yyjson-ideas` (all trials, also rejected ones) and `trial-yyjson-set` (the proposed set) in the scratch
clone. Measured against master with rough runs (one fast core, other builds running beside, median of 5 samples per process,
least of 3 to 5 processes); results below 5 % on single files mean little.

Times in µs on master and ratios (yyjson / master) in the same conditions, for the record of where we stand:
tree read 0.53 to 9.1 times as slow as yyjson, geometric means by group 2.1 (strings), 3.5 (structure), 2.9 (numbers), 4.6 (records),
3.1 (real files); writing a tree 1.7 to 3.8; `Doc.parse` 0.2 to 3.0 (faster than yyjson's whole reading on long strings and on
citm_catalog); typed reading of records as fast as yyjson (0.99), canada 3.0, products 2.4; typed writing faster than yyjson on
records (0.64).

The proposed set, `trial-yyjson-set` (A2 + B3 + D), against master; new ÷ old time:

| Task | Group | Geometric mean | Best | Worst |
|---|---|--:|---|---|
| tree read | records | 0.96 | products 0.93 | records 0.98 |
| tree read | real files | 0.96 | twitter 0.89 | lottie 1.02 |
| tree read | strings, numbers, structure | 1.01 to 1.03 | object_flat 0.93 | integers 1.05 (placement: 0.90 to 1.06 over 7 layouts) |
| typed read | records | 0.87 to 0.88 | size_1KB 0.84 | events 0.92 |
| typed read | canada | 0.73 (twice) | | |
| tree write | strings | 0.78 | texts_lines 0.31 | texts_french 1.01 |
| tree write | real files | 0.79 | gsoc-2018 0.45 | lottie 0.99 |
| tree write | records, structure, numbers | 0.99 to 1.00 | orders 0.95 | whitespace 1.05 (not touched) |
| typed write | records | 0.97 | orders 0.92 | size_10MB 0.99 |

Beyond the corpus: names of 8, 12, 17 and 40 bytes 0.91, 0.83, 0.82, 0.52; names of 1 and 3 bytes 1.01 and 0.99; escaped and
non-ASCII names 1.05 and 0.94. Writing: a long string with one escape 0.31, control characters 0.43, non-ASCII with escapes 0.50,
short strings with an escape 0.78, strings of escapes only 0.90, tiny strings 1.03 (unchanged code), long plain strings 1.00.
Typed floats: 2 decimals 0.77, 15 digits 0.70, 17 digits 0.71, exponents up to ±300 0.21, integers 0.69, `0`/`1`/`0.5` 0.83,
more than 19 digits 1.01 in the trial (the routine gives up and calls Lean); measured again in all layouts 1.01 to 1.04, now
placement for numbers of more than 26 bytes, which go to Lean at once, and 1.015 to 1.051 for 20 digits in 21 bytes.

**A2, names compared in C.** `equalFrom` (byte by byte, a `Nat` index) becomes a routine: two overlapping loads of 4 or 8 bytes up
to 16 bytes, `memcmp` beyond. A (with a call to `memcmp` for every length) gained about half as much; A3 (names of up to 3 bytes
left to Lean) was slower on them (1.07 to 1.12) and was reverted.

**B3, strings with escapes written in C.** A string without escapes is copied as before; one with escapes goes to a routine that
asks for room for the whole string once, finds the runs that need no escape 16 bytes at a time (a plain loop the C compiler turns
into vector instructions), copies them, and writes each escape from a table. B (every string to the routine, room for `6n` bytes)
lost 1.2 to 1.7 times on long plain and non-ASCII strings: the over-reservation and an 8-byte scan slower than the compiled
`allCopied`; B2 (room as needed) still lost on short strings and on non-ASCII ones.

**C, integers written by one routine** (sign, digits and zeros at once): integers 0.91, otherwise within noise, small_containers
1.08. Rejected: too little.

**D, floats read in C.** `floatAt` becomes a routine: the digits into one word (at most 19), the exact fast path for up to 2^53 and
10^±22, otherwise the product with 128 bits of the power of ten, with a margin of 2 units for the cut digits; near half-way, for
zero, more than 19 digits, subnormal numbers and beyond the largest float, it calls the definition in Lean. As adopted, zero is
+0.0 at once (the trial lost 1.01 to 1.19 on arrays of zeros) and numbers of more than 26 bytes go to Lean at once. Checked against
`JsonNumber.toFloat` on a million random numbers and 26 edge cases: no difference. The trial made its table of powers with a
script; as adopted, the routine is given the tables in Lean `powersOfTenHigh` and `powersOfTenLow` (617 entries, 10^324 down to
10^-292), which `powersOfTen_eq` checks, so there is no second table to drift.

## 5. Proposed

1. **A2** (`json_lib_equal_from`, 30 lines of C). Proof: none beyond `rfl` for the `csimp`, as for the routines of #122. Trust: that
   the routine equals `equalFrom`, also beyond the end of the array and where positions wrap; tests in `Routines.lean`.
   3 to 11 % for trees and typed reading of texts with names; up to 2 times for long names.
2. **B3** (`json_lib_push_string`, 80 lines). Proof: that `pushStringWithC` is `pushString` where nothing needs an escape (a few
   lines), and `rfl` for the routine. Trust: the escapes, the small hex digits, the two halves above U+FFFF with `asciiOnly`, and the
   count of characters of the `String`; tests against `pushString` on random strings. 1.3 to 3 times for strings with escapes.
3. **D** (`json_lib_float_at`, 90 lines; the table is the one in Lean). Proof: `rfl`. Trust: the most of the three, as the rounding of floats is
   subtle; it is limited by giving up near half-way with a margin, and checked against the definition on random numbers. Typed
   reading 0.73 for canada, 0.87 for records, 1.2 to 5 times for arrays of floats. It is a routine for digits, within the decision of
   2026-12-20.

As adopted (c6a269a against 8d7613c, `bench.py placement`, 7 layouts): typed read canada 0.77 to 0.82, records 0.86 to 0.92; write
texts_lines 0.30 to 0.32, twitter 0.70 to 0.88; small_containers, integers and nested_100 placement (geometric means over the
layouts 1.007, 0.994, 1.002), so the loss of about 3 % on small_containers in single layouts of the trial was mostly layout.

Not tried, for later: the same routine for `JsonNumber.toFloat` of tree numbers (`read-use`); a pool of values with containers
sized at the end, in `direct` (one object fewer per container, and arrays of exact size, without counting first as M3 did); an
index of raw words. The rest of the gap to yyjson in trees is allocation of Lean objects.
