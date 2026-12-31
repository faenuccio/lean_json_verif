# Performance: the plan for stage C

This file stays as the history of the work, in the order it happened. The ideas that were measured and not adopted are
collected, one file each, in the [record of trials](../trials/README.md).

Status: third version, 2026-12-20. The first four steps are done (#32 to #35), O2, L1, I1, D1, R1 for `Reader`, P1, N1, S2, S3, S4, W4, W5, C1, F2, T2, T3, S5, T4, F3, E1, E2, S6, E3, L2, N3, S8, V1, S9, V2, L3, F4, F4b, S1, N2, F5, D3, D4, D5, D6 (not adopted), D7 (a summary of exploration I), W6 (#191), W7 (#199) and T6 (#196; the cursor, internal and experimental), and T5 was measured and designed, with its stages 1, 2 and 3a done (#106, #107, #114) and stage 2b measured and left (#109); their
results, and what was tried and rejected, are under [Done](#done). The other ideas are as the review left them, in a [new order](#order). They
were written against commit d9cacd1, and their line numbers refer to it.

**In short.**

* Numbers, the writer, the memory of small values and the rejection of texts are improved, the index has half the size (I1), texts in
  pieces are read 2 to 19 times as fast (R1), floats with 16 and more digits two to four times (P1), objects with repeated names
  1.2 to 4 times (N1), texts that are mostly long ASCII strings up to 2 times (S2), and integers of 19 to 54 digits 1.3 to 2 times (#49).
  Long strings are written up to 12 times as fast (W4), those of more than 96 bytes with few escapes 1.3 to 3.5 times (W5; very long ones more).
  The end of a string is found up to 5 times as fast (S3), so texts with long strings are read 1.1 to 1.9 times as fast.
  Sixteen bytes are compared at once (S4): the index of ordinary texts takes 0.57 to 0.75 of the time, trees 0.86 to 0.92.
  Strings begin with such a block and UTF-8 sequences of two and three bytes are checked without a loop (S5): the index takes another 0.81 to 0.96.
  Canonical texts and maps are written without a copy of the data (C1), mostly in 0.55 to 0.85 of the time.
  Floats from 2^(-37) to 2^52 are written 3 to 8 times as fast (F2); digits two at a time (F3) gain 5 to 16 % more, and up to 33 % for integers of up to six digits.
  All other floats are written by a table of powers of ten (F4): 1.4 to 16 times as fast, subnormal floats and those near 10^(±300) up to 70 times.
  Typed data is read with fewer objects (T2, T3): arrays of numbers in 0.50 to 0.68 of the time, records in 0.88, and types with
  alternatives more than twice as fast. Objects with errors are read up to 1.9 times as slowly.
  Names are compared length first (T4): fields in no order 1.1 to 2 times as fast, types with many alternatives 1.3 to 1.5 times.
  Trees are read straight from the text (E1), in 0.57 to 0.95 of the time; texts that are not JSON are rejected 1.4 to 4 times as slowly,
  up to about 9 times for texts of large objects.
  Numbers are one object in the tree (E2): trees of integers in 0.78 to 0.93 of the time, up to 28 % less memory for files of numbers.
  Strings in a tree are no longer checked for UTF-8 a second time (S6): trees of ordinary files in 0.90 to 0.99 of the time, of text
  that is not ASCII in 0.32 to 0.92. Lazy strings in the tree (S7) were measured and rejected.
  The table of single names only where it pays (E3): trees of small texts of 0.6 to 3 KB in 0.73 to 0.95 of the time.
  Ends of JSON lines are found 16 bytes at a time (L2): reading lines in blocks in 0.93 to 0.96 of the time for lines of 100 bytes,
  0.88 to 0.91 from 1 KB; `foldLines` by default is unchanged, since asking for each byte alone takes nearly all its time.
  Strings of a document are checked for UTF-8 once (S8): typed reading in 0.92 to 0.98 of the time, strings that are not ASCII 0.52 to
  0.64. Typed data read straight from the text (T5) was measured without proof: 0.72 to 0.91 of the time on a9734cd; it is done with
  proofs, in three stages (numbers, strings and containers; derived structures; alternatives and recursive types). Stage 1 is done:
  arrays of numbers, strings, options and pairs in 0.44 to 0.96 of the time. Stage 2 too: derived structures, unknown members
  skipped, absent fields at the cost of a comparison, an empty object at once, records in 0.59 to 0.61, canada 0.75 to 0.81; a text where the reader gives up
  (an object with members out of order, as in orders and products, or a field of a type without a reader from the text) is read as
  before if that comes early, and up to 1.7 times as slowly if it comes late, whatever the size; an error at the end, up to 2.6. Reading
  members out of order from the text (stage 2b, #109) was designed and measured, and left: see T5.
  Stage 3 has begun with types with alternatives that are not recursive: events whose members are in the order of the fields in 0.70
  to 0.71 of the time; the events of the benchmark gain nothing, as a tenth of their objects have members out of order.
  Values are looked up in a document, without a tree, with a proof that the results agree (V1): to parse and look up a few values takes
  0.24 to 0.46 of the time of a tree on ordinary files. Each lookup is slower than in a tree, so beyond about 50 to 2,000 lookups in
  the same text a tree is faster.
  The strings of `Doc.toJson` and of `Doc.parse` with `.reject` are checked once too (S9): trees by way of a document of twitter in 0.93
  to 0.95 of the time, of text that is not ASCII in 0.45 to 0.73.
  `members?` makes no search tree for an object (V2): a walk of a document through `members?` in 0.67 to 0.90 of the time on ordinary
  files; large objects with a repeated name, or whose names collide in the table of N3, 1.04 to 1.27. A cache of names for `foldMembers`
  was tried and left out.
  JSON Lines in memory are read by several tasks if asked (L3, `LineReader.readParallel`), with the proof that the results are those of
  `LineReader.read`: with 8 tasks 5.1 to 5.3 times as fast as with one for lines of 100 bytes and 1 KB, and 6.7 times for 1 GB of mixed
  lines, when the function given to it keeps little of each document. Kept documents cost the program as much again when it goes through them afterwards.
  The two changes to the reservation of memory (M1, M3) were tried and lose more than they gain, and reading each digit once (P2)
  gains too little.
  Exploration I (D4 to D7) took routines in C after yyjson (D4: names, strings with escapes, floats) and with vector instructions (D5: ends
  of strings, UTF-8, the index of documents: twitter read in 0.56 of the time, texts_french 0.14), and left a build for `x86-64-v3` (D6: 0.974
  of the time, numbers read 2 to 10 % slower) and an index in two stages.
* What is left for trees in memory is mostly allocation. A study of simdjson, yyjson and serde_json (2026-12-17) found more for typed data, and
  showed that one reason in this plan was wrong, the price of 128-bit products. Another, against bit masks, had never been measured, and was wrong too (S4).
  Three trials follow; see [Order](#order).

## Basis, and how far the numbers can be trusted

* *Measured*: everything under [Done](#done), and what the remaining ideas say about the library at 2bf5f23 (one core; memory;
  several cores; JSON Lines).
* *Counted*: how many values and names the test files contain, and what the C code that Lean generates does for each of them.
* *Counted in the review*: instructions of single functions, by stepping through compiled programs. Where this plan gives
  instructions, they come from there.
* *Estimated*: the other gains. They rest on the first two and on rough costs: 20 ns (nanoseconds) to allocate and free a small
  object, 40 to 60 ns for an operation on numbers above 2^63, which Lean hands to GMP (the GNU library for large integers), 2 to 3
  ns for a call into the runtime such
  as `ByteArray.push`. An estimate can be wrong by a factor of 2. That is what the quick versions without proof are for. Where the
  estimates could be compared: F0, M2 and W1 to W3 gave what was expected or more, R1 more, M1 and M3 less than nothing, O2 a third.
* Two builds with the same machine code for a loop can differ by up to 9 %, because the loop lies at another address, and when only the index is
  made, by up to 20 %. A gain below 10 % on a single file shows little.
* The i7-12700 has fast and slow cores. On a slow one the index takes 1.7 times as long, and a run of a few milliseconds can fall on it as a whole.
  Since S3 the programs are bound to one fast core (`taskset`).

"B/B" is bytes of memory for each byte of text. "Entry" is what the index holds for one value or name: one number,
8 bytes, since I1; in the figures from before it two numbers, 16 bytes.
"Baseline" is the earlier library.

## Where the time and the memory go

This table has only what is still slow or large.

| What | Now | Baseline | Cause |
|---|---|---|---|
| write typed, floats (`canada`) | 474 MB/s, serde_json 1422 | | each character is pushed on its own, after a division ([F3](#f3-two-digits-for-each-division)) |
| write typed, floats below 2^(-37) or from 2^52 on | 0.5 to 2 µs each | | a search for the shortest digits ([F2](#f2-floats-written-with-one-product-of-words)) |
| read typed, records | 196 MB/s | | the index; allocation |
| read typed, floats with exponents beyond ±250 | 0.4 to 1.0 µs each | | large integers; see [P1](#p1-floats-with-one-product-of-words-45) |
| tree of natural numbers, kept | 8.0 B/B | 6.9 | 48 bytes for each number above 511 |
| strings with escapes to a tree | 149 MB/s | 132 | byte by byte, and copied again (S1) |
| an object with 80,000 different names, each twice | 41 ms | 27-50 | a search tree of hash values |
| tree of 40,000 records of 5 fields with `.reject` | about 15 ms, by default 7 (c127b42) | 26 and 12 | the index and a second pass over it; objects of more than 8 names still use a search tree of strings; no direct reader (N2) |
| texts in pieces (`Reader`) | two to three times the time of `Doc.parse` | | the text is read twice |
| `foldLines` by default | 37 to 41 MB/s | | one call for each byte; needs a function in Lean (L1) |
| `fromJson?` from a tree, peak | 6.8 B/B (23 for empty strings) | 1.2 (2.7) | text, bytes and index (T1) |

A profile of typed reading of records (#32, samples of the running program), as it is the most common case: the index about 25 %;
allocating and freeing 20 to 25 %; finding the field for each name 20 %, with O2 13 %; checking the UTF-8 of strings again 5 to 6 %,
of which S2 has removed most for ASCII; copying them 2 %. The rest is spread over many functions.
Of the 15.5 objects allocated for each record the result needs 5.5; since T2 and T3 it is 10.5.

## How far from the floor

To know when to stop, each main operation is set beside a *floor*: a program in Lean that does only the work that every program
with the same result has to do, with all else prepared before the clock starts. The time of the library divided by that of the floor
is the room that is left. The programs are in `bench/floors/` (a package of their own, outside the library); `bench/floors/run.sh`
builds them and measures again.

* *Tree*: the same `Json` built from a flat list of tokens. Each string is copied from bytes and checked as UTF-8 with
  `Internal.slice`, as every reader must; each node and number is allocated; arrays have their final size; the names of objects come
  from a shared table, as in the reader. Finding the tokens is not included: "tree + scan" adds the floor of the index.
* *Index* (`Doc.parse`): one pass over the bytes, 16 at a time with `Internal.mark16`, marking quotes, backslashes, brackets, commas
  and colons (the first stage of [simdjson](https://github.com/simdjson/simdjson), without its checks), and an array with as many
  entries as the index, of its final size.
* *Typed reading* (`fromBytes?`): the result built again from a decoded copy, every object, string and float allocated anew, the
  strings copied and checked. `fromBytes?` makes the index first, so "+ index" adds that floor.
* *Writing*: the finished text appended in the writer's pieces, one for each token (a bracket, a comma, a colon, a whole string, a
  number). One copy of the whole text takes 25 to 86 times less than the writer on every file: the bytes cost little, the pieces the rest.

No floor includes turning digits into numbers or numbers into digits, or decoding escapes; for `canada` that work is most of the gap.

Library at d82a0b2 (with flat numbers, #74, and strings checked once, #77), one fast core, lower quartile of 15 samples. Against a first
run at 0236a42, the columns without trees moved by at most 6 %; trees took 4 to 10 % less, and their floor up to 24 % less (`canada`),
since a flat number is one object fewer for the floor too. Library ÷ floor:

| | tree | tree + scan | index | typed | typed + index | write | typed write |
|---|--:|--:|--:|--:|--:|--:|--:|
| twitter | 2.42 | 1.99 | 3.90 | | | 1.60 | |
| citm_catalog | 2.48 | 1.74 | 2.76 | | | 1.35 | |
| canada | 2.59 | 2.12 | 3.46 | 5.77 | 4.15 | 3.30 | 3.50 |
| records | 1.64 | 1.46 | 4.40 | 3.44 | 2.84 | 1.27 | 0.87 |
| github_events | 2.45 | 2.03 | 2.87 | | | 2.16 | |
| size_10MB | 1.57 | 1.41 | 4.40 | | | 1.21 | |
| texts_short | 1.10 | 1.02 | 3.78 | | | 1.96 | |
| orders | 1.88 | 1.69 | 4.13 | 3.35 | 2.83 | 1.34 | 1.01 |
| products | 2.03 | 1.78 | 3.52 | 3.91 | 3.17 | 1.65 | 1.38 |
| events | 1.80 | 1.59 | 3.77 | 3.46 | 2.84 | 1.54 | 1.17 |

What it says:

* *Typed reading has the most room*: 2.8 to 3.2 times the floor of index and result, 4.2 for `canada`. The index is a quarter of its
  time (0.21 to 0.27); the rest, decoding into fields, is 2.5 to 3.1 times the floor of the result objects alone (4.4 for `canada`,
  where the floats are read). This is where the extra objects (10.5 for each record where 5.5 are needed) and finding the field of
  each name go.
* *The index* is 2.8 to 4.4 times one pass that only marks bytes. The floor checks nothing, so part of this cannot go; what is left
  can only be had with a different design of the index (in two stages, as in simdjson), not by small steps.
* *Trees* are 1.0 to 2.1 times "tree + scan". Texts of strings (`texts_short`, 1.02) and `size_10MB` (1.41) are at or near their
  floor: there copying the strings is the cost, and it cannot go. The most is left in `canada` (2.12, numbers read from digits) and
  `github_events` and `twitter` (about 2.0).
* *Writing* is at or below the floor of its pieces for typed data (0.87 to 1.17, except products 1.38) and 1.2 to 2.0 for trees; only
  `canada` (3.3) is far, from writing floats ([F3](#f3-two-digits-for-each-division)). A faster writer would need fewer pieces, not
  faster ones.

## Done

MB/s before and after, on an i7-12700, unless something else is said.

### F0. Powers from a table, words of 64 bits (#32)

In Lean v4.37.0 every power of natural numbers, even `10^0`, is computed by GMP and costs about 400 instructions; writing a float took
40 of them. Now they come from a table, and the parts of numbers are words.

| | before | after |
|---|--:|--:|
| write typed, canada / records | 7.2 / 43.3 | 85.2 / 279 |
| write a tree, canada / decimals_17 | 117 / 106 | 327 / 303 |
| read typed, canada / records | 60.5 / 138 | 64.4 / 149 |

**F1**, the shortest digits of a float from the interval around it, was *not needed* after this (with words it was done later, see [F2](#f2-floats-written-with-one-product-of-words)): it would make one function 1.2 to 1.6
times as fast, for 300 to 500 lines of proof.

### M2. Shared constants for small values, and lines (#33)

`true`, `false`, `""` and the integers from 0 to 511 are one value in memory each. Trees of one-digit numbers keep 4.0 B/B instead of
28.1, empty strings 2.7 instead of 21.4, small objects 4.6 instead of 6.5, one large object 4.0 instead of 7.0; small_containers is read
in 0.85 of the time. `LineReader` no longer reserves twice the bytes of a line: 8.0 → 6.8 B/B for lines of 1 KB. Worse: canada as a
tree is read 3.6 % slower, and the peak of array_flat is 12.6 instead of 10.5 B/B. A table of 1000 integers was rejected:
github_events took 1.27 times as long.

### M1. The reservation of the index: rejected

Predicting the size of the index from samples of the text made twitter and citm_catalog 12 to 13 % faster as documents. But twitter
kept 44 % more, dense texts below 512 bytes a quarter more, `[123,123,…]` up to 64 KB 20 to 37 % more, and a text made to mislead the
samples raised the peak of `Doc.parse` from 9 to 18-22 B/B. To copy the finished index only if it uses less than a quarter of the
space gave the same 12 to 14 %, but twitter keeps 2.2 instead of 0.8 B/B, github_events 2.0 instead of 0.7.

### M3. Arrays of the right size in the tree: rejected

Five variants that count the elements first: small containers 5 to 11 % slower, the peak at most 10 % lower.

### R1 for `parseError`: the indexer says where it stopped (#35)

The machine goes on from where the indexer failed. A string of 1 MB without its end 19.6 → 1.4 ms, 80,000 records without the last byte
180 → 23 ms; peak for records 6.2 → 2.3 B/B, for deep nesting 29.7 → 20.0.
The part for `Reader` is [below](#r1-for-reader-each-piece-read-by-the-indexer-43).

### W1, W2, W3. The writer (#34)

Digits go straight into the output, names of members are finished constants, and a tree is written without counting references, so
several threads can write one.

| | before | after |
|---|--:|--:|
| one shared tree of records, one core; times as fast with 8 | 282; 1.4 | 537; 7.4 |
| write a tree: records / integers / citm_catalog / canada | 305 / 148 / 1136 / 326 | 520 / 305 / 2112 / 397 |
| the same, indented: citm_catalog / canada | 610 / 169 | 1267 / 318 |
| write typed: records / documents_100k / canada | 277 / 245 / 85 | 365 / 317 / 88 |

Rejected: a table of the integers below 1000 (182 → 189), and the line start computed once for each container (nested_100 15.4 →
10.7).

### O2. Fields in order when typed objects are read (#37)

The search for the field of a name begins after the field found last and goes outwards from there, so it needs one comparison if the
members come in the order of the fields.

| | before | after |
|---|--:|--:|
| read typed: records / documents_100k / canada, MB/s | 149 / 129 / 64.6 | 156 / 135 / 64.9 |
| 20 fields, in order / reversed / shuffled, ns for an object | 2670 / 2660 / 2660 | 1750 / 2310 / 2780 |
| 50 fields, in order / reversed / shuffled | 12770 / 12830 / 12820 | 4420 / 6070 / 12480 |
| 6 fields, in order / reversed / shuffled | 618 / 620 / 618 | 607 / 678 / 678 |

Expected were 10 to 15 % for records; it is 5 %. Worse: few fields in another order, 10 %; a type with two fields 1 to 14 %. An order
made on purpose needs up to three times as many comparisons as before, but never more than one for each field and name.
Rejected: to go forwards only and around once (20 fields reversed 3800, 50 fields reversed 22,100), and to keep the old search below 8
fields (records 143 MB/s, as the new loop then only costs).

### L1. Files with one document in each line

`Doc.foldLinesOfFile` opens a path and reads blocks of 64 KB. The end of a line is found with positions in machine words, and each
document is given on as soon as its line has ended.

| lines of, MB/s | in memory | in blocks, before | `foldLinesOfFile` |
|---|--:|--:|--:|
| 100 bytes | 417 | 258 | 304 |
| 1 KB | 504 | 328 | 417 |
| 100 KB | 529 | 341 | 443 |

Rejected: other sizes of blocks (no difference, but 7 % for lines of 100 KB), and four bytes in each step of the search (2 to 4 %).

Open: `foldLines` for a stream that stays open asks for every byte alone, at 37 to 41 MB/s. Lean v4.37.0 has no other way: `read n` is
C's `fread` and returns when `n` bytes are there or the stream ends; `getLine` returns in time, but as a `String`, in which bytes that are
not UTF-8 have been replaced, so a wrong line could be accepted as a right one, and it reads a line of any length, against `maxBytes`.
`Std.Async` offers only sockets, timers and signals. A task that reads ahead does not help, as it waits in the same call. A request to
Lean for a function that returns the bytes of a line, or what has arrived, would be about 15 lines of C beside `getLine`.

### I1. An index with half the memory (#39)

A document keeps one number for each value and name instead of two: `first + 2^41 · rest`, where `rest` is the length, or for arrays and
objects the number of entries inside. `Doc.index` is a function that gives the former two numbers. `Reader` no longer keeps an index;
it reads the text again at the end.

Memory in bytes for each byte of text, for texts of 8 MB:

| | before | after |
|---|--:|--:|
| document, kept: records / `[1,1,…]` | 2.53 / 8.00 | 1.27 / 4.00 |
| peak for records: as a tree / typed / refused | 7.91 / 5.25 / 2.53 | 6.65 / 3.99 / 1.26 |
| peak of `Reader`, its copy of the text included: records / `[1,1,…]` | 15.0 / 39.2 | 3.6 / 6.5 |
| peak for `[[[…]]]`, depth 4 / 20 / 60 million | 20.0 / 20.0 / 20.0 | 16.0 / 26.2 / 30.1 |

Time, 1 = before (67de239 against 3e1e82c, 25 inputs, 5 to 7 processes each; two builds of 3e1e82c differed by at most 2.6 %,
for short texts with errors by up to 11 %):

| | mean | best | worst |
|---|--:|--:|--:|
| `Doc.parse` | 0.91 | 0.81, array_flat | 1.04, strings_non_ascii; 1.03, citm_catalog |
| `Doc.parse`, then every value | 0.98 | 0.91, twitterescaped | 1.04, citm_catalog |
| into a tree | 0.97 | 0.89, array_flat | 1.04, strings_plain |
| into a tree, then every value | 0.97 | 0.90, array_flat | 1.06, strings_plain |
| into a type (6 inputs) | 0.98 | 0.96, records | 1.00, canada |
| files with a document in each line | 0.94 | 0.90 | 0.98 |
| `Reader`, pieces of 64 KB (5 inputs) | 1.10 | 1.05, citm_catalog | 1.18, nested_100 |

Texts with an error take 0.90 of the time (mean), some half; texts with a repeated name at the end up to 1.05.

Worse: an entry that does not fit into 63 bits becomes a large number, which is slower and takes more memory. This is so behind the
first 256 GB of a text, for strings above 2 MB, and for each array or object with more than four million entries in it, so for nearly
all of a text that is nested tens of millions of levels deep (last row). Only `maxBytes` bounds that. `Reader` is slower, as
it reads the text twice; R1 has repaired this. In the trial, nested arrays were 9 % slower; the loops were changed after that, and
nested_100 now takes 0.90 of the time to read and 0.99 to read and visit.
Rejected: 4-byte numbers in a `ByteArray` (Lean has no read of 4 bytes there, so four reads and shifts), and a `FloatArray` as a store of
8 bytes (conversion by bits each time, and proofs about floats for something that is none).

### D1. Deriving for types with many fields (#42)

Seconds that `lean` takes for a file with one type and one `deriving`, start included. The fields are `Nat`, `String`, `Bool` and
`Option Nat` in turn. The C compiler is not included: for `FromJson` it takes 1.7 s for 50 such fields (before 2.7) and about 5 s for 100.

| fields | 10 | 25 | 50 | 100 | 200 | 300 |
|---|--:|--:|--:|--:|--:|--:|
| `FromJson`, before | 0.28 | 0.56 | 1.85 | fails after 6.1 | | |
| `FromJson` | 0.31 | 0.38 | 0.54 | 0.88 | 2.4 | 2.8 |
| `ToJson`, before | 0.27 | 0.47 | 1.49 | 4.9 | | |
| `ToJson` | 0.25 | 0.26 | 0.31 | 0.63 | 1.4 | 3.4 |

There were two causes.

* `FromJson`: in the reader the rest of the fields stood inside each field, and Lean's compiler went through that rest again for each of
  them. These passes took 5 to 7 times as long for twice the fields, and gave up at 100. Now a reader of more than 8 fields is cut into functions
  that read 8 each and call the next one.
* `ToJson`: the kernel checked that the names are distinct by comparing strings, 0.4 ms a pair, three times for a type. Now it compares
  numbers made from the names, once, 0.02 ms a pair. The proofs for a type (`FromJsonSpec`, `FromJsonErrors`, `LawfulJson`) use this too.

For many fields `ToJson` reached `maxRecDepth`, as the terms are as deep as the type has fields. Deriving now raises it by the number of
fields, inherited ones included.

Reading is as fast as before (records of 8 to 20 fields the same, of 50 fields 4 % faster). The compiled reader is larger, by 1 to
36 % depending on the types of the fields: for the mixture above two measurements gave 1 and 8 % for 10 fields, 27 and 14 % for 25, 36 %
for 50; for fields that are all `Nat` 8, 28 and 12 %. `Growth.lean` derives for 100 fields with a limit on what Lean may allocate,
which fails if either growth comes back.

Open: for 100 fields the proofs take 3.4 s (`FromJsonSpec`), 0.9 s (`FromJsonErrors`) and 5.8 s (`LawfulJson`), the first 9 times as
long as for 50. More than half of the first is a single `obtain`, probably the one that takes a conjunction of 100 parts to pieces. The
pairs of names are still quadratic: 1 s for 300. Constructors whose arguments have no names are not cut.

### R1 for `Reader`: each piece read by the indexer (#43)

`go` reads each piece, and its index is thrown away. The machine, with jumps, reads only the token that the end of a piece cuts: its
beginning at the end of one piece, the rest at the beginning of the next. A number at the end is recognized by the last byte, so `go` did
not change. If something is wrong, the machine reads the piece once more to say what it is. Pieces below 16 bytes are left to the machine.

Milliseconds (median of 3 processes), pieces of 64 KB:

| | size, MB | before | after | times as fast |
|---|--:|--:|--:|--:|
| strings_plain | 2.0 | 35.5 | 1.9 | 19 |
| twitter | 0.6 | 10.9 | 1.2 | 9.0 |
| citm_catalog | 1.7 | 20.5 | 2.6 | 8.0 |
| canada | 2.3 | 26.6 | 5.1 | 5.2 |
| records | 2.0 | 39.2 | 7.9 | 4.9 |
| records without the last byte | 2.0 | 39.9 | 9.0 | 4.4 |
| strings_escapes | 2.0 | 41.9 | 9.3 | 4.5 |
| array_flat | 2.0 | 35.1 | 9.7 | 3.6 |
| nested_100 | 2.0 | 41.1 | 17.6 | 2.3 |
| small_containers | 2.0 | 46.1 | 20.4 | 2.3 |

In pieces of 1,000 bytes twitter is read 7.5 times and records 4.6 times as fast, in pieces of 16 bytes 1.6 and 1.3 times; below that
nothing changes (0.96 to 1.0).

Against `Doc.parse` for the whole text, 8 MB in pieces of 64 KB (the last two rows 4 MB), in ms:

| | `Doc.parse` | `Reader`, before | after | times `Doc.parse` |
|---|--:|--:|--:|--:|
| records | 14.2 | 161 | 29.6 | 2.1 |
| nested objects | 28.3 | 163 | 57.7 | 2.0 |
| strings with escapes / plain | 11.3 / 4.9 | 165 / 156 | 22.9 / 10.6 | 2.0 / 2.1 |
| `[1,1,…]` | 27.5 | 147 | 40.8 | 1.5 |
| `[[[1]]],[[[1]]],…` | 43.3 | 204 | 88.2 | 2.0 |
| `[[[[…` two million deep, closed again | 21.2 | 100 | 42.0 | 2.0 |
| `{"a":{"a":…`, closed again | 8.4 | 48 | 17.3 | 2.1 |

In another series, with another program, the factor was up to 2.7. A piece that begins directly after a `[` needs care: there the array may
also end, for which the indexer has no mode, and the machine would read all that follows as long as arrays begin. `afterOpen` looks at
the next byte and lets the indexer begin at once. Without it `[[[[…` took as long as before.

Memory: what is needed is the same; with freed memory given back at once (`MIMALLOC_PURGE_DELAY=0`) the peaks before and after agree within
0.1 B/B. But the allocator normally gives it back only after some time, and the text now arrives faster than that, so the measured peak can be
higher: 9.4 instead of 6.5 B/B for `[[[…1,[1]…]]]` of 8 MB, 8.5 instead of 5.2 for nested objects of 32 MB. For records of 32 MB one
measurement gave 5.6 instead of 3.0, another 2.7 for both. If the whole text comes as one piece, the peak is lower: records of
8 MB 1.4 instead of 5.6, of 32 MB 2.7 instead of 7.6.

Rejected: to keep the index from piece to piece, so that nothing is read twice. This takes about half the time again (records 4.3 ms,
nested_100 8.9), but the index then grows with the text: peak for records 4.9 instead of 3.1 B/B in the trial. Rejected too: the machine
with jumps for everything (`runFrom` in `runPiece`), which is 3 times as fast for twitter, 18 times for plain strings, but slower
than before for array_flat, nested_100 and small_containers (1.4 to 1.7 times the time).

### P1. Floats with one product of words (#45)

A number with a coefficient from 2^53 to 2^64, as most floats with 16 and more digits have, was read with five operations on large
integers. Now the coefficient is multiplied by the first 64 binary digits of the power of ten, from a table, and only the upper half of
the product is used (`wordFloat`). The exact number is less than 2 units above it. If a rounding boundary may lie in between, the former
way decides: for about one in 250 numbers that are spread evenly, and for every number exactly half-way between two floats. An integer
below 2^64 is converted as it is. The plan was the method of
Eisel and Lemire with powers of 128 bits; 64 bits are enough, as the former way is there for the rest.

Medians of 4 rounds with 9 runs each, 8753321 against this change:

| | before | after | times |
|---|--:|--:|--:|
| read typed: canada, MB/s | 66 | 278 | 4.2 |
| read typed: decimals_17 | 64 | 282 | 4.4 |
| read typed: exponents | 26 | 50 | 1.9 |
| write an array of floats: decimals_17 / exponents, ms | 30.3 / 489 | 19.1 / 289 | 1.6 / 1.7 |
| an integer from 2^53 to 2^55, the conversion alone, ns | 8.5 | 3.4 | 2.5 |
| read typed: records, integers, strings_plain, decimals_1000, integers_20_to_40 | | | 0.98 to 1.02 |

The writer gains because it finds the shortest digits by rounding candidates. In canada the former way is still taken for 1.5 % of the
numbers with a long coefficient, as they were written from floats and so lie near one.
Worse: a number exactly half-way between two floats costs 270 instead of 250 ns, as both ways are taken; an array of them is read 6 %
slower. The proof is about 200 lines. The table is not checked entry by entry: one proof holds for all powers. It takes about 20 KB of memory. It does
not occur in the logic (`powerWord_fast` is marked `csimp`), since otherwise a user's proof by computation about one float would compute all
501 entries, which took 7 s and 2.9 GB.
Open: exponents beyond ±250 (32,215 of the 197,370 numbers in exponents; 0.4 to 1.0 µs each) and coefficients from 2^64 on are read as before, with large
integers. Beyond ±250 the last multiplication would no longer be exact near the ends of the range.

### N1. Repeated names with one search tree

For an object with a repeated name `mkObject` built a search tree of hash values, one of strings, a map from strings to places, and then
checked the names of the result from the start. Now `selectMembers` is compiled as one map from hash values to places. At a hit the
names are compared. If two different names have the same hash value, it is done again with the names themselves as keys, so it is
never quadratic. The names of the result are distinct by a theorem and are not checked again.

`Json.parse`, ms, the best of three rounds with 7 runs each (the last row 15), 8753321 against this change:

| | before | after |
|---|--:|--:|
| 80,000 names, all twice: one after the other / each twice in a row | 121 / 71 | 41 / 39 |
| 80,000 names, the first again: at the end / directly after it | 106 / 59 | 26 / 31 |
| 80,000 names drawn from 40,000 | 36 | 21 |
| 400 objects of 100 names, all twice | 24.4 | 9.6 |
| records with one name twice, 5 / 15 / 20 / 50 different names | 39 / 42 / 60 / 72 | 31 / 30 / 27 / 26 |
| names with one hash value: 65,536 and the first again / 32,768, all twice | 134 / 83 | 67 / 53 |
| 80,000 names, all twice, then two with one hash value | 153 | 81 |
| 80,000 different names / 65,536 with one hash value | 26.4 / 64.1 | 25.9 / 65.5 |
| records without repetition, 5 / 15 / 20 / 50 names | 21.2 / 22.3 / 23.7 / 24.4 | 21.4 / 22.4 / 24.0 / 25.0 |

The records are 40,000 / 14,000 / 10,000 / 4,000 objects with names that change from one to the next. The peak for the names twice is 98
instead of 107 MB, for different names the same.
Worse: records of different names take up to 2 % longer. Which ones differs between measurements: here those with 20 and 50 names, also in
a second build with the code at other addresses; in the review those with 3 and 5 names, and none with 20 and 50. Objects of 17 names, two
of them with one hash value, take 4 to 5 % longer. `Json.mkObj` gains less (40,000 names, all twice: 53 → 46 ms), as it still checks
the names before and after. The compiled code grows by about 23 KB. With `.reject` the differences are
below 2 %, no larger than between builds of the old version with the code at other addresses.

The plain `mkObject` and `selectMembers` stay the definitions (`mkObject_fast` and `selectMembers_fast` are marked `csimp`), so
proofs by computation cost the same as before. The proof is about 250 lines. `.reject` and `.keepAll` do not change.

### S2. No check of UTF-8 for strings that are ASCII

Each string that is taken from the text was checked for valid UTF-8 (the encoding of the text) once more, 0.6 ns a byte. Now a loop
first joins all its bytes by "or"; the C compiler joins 32 at a time, and 4 below that. If the result is below 0x80, all characters are ASCII and the
string is valid; otherwise it is checked as before. A theorem says that this is the same (`isUTF8_fast`, marked `csimp`, about 45 lines
with its lemmas). The plain check stays the definition, so proofs by computation about `ofBytes` cost the same as before (parsing a
text cannot be computed by the kernel, before or after).

Medians of 3 rounds with 9 runs each, 841a57e against this change:

| | before | after | times |
|---|--:|--:|--:|
| strings_plain, MB/s: tree / typed | 712 / 752 | 1430 / 1440 | 2.0 / 1.9 |
| gsoc-2018: tree / typed | 400 / 425 | 477 / 497 | 1.19 / 1.17 |
| records: tree / typed | 169 / 166 | 181 / 173 | 1.07 / 1.04 |
| strings_escapes: tree / typed | 138 / 139 | 149 / 149 | 1.07 |
| github_events, twitter, twitterescaped: tree | | | 1.2, 1.05, 1.05 |
| twitter, twitterescaped: typed | | | 0.99, 1.00 |
| citm_catalog, canada, small_containers, strings_unicode_escapes | | | 0.98 to 1.02 |
| one ASCII string of 8 / 16 / 64 / 1,000 bytes, ns | 35 / 50 / 95 / 890 | 30 / 32 / 50 / 280 | |

With a `String` as input, or with every value of the tree used, the ratios are the same. The peak of the memory is the same within about 1 %.
Worse: text that is not ASCII goes through one more loop: whole texts are read 1 to 4 % slower. A single string of up to 200 bytes
takes up to about 15 ns longer, one of 1,000 bytes 7 to 9 %. The small typed files (twitter, twitterescaped) gain nothing. In the
interpreter (`#eval`) the new loop runs byte by byte: there strings_plain takes 1.5 times as long, records 6 % longer.
The first version copied the new check into every caller; then canada and strings_escapes were indexed 8 % slower, although the code of
the indexer was the same. As a function of its own it does not do that.

Not done: to keep the `String`, if the input is one, and to take its parts with one allocation and one copy, as this plan first
proposed. Alone, a string of 4 bytes takes 12 ns in this way instead of 30, one of 64 bytes 33 instead of 47. It was not tried on whole
texts. It needs a change of `Doc`, and for bytes as input a second copy of the text.

### W4. Strings without an escape are written many bytes at a time

Before a string is copied into the output, each of its bytes is tested for a character that needs an escape. The loop stopped at the
first one, so the C compiler could not take several bytes at once: 1.1 ns a byte. Now a flag for each byte is joined by "or" to the end
of the string (`joinFlags`), 32 bytes at a time: 0.09 ns. `allCopied_fast`, marked `csimp`, says that the answer is the same; the proof
is about 45 lines.

Medians of 3 rounds with 7 runs each, fafd05a against this change, ms:

| | tree | typed |
|---|--:|--:|
| strings_plain | 2.33 → 0.18 | 2.31 → 0.17 |
| strings_non_ascii | 2.42 → 0.30 | 2.40 → 0.28 |
| strings_unicode_escapes | 0.96 → 0.11 | 0.95 → 0.10 |
| twitter | 0.64 → 0.38 | 0.12 → 0.07 |
| gsoc-2018 | 5.43 → 4.11 | 4.76 → 3.78 |
| records | 3.66 → 3.39 | 5.36 → 4.95 |
| citm_catalog | 0.81 → 0.74 | |

One string of 8 / 64 / 1,000 bytes takes 6 / 8 / 86 ns instead of 11 / 72 / 1157. Reading does not change, nor does the peak of the memory.
Worse: a string with an escape is now read to its end first. strings_escapes is written 4 to 5 % slower, a short string with an escape
takes up to 8 ns longer. canada has few strings; it took 0.93 to 1.09 of the time in different builds, which is probably placement of code. In
the interpreter (`#eval`) strings_plain and records take 1.5 and 1.4 times as long.

Tried and slower: the same in blocks of 64 bytes with an exit after each (0.11 instead of 0.08 of the time for strings_plain, and no
gain for strings with escapes), and eight bytes at a time as one word (0.15). `escapeStart` in the same way changes nothing by default,
since the index knows which strings have an escape; only with `loneSurrogates := .reject` gsoc-2018 is indexed 1.2 times as fast, and
texts with many escapes 1 to 5 % slower.

### S3. The end of a string is found eight bytes at a time (#51)

S4 has replaced this loop; the measurements of short strings still hold.

`plainEnd` goes over the bytes of a string up to a quotation mark, a backslash, a control character or a byte from 0x80 on. It looked at them
one by one. Now the first byte is tested where the function is called, the next 16 one by one, and then eight bytes are read as one
word and tested at once (`allPlain`). A word that does not pass is read again byte by byte.

`plainEnd_fast`, marked `csimp`, says that the end is the same; code and proof are about 180 lines. As a word that fails decides nothing, only one
direction is needed: if a byte is not plain, its highest bit is set in the word or in one of three differences. This holds with or without a
borrow from the bytes below, so each byte is looked at for itself.

The C compiler makes one load of the eight bytes (seen in the machine code of clang 23.1.3, which comes with Lean v4.37.0). `lake test` compares the
time: plain bytes are passed over 16 times as fast as characters are counted, and 3 times if it goes byte by byte; below 7 the test fails.

Time in ms, the mean of three builds with the code at different addresses, 85580ef against this change:

| | index only (`Doc.parse`) | times | tree | times |
|---|--:|--:|--:|--:|
| strings_plain | 0.85 → 0.17 | 5.03 | 1.43 → 0.75 | 1.92 |
| gsoc-2018 | 1.94 → 1.13 | 1.72 | 6.97 → 6.20 | 1.12 |
| github_events | 0.057 → 0.045 | 1.26 | 0.180 → 0.171 | 1.05 |
| poet | 3.74 → 3.26 | 1.15 | 9.28 → 8.83 | 1.05 |
| twitter | 0.62 → 0.56 | 1.10 | 1.87 → 1.83 | 1.02 |
| strings_non_ascii | 2.01 → 1.82 | 1.10 | 4.72 → 4.57 | 1.03 |

The other 12 files are within 2 % or faster. The peak of the memory is the same within 2 %. In the interpreter (`#eval`) a tree of strings_plain
takes 0.72 of the time, and records and twitter take the same; strings of 17 to 24 bytes take up to 1.15 times as long for the index and 1.08 for a
tree.

**Strings of medium length decide.** The first version joined the flags of 32 bytes at a time by "or", as W4 does, after 16 bytes one by one. On the files
of the benchmark it looked nearly as good, with a shorter proof. But with 16 to 47 plain bytes between two special ones a block is joined
for nothing, and the files have few such strings. Parts of the time before; made-up strings of random letters, and sample texts each as one string:

| | this change: index | tree | blocks of 32: index | tree |
|---|--:|--:|--:|--:|
| strings of 8 bytes | 0.84 | 0.97 | 0.95 | 0.97 |
| strings of 20 bytes | 0.99 | 1.00 | 1.14 | 1.07 |
| strings of 40 bytes | 0.68 | 0.93 | 1.10 | 1.09 |
| strings of 100 bytes | 0.40 | 0.74 | 0.55 | 0.80 |
| strings of 5 to 30 bytes | 1.03 | 1.02 | 1.12 | 1.04 |
| strings of 17 to 100 bytes | 0.83 | 0.93 | 1.01 | 1.01 |
| an escape after every 16 bytes | 0.92 | 0.98 | 1.40 | 1.06 |
| an escape after 20 to 90 bytes | 0.74 | 0.93 | 1.05 | 1.01 |
| é after 15 to 30 bytes | 1.03 | 1.01 | 1.19 | 1.07 |
| lines of 8 words | 0.54 | 0.85 | 1.03 | 1.00 |
| the text of a licence | 0.42 | 0.82 | 0.73 | 0.92 |
| lines of a log | 0.42 | 0.83 | 0.70 | 0.90 |

Text that is not ASCII, in strings of usual length: Chinese 0.92 and 0.96, Cyrillic 0.97 and 0.99, German 0.91 and 0.99. **Worse:** French,
1.05 and 1.02, where words of 1 to 10 bytes stand between the accents; and strings a little above 17 bytes, such as e-mail addresses, 1.02 and 1.02.

Tried and left: words from the first byte on, or after one byte. They gain more from 16 bytes on, but the index of strings of 1 to 16 bytes takes 1.2
times as long, and that of French text 1.27 times. Without the test of the first byte at the call strings_non_ascii took 1.10 of the time.
Digits eight at a time in the index (`digitsEnd`) were slower: exponents up to 21 %; only decimals_1000 gains.

### S4. Ends are found 16 bytes at a time

This was trial 3. The plan had rejected bit masks, since without vector instructions they are slower than bytes one by one. But the C compiler
makes vector instructions by itself, if it recognises what is meant. With clang 23.1.3, which comes with Lean v4.37.0, two forms are enough (`Internal/Marks.lean`):

* *`marks`*: a test that gives 0 or 1 for each of 16 bytes, each result shifted to its place and all joined by "or". It becomes one load, a few
  comparisons of 16 bytes (`pcmpeqb`) and one instruction that collects the bits (`pmovmskb`).
* *`lowestBit`*: the number of ones in `~~~m &&& (m - 1)`, counted in the usual way with three constants. It becomes one instruction (`tzcnt`).

`plainEnd`, `skipWs` and `digitsEnd` use them, and `literalEnd` compares its three or four bytes at once. For strings and whitespace the first four bytes are
still tested one by one, the first where the function is called: many runs are that short. The definitions stay; `plainEnd_fast`,
`skipWs_fast`, `digitsEnd_fast` and `literalEnd_fast`, marked `csimp`, say that the ends are the same.
Code and proofs are 282 new lines in the library, and 159 of S3 are gone. `json_lib_verif` did not change.

**Where the time of the index went** (samples of the running program, before): finding ends takes 25 % for twitter, 40 to 46 % for canada and records, 55 % for
citm_catalog, 70 % for strings of a few words, and 7 % for small containers. Making the entries and pushing them takes 12 to 28 %.

**Time**, as a part of that before (b6c0e35), the mean of three builds with the code at different addresses:

| | index (`Doc.parse`) | tree |
|---|--:|--:|
| canada | 0.57 | 0.86 |
| citm_catalog | 0.69 | 0.88 |
| gsoc-2018 | 0.64 | 0.92 |
| records | 0.71 | 0.91 |
| github_events | 0.74 | 0.89 |
| twitter | 0.75 | 0.91 |
| French text | 0.65 | 0.90 |
| strings of a few words | 0.57 | 0.86 |
| strings of 5 to 60 bytes | 0.58 | 0.85 |
| strings of 5 bytes | 0.86 | 0.96 |
| names of objects | 0.54 | 0.87 |
| integers | 0.82 | 0.95 |
| small_containers | 0.88 | 0.97 |
| poet | 0.96 | 0.99 |
| strings_non_ascii | 1.00 | 0.99 |
| a document of 100 bytes | 0.82 | 0.96 |

Before the first four bytes were tested one by one (see below), typed reading took 0.86 for canada, 0.89 for records and 0.97 for integers; texts in
pieces (`Reader`) 0.61 to 0.82; `foldLines` 0.85; texts with an error at the end 0.75 to 0.98, but 1.01 where they are mostly whitespace.

**Worse.** A run that is found with a block of 16 bytes costs more than one of a few bytes found one by one. So short runs of the same length, one
after the other, are slower than before, and the first four bytes of plain text and of whitespace are tested one by one. What is left, against
b6c0e35, index and tree:

| | testing the first two bytes | the first four, as now |
|---|--:|--:|
| `"aaé"` repeated in a string | 1.34, 1.37 | 0.57, 0.99 |
| `"aaaé"` repeated | 1.75, 1.26 | 1.12, 1.05 |
| `"aaa\n"` repeated | 1.35, 1.09 | 0.97, 0.97 |
| `[1,\r\n1,\r\n…]`, lines ending in CR LF | 1.91, 1.35 | 1.57, 1.32 |
| `[1, 2, …]`, numbers of one digit with a space | 1.18, 1.09 | 1.12, 1.07 |
| two spaces between all tokens | 0.99, 1.00 | 0.86, 0.95 |

A number of one digit still pays for a block. Testing its first digit alone too removes the last two rows, but makes the index of canada, integers and
records 5 to 15 % slower. Runs of random length are all faster. The four bytes one by one cost the usual texts up to 6 % of the time of the index
(citm_catalog 0.69 in place of 0.66, French text 0.65 in place of 0.61, names 0.54 in place of 0.50). Nothing is gained for strings that are mostly `\u`
escapes or not ASCII, nor for writing (0.99 to 1.02), which does not use these functions.

The peak of the memory is the same within 2 %.

**In the interpreter** (`#eval`, `#guard`) there are no vector instructions, and 16 bytes are tested one by one with more steps for each. The index takes 1.7
times as long for twitter, 1.9 times for strings of 5 to 60 bytes, 2.1 times for documents of 100 bytes and 2.3 times for strings of 1 to 8 bytes; a tree
1.3, 1.5, 1.5 and 1.7 times. With only the first byte tested alone it was up to 3.3 and 2.2 times. Nothing else that is cheap lowered it.
`precompileModules` would avoid it, but changes how every user builds.

**It depends on the compiler.** The versions of clang in Lean 4.35 to 4.37 recognise the forms; those in Lean 4.34 and before, clang 19 of Debian and gcc 14 do
not, and then the ends are found more slowly than with S3. For ARM processors clang also makes vector code, which was not run. `lake test` measures both
forms on 32 KB, which stay in the cache of the processor, so that other programs that load the memory matter little: plain bytes are passed over 32 times as
fast as characters are counted, whitespace 29 and digits 39 times (24 to 32 with 20 programs that copy 32 MB each), and 2.4 times if the form is missed;
below 10 it fails, if a second measurement agrees. It prints one line with these figures. For `lowestBit` it compares two chains of multiplications, one with it: 0.5 to 0.6, 0.2 if missed, and it fails below 0.3.

**Tried, and left as later options.**

* *The first 16 bytes of a string tested where the function is called*: documents of 100 bytes take 0.73 in place of 0.82. The main loop gets larger.
  Done in a separate function: [S5](#s5-strings-begin-with-a-block-utf-8-without-a-loop).
* *An exact reservation of the index*, from the number of commas, colons and opening brackets, plus one: mostly within 15 %,
  but 1.3 to 1.75 times too large for texts with commas in strings. twitter gains another 5 to 7 %, many small documents lose 5 %. Tried again after S5: see there.
* *64 bytes in one mask*, kept in a local word: 0.81 of the time of 16 for strings of a few words, 1.05 for citm_catalog.
* *Two stages*, as in simdjson: first the places of all brackets, quotation marks and so on, then the entries. Not built. All the finding of
  ends that is left takes at most about 17 % for twitter, 21 % for records and 30 % for citm_catalog, so this is the most it could gain, and the
  first stage has a price and needs a much longer proof.

**What assembly would add**, measured with C in its place: see [below](#verified-assembly-later).

### S5. Strings begin with a block, UTF-8 without a loop

Two changes to the finding of the end of a string (`Internal/Index.lean`):

* *`stringEndFast`*: the first 16 bytes of a string are marked at once (`mark16`, as in S4) without a call of `plainEnd`, since most strings end there.
  The first byte that is not plain is handled there too, so that `plainEnd` does not begin again with a block that finds only it: an escape at the start of a
  string, or a character that is not ASCII. It is a function of its own (`noinline`). Two trials put it into the main loop of the index: in one the C compiler
  no longer compared the 16 bytes at once, in the other the position and the entry were returned as a pair, which was allocated for each string; the
  index took 1.3 to 1.9 times as long.
* *`utf8EndFast`*: a sequence of UTF-8 is checked without a loop. Sequences of two bytes are tested first, with one test of size; then those of three
  whose second byte may be anything from 0x80 to 0xBF (most of them), with one comparison for both bytes; then the other leads of three bytes (E0, ED)
  and those of four, with the bounds of their second byte. The order matters: with the two-byte test after the three-byte one, `"aaé"` repeated took
  1.16 times as long as before; with the common three-byte case handled like E0 and ED, poet took 1.22 times as long as with the comparison for both bytes.

`stringEnd_fast` and `utf8End_fast`, marked `csimp`, say that the results are the same. Code and proofs are 156 new lines in the library; 61 lines of
lemmas about progress moved there from `json_lib_verif`.

**Time**, as a part of that before (a41824e), the mean of three builds with the code at different addresses:

| | index (`Doc.parse`) | tree |
|---|--:|--:|
| twitter | 0.82 | 0.97 |
| citm_catalog | 0.90 | 0.96 |
| records | 0.81 | 0.95 |
| canada | 0.96 | 0.99 |
| gsoc-2018 | 0.92 | 0.98 |
| github_events | 0.89 | 0.98 |
| lottie | 0.89 | 0.97 |
| French text | 1.00 | 1.00 |
| strings of a few words | 0.95 | 0.99 |
| strings of 5 to 60 bytes | 0.96 | 0.99 |
| strings of 5 bytes | 0.65 | 0.93 |
| names of objects | 0.71 | 0.96 |
| poet | 0.65 | 0.88 |
| strings_non_ascii | 0.81 | 0.92 |
| Devanagari or Thai words | 0.79 to 0.82 | 0.92 |
| long Devanagari strings | 0.69 | 0.85 |
| emoji: one, or 60 in a string | 0.85, 0.71 | 0.95, 0.86 |
| integers | 0.99 | 0.99 |
| small_containers | 0.98 | 0.99 |
| nested_100 | 0.92 | 0.98 |
| a document of 100 bytes | 0.88 | 0.97 |
| 100,000 documents in lines | 0.90 | 0.96 |

`foldLines` over the documents in lines: 0.93.

**Texts an adversary would choose**, index and tree: `"aaé"` repeated in one string 1.00, 1.01; `"aaaé"` 0.99, 1.00; `"aaa\n"` 1.01, 1.01; strings `"aaé"` 0.78, 0.94;
strings of two Thai letters 0.83, 0.96; strings of 24 bytes that begin with an escape 0.87, 0.98; ASCII strings of 17, 18 and 20 bytes 0.91 to 0.94, 0.97 to 0.99;
empty strings 0.75, 0.86; strings of one byte 0.71, 0.93; lines ending in CR LF 0.87, 0.92; numbers of one digit 1.00, 0.99, with a space 1.00, 1.00.
Texts without strings do not run the new code; for them the three builds differ by up to 10 % in either direction, and the means by at most 2 %.

These texts are arrays of about 1 MB with one string repeated (`["aaé", "aaé", …]`), timed as the lowest of three samples of at least 1.5 ms, in three
builds whose code is moved by unused functions (the first is the usual build). Arrays without spaces give the same: strings of 10 bytes that begin with an
escape 0.92, five Cyrillic or Arabic letters 0.94 to 0.96, ASCII strings of 17, 18 and 20 bytes 0.91 to 0.95, `"aaé"` 0.77.
A second harness, built on its own, found losses for some of these with the usual flags: 1.10 to 1.12 for strings of 10 bytes that begin with an escape and
for five letters of two bytes each, up to 1.09 for ASCII strings of 17 to 20 bytes and for `"aaé"`; and twitter 0.83 to 0.85, poet 0.68, records 0.86 to 0.88.
With functions and loops aligned to 64 bytes most of the losses go (escape 1.08 to 1.11, letters 1.03 to 1.04), so they depend on where the code lies.
A test of the first byte before the block, which would send such strings to `stringEnd` at once, stops the C compiler from comparing the 16 bytes at
once (twitter 1.00 in place of 0.82), so it is not done.
The peak of the memory is the same (within 2 MB granularity, for twitter, poet, strings_non_ascii, texts of 0.5 MB and of empty strings).
The results are the same as before on all 669 test files and 100,000 random and damaged texts.

**In the interpreter** (`#eval`, `#guard`) the index takes 0.94 of the time for twitter, 0.92 for documents of 100 bytes, 1.03 for strings of 5 to 60 bytes,
and 1.09 for strings of 1 to 8 bytes (trees 0.95, 0.95, 0.99 and 1.07), since a short string now pays for a block that is tested byte by byte.

**Tried and left out.**

* *The reservation of the index from the size of the text*: one entry for every 32 bytes in place of the present estimate, and a copy only above 64 unused
  entries in place of the present rule. twitter and github_events take 0.90 of the time, but the peak of the memory grows by 4 MB for texts of 0.5 to 1 MB
  with many values; with one for every 16 bytes the same gain and 2 MB.
* *A count of the commas, colons and opening brackets* before the index, for an exact reservation: only twitter gains (0.95), and a text with an error
  at its first byte would first be counted to the end.
* *The copy of the index at its end* (`Array.extract`, 6 to 9 % of the time for twitter and citm_catalog) as a loop over `USize`: about 3 %.
* *The first 16 bytes of a string inlined into the main loop*: see above.

**What is left**, from samples of the running program: the main loop of the index takes 30 to 65 % of the time, finding ends most of the rest, the copy at the end
6 to 9 %, freeing memory 3 to 4 %. For records and small_containers the main loop is mostly waiting for branches the processor predicted wrongly, which
an index made in two stages, as in simdjson, would avoid (see S4).

### W5. The text between two escapes is copied whole, if there are few

A string with an escape was written character by character, although most of it is copied as it is. Now the bytes that need an escape are
counted first (`isSparse`), many at a time. If the string has more than 96 bytes and less than one in 64 needs an escape, the text between
two escapes is copied whole (`pushRuns`); if not, the string is written as before. `pushString_fast`, marked `csimp`, says that the output is
the same; with the proofs this is about 230 lines, 165 of them proofs.

Medians of 3 rounds with 7 runs each, 85580ef against this change: gsoc-2018 4.10 → 2.42 ms as a tree and 3.77 → 2.10 typed. The other files
take 0.94 to 1.04. The peak of the memory is 4 MB lower for gsoc-2018 and otherwise the same. One string of 1,000 bytes with one escape takes
0.28 of the time, one of 100 bytes 0.6.

New time through old time for texts, cut into strings of 200 and 2,000 characters and as one string. The first version did not count; it
copied after 32 characters without an escape:

| | 200 | 2,000 | whole | `asciiOnly`: 200 | 2,000 | whole | first version: 2,000 | whole |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| paragraphs, a break every 170 or so | 0.66 | 0.44 | 0.43 | 0.69 | 0.47 | 0.46 | 0.49 | 0.57 |
| French | 0.64 | 0.44 | 0.42 | 1.00 | 0.99 | 1.01 | 0.47 | 0.52 |
| Chinese | 0.57 | 0.53 | 0.49 | 0.88 | 0.87 | 0.88 | 0.67 | 0.74 |
| log lines of 72 | 0.78 | 0.64 | 0.62 | 0.82 | 0.70 | 0.66 | 1.14 | 1.42 |
| GPL-3 licence, lines of about 70 | 0.97 | 1.02 | 1.03 | 0.97 | 1.03 | 1.04 | 1.14 | 1.30 |
| prose in lines of 40 | 1.03 | 1.04 | 1.03 | 1.02 | 1.03 | 1.03 | 1.28 | 1.57 |
| lines of 33 to 50 | 1.02 | 1.03 | 1.03 | 1.02 | 1.02 | 1.03 | 1.26 | 1.53 |
| prose with quotations | 1.01 | 1.03 | 1.03 | 1.02 | 1.01 | 1.03 | 1.04 | 1.20 |
| CSV with quotation marks | 1.02 | 1.02 | 1.02 | 1.01 | 1.03 | 1.02 | 1.06 | 1.34 |
| JSON inside a string | 1.02 | 1.04 | 1.03 | 1.01 | 1.03 | 1.04 | 0.97 | 1.22 |
| Lean source | 0.99 | 1.03 | 1.03 | 1.01 | 1.01 | 1.01 | 1.00 | 1.25 |
| Python source | 1.04 | 1.03 | 1.03 | 1.00 | 1.02 | 1.03 | 1.02 | 1.05 |
| Windows paths | 1.01 | 1.03 | 1.03 | 1.01 | 0.99 | 1.02 | 1.03 | 1.15 |

Worse: to count takes 2 to 4 % of the time, and is in vain in text with more escapes. Of 196 combinations of these texts, of strings of 20 to 150
characters and of `asciiOnly`, one is above 1.05 (prose in lines of 40, 130 characters, `asciiOnly`: 1.08).
Measured again with another program, strings of 97 to 200 bytes take typically 3 to 6 % longer then, and at most 8 %. Without the limit of 96 bytes, strings of 66 to 90
bytes with two escapes or more took up to 1.11, but those with one gained.

With escapes at equal distances the gain begins where the count allows it:

| one escape in | 40 | 64 | 72 | 80 | 96 | 110 | 128 | 150 | 200 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 200 bytes | 1.03 | 0.99 | 0.60 | 0.54 | 0.63 | 0.62 | 0.59 | 0.60 | 0.37 |
| 2,000 bytes | 1.03 | 1.02 | 0.51 | 0.50 | 0.63 | 0.69 | 0.68 | 0.48 | 0.37 |
| 20,000 bytes | 1.03 | 0.96 | 0.48 | 0.47 | 0.60 | 0.63 | 0.68 | 0.45 | 0.36 |

Tried and left: no count, and a copy after 16 or after 32 characters without an escape. Text in lines of ordinary length took up to 1.57 times as long.
A count with a limit of one in 80, 96 or 128: the log lines gain nothing then, and with 128 gsoc-2018 takes 0.71. A count without the
last bytes that do not fill a block of 16 or 32: nothing gained.

### Integers with more than 18 digits (#49)

Every number is kept in lowest terms, so `make` asks whether the coefficient ends in 0, which for a large integer is a division by GMP
(55 ns). Now the last 18 digits are read as a word, and only this word is divided (`longNumber`). That is about half of the gain. The rest is
that up to 36 digits no table of powers is built, and that some lengths, such as 37, need fewer products. What is left for a number of 20 to 36 digits
is one product and one sum of large integers, together 168 ns, and the memory for them. `lake exe arithmetic` counts them.

integers_20_to_40, MB/s, the mean of three builds with the code at different addresses, fafd05a against this change:

| | before | after | times |
|---|--:|--:|--:|
| read / read and use | 75 / 64 | 104 / 87 | 1.37 |
| read typed, as `Int` | 65 | 86 | 1.32 |

One integer in a tree, by its length (one build of each version). From about 55 digits on the gain is mostly small:

| digits | 19 | 20 | 30 | 37 | 40 | 54 | 60 | 73 | 100 | 1000 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| before, ns | 86 | 330 | 349 | 604 | 629 | 652 | 750 | 980 | 1175 | 10980 |
| after, ns | 55 | 237 | 254 | 308 | 473 | 497 | 710 | 739 | 1133 | 10560 |

Worse: canada and decimals_17 are read about 2 % slower, 1 to 1.5 ns a number, though nothing changed for numbers with a point but the code
around them. Two other ways to write it gave the same. The other files are within 1 %, and the memory is the same.
Not covered: numbers with a point and more than 19 digits. The definition is as before (`wholeNumber_fast` is marked `csimp`). The proof is
about 100 lines and holds for all bytes, also for those that are no digits.

Not worth it: to make the large integer by a shift instead of the product. It would save about 37 of the 237 to 270 ns for 20 to 36 digits, and needs a product of
128 bits.

### P2. Each digit read once: rejected

`number` goes over the digits three times: to the point, back over zeros, and for the value. The plan was one loop for numbers of at most 19
characters, for an estimated 10 to 20 % on canada and integers.

Samples of the running program for `read`: `number` takes 27 % on integers and 31 % on canada, allocating, freeing and pushing about
30 %, the index about 25 %. Timed alone, outside of `read`, `number`
takes 16 ns for a number of integers, and its three passes about 6, 2 and 6; the whole `read` takes 36 ns a number.

The speed against fafd05a, with one loop (32 lines), and with eight digits at a time as well (67 lines), both without proof:

| | one loop: read | read typed | eight digits: read | read typed |
|---|--:|--:|--:|--:|
| integers | 1.02-1.04 | 1.05 | 1.02-1.03 | 1.03-1.04 |
| canada | 1.03-1.05 | 1.06-1.07 | 1.00-1.02 | 1.06-1.08 |
| decimals_17 | 1.07 | 1.06-1.07 | 1.07 | 1.06 |
| exponents | 1.03-1.04 | 1.00-1.01 | 0.99 | 0.99 |

The other files did not change. This is less than two builds of the same code can differ by, for a proof of perhaps 150 lines or more.

### C1. Canonical texts and maps without a copy

**Canonical writing.** `writeCanonical` made a second tree with sorted members, and then wrote it. The definition still does. The compiled
program now goes over the tree once: for each object it looks whether the names are in order, and if not, sorts an array of positions. What is
nested deeper than 100 levels is still written by way of a second tree, so no more stack is needed. If a number is not allowed, it
gives up and the definition finds the error.

`Json.writeCanonical_fast`, marked `csimp`, says that the text, or the error, is the same. The proof has about 390 lines, much
more than expected: a text is written only if all numbers are allowed, writing in the order of the names gives the same as sorting first, and names
that ascend step by step are in order.

**Maps.** `TreeMap` was copied into an array; now a fold goes over it. The proof has 25 lines.

Time in ms and peak in B/B of the output, f383cf1 against this change. The large files are the usual ones several times in one array:

| | time | times | peak |
|---|--:|--:|--:|
| records | 22.9 → 16.5 | 0.72 | 7.3 → 4.2 |
| citm_catalog, 5 times | 30.6 → 16.8 | 0.55 | 8.4 → 4.2 |
| github_events, 100 times | 18.8 → 12.9 | 0.69 | 4.7 → 3.5 |
| twitter, 16 times | 36.9 → 26.4 | 0.72 | 3.1 → 2.8 |
| small_containers | 101.7 → 66.8 | 0.66 | 8.4 → 3.2 |
| records of 6 / 12 / 30 fields in no order | 36.8 / 34.2 / 33.4 → 29.2 / 27.6 / 27.9 | 0.79 / 0.81 / 0.83 | |
| objects of one member | 71.8 → 42.7 | 0.60 | 11.8 → 3.9 |
| arrays, 100 deep | 51.1 → 12.6 | 0.25 | 18.9 → 3.2 |
| one object, 100,000 names in order | 36.3 → 21.0 | 0.58 | 6.1 → 1.5 |
| the same in no order | 66.9 → 60.3 | 0.90 | 6.1 → 3.0 |
| map of 100,000 numbers | 2.46 → 1.81 | 0.74 | 13.3 → 8.3 |
| map of 100,000 strings | 3.16 → 2.20 | 0.70 | 9.2 → 5.5 |
| 50,000 maps of 3 numbers | 3.65 → 2.34 | 0.64 | 8.8 → 8.8 |

Texts that are mostly one kind of string or long numbers take the same time. Worse: if there is an error, the work up to it is done twice, so it
takes up to twice as long. Many small objects deeper than 100 levels take 1.07 times as long. gsoc-2018 has a peak of 4.1 instead of 2.7, and
twitter as a single file 27 instead of 18, though 16 of them need less than before. A map of 20,000 arrays with
40 numbers each took 1.05 to 1.3 times as long in most builds, but 0.92 to 1.05 with all loops at addresses that are multiples of 64.

Tried and left out: a sorted copy of each object, without positions (`sortedObject` for one object at a time). Objects in no order then gain only
0 to 15 % time, and one of 100,000 names needs more memory than before.

### F2. Floats written with one product of words

The shortest digits of a float were found by a search: about four lengths are tried, and five to seven numbers read back, 100 of the 150 ns
for a number. Now `shortestWord` computes the interval of the numbers that are read as the float. From 2^(-37) to 2^52 a power of five
below 2^64 makes everything an integer, so one product of two words is exact. At most one multiple of ten units is in the interval; if one is, it
is the shortest, and if not, the nearest unit is. That the multiple of ten is tried first is also how
[zmij](https://github.com/vitaut/zmij) proceeds; no text or code comes from there. Every other float is left to the search.

ns for each number in an array, medians of several runs of two builds, ef038ac against this change:

| | before | after | times |
|---|--:|--:|--:|
| **typed: canada, MB/s** | 122 | 445 | 3.7 |
| **typed: records, MB/s** | 388 | 855 | 2.2 |
| canada / decimals_17 | 154 / 178 | 42 / 51 | 3.7 / 3.5 |
| one decimal / two / six | 158 / 149 / 149 | 23 / 29 / 35 | 6.8 / 5.1 / 4.2 |
| integers as floats, 4 digits / 12 digits | 140 / 151 | 17 / 31 | 8.4 / 4.9 |
| results of computations, 15 to 17 digits | 192 | 56 | 3.4 |
| around 10^(-9) | 622 | 88 | 7.1 |
| `ofFloat?` alone, canada | 123 | 23 | 5.4 |
| canonical text of a tree, canada / records, ms | 22.5 / 16.8 | 10.5 / 11.4 | 2.1 / 1.5 |
| exponents / random bits | 1501 / 2047 | 1481 / 2011 | 1.0 |
| above 2^53 | 475 | 480 | 0.99 |

Worse, as the test comes before the search: floats from 2^52 to 2^53 (the integers from 4.5 · 10^15 to 9 · 10^15) are written 5 %
slower (177 instead of 169 ns), floats below 2^(-37) 1.7 to 2.3 %, those above 2^53 1 %, and as canonical text 1.5 %. The peak of memory is the same.
The definition of `ofFloat?` has changed, and its theorems are the same. An equality for the compiler (`csimp`) would need the whole
proof about floats, over 2,000 lines and the specification, inside the library. The proof is about 790 lines, more than the 350 to 520 estimated,
and has no bounds for errors, as nothing is rounded.

Rejected: the same number only as a guess for the length, checked by the functions of the search. This needs 40 to 80 lines of proof, but the check
takes 78 of 90 ns, and canada gains 1.14 to 1.19 times.
Left for later, measured without proof:
* *Two digits for each division*: done, see [F3](#f3-two-digits-for-each-division).
* *The method of zmij* for all other floats: done, see [F4](#f4-the-other-floats-with-a-table-of-powers-of-ten).

### F3. Two digits for each division

`pushWord` and `pushPoint` wrote one digit for each division by 10. Now they divide by 100 and write two digits, by the same character
function as before. `pushInteger`, for integers, writes up to six digits without a call (the last four as two pairs), and from 16 digits up
to 2^63 still takes `Nat.repr`. The theorems on the characters, `pushWord_toList`, `pushPoint_toList` and `pushInteger_eq`, have the same
statements; with seven small lemmas the file grows by 111 lines, 68 of them the proof of `pushInteger_eq`.

Medians of two rounds of two builds (three for the integers), ef5dcfc against this change (the writer of ef5dcfc is that of a41824e);
ns for each number unless marked:

| | before | after | times |
|---|--:|--:|--:|
| **typed: canada, ms** | 4.66 | 4.41 | 0.95 |
| typed: decimals_17 / results of computations / single precision | 50.2 / 54.8 / 52.8 | 44.8 / 46.6 / 44.1 | 0.89 / 0.85 / 0.84 |
| typed: around 10^(-9) | 88.3 | 74.1 | 0.84 |
| typed: records (two decimals, below 100) / whole file, ms | 20.5 / 2.2 | 19.9 / 2.2 | 0.97 / 0.97 |
| canonical text of a tree: canada, ms | 10.4 | 9.3 | 0.90 |
| writing a tree: canada / integers.json, ms | 4.9 / 6.8 | 4.0 / 5.8 | 0.82 / 0.86 |
| 200,000 `Int64` of 1 / 2 / 3 / 4 / 5 / 6 digits | | | 1.00 / 0.89 / 0.86 / 0.81 / 0.72 / 0.70 |
| 200,000 `UInt64` of 1 / 2 / 3 / 4 / 5 / 6 digits | | | 0.95 / 0.82 / 0.78 / 0.78 / 0.69 / 0.67 |
| 200,000 `Int64` / `UInt64` of 7 to 15 digits | | | 0.88 to 0.96 / 0.86 to 0.94 |
| 200,000 `Int64` / `UInt64` of 16 to 19 digits (`Nat.repr`) | | | 0.99 to 1.01 / 1.00 to 1.03 |
| 200,000 negative `Int64` of 16 to 19 digits | | | 1.01 to 1.04 |
| floats that are integers of 1 to 6 / 7 to 8 / 9 / 10 to 15 digits | | | 0.88 to 1.01 / 0.98 to 1.01 / 1.04 to 1.06 / 0.83 to 0.99 |
| one decimal / two / six | 23.4 / 28.9 / 34.7 | 22.4 / 28.4 / 34.7 | 0.96 / 0.98 / 1.00 |
| floats above 2^53 (code not changed) | 476 | 485 | 1.02 |

Worse:
* floats that are integers of 9 digits, 4 to 6 % (21.1 → 22.4 ns in a second measurement); those of 7 and 8 digits are level;
* negative `Int64` of 16 to 19 digits, 1 to 4 %, and `UInt64` of 19 digits up to 2.6 % (0.95 in a second measurement): they pass two more comparisons,
  `u < 10000` and `u < 1000000`, and otherwise take the same code as before;
* depending on the build: `Int64` of one digit 1.00 or 1.08, negative `Int64` of 8 digits up to 1.04, floats above 2^53 up to 1.7 %, which
  take the same code as before.

The peak of memory is the same within 1 %. The text written is the same, byte for byte, for all test data. Integers of 16 to 19 digits keep `Nat.repr`: by `pushWord` alone
`Int64` of 19 digits became 3 to 8 % slower, and in the interpreter (`#eval`) such integers 8 times slower.
Tried and rejected: groups of eight digits, each written two at a time in 32 bits: also 7 % for canada, but 5 to 10 % slower for short decimals.
The test for 16 digits first, as before: no gain for them, and 5 to 8 % slower for one digit.

### T2. Numbers straight to the value

A typed reader made a `JsonNumber` for each number, with a result around it, and took the value out of it.
Now the compiled program goes from the digits to the value.

* `floatAt` computes the parts of the number in registers and rounds them.
* `wordAt` gives an integer below 2^63 as a word, with one pass if there are at most 18 digits and nothing else. `nat?`, `int?` and the readers
  of `UInt64` and `Int64` ask it first. If it does not know, or there is an error, the function from before decides, so all messages
  stay the same. That function is not inlined, so derived readers have less code.
* Integers of more than 19 characters, or of 19 that begin with 9, are left to that function at once: their amount is mostly 2^63 or more, and
  would be computed twice.

Equalities marked `csimp` say that nothing else has changed (`int?_fast`, `nat?_fast`, `float?_fast`, `uint64?_fast`, `int64?_fast`, `wordAt_fast`).
Code and proofs have about 430 lines, of which about 330 are proofs, most of them on digits that are read in one pass instead of two.

Time for text to value, c720ff9 against this change, best of two rounds with 15 runs each, in two builds (the second has all loops at multiples
of 64 bytes). Objects are those allocated for each record:

| | MB/s | times, two builds | objects |
|---|--:|--:|--:|
| records | 170 → 182 | 0.93, 0.92 | 15.5 → 12.5 |
| nested records | 147 → 170 | 0.87, 0.89 | 36.5 → 28.1 |
| records with optional fields | 129 → 151 | 0.85, 0.87 | 12.3 → 8.7 |
| 24 fields | 202 → 239 | 0.85, 0.85 | 34 → 16 |
| records of `UInt64` and `Int64` | 226 → 315 | 0.72, 0.73 | 13 → 4.7 |
| records with arrays of numbers | 134 → 203 | 0.66, 0.68 | 55 → 23 |
| arrays of integers below 1,000 | 114 → 226 | 0.50, 0.52 | |
| arrays of negative integers, as `Int` | 97 → 174 | 0.56, 0.58 | |
| floats with 17 digits | 251 → 279 | 0.90, 0.90 | |
| types with alternatives | 65 → 68 | 0.96, 0.93 | 16.5 → 15.3 |
| integers of 19 digits below 9·10^18 | | 0.99, 1.07 | |
| integers of 19 digits from 2^63 on, as `UInt64`, `Int`, `Nat` | | 1.04 to 1.09 | |
| `UInt64` of 20 digits; `Int64` -2^63 | | 1.04 to 1.07 | |
| integers of 64 to 103 bits | 78 → 77 | 1.02, 1.00 | |
| strings; trees (code not changed) | | 0.98 to 1.01 | |

The peak of memory is the same. Types with a derived reader are compiled faster: 1.22 → 0.99 s for 100 fields, 0.38 → 0.34 s for 20.

Values of the wrong kind read as integers take 16 to 22 ns more for each: the new path is tried first, and then the function from before
gives the error. Measured on single values in a document that is already parsed, c720ff9 against this change, best of 15 runs: a float as
`Int64` 15 → 36 ns, `null` or `true` as `Int64` 1 → 17 ns, a negative number as `UInt64` 17 → 38 ns, and a right `Int64` 29 → 10 ns. With
the parsing of a text of one value included, the wrong ones take 1.3 to 1.4 times as long (48 to 72 → 62 to 95 ns).

Not done: the integers of 8 to 32 bits still go through a `JsonNumber`.

### T3. Typed objects with fewer allocations

* **Fields of a derived reader.** The loop that finds the entries of the fields made an object for "no error" at each name. `plainEntries` gives
  the array alone, and an empty one for an error; then the loop from before goes over the object again and finds the message.
* **What depends on the names only.** The check that the names of the fields are distinct, and the array of zeros with which the loop begins, were
  meant to be constants of the program. They were made again for each value of a type with alternatives, with time for the square of the number
  of alternatives. Now they are constants there too, and the loop for an error gets them as arguments.
* **Types with alternatives.** An object with one member needs no list of entries: `variantPlace` looks up its name. If the name is not there, the
  error is given at once. Other objects, and unknown strings, take the loop from before, without the check that the names are distinct.
  That loop compares each name first with the one found for the member before, so an object that repeats one name, as `keepFirst` and
  `keepLast` allow, takes one comparison for each repeat and not a search among all alternatives.
* **`n.field`**, for readers written by hand, makes no object for each member that it passes.
* **Arrays** begin with room for their elements, if the first one shows how many there are, but for 16 at most (`firstRoom_le`). An empty
  array is the one constant `#[]`.

Equalities marked `csimp` say that results and errors are the same (`entries_fast`, `variant_fast`, `field_fast`). Code and proofs have about 340
lines, of which about 220 are proofs. `lake test` has twelve more cases, among them errors in objects of a type with 32 and with 128 fields, and
unknown alternatives among n, and the name of the last of n alternatives n times.

Measured as for T2; "before" is with T2. The types with alternatives tried first have 40 of them, as a reader does that tries several types in turn;
"100 fields" are 1,000 objects of a type with 100 optional fields:

| | MB/s | times, two builds | objects |
|---|--:|--:|--:|
| types with alternatives | 68 → 140 | 0.48, 0.49 | 15.3 → 2.8 |
| a recursive type with alternatives | 56 → 124 | 0.45, 0.44 | |
| 40 alternatives, all values right | 1 → 61 | 0.02, 0.02 | |
| 40 alternatives tried on objects of another type | 1 → 21 to 30 | 0.01 to 0.05 | |
| records, read by hand with `n.field` | 126 → 147 | 0.86, 0.85 | 27 → 9.3 |
| the same with an error in each record | 81 → 89 | 0.90, 0.90 | |
| records | 182 → 196 | 0.93, 0.97 | 12.5 → 10.5 |
| nested records | 170 → 175 | 0.97, 0.96 | 28.1 → 22.6 |
| records with optional fields | 152 → 156 | 0.97, 0.98 | 8.7 → 7.7 |
| fields in no order; unknown; escaped or repeated names | | 0.92 to 0.98 | |
| an error in each record | | 0.97 to 0.99 | |
| records with arrays of numbers | 203 → 203 | 1.00, 0.97 | 23 → 16 |
| 100 fields, a required one missing in each | | 0.84, 0.81 | |
| 100 fields, an unknown name with `json_strict` in each | 15 → 8 | 1.88, 1.88 | |
| 100 fields, a name twice with `keepAll` in each | 74 → 50 | 1.49, 1.49 | |
| 100 fields, a number in place of each object | | 1.21, 1.17 | |
| types without fields, `{}` | 171 → 149 | 1.15, 1.01 | |
| empty arrays | | 1.05, 1.04 | |
| arrays of two numbers | 122 → 117 | 1.04, 1.03 | |
| arrays of a short and a long array | | 1.02, 1.01 | |
| 40 alternatives tried on unknown strings | | 1.09, 1.02 | |
| other flat arrays of numbers or strings | | 0.97 to 1.02 | |

Where an object has an error, it is gone over twice: once by the new loop, which stops at the error, and once by the loop from before, which
finds the message. That is the loss for unknown and repeated names; before T3, a type with alternatives took about 11 µs for each value,
right or wrong. The loss grows slowly with the number of fields, up to 2 times as long. For objects with all 100 fields and one unknown name,
with `json_strict`, measured in a document that is already parsed, a41824e against this change: 1.92 times as long with the unknown name at
the start (574 → 1,104 ns for each object), 1.91 at the end (1,931 → 3,694 ns). With the parsing of a text of one object included: 1.30
and 1.54.

The peak of memory: records with arrays of numbers 3.8 → 3.2 B/B, a recursive type 4.2 → 3.8, strings 4.8 → 4.3, records 2.85 → 2.75, arrays of two
numbers 9.5 → 10.4, 3 million empty arrays 9.8 → 10.3.

Tried and left out:

* The fields found so far as bits of a word, in place of the array of positions: 2 to 5 % better with the fields in order, worse otherwise, and
  a type with 100 fields takes 18 % longer to compile.
* Reading straight from the text without an index: nothing for one large text, 20 % for many small ones. It has to give up at names
  with escapes and at unknown ones, and would be a second reader to prove.
* Comparing names four bytes at a time: 1 to 4 % slower.
* Comparing names eight bytes at a time, against a table that a derived reader makes once (9ef4678, #63, against the same with this): records 0.97,
  nested 0.97, 24 fields 0.91, 100 fields shuffled 0.86, names of 16 bytes 0.82, of 40 bytes or with a long common beginning 0.58; many small
  objects 1.02 (1.13 for the reading alone). Below the 10 % asked for typed records, with bounds to prove for each load.
* The fields as arguments of a loop that a derived reader would have for each type, with the names as constant words chosen by their length:
  records 0.91, nested 0.87, optional fields 0.82, fields in no order 0.78, 100 fields shuffled 0.15, many small objects 0.77; but repeated names
  1.16, names of 40 bytes 1.36, and the measuring program takes 45 % longer to compile, with 33 % more C. A proof would be needed for the
  code made for each type.
* A small key for each name, from its length, its first and its last four bytes, with a table made once for each type that gives the fields
  with each key (9ef4678, #63, against the same with this, two builds): 100 fields in no order 0.14 and 0.13, 100 long names of one length in no
  order 0.07, an unknown name with `json_strict` in 100 fields 0.21, types with alternatives 0.65 to 0.73, records 0.98 to 1.01; but escaped
  names 1.04 to 1.08 and a name twice with `keepAll` 1.05. Left out for that loss and because the proof of the table would be intricate; an
  option for later, if the loss can be removed. What was taken instead is in T4.
* Room in an array for exactly the elements that it has, by counting them first: up to 13 % slower for arrays of numbers. Room as guessed from
  the first element without a limit: with arrays in arrays the memory could grow with the square of the text.

### T4. Names: the length first

`place` and `placeNear` first compare the name with the field where they begin, as before; mostly that is the right one. Only if it is
not, and the name has no escapes, do they compute where it begins and how long it is once, and compare that length with each further field
before its bytes. Before, `k.is` worked both out again for every field it was compared with. A name with escapes goes on as before. The
equalities `place_fast` and `placeNear_fast` (`csimp`) say that the result is the same. Code, proofs and comments have about 100 lines. Derived
readers, types with alternatives and the loop for errors all use these two functions; `n.field` looks for one name at a time and is not
changed.

So what gains is a search past the first field: fields in another order than that of the type, unknown names, and types with many
alternatives whose values are not mostly the first ones. A small type, or fields in order, finds its names at the first comparison and
stays as it was.

Time for text to value, ef5dcfc (#66) against this change, best of three rounds with 15 runs each, in two builds as for T2:

| | MB/s | times, two builds |
|---|--:|--:|
| 100 fields in no order | 26 | 0.53, 0.53 |
| 100 fields in the reverse order | 150 | 0.92, 0.90 |
| 100 long names of one length, in no order | 24 | 0.86, 0.82 |
| 100 fields, an unknown name with `json_strict` in each | 8 | 0.32, 0.32 |
| 40 alternatives, values of all of them in no order | 22 to 65 | 0.65 to 0.79 |
| 6 alternatives (2 without arguments), in order or in no order | 126 to 146 | 0.98 to 1.00 |
| records with the fields in no order | 157 | 0.94, 0.95 |
| unknown and repeated names | | 0.96 to 0.98 |
| records, nested, optional fields, 2 to 100 fields in order | 174 to 288 | 0.97 to 1.01 |
| one field | 161 | 1.00; another harness 1.04, with loops aligned 1.00 |
| eight names of one byte in order | 224 | 0.99 to 1.00 |
| names of 1 to 40 bytes; long common beginnings | | 0.96 to 1.02 |
| records read with `n.field`, also with errors and escapes | | 1.00 to 1.02 |
| escaped names: some, every second one, or all, in order | 165 to 189 | 0.98 to 1.01 |
| all names escaped, in no order | 71 | 1.03, 1.03 |
| 100 fields, a name twice with `keepAll`, with and without error | | 1.02 to 1.05 |

A first version computed the length before the first comparison too. Names found at once then paid for it, 1 to 6 %: one field, short
names in order, every second name escaped (1.05). The peak of memory differs by less than 4 %; nothing is allocated that was not before. The
results of all cases are the same as before.

### E1. Trees straight from the text

`Json.parseBytes` indexed the text and then built the tree from the index. The compiled program now reads the tree in one pass, without
the index (`JsonLib.Internal.direct`). It goes from token to token as the indexer does, and where the indexer writes an entry, it adds a value.
Where `direct` gives no tree, the present way runs: when the text is not JSON, and when the options refuse something in it. The present way is
still the definition. `Json.parseBytes_fast`, marked `csimp`, says that both give the same result. The proof follows both step by step, in
1,119 lines (`JsonLib.Internal.DirectProof`), and about 130 lines on what the indexer keeps of its entries (`Kept` in
`JsonLib.Internal.Entries`). The facts about packed entries that it needs moved there from the proofs.

Two guesses save allocations. The names of an object are compared in the text with those of the last object that had the same first name
(O1). While they agree, no array of names is made, and the object shares the names of the earlier one. Where they do not, the names are
compared at the end with those of the last object with as many names modulo 16, as `buildFrom` does. The values of an object get as much
room as that object had names, and the elements of an array as much as the last array had. Every reservation has a bound: at most 16
for an array and 8 for the values of an object right after an array or object ends, and half as much for each one opened since. So the
arrays and objects opened one inside the other reserve together at most 31 places before one ends, and no text can make the reservations
grow faster than the text. The tables for the names (256 and 80 entries) are made when the first object opens in a text of 512 bytes or
more (for the table of single names, now made otherwise, see [E3](#e3-the-table-of-single-names-only-where-it-pays)). Besides, `mkObjectFast` is inlined into `buildFrom`, so that a tree from a document needs no `Except` for an object whose names are
found at once.

`direct` is used only with no limits, without `.reject` for repeated names or lone surrogates, and when no byte order mark is skipped. Otherwise
everything is as before.

Time for a tree, as a part of a41824e, medians of 3 rounds, for two builds:

| | times | | times |
|---|--:|---|--:|
| twitter | 0.76 | lottie | 0.73 |
| citm_catalog | 0.70 / 0.71 | github_events | 0.83 / 0.84 |
| records | 0.74 | gsoc-2018 | 0.94 |
| canada | 0.81 | nested_100 | 0.70 |
| small_containers | 0.63 | array_flat | 0.57 |
| integers | 0.86 | documents of 100 and 30 bytes | 0.86 to 0.89 |
| texts_short | 0.86 | strings_plain, strings_escapes | 0.95, 0.98 |

Texts made against the guesses: objects that alternate their names 0.74, objects that mislead the guess 0.85, arrays that mislead the room
0.59, deep arrays 0.80, deep objects 0.85, an object with every name twice 0.96 / 0.97, 65,536 names with the same hash value 0.97, objects of
1,000 names and of one name in turn with the same first name 0.86 / 0.87 (also with five objects inside each other in place of the small one),
an object of 10,000 or 100,000 names and then objects with its first name 10,000 or 100,000 deep 0.85 to 0.97, an array of 16 elements and
then 1,000,000 arrays inside each other 0.80. One string of 38 MB of escapes takes 1.00. A tree from a document (`Doc.parse`, then
`toJson`) takes 0.88 to 1.00, from the inlining (measured at 60310cb).

Peak memory while a tree of a 40 MB file is read, without what a 100-byte document needs, as a part of a41824e: twitter 0.81, citm_catalog
0.83, records 0.82, canada 0.89, integers 0.90, small_containers 0.70, texts_short 0.96, many names 0.65, deep arrays 0.80, deep objects
0.92 / 0.96, the texts against the guesses above 0.49 to 0.81. The worst found is `[{"":0},[{"":0},…` 400,000 deep after an array of 16:
1.28 (78 → 100 MB; 1.17 with the start of the process), in 0.68 of the time. `lake test` measures the peak for texts against the guesses, for `n` and
`4 * n`, and fails if it does not grow linearly or is more than twice that of the tree through the index.

**Worse:**
* *A text that is not JSON* is first read by `direct` up to the error, then once more by the present way, which finds the error. Time, as a
  part of a41824e: an error at the end or in the middle of twitter 2.8, records 2.9, citm_catalog 2.0 / 2.1; 38 MB of records 3.1 for both;
  100,000 texts of 600 bytes with an error at the end 3.3, at the first byte 1.4, with a lone surrogate at the end 1.7; 300,000 texts of
  20 bytes with an error at the end 2.4; the last byte cut off: object_flat 4.2, gsoc-2018 3.1, github_events 3.1, size_10MB 3.1. On
  texts of large objects, where a41824e rejects from the index alone, it reaches about 9: pairs of objects of 2,000 names that agree for
  1,000, cut, 9.0 (22 → 200 ms), objects that differ only in the last name 3.9, objects of 17 and of 1 names in turn 3.9; the review
  measured 6.7 to 8.5 on such texts. The review measured 3.9 for 100 MB of records with an error at the end, and 1.4 for a repeated
  name at the end with `.keepAll`. The peak of memory is that of the tree up to the error, so it grows linearly and is never above that for
  the text without the error, but it is well above that of a41824e, which keeps only the index: without what a 100-byte document needs,
  for 38 MB of records 3.1 times (78 → 240 MB) with the error at the end, 2.4 times (58 → 142 MB) in the middle; size_10MB cut 2.8 times
  (22 → 62 MB); `[{"":0},` 400,000 deep after an array of 16, cut, 3.9 times (26 → 100 MB).
  Making `direct` report the error itself would leave the time of `direct` up to the error: from the figures above 2.1 for the 38 MB and
  the texts of 600 bytes, 1.9 for records, 1.8 for twitter, 1.4 for the texts of 20 bytes, 1.0 for citm_catalog and for an error at
  the first byte, and 8 for the pairs of objects of 2,000 names (0.89 × 199 ms against 22 ms). The peak of memory would stay. It needs a second theorem, that the error is the one of the definition, of
  about 400 to 600 lines: `direct` would count the entries and keep the place of each open array and object, so that where it stops it
  can give `go`'s stack (about 30 lines of code, and 100 to 150 lines more in the present proof), one case for each of about 20 places
  where it stops (200 to 250 lines), that the error depends on the index only by its size (20 lines), and the step from `go` to
  `Json.parseBytes` (50 lines). Lone surrogates without `.replace` and repeated names with `.keepAll` would still be read again.
  Counting costs one addition for each value, to be measured.
* *With `.reject`* for repeated names or lone surrogates, with limits, or with a byte order mark skipped, nothing gains (0.98 to 1.00).
  With `.reject`, `direct` would have to show that the options refuse nothing in the text, in the terms of `refused?`.

Results are the same as before on 668 files (the benchmark data, the adversarial data, JSONTestSuite, the corpus of the repository) and on
100,000 random and damaged texts, each with 9 sets of options, and on the texts against the guesses and with errors above. `lake test`
compares both ways on its texts.

### E2. Numbers flat in the tree

A number of a tree was `Json.num n`, an object that points to a `JsonNumber`, a second object. Now the constructor `Json.number neg coeff
exp reduced` holds the parts itself: one object of 32 bytes in place of two of 16 and 32, and one allocation in place of two. `Json.num n`
stays, as a function that takes the parts of `n`, so that every expression that makes a number is as it was; `j.num?` gives the
`JsonNumber` back, and `Json.casesNum`, the eliminator that `cases` uses, gives a case `num n` for proofs. The simp lemmas of `num`
(`num_inj`, `num_ne_null`, …) make it behave like a constructor. A `match` on `.num n` no longer compiles: it becomes
`.number neg coeff exp _`, or a `match` on `j.num?`.

The reader makes no `JsonNumber` either: `numberWith` takes the parts of `number` where it is inlined, and 0 is a value made once
(`numberOf`, with `numberWith_numberOf` for the `csimp` theorems). The writer has `pushParts`, `pushNumber` of the parts. `==` compares
the parts, `isShortest` has a form for the parts (`isShortestParts`, by `csimp`), and the conversions to Lean's numbers are inlined, so
that none of them makes a `JsonNumber` for a number of a tree. The statements
that the comparator checks are the same text. The view `Json.value`, on which they rest, now takes the parts and makes the
`JsonNumber` for `JsonNumber.decimal`; `Json.value_num` says that this is the value of `num n` as before.

Time as a part of a71dccb, medians of 3 rounds, two builds that place the code differently:

| | tree | written |
|---|--:|--:|
| integers | 0.85 / 0.86 | 0.94 / 0.95 |
| decimals_17 | 0.98 / 0.97 | 0.97 |
| canada | 0.99 | 1.00 / 1.01 |
| exponents | 0.97 / 0.98 | 0.98 / 0.97 |
| citm_catalog, twitter, records, small_containers | 0.99 to 1.01 | 0.99 to 1.01 |
| gsoc-2018 | 1.03 | 1.00 / 0.99 |
| integers_20_to_40, decimals_1000 | 1.01 | 0.97, 1.01 |

The driver of the suite, which reads each text into a tree and lets it go, gives more: canada 0.87, decimals_17 0.82, integers 0.84,
citm_catalog 0.95, records 0.98, twitter 0.99, gsoc-2018 1.00. Typed reading and writing make no tree, and stay as they were (0.99 to
1.01).

Numbers outside the benchmark data (`gennum.py` with seed 20261218, arrays of about 0.3 to 2 MB): integers of 3 to 19 digits 0.80 to
0.96 for a tree, also negative ones; of 20 to 40 digits 1.00 to 1.02; decimals of 6 digits 0.92, of 15 to 25 digits 0.98 to 1.02;
exponents 0.91, huge exponents 0.97; floats as Python writes them 0.94; records of numbers 0.96; records of text with almost no number
1.03 (0.99 in the driver of the suite). Written: 0.93 to 1.01.

Other operations on trees, measured after the review, as a part of 33cbc8a (two builds): `==` of two trees read from the same text
0.86 to 0.95 on texts of numbers, records 0.99, twitter 1.00, gsoc-2018 1.02 to 1.06; `hash` 0.91 to 0.99, twitter 1.01 / 1.03;
`writeCanonical` 0.71 to 0.83 on numbers, records and twitter 0.95, gsoc-2018 0.99 / 1.00; `toLean` 0.93 to 1.00; `ofLean` 0.87 to 0.96
on numbers, 0.99 to 1.02 on texts. Before the review `==` took 1.45 to 4.8 of the time: it compared the numbers as `JsonNumber`s, two
allocations for each pair.

Peak memory while a tree of a 38 MB file is read, without what a 100-byte document needs: integers 0.77, canada 0.84, integers of 4
digits 0.74, decimals of 17 digits 0.79, floats 0.78, integers of 20 digits 0.89, records of numbers 0.83, records 0.94, citm_catalog
0.93, twitter 0.98; texts and small_containers 1.00.

**Worse:**
* *Zeros written in another form* than `0`, as a part of 33cbc8a after the review: arrays only of `-0.000` take 1.08 to 1.11 of the
  time, of `0.0` 1.01 / 1.02, of `0e5` 1.01 to 1.04, of `-0` 0.89 / 0.92. Before the review the same arrays took up to 1.28 (`0.0`),
  with the same code for reading numbers: they depend on the place of the code. A mixture of zeros in six forms takes 0.95.
* *Integers of one and two digits*, which come from the table of 512 numbers in both: 1.01 to 1.03 for one digit, 1.07 for two (1.02
  to 1.13 before the review, 1.04 in the driver of the suite), and 1.00 for numbers up to 520.
* *Records of text with almost no number* 1.02 for a tree (0.99 in the driver of the suite).
* *`ofLean`* of arrays of zeros 1.04 to 1.07: a zero from Lean becomes `JsonNumber.zero` and then an object of 32 bytes, where it was one
  of 16. *`==`* on gsoc-2018, which has few numbers, 1.02 to 1.06 (105 µs). *Writing* `exponents` 1.02 to 1.04 and `records` 1.00 to
  1.05 in some runs and 0.99 to 1.02 in others; the code of `pushParts` is the same as before, so this is the place of the code.
* *Users* who `match` on `.num n` have to change it, see above. The proofs changed in 34 places in 13 files, 56 lines added and 37 removed.

Results are the same as before on 668 files and on 100,000 random and damaged texts, each with 9 sets of options, and on the 47
generated files.

### S6. Strings in a tree are checked once

Each string of a tree was taken from the text with `slice`, which copies the bytes into a `ByteArray`, checks that they are valid UTF-8
(`isUTF8`, for text that is not ASCII Lean's `validate_utf8`), and copies them again into a `String`. But `stringEnd`, which found the end
of the string, has already looked at every byte: outside escapes it passes only ASCII and the UTF-8 sequences of RFC 3629. Now
`direct` copies a string without escapes, value or name, with `String.fromUTF8` and a proof in place of the check (`scanned?`, in
`JsonLib.Internal.Valid`). The theorem `stringEnd_valid` says that the bytes that `stringEnd` passes without an escape are valid UTF-8, by
induction over `stringEnd`: ASCII from `plainEnd`, and for each sequence from `utf8End` a character with just these bytes (its number is
computed from the bytes, and `omega` checks the encoding). `scanned?_eq` says the result is that of `string?`, so the proof of `direct`
changes in two lines. The module has 260 lines. Strings with escapes are decoded as before. The type `Json`, `Doc` and the index do not
change.

Time, as a part of e2c470b, medians of 9 runs in 2 rounds (the range of the two): read a tree / read and write it / read it and hash every
string three times:

| | read | read and write | read and use |
|---|--:|--:|--:|
| twitter | 0.90 | 0.93 | 0.91 to 0.92 |
| github_events | 0.92 to 0.93 | 0.96 | 0.92 |
| citm_catalog | 0.94 to 0.95 | 0.96 to 0.97 | 0.94 to 0.96 |
| texts_short | 0.92 to 0.94 | 0.93 to 0.95 | 0.91 to 0.93 |
| strings_plain | 0.92 | 0.94 to 0.95 | 0.94 to 0.95 |
| strings_non_ascii | 0.56 to 0.57 | 0.60 to 0.68 | 0.57 to 0.61 |
| texts_french | 0.54 | 0.57 | 0.54 |
| records, gsoc-2018, size_1KB to size_10MB | 0.96 to 0.99 | 0.97 to 1.01 | 0.97 to 1.01 |
| strings_escapes, twitterescaped, strings_unicode_escapes | 0.93 to 1.00 | 0.94 to 1.00 | 0.93 to 1.01 |
| canada | 0.99 to 1.02 | 1.00 | 1.00 to 1.01 |

Texts outside the corpus (made by a script with fixed seeds; arrays of 2 MB): strings of 1, 2, 7, 15, 16, 17, 31, 32, 33, 64, 200
and 2,000 bytes, ASCII 0.82 to 1.00, with one `é` 0.32 (2,000 bytes) to 0.92 (1 byte), Japanese 0.56 to 0.91; strings of 40
characters with no escape 0.94, with one in 100 0.98, with one in 20 to all escaped 1.00 to 1.02; objects of 8 names that are not
repeated 0.88 with an accent, 0.98 in ASCII, the same words as values 0.79 to 0.81 and 0.93 to 0.95; the generated files of the corpus
with another seed as with the first. Reading and writing gains a little less, as writing does not change. The peak of the memory is the
same within 0.4 %, and a value kept from a large text keeps no more than before, since strings are still copied: 20 texts of 10 MB read
one after the other, of each the first element kept, 141 MB at the peak before and after. The text written is the same on all files.

**Worse:** nothing measured above 1.02 for reading (canada read 0.99 to 1.02, strings with one escape in 20 1.00 to 1.02). Writing, `==` and hashes do not change; a review found that they vary by up to ±10 % between two builds even on trees that are byte for byte the same, so figures for them such as gsoc-2018 written 1.01 are within that noise.

**Tried and left out: the same for `Doc` and typed data.** There the end of a string comes from the index, and the proof would need that
the index is that of the text, which is proved in `json_lib_verif`, not in the library. So `string?` was compiled (marked `csimp`) with
`stringEnd` run once more in place of Lean's check, for strings that are not ASCII and have 16 bytes or more. Typed arrays of strings:
texts_french 0.77, strings with one `é` of 16 to 2,000 bytes 0.38 to 0.82, Japanese 0.88 to 1.04; but short strings lost 3 to 8 %
(ASCII of 7 to 64 bytes 1.02 to 1.09, one `é` in 1 to 7 bytes 1.03 to 1.08), from the extra function for each string; copied into its
callers it made ASCII files up to 8 % slower. Below 16 bytes `stringEnd` is slower than Lean's check. To be tried again if the index
proof moves into the library: then a string from the index would need no check at all. **Done** as [S8](#s8-strings-of-a-document-are-checked-once),
with only the fact about the ends of strings proved in the library.

### S7. Lazy strings in the tree: rejected

A string node that refers to its bytes in the text, decoded only when it is asked for, would save the copy and the allocation of the
`String`. Measured without proof on e2c470b, time to read a tree:

* *The bound*, each string without escapes one small allocation and nothing else: twitter 0.75, github_events 0.66, records 0.68,
  size_100KB 0.69, texts_short 0.31, strings_non_ascii 0.35, texts_french 0.23, citm_catalog 0.96, canada 1.00. A real slice needs a
  larger node, so less.
* *One `String` for the whole text*, and each string cut from it with `String.extract` (one allocation and one copy, no check): twitter
  1.36, citm_catalog 1.94, github_events 1.39, canada 1.13, as the whole text must first be checked and copied; without that check
  (which would need the proof that the text is JSON before it is read) still twitter 1.00, citm_catalog 1.24.

Rejected, for these reasons:
* Writing pays the saving back. Lean has no way to append bytes of a `ByteArray` to a `String` without making a `String` of them, which
  is the allocation, copy and count of characters that reading saved. So reading and writing stays about level.
* Every access to the string decodes it again, an allocation each time; a program that uses every string loses.
* It changes `Json.str`, which users match on, every proof about trees, and what the files of the comparator state. `==`, hashes and
  canonical writing would decode first.
* The text stays in memory as long as one node refers to it: a string of 30 bytes kept from a text of 10 MB keeps 10 MB.
* Names (option c) are already shared through the tables of E1, and `Names` needs distinct `String`s.

S6 takes the part of the gain that needs none of this: the second check.

### L2. Ends of lines 16 bytes at a time

`lineEnd` (`Lines.lean`) looked for the byte 0x0A one byte at a time. It now goes through `Internal.blocks` with a mark for 0x0A, as
the ends in S4 do (the idea of the first stage of [simdjson](https://github.com/simdjson/simdjson)); `lineBlocks_eq` says the end is the
same, with the lemma `blocks_eq` of S4, in 12 lines. The first bytes are not tested one by one first: for lines of 1 to 20 bytes that
made the search slower, not faster.

**Where the time went before** (one fast core, each part alone, ms):

| | `foldLines` by default | of it, reading byte by byte | in blocks (`blocks := true`) | of it, finding ends | `Doc.parse` of each line |
|---|--:|--:|--:|--:|--:|
| documents_100k (lines of 100 bytes) | 275 | 233 | 28.4 | 3.5 | 18.9 |
| lines_1KB | 101 | 92 | 7.1 | 0.9 | 5.6 |
| lines of 1 to 20 bytes | 88 | 42 | 30.0 | 3.3 | 17.7 |
| lines of 1 MB | 95 | 87 | 7.1 | 0.8 | 5.7 |

By default nearly all the time is the call that asks for each byte (`readLinePiece`, 44 to 45 MB/s alone), as L1 found; finding the ends
is a tenth of the time in blocks, and reading the documents most of the rest. That every byte is asked for alone can still not be avoided
in Lean v4.37.0: `read 100` on a pipe that has sent a line of 8 bytes returns only when 3 seconds later the next one comes; `getLine`
returns in time, but turns each byte that is not UTF-8 into U+FFFD (EF BF BD), so a line with a wrong byte in a string would be accepted.

**Time**, new ÷ before, the median of two runs of each build in turn, on files of the suite and on generated ones, 1.5 to 10 MB each
(the script that makes them, with the seed 20261219, is in the pull request):

| | `foldLines` by default | `foldLinesOfFile` | `LineReader` in memory | `foldLines` in blocks |
|---|--:|--:|--:|--:|
| documents_100k | 0.99 | 0.93 | 0.92 | 0.93 |
| lines_1KB | 0.98 | 0.90 | 0.89 | 0.90 |
| lines of 1 to 20 bytes | 1.01 | 1.01 | 0.97 | 1.00 |
| 4 lines of 1 MB | 0.99 | 0.91 | 0.91 | 0.90 |
| lines of 1 KB with CR LF | 1.00 | 0.91 | 0.91 | 0.91 |
| lines of 1 KB, no final 0x0A | 1.00 | 0.91 | 0.91 | 0.91 |
| lines of 1 byte to 10 KB | 0.99 | 0.91 | 0.93 | 0.91 |

An independent run on other generated files (4 rounds, base a2ef04c, whose library is the same as that of d82a0b2) gave 0.94 to 0.96 for
lines of 100 bytes (also with text that is not ASCII, CR LF, or no final 0x0A), 0.91 to 0.94 for 1 KB, and 0.88 to 0.89 for 1 MB.
Lines of 1 to 16 bytes lose 1 to 2 % in blocks, in every round; there the time goes to the work for each line (about 120 ns in
blocks), not to the search. The memory does not change. `foldLines` by default stays at 37 to 41 MB/s.

### N3. Distinct names with a table of hash values

The tree of an object of 200,000 names took 79 ms, and the navigation trial (#75) found 81 % of that in the check that no name is repeated:
above 16 names a search tree of hash values, about 300 ns a name. Now a table of the hash values comes first (`Names.hashesDistinct`):
open addressing with linear probing (Knuth, The Art of Computer Programming, vol. 3, §6.4, algorithm L) in an `Array Nat` of two to four
times as many slots as names. If the table finds a repeated hash value, or no empty slot within 64, or all searches together have looked
at more than `4 n + 64` slots for `n` names, it says nothing and the search trees run as before. So no choice of names, also not those of
hash flooding ([CREDITS.md](../../CREDITS.md)), makes the check quadratic: the old `n log n` and at most about 4 slots for each name.
`distinctKeys` and the compiled `selectMembers` (`keepFirst`, `keepLast`) try the table first; `hashesDistinct_spec` says that a `true`
of the table means distinct names, whenever the table gives up, so `distinctKeys_iff` and `selectMembers_fast` still hold.

*The cap of one search*: at most 16 slots, as first tried, was not enough. In a table at a load of 0.3 to 0.5 the longest run grows
with the number of names; names as plain as `k000000` to `k049999` already needed 21 slots, so the table gave up on objects of 50,000
names and more (and `lake test` found `Names.ofKeys?` not linear from 40,000 to 160,000 names). With 64 the longest run in these tests
was 22, for 800,000 names.

*The budget*: without it, a review found names that make each search go through all 64 slots, the home of each name 63 slots before
the end of one growing run, the last name failing: 1.2 to 1.65 times the time of before, for one object of 50,000 to 800,000 names and
for objects of 100 to 1000 names. Ordinary names take 1.15 to 1.5 slots each on average; the most over 20,000 objects of 17 names
was 2.5 a name, over 5,000 of 60 names 2.95, over 3,000 of 100 names 2.0. So `4 n + 64` leaves room, and `2 n + 16` would not.

`Json.parseBytes`, ms, the median of two runs of each build in turn, cd15395 against this change; the rules for repeated names
`keepLast` (the default), `keepFirst` and `reject`:

| | keepLast | keepFirst | reject |
|---|--:|--:|--:|
| one object of 10,000 names | 2.38 → 0.75 | 2.36 → 0.74 | 5.20 → 3.62 |
| 50,000 names | 14.7 → 4.0 | 14.8 → 4.0 | 31.9 → 21.1 |
| 200,000 names | 79.5 → 17.4 | 79.2 → 17.4 | 160 → 99 |
| 800,000 names | 468 → 83 | 466 → 83 | 844 → 459 |
| `object_flat` | 36.7 → 10.1 | 36.8 → 10.1 | 90.5 → 63.4 |
| 20,000 names of 1 to 500 bytes | 6.66 → 3.02 | 6.65 → 3.01 | 15.7 → 12.1 |
| objects of 17 / 32 / 100 / 1000 names, 10 MB | 101 / 100 / 112 / 152 → 66 / 60 / 57 / 62 | the same | 188 / 197 / 237 / 361 → 154 / 159 / 185 / 272 |
| objects of 1 to 16 names, 10 MB | 1.01 to 1.03 of before | 1.00 to 1.03 | 1.00 |
| twitter / github_events / gsoc-2018 | 0.95 / 0.95 / 0.96 of before | 0.93 / 0.95 / 0.97 | 0.95 / 0.98 / 0.98 |
| other files of the suite (citm_catalog, canada, records, size_10MB, small_containers, texts_short) | 0.98 to 1.00 | 0.98 to 1.02 | 1.00 to 1.02 |
| *attacks:* every search through 64 slots, one object of 50,000 / 200,000 / 800,000 names | 1.03 / 1.03 / 1.06 of before | 1.03 / 1.03 / 1.05 | 1.02 / 1.04 / 1.01 |
| the same, the last name failing | 1.03 / 1.01 / 1.02 | 1.03 / 1.03 / 1.04 | 1.03 / 1.03 / 1.01 |
| the same in objects of 100 / 300 / 1000 / 5000 names, 10 MB | 1.12 / 1.07 / 1.05 / 1.04 | 1.12 / 1.08 / 1.05 / 1.04 | 1.05 / 1.04 / 1.02 / 1.02 |
| 200,000 names, then 17 with one hash value | 149 → 156 | 150 → 154 | 228 → 236 |
| 50,000 names with one hash value | 34.9 → 34.9 | 34.8 → 35.0 | 70.5 → 69.8 |
| *repeated names:* 50,000 objects of 17 names, the last repeating the first | 106 → 118 | 106 → 117 | 92.6 → 92.6 |
| 100,000 names, each twice | 55.6 → 57.5 | 55.3 → 57.4 | 40.2 → 40.6 |
| 200,000 names, then the first again | 81.3 → 85.3 | 81.2 → 84.7 | 82.7 → 83.4 |
| one name, 80,000 times / 1000 names, each many times | 4.02 / 10.9 → 4.09 / 11.3 | 3.96 / 10.7 → 4.03 / 11.1 | 2.24 / 2.37 → 2.12 / 2.46 |

**Worse**: where the table runs and then hands over, its work is lost, and the trees run as before.
* Objects of 17 to a few hundred names with a repeated name: 50,000 objects of 17 names, the last repeating the first, take 1.11 times as
  long. For each object a table of 128 slots is made (16 to 32 bytes for each name, and 512 bytes at its end) and filled, and the 17
  names are hashed again by the trees. Checking the trees first for these objects would lose the gain of all objects without a
  repetition (objects of 17 names: 0.65), which are the common case; so it stays, and it is documented here.
* The attack above, in objects of 100 to 300 names: 1.07 to 1.12; the budget and the table of 256 to 1024 slots are spent, then the trees.
  For one large object at most 1.06.
* Large objects with a repetition, or 17 equal hash values at the end: 1.02 to 1.05.

Objects of 1 to 16 names (1.01 to 1.03) and canada go through no new code: `bench.py placement` gives 0.97 to 1.01 for objects of 1 name,
0.97 to 1.06 for 8 and 16 names, 0.92 to 1.06 for canada, all "placement" (and 0.94 to 1.04 for citm_catalog, 0.99 to 1.03 for records
and size_10MB at the first version). The peak memory is the same or lower, as the search trees are not built: 800,000 names 207 → 192 MB,
200,000 names 123 → 116 MB; twitter 72 → 75 MB in one process each (first version).

*The loss on small objects is placement.* The run for the charts found the tree of `size_1KB` 1.04 to 1.07 times as slow after this
change. `size_1KB`, `size_100KB`, `records` and `small_containers` have no object of more than 6 names, so none of them reaches the
table. The change adds 3.6 KB of code in `Names`. The linker puts `Names` after the scanner (`Machine` to `Reader`) and before `Direct`
and the runtime. So the change moves these against each other, and `bench.py placement` cannot show that: it pads in front of the whole
library. The test, `Json.parseBytes` with `keepLast`, the lower quartile of 15 samples, 3 rounds, on one core: cd15395 linked again
with 1008, 2000 or 3632 bytes of padding in front of `Names.c.o` (as `placement` pads, in a section that nothing calls), and c09bbe8
the same. Times are relative to cd15395 as built:

| | cd15395 + 1008 / 2000 / 3632 bytes | c09bbe8 | c09bbe8 + 1008 / 2000 / 3632 bytes |
|---|--:|--:|--:|
| `size_1KB` | 1.018 / 1.016 / 1.010 | 1.011 | 1.006 / 1.015 / 1.010 |
| `size_100KB` | 1.015 / 1.017 / 1.014 | 1.013 | 1.002 / 1.000 / 1.001 |
| `records` | 1.018 / 1.012 / 1.011 | 1.012 | 0.998 / 1.006 / 1.001 |
| `small_containers` | 1.037 / 1.015 / 1.031 | 1.030 | 1.008 / 0.997 / 1.022 |
| `twitter` | 1.007 / 1.022 / 1.006 | 0.948 | 0.937 / 0.946 / 0.923 |

The same code before the change, with only 3632 bytes in front of `Names`, is as slow as after it: cd15395 is a fast layout, not a
faster program. The gain on `twitter` (346 objects of 17 to 40 names) holds in every layout. `bench.py placement cd15395 c09bbe8
--points size_1KB --tasks read` gave 0.98 to 1.01 here, "placement", in 5 rounds. There is nothing to fix in the code.

### E3. The table of single names only where it pays

The random documents of `bench.py fuzzed` found trees of small texts read 1.3 to 1.6 times as slowly after E1: texts of 0.6 to 3 KB with
few values, read in 0.5 to 1.1 µs, took about 0.3 µs more. `direct` made both tables for the names when the first object opened in a text
of 512 bytes or more; the indexed way made its tables only for 64 entries or more. Making and freeing the table of 256 single names took
about 0.3 µs, the table of 80 objects about 0.07 µs. Now the table of single names is made with 256 entries when the first object opens
in a text of 4096 bytes or more. In a text of 512 to 4095 bytes it is made at the first name that the table of objects did not give
(`stringsAt`), with 64, 128 or 256 entries as the text is shorter than 1, 2 or 4 KB, and a name is kept at its slot cut to that size.
So a text with no such name makes no table, and the cost of the table grows with the text. The table of objects is as before. The proof
changes only in the names of two cases.

Time of tree reading against a2ef04c (the code of d82a0b2, after S6), with each build linked again with 16, 32 and 48 bytes in
front of the library (`bench.py placement`); "in every layout" means every layout of one build was faster than every layout of the other:

| texts | time | verdict |
|---|--:|---|
| small texts with few values, 0.6 to 3 KB | 0.73 to 0.95 | faster in every layout |
| small texts of many objects (records 1.5 KB, small objects 0.6 KB) | 0.90 to 0.97 | faster in every layout |
| objects of five names in shuffled order, 0.5 to 1 KB | 0.88 to 0.97 | faster in every layout |
| objects with optional members, 0.5 to 2 KB | 0.94 to 0.99 | faster in every layout |
| trees of typed documents, 0.9 and 1.7 KB | 0.93 to 0.97 | faster in every layout |
| trees of typed documents, 2 and 2.5 KB; shuffled 2 KB; optional 3 KB | 0.96 to 1.01 | placement |
| objects of six names out of 20, 2 KB; empty names, 2 KB | 0.95 to 1.06 | placement |
| 182 objects one inside the other, 50 names in turn, 2 KB | 1.01 to 1.05 | slower in every layout |
| texts of 6 and 12 KB (records, one object, nested, empty names, one member) | 0.94 to 1.06 | placement, except one member: 0.97 to 1.00 |

Over 4 KB the code is the same as before; what moves there is the place of the code, by up to about 5 % either way. `bench.py fuzzed`
with seed 40696389819500: tree reading median 0.991, worst 1.026, in texts where the code is unchanged. Against
7caeecc (before S6) the first version of E3 gave 0.68 to 0.80 for the seven small texts of the first run, and 1.005 as the median of all
main points for tree reading.

The first version of E3 counted the first eight names that the table of objects did not give, and made the table of 256 at the ninth.
While counting, every such name was scanned and allocated, even when it repeated, so objects with optional or shuffled members of 0.5 to
2 KB read in 1.03 to 1.10 of the time before E3, about 0.2 to 0.27 µs more, and so did trees of typed documents of 0.75 to 2.5 KB (1.02
to 1.10). The table sized by the text ends these losses. It gives back part of the gain on texts with few values of 2 to 4 KB, where it
now makes a table of 256 at the first name: 0.93 to 0.95 for one of 2.9 KB, not 0.80.

Tried, measured without proof against E1:

* *No tables below 4096 bytes*: small texts of many objects twice as slow.
* *Both tables at the ninth object*: up to 1.15 on small texts of many objects, whose first names then each need a `String`.
* *Smaller tables for every text* (64 and 32 entries): 7 to 9 % slower on lottie and github_events.
* *Single names only from 4096 bytes*: trees of typed documents of 2 KB 1.10 to 1.16.

Tried against a2ef04c, measured with proof but without the layouts:

* *A table of 16, 32 or 64 entries for every text of 512 to 4095 bytes*: as good as the sized table on shuffled and optional members, but
  182 nested objects of 50 names in turn read in 1.11 to 1.31 of the time, and (with 32 or 64) objects of six names out of 20 in 1.08 to
  1.12.
* *A table of 32 or 64 that becomes one of 256 after 8 or 16 more names scanned, or after 8, 16 or 32 names pushed out of their slot*:
  optional members and trees of typed documents up to 1.14, as two names on one slot soon make the table of 256 anyway.
* *The sizes one step smaller* (32, 64 and 128 entries for texts under 1, 2 and 4 KB): nested objects of 2 KB 1.10, objects of six names
  out of 20 at 2 KB 1.07 to 1.08.

**The place of the code.** Writing a tree read by E1 seemed 1.1 to 1.35 times as slow. It is not the tree: the same driver, linked again
with 16 to 48 bytes in front of the library, writes the same document in 28.3, 37.7, 28.5 and 37.3 µs, and a program of its own writes
trees from both ways equally fast. E3 does not touch the writer and moves writing by 1.16 on four documents. Functions aligned to 64
bytes (`-falign-functions=64` for the library) end these swings for writing, but only fix another layout: `Doc.parse` of numbers of 19
digits 1.29, tree reading of decimals_17 1.10 and canada 1.05, while reading a document gains about 5 % and decimals_1000 0.81.
Rejected. The memory of writing seemed to grow by up to 32 % after E1 for the same reason as a measurement: the indexed way leaves the
index freed but resident, and writing reuses it, so the growth of the resident memory is larger after E1 while its peak is not.

### S8. Strings of a document are checked once

S6 left this for later: in a document the end of a string comes from the index, and nothing in the library said that the index is that of the
text. Only one fact about the index is needed, though, not the whole proof of `json_lib_verif`: every string and name in it ends where
`stringEnd` says. `go_strings`, in `JsonLib.Internal.Checked` (since S9 in `JsonLib.Internal.Ends`), proves it by induction over the indexer `go`, which keeps two facts at each
step: the strings written so far end where `stringEnd` says, and the open arrays and objects are entries of these kinds, so that closing one
changes no string. `Doc.stringEnd_eq` follows from the field `valid` of a document. Then `str?` is compiled (marked `csimp`) as
`strChecked?`, which copies a string without escapes with `scanned?` of S6, without Lean's check of UTF-8. Every reader that takes strings
through `str?` in a module that imports `Checked` (`FromJson.lean` and those after it) gets this: derived readers, `n.field`, readers
written by hand. The names of `members?` get it too since `Members.lean` imports `Checked` (below). The module has 237 lines, about 190 of them proofs; no other file changes, except one import in
`FromJson.lean`.

Time of `fromBytes?`, a2ef04c against this change, typed as in the benchmarks, the best of 3 rounds of each build in turn (L2, N3
and E3, merged since, do not touch typed reading; an independent run against 539c56d on other inputs agrees: strings of ASCII 0.93 to
0.98, with one `é` in 500 bytes 0.36, other scripts 0.65 to 0.69, numbers only 1.01 to 1.02, escapes 0.99 to 1.03 and placement):

| | time |
|---|--:|
| orders, products, events (corpus and a new seed) | 0.92 to 0.97 |
| records (corpus, new seed, members shuffled, unknown, absent, pretty-printed) | 0.95 to 0.98 |
| orders with members shuffled and unknown, with optional fields absent | 0.94 to 0.95 |
| texts_short and the same with another seed | 0.97 to 0.99 |
| arrays of strings of 21 characters with one `é`; of 10 Japanese characters | 0.63, 0.64 |
| arrays of ASCII strings of 1, 7, 16, 33, 200 bytes | 0.99, 0.90, 0.97, 0.98, 0.93 |
| arrays of strings with an escape | 0.99 |
| canada, 100-field records, `Array (Array Float)` | 0.98, 0.99, 1.00 |
| small documents: a record (100 B), an order (818 B), 3 records, one 100-field record | 1.00, 0.97, 0.97, 0.99 |
| records read by a reader written by hand with `n.field`; with `get?` and `str?` | 1.00, 1.01 |
| `fromJson?` of a tree of records | 1.00 |
| text rejected: a syntax error at the end; a type error at the end; at the start | 1.02, 0.98, 1.04 |

**Worse:** nothing in the code that changed. The texts rejected at a syntax error, or at a type error in the first record, take the time of
`Doc.parse`, whose code did not change: the same `Doc.parse` of records, linked again with 16, 32 and 48 bytes in front of the library
(`bench.py placement`), takes 0.96 to 1.04 of the time of a2ef04c, so 1.02 and 1.04 are within placement. The rejected texts themselves
cannot go through `bench.py placement`, whose driver stops at an error.

With `bench.py placement` (median of 3 processes in each of 4 layouts, or 3 layouts for the second group): `texts_short` 0.95 to 0.98 and
strings with one `é` 0.52 to 0.59, faster in every layout; orders, products, events 0.93 to 0.96, records with a new seed 0.97 to 1.00,
records with absent fields 0.98 to 1.00, faster in every layout; `records` 0.97 to 1.02 and `canada` 1.00 to 1.03, placement.

*The names of `members?`.* `Members.lean` did not import `Checked`, so `Distinct.put` copied each name with Lean's check of UTF-8.
Importing it seemed to change nothing: the compiled `Members.c` still calls `isUTF8Fast` in the same places. But those calls are in the
paths that `scanned?` leaves to `string?` (names with an escape, the empty name) and in the error of `keepAll`, whose `str?` was compiled
inside `choose` in `Doc.lean`. With the import, each function that takes a name has one path more: a copy without a check
(`lean_string_from_utf8_unchecked`). So `csimp` does reach `Members.lean`, and nothing in Lean was in the way. So the change is the import alone,
and no proof changes. The other compiled uses of `str?` before `Checked` (`choose` in `Doc.lean`, `Json.lean`) only make the text of
an error. `get?` and `find?` compare names as bytes and take no `str?`.

Time of `members?` over every object of a document (`walk`), and of `Doc.parse` with it, ba7f3b7 against this change, the lower
quartile of 9 samples, median of 3 rounds. The layouts are as `bench.py placement` makes them, with this benchmark's own driver:
16 and 48 bytes in front of the library, and 1040, 2096 and 3632 bytes in front of `Members.c.o`. The ranges are of the 6 layouts of
each build, relative to ba7f3b7 as built:

| | ba7f3b7, 6 layouts | this change, 6 layouts | |
|---|--:|--:|---|
| one object of 10,000 ASCII names | 0.993 to 1.005 | 0.956 to 0.976 | faster |
| one object of 10,000 names in Japanese and Cyrillic | 1.000 to 1.008 | 0.895 to 0.913 | faster |
| the same names, written with `\u` escapes | 0.981 to 1.000 | 0.979 to 1.003 | placement (no new code runs) |
| 20,000 objects of 20 ASCII names | 0.981 to 1.004 | 0.953 to 0.975 | faster |
| 20,000 objects of 20 names with an `é` | 0.976 to 1.005 | 0.861 to 0.885 | faster |
| 50,000 objects of 3 short names | 0.969 to 1.009 | 0.941 to 1.012 | placement |
| twitter | 0.990 to 1.013 | 0.960 to 0.989 | faster |
| citm_catalog | 0.973 to 1.000 | 0.948 to 0.973 | faster |
| twitter, with `Doc.parse` | 0.995 to 1.004 | 0.975 to 0.985 | faster |
| citm_catalog, with `Doc.parse` | 0.983 to 1.000 | 0.953 to 0.977 | faster |

**Worse:** nothing. Most of the time of `members?` is the search tree of names (`Std.TreeMap String Nat`), which did not change, so the
gain is small for ASCII names. `bench.py placement` has no task that calls `members?`, so its layouts were made with the same
padding by hand.

### T5. Typed data straight from the text: a quick version, not proved

The part of item 2 of the [order](#order) that was not done: a single pass without an index, as E1 did for trees. Measured on a2ef04c and
d82a0b2 without proofs, in a file beside the library.

*Where typed reading spends its time.* The index (`Doc.parse`) is 21 to 27 % of it (records: 2.3 ms of about 9); the rest is decoding. In a
profile of decoding the largest parts are matching names to fields (`placeNearFast`, `plainEntriesFrom`, `equalFrom`), allocating and freeing,
and strings (checking UTF-8 again, counting characters, copies); in `canada`, reading floats (`floatAt`). Checking the text without writing an
index (a skip of every value) takes 1.8 ms on records, so writing the index costs only about 0.5 ms more than checking.

*The quick version.* A reader for each type, generated by a script from the types of the benchmarks and a type of 100 fields. It reads the
members of an object in the order of the text and decodes each at once into an accumulator, a structure with a field for each field and a
mask of the fields seen. A repeated name gives up; unknown members are checked and skipped; the name is compared first with the field after
the one before, the length first. Each result is one object, the value with the position after it as an unboxed word. On any failure the
ordinary reader runs, which gives the error and its position as before. Time against `fromBytes?` of d82a0b2:

| | time |
|---|--:|
| records, orders, products, events, canada, texts_short | 0.75, 0.86, 0.85, 0.82, 0.87, 0.82 |
| the same with a new seed | 0.74, 0.86, 0.85, 0.82, 0.83 |
| records: members shuffled, unknown, absent, pretty-printed | 0.86, 0.78, 0.77, 0.78 |
| orders: members shuffled and unknown; optional fields absent | 0.92, 0.85 |
| 100-field records, `Array (Array Float)`, `Array Nat` | 0.85, 0.79, 0.52 |
| a record (100 B), an order (818 B), 3 records, `[1,2,3]`, one 100-field record | 0.62, 0.78, 0.64, 0.28, 0.78 |
| rejected: syntax error at the end; type error at the end; at the start | 2.9, 1.66, 1.0 |

A text with an error near its end is read twice, as the trees of E1 are.

*Two traps of the compiler*, found on the way:

* A result `Option (α × USize)` costs three allocations for each value: the `some`, the pair, and the word in a box. A structure with the value
  and an unboxed `USize` field, with position 0 for a failure, costs one.
* `{ r with f := x }` on an accumulator of 25 fields, written in the loop, made Lean take all fields out of `r` at the start of the function and
  build a new structure at every member, with no reuse: products took 1.28 times as long as the ordinary reader. The same update in a
  small function of its own (`@[noinline]`) reuses the object in place: 0.85. With 100 fields, the step to the next member written inline in
  each of 100 branches gave a function of 263,000 lines of C, for which clang needed 6.5 GB.

*The options for a proved version:*

* (a) a reader from the text for every type: a second method of `FromJson` with a law, whose default gives up, so that readers written by hand
  lose nothing; (b) the same for derived readers only, which comes to the same. The proof needs a description of the entries of the value at a
  position and the lemma that `go` appends them, accessors for such entries, laws for the readers of numbers, strings, `Option`, arrays and
  pairs, and for each structure a proof that the deriving handler generates: that reading the members in the order of the text gives what
  `entries`, `choose` and `fieldAt` give in the order of the fields, with defaults, `json_strict`, `json_names` and inherited fields. Types
  with alternatives and recursive types on top. Estimated at 3,000 to 5,000 lines with the meta code.
* (c) an index made only for the parts that a reader skips: does not fit, as a `Doc` carries `valid : index bytes = some packed`, so any node
  needs the whole index.
* (d) faster decoding with the index, proved function by function as before. Of the techniques of the quick version, the index path has most
  already: one object for each result (`Except`), no `{ r with }` (a structure is built once at the end), the expected field first and the length
  first (T4). What was left is [S8](#s8-strings-of-a-document-are-checked-once).

The ideas of a reader in one pass without an index come from [con-leche](https://github.com/leanprover/con-leche), named in item 2, and from the derived readers of [serde](https://serde.rs), which drive a
visitor from the text; nothing of their code is taken.

**First decision:** (d) first, as S8. After S8 the quick version still takes about 0.76 of the time on `records` (6.5 against 8.5 ms), so (a) would still gain 8 to 24 %. Decided on 2026-12-18: not now. Its proof is estimated at 3000 to 5000 lines, texts with an error
would be rejected 1.7 to 2.9 times as slowly unless the fallback is improved, and the stage of the interface (D2) may change how typed
data is read. It is taken up again after that stage, if the gap is still 10 % or more.

*Measured again on a9734cd*, after S8, S9, V2 and the stage of the interface (#93 to #99). The quick version was brought up to date
without a change of method: `Doc.parseBytes` for the index, and strings without escapes read with `scanned?`, as the library reads
them since S8 (with `string?`, as before, arrays of strings that are not ASCII took 1.3 to 1.6 times as long as `fromBytes?`). Its
values are those of `fromBytes?` on all files of the test corpora with each of 11 types, on the benchmark data and on 20,000
random texts made from it (members shuffled, left out, unknown or repeated, wrong types, text that is not ASCII, escapes, texts cut
short or with a byte changed): never a different value; it gives up (and the ordinary reader runs) on repeated names, `-0` for a
`Nat` and the like. Time against `fromBytes?`, in the 7 layouts of [`bench.py placement`](../../bench/README.md#where-the-code-lands)
(none; 16, 32, 48 bytes in front of the library; 1040, 2096, 3632 bytes in front of `Doc`, `FromJson`, `Fields`, `Deriving` and
`Internal.Text`), 2 rounds, the lowest to the highest ratio over the layouts. In every row with a ratio below 1 the quick version is
faster in every layout than the library in every layout:

| | time |
|---|--:|
| records, orders, products, events, canada, texts_short | 0.72–0.73, 0.84–0.85, 0.83–0.85, 0.79–0.81, 0.87–0.91, 0.79–0.81 |
| the same with a new seed (no canada) | 0.72–0.73, 0.84–0.85, 0.84–0.85, 0.79–0.81, 0.79–0.80 |
| records: members shuffled, unknown, absent, pretty-printed | 0.83–0.85, 0.75–0.76, 0.73–0.74, 0.74–0.76 |
| orders: members shuffled and unknown; optional fields absent | 0.93, 0.83–0.84 |
| 100-field records, `Array (Array Float)`, `Array Nat` | 0.84–0.86, 0.78–0.82, 0.52–0.53 |
| a record (100 B), an order (818 B), 3 records, `[1,2,3]`, one 100-field record | 0.57–0.59, 0.76–0.79, 0.60–0.61, 0.30–0.32, 0.77–0.79 |
| rejected: syntax error at the end; type error at the end; at the start | 2.82–2.86, 1.63–1.64, 1.00 |

Inputs outside the corpus (seed 5303): records of 1 KB, 10 KB, 200 KB and 20 MB 0.64–0.74; members in reverse order 0.88–0.92,
events and products with shuffled members 0.91–0.93, the smallest gain; `email` always absent 0.75–0.77, always present 0.72–0.74;
three unknown members in each object, some nested, 0.79–0.87; names and tags in other scripts 0.72–0.73, all escaped as `\u`
0.81–0.83; arrays of strings in Japanese, with accents, with escapes, of 7 and of 200 ASCII letters 0.79–0.95; floats with long
fractions, with exponents, written as integers 0.76–0.81. No input was slower, except the texts with errors above.

**Decision (2026-12-19):** the gap is still 10 % or more on ordinary typed files after the stage of the interface (canada 9 to 13 %), so
T5 is done, with proofs, in stages; each stage is fully proved and useful on its own. Texts with an error are rejected 1.6 to 2.9
times as slowly, as with E1: the text reader stops at the error, and the ordinary reader then reads the text again to report it. A
cheaper fallback would need the text reader to report errors itself, with a second theorem for them (as E1 says of `direct`); not done.

*The design.* `FromJson` gets a third field, `[fromText : Internal.FromText α read]`: a reader from the text, `text`, and a law, `law`,
that relates it to `read`. The field is instance-implicit, and `Internal.FromText` has one instance, of low priority, whose reader gives
up at once and whose law is therefore trivial. So every instance written by hand, also as `⟨read, onMissing⟩`, gets this one and
reads as before; the instances of the library and the derived ones give a reader of their own, one type after another.
`fromBytes?` is compiled as `fromBytesFast?` (`csimp`): where the options allow it (`directFits`, as for E1), it runs `text` from the
start of the text, and if that reads one value up to the end of the text, it is the result; otherwise the ordinary reader runs, so
every error, its kind, path and position stay as they are. A class of its own beside `FromJson` (`[FromText α]` on `fromBytes?`) does
not fit: `csimp` needs `fromBytesFast?` to have the type of `fromBytes?`, a new instance argument would change the interface, and code
that is generic in `[FromJson α]` would lose the fast reader without notice. A second method of `FromJson` with a default (option (a)
above) would break every instance written as `⟨read, onMissing⟩`, since an anonymous constructor needs all explicit fields.

A reader from the text takes the options, the bytes and a position, and gives the value and the position after it, or gives up:
`Internal.TextResult α`, with `ok (x : α) (stop : USize)` (one object; the position is not boxed) and `fail` (no object). Its law says,
like `direct_go` of E1, that where it gives `ok x e` from `i`: for every index `t` that the indexer `go` has made up to `i`, there are
entries `t'` such that `go a .value i t st = go a .after e t' st` for every stack `st` (the text from `i` to `e` is one value, `t'` is
`t` with its entries, and the arrays and objects around it do not matter), the value at the entry `t.size` takes `t'.size - t.size`
entries, and in every document of the text read with these options whose index holds these entries, `read` of the node at `t.size`
gives `.ok x`. Stated so, the laws compose: the reader of `Array α` applies the law of `α` to each element, from one `t` to the next,
and the steps of `go` for brackets and commas are those of `JsonLib.Internal.DirectProof`. At the top, `go` completes with `t'`, the
options of `directFits` leave nothing to refuse, and `fromBytes? α a o = .ok x` follows as in `parseBytes_of_directOf`.

*The stages:*

1. *Numbers, strings and containers*: `Nat`, `Int`, `Float` (numbers; the strings `"Infinity"` and the like give up), `String`, `Bool`,
   `Option`, `Array`, `List` and pairs. Proofs: the definitions, the instance that gives up, the top theorem and the `csimp`
   (about 250 lines); one step of `go` and the accessor (`str?`, `nat?`, `int?`, `float?`, `bool?`, `isNull`) for each scalar,
   with the lemmas of words that `nat?_fast` and `int?_fast` use (about 350); `foldElems` and `sizeAt` against the loop of the array
   reader, by induction over the elements (about 350); `Option` and pairs (about 150). About 1,100 lines. Gain (the quick version on
   these types alone): `Array Nat` 0.52–0.53, `Array (Array Float)` 0.78–0.82, `Array String` 0.79–0.81, strings not ASCII
   0.80–0.88. Other types are not slower: the reader of a structure gives up at its first character.
2. *Derived structures*: the reader goes through the members in the order of the text, compares the name first with the field after
   the one before, length first, decodes each value at once with the reader of its field into an accumulator, a structure with a field
   for each field and a mask of those seen, and gives up on a repeated name or a name that `json_strict` refuses. The library gets a
   generic lemma: where the members have distinct names and the reader of each field obeys its law, the slots that `choose` gives
   are those of the members read, so `fieldAt` gives the values decoded; absent fields take the default or `onMissing`. The deriving
   handler generates the reader and the proof that applies this lemma, with `json_names` and inherited fields. About 1,500 lines with
   the meta code. Gain: records 0.72–0.73, orders 0.84–0.85, products 0.83–0.85, canada 0.87–0.91, 100 fields 0.84–0.86; members out
   of order 0.83–0.93. A structure with a field whose type has no reader yet gives up there, at its first value.
3. *Alternatives and recursive types*: the reader of a type with alternatives decides by the string or by the single name, and then
   reads the arguments with the machinery of stage 2; a recursive type is read by recursion on the position, which grows, and its
   law is proved by induction on it. About 800 lines. Gain: events 0.79–0.81 (until then they give up at the member `action` of the
   first event); no benchmark has a recursive type.

*Stage 1, done.* `JsonLib.Internal.FromText` (about 800 lines with the proofs) and the instances in `JsonLib.FromJson`. The readers of
`Nat` and `Int` take up to 18 digits in a word and give the rest to `toNatUpTo?` and `toIntUpTo?`, as `nat?` does; the reader of
`Float` takes the strings `"Infinity"`, `"-Infinity"` and `"NaN"` without escapes, as the instance does; `String` checks a string without escapes with `scanned?`, as the document does. The law of an array is
proved by functional induction over the loop of its reader, with the step of `readArray` as a hypothesis (`Pushes`), and the
`csimp` theorem `fromBytes?_fast` from `parseBytes_of_text`. Measured in the same program against `fromBytes?` as it was (its
definition, which `csimp` does not replace), 7 layouts, 2 rounds:

| | time |
|---|--:|
| `Array Nat`, pretty-printed, of 3 elements; 25- to 30-digit integers | 0.53–0.54, 0.52–0.54, 0.56–0.61; 0.94–0.95 |
| `Array (Array Float)`, exponents up to ±300, of 3 elements | 0.79–0.82, 0.92–0.93, 0.65–0.69 |
| `Array Int` (13 digits; 2 digits), `Array Bool`, `Array (Option Nat)` | 0.86–0.88, 0.59–0.64, 0.44–0.45, 0.57–0.60 |
| `Array String`: ASCII of 7, 33, 200 bytes; accents; Japanese; escapes | 0.80–0.82, 0.81–0.85, 0.90–0.92, 0.81–0.83, 0.83–0.87, 0.87–0.96 |
| `Array (Array String)`, `Array (Option String)`, `List (List Nat)`, `Array (Float × Float)` | 0.72–0.74, 0.78–0.79, 0.66–0.70, 0.74–0.77 |
| records, orders, canada, a record, records read by hand, records with errors | 0.99–1.01 |
| 3 records (1.6 µs) | 1.02–1.03 |

Derived structures give up at their first character, so canada and the records gain nothing until stage 2; three records take 30 to
50 ns more, the price of the attempt.

**Worse:** a text with an error that the reader from the text reaches is read twice, first by it and then by way of the index, which
reports the error. Measured after a review, in one layout (time with the reader from the text ÷ time without):

| text with an error | time |
|---|--:|
| a single `Nat`, `Int`, `Float`, `String` or `Bool` of the wrong type, or `-5`, `1.5`, `01` as `Nat` | 1.25–1.45 |
| a lone surrogate in a string, without the option to replace it | 1.48 |
| an array of up to 9 numbers with an error at the first or the last element | 1.15–1.16 |
| an array of 100,000 numbers with an error at the last one; with a lone surrogate in the last of 100,000 strings | 1.36; 1.63 |

Text after the value (`[1,2,3] x`, also after 100,000 numbers) was 1.45 to 1.98 times as slow; it is now 1.00 to 1.21, since the
reader from the text runs only if the last byte that is not white space can end the value (`Internal.endsLike`: `]` for an array, `}`
for an object, `"` for a string). A `Float` written as `"Infinity"` was read twice too (1.41 alone, 1.68 at the end of 100,000
floats); the reader from the text now takes the three strings: 0.86 and 0.70. The test of the end costs a few nanoseconds: documents of
a single scalar take 0.74 to 0.85 of the time, 0.73 to 0.80 before. The values were compared with those of the old definition on the test corpora, the examples,
the inputs of the trial and 20,000 random texts (seed 77), with all the types above: no difference, as the theorem says.

*Stage 2, done.* `JsonLib.Internal.FromFields` (1,180 lines: 360 of definitions and statements, 820 of proofs) and about 250 lines
of meta code in the deriving handler, which generates for each structure that is not recursive the reader from the text and the
proof of its law, in parts of 8 fields as the reader from the index has them; no proof is written for a type. Unknown members took
about 400 of these lines. The reader differs from the plan above: it goes through the members in the order of the fields, not of the
text, and needs no accumulator. It knows the next member: where its value begins and the place of its name among the names of the
fields, or that the object ends. If that is the field, its value is read, and the member after it found; otherwise the field is absent
and takes its default, or the reader gives up. An absent field costs a comparison. An object that ends at once gives the result with
every field absent, which is computed once for the type, without a step for each field. The next member is found by `nextMember`: it skips
members whose names, without escapes, are of no field (not for `json_strict`), whatever their values (`skipFrom` takes the steps of
`go` without entries, for at most 1,023 arrays and objects inside each other), and looks for the name from the field on, length
first. After a value, the name of the next field, or the end of the object, is tried first without a search. So members out of order,
repeated names and names with escapes make the reader give up, and the whole text is read by way of the index; so does a field of a
type without a reader from the text (alternatives: stage 3). Names of `json_names` that need escapes never take this way, and the
fields are read in the order of the reader from the index, in which a field whose default depends on later fields comes after them;
written in the order of the declaration, such a type gains nothing. The law is composed field by field as the reader is: `RestLaw` says
what the rest of the reader from a field on does at the next member (`Next`), `fieldLaw` and `closeLaw` add a field and the end, and
`objectLaw` concludes with `Doc.Node.entries`. Where the names of the fields are distinct (`distinctNames`, a constant for each type),
the members read (`ReadMembers`: names of fields in increasing order, and unknown ones) give the slots that `entries` computes, so `fieldAt` gives the values read and the defaults. Measured as stage 1, 7 layouts, 2 rounds:

| | time |
|---|--:|
| records; pretty-printed; with `email` absent; with names and tags in other scripts, escaped | 0.59–0.61, 0.62–0.64, 0.60–0.62, 0.73–0.75 |
| records with an unknown member; with three, some nested; with two, nested up to 6 levels deep; an unknown member each | 0.62–0.65, 0.68–0.70, 0.65–0.68, 0.71–0.74 |
| canada; 100-field records | 0.75–0.81; 0.71–0.73 |
| a record (0.57 µs), the same with an unknown member; 3 records (1.55 µs); an order with unknown members (3.0 µs); a 100-field record | 0.58–0.61, 0.62–0.64; 0.53–0.56; 0.62–0.65; 0.67–0.69 |
| 30 `Option Nat` fields: all `null`; half of them absent; only the last present | 0.53–0.55; 0.74–0.75; 0.72–0.92 |
| 2 MB of `{}` for 10, 30, 60, 100 `Option Nat` fields | 0.23–0.24, 0.12–0.13, 0.07, 0.03 |
| the same, only the first field present; the first and the middle one | 0.53–0.55, 0.66–0.69, 0.83–0.87, 0.80–0.82; 0.63–0.69, 0.59–0.75, 0.79–0.82, 0.82–0.86 |
| 30 `Nat` fields, each followed by an unknown member; an unknown member after every fifth | 0.87–0.95; 0.74–0.78 |
| a long name with unknown names of the same length; names that are prefixes of each other, with unknown ones | 0.78–0.81; 0.59–0.63 |
| orders, products, events; records, orders and products with members shuffled or reversed; records read by hand | 1.00 |
| `Array Nat` | 0.54–0.55 |

Three records took 1.02 to 1.03 of the time after stage 1; now 0.53 to 0.56. Orders and products gain nothing: 29 % of the orders
and 5 % of the products have an object with members out of order, mostly in the items, and the first comes early. Events have
alternatives. Members out of order were tried in a stage of their own, 2b, and left ([below](#t5-stage-2b-members-out-of-order-measured-and-left-109)). A first version of this stage compared the name of the
next member with each field, and searched the names again for each absent field: 30 optional fields of which only the last is
present took 15 times as long as before, half of them absent 1.5, and unknown members between fields 1.3. The 100-field records
gained more with it (0.66–0.67; one record 0.62–0.64): now each field also carries and compares the place of the next member.

**Worse:**

| | time |
|---|--:|
| an order of 818 bytes whose last two members are swapped (3.06 µs before) | 1.66–1.69 |
| 2 MB of records, only the last with two members swapped; the one in the middle | 1.58–1.62; 1.29–1.31 |
| 2 MB of objects with a field `Option Json` (no reader from the text), `null` but in the last object; in the middle one | 1.50–1.54; 1.24–1.26 |
| 2 MB of records with an error of type at the end (10.0 ms before) | 1.52–1.54 |
| the same with an error of syntax at the end (3.4 ms before: the index stops at the error and reads no field) | 2.51–2.57 |
| the same with an error at the start | 1.00 |

The reader from the text reads up to the place where it gives up, and the index then reads the whole text: a give-up late in the
text costs up to about 1.7, whatever its size. An empty object took 1.22 to 1.25 for 30 fields when each absent field was a step
of the reader (a review measured 0.94 to 0.97 for 10 fields and 1.43 to 1.48 for 60); it now gives the defaults at once. Objects
with one or two fields present and the others absent still take a step for each field, so they gain less with more fields (0.54
for 10, about 0.8 from 60 on), but no loss was measured. The values were
compared with those of the old definition on the test corpora with all the types of the harness, on the 20,000 random texts of stage 1
and on 4,000 texts of records with unknown members of random values, a third of them with an error (seed 2026), and in the
harness of the review (derived structures of every kind, mutated, with 7 sets of options; and its chosen cases), run again by the
author with more seeds: 896,322 comparisons, no difference. Tests check that the reader from the text reads, rather than gives up, for defaults, `json_names`, `json_strict`,
inherited fields, a generic structure and 20 fields in parts.

*Stage 3, types with alternatives, done.* `JsonLib.Internal.FromVariants` (236 lines) and about 125 lines of meta code; recursive
types are left for a step of their own. A derived inductive type that is not a structure and not recursive has a reader from the
text (`variantText`): a string is looked up, without escapes, among the names of the constructors without arguments; an object
with one member among those of the constructors with arguments, by `nextMember` as in stage 2, and its value is read by the reader of
that constructor, after which the object has to end. A constructor whose arguments have names is read as a structure is (the plan of
stage 2 for its fields, in parts, with the same law); one with a single argument by the reader of its type (`TextReader.map`); one with
several arguments without names, written as an array, gives up. The law (`variantLaw`) is that of `Doc.Node.variant`: for a string the
place of its name, for an object the slots of `entries` with only the member of the constructor. The deriving handler proves the
constructors without arguments one by one (`below_succ`) and composes the others with `caseLaw`; no proof is written for a type.
Other names, a second member, names with escapes and members out of order make it give up, as in stage 2. Measured as stage 2, 7
layouts, 2 rounds:

| | time |
|---|--:|
| events, every object with its members in the order of the fields | 0.70–0.71 |
| events as in the benchmark (a tenth of the objects with members out of order, the first early); orders; products | 1.00 |
| records; canada | 0.58–0.62; 0.75–0.80 |

**Worse:** the events in order with an unknown constructor in the last event, 1.58–1.60; 2 MB of constructor strings with an unknown
one at the end, 1.77–1.79 (a review's figure): the reader gives up at the end, and the index reads the whole text, as for structures.
A constructor name is found by a linear search, so with 40 or more constructors a single string near the end gains little (0.90–1.02). `Growth.c` keeps its size (28 MB), since its type with alternatives is recursive.

`ChallengeLib.lean` does not change: the guarantees about typed reading are about `fromBytes?` and `fromString?`, whose definitions stay;
the `csimp` theorem proves that the compiled program gives the same. The interface (`json_lib/api/JsonLib.api`) changes only in
stage 1, by the new field of `FromJson`; everything else is under `JsonLib.Internal`.

#### T5 stage 2b: members out of order: measured and left (#109)

*The aim.* Objects whose members are not in the order of the fields are read from the text instead of giving up to the index. 29 % of
the orders and 5 % of the products have such an object. Four designs were built, proved and measured, against `fromBytes?` of stage 2
(#107) in the 7 layouts of `bench.py placement`; none was kept, and #107's behaviour stands. Figures are time against the old definition.

| design | best | worst | why it was left |
|---|---|---|---|
| A second pass after the reader in order gives up, nesting bounded by 2 | orders 0.74–0.76, products 0.75–0.76 | nested structures, leaves with two members swapped: 3 to 6.4; flat records with two swapped: 1.39–1.44 | each level reads its inside again |
| No guessing: switch to positions at the first later field | nested cases about 1.2 | orders 0.93; many absent fields 1.5–3.5 | input in field order pays for a check |
| A check of the rest of the object before a field is taken as absent (#109 as closed) | products 0.73–0.75; records with members swapped 0.60–0.63 | 1.25–1.33 on the earlier inputs; sparse objects 1.06–1.24 (0.75 on #107); an absent optional field at each level, in field order: 1.44–1.48 at 3 levels, 2.13–2.20 at 6 (field present: 0.52–0.55); an absent optional field before a big string 1.27–1.34 | cost grows with depth; compile time (below) |
| Guessing absent with no check, for scalar fields only | | retry from the guessed field: in-order 100-field records 1.52; the whole object read again: sorted keys 1.65, nested input 1.83–1.93 | a retry breaks tail calls, or compounds with depth |

The first design needed a bound on nesting, because each level reads what is inside it again. The third was the final #109: the
rest of the object is scanned once (`scanMembers`, skipping values with `skipFrom`) and the values are then read at the positions
found. Its worst cases grow with the depth, though not exponentially. The CI growth test went from about 8 to 19 minutes: the C
generated for the derived types of its harness grew from 28 to 49 MB, and clang took 909 s against 291 s. The reading at
positions needs a part at every field; with parts of 8 fields the C was 75 MB.

*What was found.*

* Input in field order must guess an absent field with no check, as #107 does: any check costs the inputs that are in order, and
  more with depth.
* A retry from the guessed field breaks tail calls.
* A retry of the whole object compounds with depth.
* So a late member of a guessed field must give up to the index for the whole text, which is #107's behaviour: up to about 1.7 for
  a late give-up, up to 2.6 for an error.
* What would remain is a switch only for fields without a default, with a scan that never skips structured values. It still needs
  the reading at positions, and its code size is the compile-time problem.
* A smaller reading at positions would need laws that allow earlier fields to be read again: a redesign of the laws.

*Where the code is.* PR #109 on GitHub, branch `t5-stage2b` (closed, not merged). In a local clone, the branches
`t5-stage2b-fix` (head d9f7d17) and `t5-stage2b-trial-flat-guess`.

### V1. Values looked up in the document

`Doc` was already one array of bytes and an index, with a proof that the index describes the text. Most of what is needed to read
values from it without a tree was there: `get?`, `at?`, `find?`, the folds and `for` loops, the readers of strings and numbers, and
`toJson` for a part. This step adds what was missing:

* *Proofs that a document gives what the tree gives* (`JsonLibVerif/Navigate.lean`, guarantee `node_child_tree`). The tree of a
  node is one for what it says (`ReadOptions.Gives`). `get?`, `at?` and `find?` lead to a node whose tree is `==` to what
  `Json.get?`, `Json.at?` and `Json.find?` give, or to none where the tree has none. Where the tree has none the document may give an
  error instead; for `get?` and `at?` only if the tree is no object or no array (`Says.get?_error`, `Says.at?_error`). Repeated names
  are chosen as the options say, on both sides. The same for the elements of an array, and for `str?`, `num?`, `bool?` and `isNull`,
  which give exactly what stands in the tree. The `size` of an array is that of the tree; for an object it counts the members as they
  are written, so with repeated names it is more than the tree has (`{"a":1,"a":2,"b":3}`: 3, the tree 2). `==` (the same JSON value), not `=`: the proofs go through
  the meaning of the text, and `=` would need one more step, from the same meaning and the same order of members to equal trees.
* *Paths written as they are*: `d.root.find? #["statuses", 0, "user"]`, by coercions from `String` and `Nat` and numerals for
  `PathSegment`.
* *`size`*: the number of elements, or of members as they are written.
* *`get?` as it is compiled* (`get?_fast`, `csimp`): the loop of `slotOf`, without an object for each member; on an error the old
  loop runs. With `keepFirst` it stops at the first member with the name (also for `field`, which the derived readers use).

The idea of looking values up in the index without a tree is that of the On-Demand interface of simdjson
([ondemand_design.md](https://github.com/simdjson/simdjson/blob/master/doc/ondemand_design.md)); no code is taken from it (CREDITS.md).

Parse and look up a few values deep in a file, against the same through `Json.parseBytes` and `Json.find?`, best of 15 runs, one fast
core, µs, with `get?_fast`, measured on top of E2 and S6. Without `get?_fast` the figures were the same within 3 %, except the deep
text (91) and the object of 200,000 names (4120 / 3765): `get?_fast` gains little, as the time is mostly that of `Doc.parse`. Rows
marked * are from the first run, before E2 and S6.

| | document | tree | gain |
|---|--:|--:|--:|
| twitter, 3 values | 343 | 1118 | 3.3 |
| citm_catalog, 2 | 707 | 1526 | 2.2 |
| canada, 2 | 1495 | 5062 | 3.4 |
| github_events, 2 | 28 | 119 | 4.3 |
| size_10MB, 2 | 12651 | 38475 | 3.0 |
| missing names in twitter | 348 | 1114 | 3.2 |
| missing names in citm_catalog, size_10MB, records * | | | 2.2 to 3.5 |
| 1,500 levels of objects and arrays, the value at the bottom | 77 | 150 | 1.9 |
| one object of 200,000 names, the last one / a missing one | 4134 / 3726 | 76923 / 77036 | 19 / 21 |
| 1,000,000 numbers, the last one (`at?` passes all) * | 7354 | 16969 | 2.3 |
| 100,000 small objects, a string in the last | 3860 | 11641 | 3.0 |
| 100,000 members all named "a" / 1,000 names 100 times each | 2108 / 2108 | 4003 / 11162 | 1.9 / 5.3 |
| records made with another seed | 12526 | 38136 | 3.0 |
| orders and events made with another seed * | | | 3.3 to 4.3 |

*Each lookup on its own* is slower in a document than in a tree: the text is parsed once, then each path is looked up 1000 times
(ns for one lookup, best of 7):

| | document | tree |
|---|--:|--:|
| twitter `statuses/99/user/screen_name` / `search_metadata/max_id_str` | 878 / 177 | 80 / 52 |
| citm_catalog `venueNames/PLEYEL_PLEYEL` / `performances/200/…/areaId` | 186 / 895 | 63 / 107 |
| canada `features/0/geometry/coordinates/479/0/1` | 1851 | 106 |
| github_events `25/actor/login` | 266 | 59 |
| size_10MB `50000/name` / `97000/score` | 242,351 / 469,646 | 50 / 68 |
| the object of 200,000 names, the last name | 1,791,123 | 554,564 |

`get?` goes through every member of an object, since with the default `keepLast` a later member of the same name would count, and
`at? i` passes the `i` elements before (2.5 ns for each number, about 5 for each object). So a document is the choice for a few
lookups in a text, and a tree for many: the break-even is where the time saved in parsing is used up, about 950 lookups like the
first of twitter, 1,000 in citm_catalog, 2,000 in canada, 450 in github_events, and 55 to 110 far into the array of size_10MB. Whoever
looks up many elements of one large array takes `elems?` once.

*`keepFirst` stops at the first member with the name*: twitter `statuses/99/user/screen_name` 878 → 534 ns, `search_metadata/max_id_str`
177 → 133 ns, github_events 266 → 215 ns, the object of 100,000 members named "a" 881 µs → 54 ns, 1,000 names 100 times each
848 → 8.5 µs. With `keepLast` the figures are the same as before within 3 %, and the parse too.

*Could a document know that an object has no repeated names*, so that `keepLast` could stop too? With `.reject` it knows, as the parse
refuses repeated names, but to use that `slotOf` would need the proof that the index of such a document has distinct names in each
object, which is in `json_lib_verif`, not in the library; this is left. With `keepLast` the parse would have to check the names, and
that costs what `.reject` costs now: twitter 341 → 1836 µs, citm_catalog 709 → 2451, canada 1497 → 2206, size_10MB 12.0 → 54.0 ms,
as much as a tree. So it is not done.

*On an error the compiled `get?` is a little slower*, as the old loop runs after the new one: a name looked up in what is no object
19 → 22 ns, a repeated name with `keepAll` 72 → 93 ns (figures of the review).

The paths: twitter `statuses/99/user/screen_name`, `search_metadata/max_id_str`, `statuses/50/retweet_count`; citm_catalog
`venueNames/PLEYEL_PLEYEL`, `performances/200/seatCategories/0/areas/0/areaId`; canada `features/0/geometry/coordinates/479/0/1`,
`type`; github_events `25/actor/login`, `29/repo/name`; size_10MB `50000/name`, `97000/score`; missing: `statuses/99/user/nope` and
`nope`, `venueNames/NOPE`, `50000/nope` and `97000/tags/9`. The texts outside the benchmark data: `{"a":[` 1,500 times, then
`{"x":"bottom"}` (path `a/0/…/x`); one object with the names `k000000` to `k199999`; an array of the numbers `i % 1000` for `i` below
1,000,000; 100,000 objects `{"i":i,"s":"vi"}`; one object of 100,000 members `"a":i`, and one of 100,000 members `"n(i % 1000)":i`;
`records`, `orders` and `events` of `bench/suite/generate.py` with `random.Random("doc-nav seed 2")`, records of 10 MB without copies.
The lookup reads the strings with `str?` and the numbers with `float?`; the tree side matches `.str` and `.num`.

Peak of memory above that of the start, kB (steps of 2 MB): size_10MB 12,292 against 45,068, canada 2,048 against 14,336, the object of
200,000 names 4,100 against 30,732, the 1,000,000 numbers 8,196 against 30,728; files below 2 MB stay at 2,048 in both.

Against the reference run of 2026-12-17 (other pointers, another harness, in which our document took about twice as long as here):
simdjson On-Demand looks up in twitter, citm_catalog and size_10MB in 74, 186 and 1655 µs, yyjson in 167, 456 and 7823. The document
is still 4 to 7 times slower than simdjson and 1.6 to 2 times slower than yyjson.

**Worse:**
* *A walk through all values*, adding up numbers and the lengths of strings and names, takes 1.15 to 1.35 times as long through the
  document as through the tree (size_10MB 58.8 against 45.4 ms, citm_catalog 2.43 against 1.82 ms), as fast on canada, github_events
  and deep texts, and less only where the tree is slow to build (the object of 200,000 names: 14 against 77 ms). With 100,000 members
  of one name the document takes 1.5 times as long, as it goes through all of them and the tree keeps one. The cause is measured: every name is decoded again,
  while the tree shares names through its cache. Without decoding names the walk of size_10MB takes 42 ms. A cache of names in
  member iteration would close the gap; tried and left out in [V2](#v2-walking-a-document-members-without-a-search-tree), which
  makes the walk through `members?` faster instead.
* *Each lookup* is slower than in a tree, and `at? i` passes over the `i` elements before; see above.
* `str?` copies the string, twice (into a byte array, then into the `String`): a `String` owns its bytes, so it cannot point into the
  document without C.

### S9. Strings of `Doc.toJson` and of `.reject` are checked once

S8 left out two readers of strings that call `string?` directly, so that its `csimp` does not reach them: the tree of a node
(`Doc.Node.toJson`, its string values in `scalar` and its names in `buildFrom`), and the search for a repeated name with `.reject`
(`repeatedName?`, which `Doc.parse` runs with that option). Each of their strings was checked for UTF-8 a second time. Trees read with
an option that `direct` does not take (`.reject` for names or lone surrogates, limits, a byte order mark to skip) go this way, and so
does `toJson` of any node.

Now the facts about the index of S8 (`go_strings`, `index_strings`) are in a module of their own, `JsonLib.Internal.Ends`, which `Doc`
imports, with `checkedString? a replace t hs p`: `string?` for the entry `p`, which copies a string without escapes with `scanned?`
of S6 if the entry is a string, and its theorem `checkedString?_eq`. `scalar` and `buildFrom` call it, with the proof that comes with
every document (`index_strings d.small d.valid`); two proofs in `DirectProof.lean` and two in `json_lib_verif` (`Build.lean`) take one
rewrite more. `repeatedName?` has no document, only bytes and an index, so it stays as it is, and `Doc.parseFrom` is compiled (marked
`csimp`) as `Internal.parseFromChecked`, which has the proof from the index it has just made and passes it to copies of `objection?`,
`refused?` and `repeatedName?` that take it (`objectionChecked?` and so on, each proved equal to the original). About 110 new lines,
most of them these copies; the rest of `Ends` moved from `Checked`.

Time, master (ba8c4fd) against this change, with `bench.py placement` (7 layouts of each build: 0, 16, 32 and 48 bytes in front of the
library, and 1040, 2096 and 3632 bytes in front of the changed modules; median of 3 processes for each). The driver is that of
`bench/drivers/lean/new`, with three tasks changed for this, as no task of the suite calls these functions: `toJson` is
`Doc.parseBytes` and then `toJson` of the root; `.reject` trees is `Json.parseBytes` with `repeatedNames := .reject` (which is
`Doc.parse` with `repeatedName?`, then `toJson`); `.reject` documents is `Doc.parseBytes` with that option. Ranges are of new against base
over all layouts:

| | `toJson` | `.reject` trees | `.reject` documents |
|---|--:|--:|--:|
| twitter | 0.93 to 0.95 | 0.96 to 0.98 | placement (0.98 to 1.01) |
| strings_non_ascii, texts_french | 0.53 to 0.58 | 0.53 to 0.59 | placement |
| citm_catalog, canada, records, texts_short | placement (0.92 to 1.05) | placement (0.94 to 1.05) | placement (0.92 to 1.06) |
| strings of 40 characters with one `é`; 10 Japanese characters | 0.45 to 0.47; 0.65 to 0.73 | 0.46 to 0.48; 0.67 to 0.72 | placement |
| ASCII strings of 7 and 200 bytes | 0.93 to 1.00, 0.93 to 0.96 | 0.93 to 1.00, 0.93 to 0.95 | placement |
| ASCII strings of 1, 16 and 33 bytes | placement (0.93 to 1.08) | placement | placement |
| objects of 8 names with an `é`; names in Japanese | 0.87 to 0.93; 0.86 to 0.92 | 0.88 to 0.92; 0.87 to 0.91 | 0.89 to 0.95; 0.89 to 0.94 |
| objects of 4 names of 100 bytes | 0.96 to 1.00 | 0.94 to 0.98 | 0.95 to 0.99 |
| short names, 12-name records, one object of 100,000 names, 1,000 levels of objects | placement (0.96 to 1.04) | placement | placement |
| 20 small objects (0.9 KB); one record (85 bytes) | 0.93 to 0.97; placement | 0.95 to 0.98; placement | placement |
| strings with an escape; names with an escape | placement (0.98 to 1.06) | placement (0.98 to 1.05) | placement (0.96 to 1.06) |

"0.93 to 0.95" means faster in every layout. With `.reject`, most of the time of `Doc.parse` is the search tree of names (`NameSet`),
so for ASCII names the check of UTF-8, which S2 made short, was little of it.

**Worse, possibly:** strings and names with an escape go through one test more (the kind of the entry) before they are decoded as
before. Layout by layout (the same padding in both builds) they take 1.00 to 1.04 of the time: strings of 40 characters with an escape
read by `toJson` 1.00 to 1.04, names with an escape in `.reject` documents 1.01 to 1.04 and trees 1.00 to 1.04. Over all layouts it is
placement. Nothing else measured is slower in most layouts.

### V2. Walking a document: `members?` without a search tree

V1 found a walk through all values of a document 1.15 to 1.35 times as slow as through a tree. Measured again on top of S9 (the driver
of the suite with the walk of `read-use`, and a program of its own for the parts), parse and walk against `Json.parseBytes` and the same
walk of the tree, lower quartile of 15 runs:

| | tree | document, `foldMembers` | names not read | `allMembers?` | `members?` | `members?`, this change |
|---|--:|--:|--:|--:|--:|--:|
| twitter | 1.09 ms | 1.34 | 0.91 | 1.50 | 2.38 | 1.58 |
| citm_catalog | 1.62 ms | 1.54 | 0.97 | 1.81 | 2.27 | 1.92 |
| canada | 5.61 ms | 1.06 | 1.06 | 1.06 | 1.06 | 1.10 |
| records | 7.76 ms | 1.55 | 1.06 | 1.73 | 2.24 | 1.80 |
| size_10MB | 41.6 ms | 1.45 | 1.00 | 1.63 | 2.11 | 1.65 |

(the document columns relative to the tree; "names not read" is `foldMembers` with only the length of each name taken; the last
column is from another run of the same program, whose tree took within 2 % of the first). Where the time goes:

* *`foldMembers`*: reading the names. With them not read (only their length taken), the walk takes the time of the tree. Each name is
  a new `String`, made with two copies and two objects (`ByteArray.extract`, then `String.fromUTF8`): 32 to 36 ns for each. The tree shares
  names through its tables (E3), so it makes few. S8 already reads names without a second check of UTF-8 wherever `str?` is compiled
  after `JsonLib.Internal.Checked`, which a program that imports `JsonLib` is, so S9 changes nothing here: the walk with
  `foldMembers` (the task `read-use` of the suite) takes 0.96 to 1.03 of the time of ba8c4fd after S9 and this change, on twitter,
  citm_catalog, records and size_100KB, all placement.
* *`members?`*: besides the names, a search tree of the names (`Std.TreeMap String Nat`) for every object, though nearly all objects
  have distinct names. This step removes it.

Now `members?` is compiled (marked `csimp`) as `Internal.membersFast?`, in three ways:

* an empty object gives `#[]` at once;
* a small object (at most 32 entries inside, so at most 16 members) is gone through once, and the place of each name is found by a
  scan of the names so far (`scanMember`, `scanPut`) instead of a search tree; this compares the same pairs as the check of distinct
  names would, and a repeated name costs nothing more;
* a larger object: the names and members are read in one pass (`collectMember`), and if the names are surely distinct
  (`surelyDistinct`: all pairs for up to 16 names, else the table of hash values of N3), the members are the result as they stand.
  Otherwise the search tree is made from the names already read (`Distinct.putName`, `Distinct.put` without reading the name), so no
  name is read twice.

The proof (`members?_fast`; with the new functions 250 lines in `Members.lean`): `foldMembersFrom` is a fold over a list of entries
(`memberSlots`); the scan finds each name where the search tree finds it (`scanMember_eq`); the names collected give the same search
tree as `members?` (`collect_put`); and with distinct names no search finds an earlier name (`putName_distinct`). No definition and
no proof elsewhere changes.

Time of the walk with `members?` (parse, then every value, names from `members?`), S9 (fa616e2) against this change, with `bench.py
placement` (7 layouts of each build: 0, 16, 32 and 48 bytes in front of the library, 1040, 2096 and 3632 bytes in front of
`Members`); the driver is that of `bench/drivers/lean/new` with `members?` in place of `foldMembers` in the walk:

| | time | verdict |
|---|--:|---|
| twitter, github_events | 0.67 to 0.70, 0.74 to 0.76 | faster in every layout |
| citm_catalog, records, size_100KB | 0.85 to 0.90, 0.80 to 0.82, 0.79 to 0.82 | faster in every layout |
| small_containers | 0.95 to 0.98 | faster in every layout |
| canada (few objects), texts_short (arrays of strings) | 0.97 to 1.03 | placement |
| `[{},{},…]` | 0.90 to 0.96 | faster in every layout |
| objects of 1 name; `{"a":{"b":{}}}` repeated | 0.99 to 1.06, 0.99 to 1.08 | placement |
| objects of 2 names, both the same | 0.97 to 1.03 | placement |
| objects of 2, 16, 17, 40 names | 0.88 to 0.91, 0.64 to 0.67, 0.61 to 0.63, 0.50 to 0.52 | faster in every layout |
| objects of 8 and of 16 names, the last repeating the first | 0.74 to 0.77, 0.65 to 0.68 | faster in every layout |
| one object of 100,000 names | 0.23 | faster in every layout |
| 1,000 levels of objects of 2 names | 0.92 to 0.94 | faster in every layout |
| 20 small objects (0.9 KB); one record (85 bytes) | 0.82 to 0.88, 0.85 to 0.88 | faster in every layout |
| objects of 41 names, the last repeating the first | 1.13 to 1.18 | **slower in every layout** |
| objects of 17 names, the last repeating the first (34 entries, just above the scan) | 1.18 to 1.21 | **slower in every layout** |
| 9 members with values `{"x":1}`, one name repeated (36 entries) | 1.12 to 1.14 | **slower in every layout** |
| objects of 17, 40, 64 names on the same slot of the table of N3 | 1.23 to 1.27, 1.14 to 1.18, 1.12 to 1.16 | **slower in every layout** |
| 300 objects of 3,000 names on the same slots | 1.04 to 1.07 | **slower in every layout** |

(The first run, S9 against 822016a, also had objects of 8 names with an `é`, with an escape, and of 4 names of 100 bytes: 0.71 to 0.86.)

**Worse:**

* Objects of more than 32 entries inside (more than 16 members, or fewer whose values are arrays or objects) with a repeated name:
  1.12 to 1.21. There is a step at the limit of the scan: a repeated name takes 0.63 to 0.67 of the time in an object of 16 members,
  and 1.18 to 1.21 in one of 17 (both measured in the review). The names are read and collected, the check of distinct names fails, and the search tree is made as before, from the
  names already read. The same trade as in N3, where such objects take 1.11 times as long.
* Names chosen to fall on the same slot of the table of N3 (the same low 8 bits of `hash k >>> 2`): objects of 17 names 1.23 to 1.27,
  of 40 names 1.14 to 1.18, of 64 names 1.12 to 1.16, 300 objects of 3,000 names 1.04 to 1.07. The budget of the table is spent, then
  the search tree is made after the work is done. The cost is bounded (at most the table plus the old search tree), not quadratic;
  N3 has the same attack at 1.07 to 1.12.

Earlier versions of this change: with `Names.distinctKeys` as the check (which on a repetition runs its own search trees) and
`members?` again from the start, objects of 8 and of 41 names with a repeated name took 1.45 and 2.26; with the table alone and
`members?` again, 1.45 and 1.33; with the search tree from the names already read, 1.13 to 1.17. With the check for every object,
`[{},{},…]` took 1.24 to 1.42, objects of 2 names both the same 1.22 to 1.29, `{"a":{"b":{}}}` repeated 1.03 to 1.14, and a repeat in
16 names 1.09 to 1.13; the shortcut for an empty object and the scan for small objects turned these into gains or placement.

**Tried and left out: a cache of names in the document.** For `foldMembers` the names would have to be shared as in a tree. `str?` is a
function of the node alone, and a walk calls `foldMembers` once for each object, so the cache would have to live in the `Doc`: a new
field, such as a table of 256 names made lazily (a `Thunk`) from the first names of the text, consulted by `str?` with the length and the
first and last byte, as `Cache.slot` does for trees. A quick version without proof, with the table passed by hand, gave for the walk
with `foldMembers`: records and size_10MB 0.77 to 0.81 of the time, twitter 0.88 to 0.91, citm_catalog 1.00 (its names are mostly
numbers, each once), but one object of 100,000 names `k000000` to `k099999` 1.19 to 1.21, as they fall on 10 slots of the table and
every miss compares 7 bytes, and small texts pay for making the table. It would change the structure `Doc` (its constructor is part of the interface), make `str?` of every string
pay a test, and lose on objects with many similar names. Not done. Decoding names straight from the index for ASCII names, as S2
did for the check, has nothing left to gain since S8: what remains is making the `String`, and a `String` cannot share the bytes of the
document without C.

### L3. JSON Lines read by several tasks

`LineReader.readParallel a f o tasks` reads a whole text in memory. It cuts the text into up to `tasks` pieces (8 by default) of about
the same size, each ending after the first byte 0x0A at or after its last byte of `size / tasks` (`Internal.cuts`), and each piece is read by a task (`Internal.readRange`), which applies `f`
to the number and the result of each line. First a task for each piece counts its bytes 0x0A (`Internal.newlines`, with `lineEnd`, 16
bytes at a time), so that each piece knows the number of its first line. The results are put together in order. Below 256 KB for each
task fewer tasks are used, and below 512 KB none. Each piece, and the count of its lines, has an operating system thread of its own;
the number of pieces is limited by `tasks` and by the size only, not by the cores (`tasks := 100000` on 100 MB started about 800
threads), and calls at the same time start their own. Memory grows with the number of tasks, since the lines read at the same time
each need theirs: 239 MB with 8 tasks and 349 MB with 64 for 100 MB of lines of 100 bytes.

Review found that the search for the end of a piece began at byte `i + step`; if that byte began a line, a whole further line joined
the piece. With 4 lines of 64 MiB, `tasks := 4` gave 2 pieces (518 to 528 MB/s), against 917 with 5. It begins now at
`i + step - 1`: 4 lines of 64 MB each ending in 0x0A give 2333 MB/s with 4 tasks and 2359 with 5 (793 with one). Lines of 100 bytes are unchanged (documents_1M, 8 tasks: 2112 MB/s).

The proof (`readParallel_eq`, about 200 lines in `JsonLibVerif/Lines.lean`, the guarantee `lines_parallel`): the result is
`(read [a] o).map fun (n, r) => f n r`. A text cut after 0x0A has the lines of the first part, then those of the second, numbered on by the
number of bytes 0x0A of the first (`splitLines_newline`, `results_cut`, `length_splitLines`); an empty line gives nothing (`result?_nil`),
so a piece that ends after 0x0A has the same results as the lines that end in it. The semantics of `Task.spawn` and `Task.get` in Lean is
pure, so nothing else is needed. A byte order mark is skipped in line 1 only, which is in the first piece; a line end inside a string
cannot occur, as JSON strings have no raw 0x0A, and a line of whitespace and CR is skipped wherever it lies.

Three things were found while measuring:

* *The pool of tasks.* In Lean v4.37.0 a worker that has finished a task is counted as idle until it takes the next one; so if the program
  has run one task before, tasks spawned one after the other all go to that one worker, and run one after the other (8 tasks: no
  gain at all). The tasks have threads of their own (`Task.Priority.dedicated`); that costs a few microseconds for each.
* *Shared options.* The options are shared by all tasks, so their reference counts, and those of the limits inside, are changed by atomic
  instructions, from all threads, for every line: with options made at run time, 8 tasks gave 1.9 times instead of 5.6. Each task now
  reads with a copy of its own (`Internal.copyOptions`).
* *Results shared by threads.* What a task gives is marked as shared by threads, so its reference counts are changed by atomic
  instructions afterwards, and freeing it is slower. A program that keeps the documents (`f := Prod.mk`) and goes through them in one
  thread spends as long on that as on reading: the whole is no faster than one task. So `f` runs inside the tasks, and the guide says to keep
  only what is needed there.
* *Objects that `f` captures* (found in review). They are shared by all tasks like the options were: 100 MB of lines of 100 bytes, with
  `f` reading `tbl[n % 8]!` from an array made at run time, gave 744 MB/s with 8 tasks against 1220 without it. The library cannot copy
  them; the docstring and the guide say to read only scalars from captured objects, or to copy them inside `f`.

Time, i7-12700 (8 performance cores, 4 efficient ones), the best of 5 to 7 rounds, in MB/s of text; `f` keeps a number, which is
summed afterwards; "read" is `LineReader.read [a]` and then `Array.map`:

| | read | 1 task | 2 | 4 | 8 | 12 |
|---|--:|--:|--:|--:|--:|--:|
| documents_100k (10 MB, 100 bytes each) | 387 | 414 | 575 | 1045 | 1713 | |
| documents_1M (100 MB) | 384 | 414 | 727 | 1310 | 2103 | |
| lines_1KB (4 MB) | 673 | 705 | 1092 | 1596 | 2408 | |
| lines_1KB 25 times (105 MB) | 613 | 693 | 1218 | 2307 | 3651 | |
| 1 GB of mixed lines (100 bytes to 100 KB, blank lines, CRLF, errors) | 571 | 763 | 1435 | 2778 | 5096 | 5418 |
| 4 lines of 64 MB (4 pieces at most) | 785 | 792 | 1392 | 2359 | 2255 | |

With the documents kept (`Prod.mk`), and then gone through in the program (in brackets: reading alone):

| | read | 1 task | 2 | 4 | 8 |
|---|--:|--:|--:|--:|--:|
| documents_1M | 355 (451) | 347 | 292 (521) | 354 (761) | 389 (939) |
| lines_1KB | 667 | 663 | 767 | 998 | 1165 |
| lines_1KB 25 times | 603 (684) | 600 | 716 (916) | 996 (1463) | 1201 (1951) |
| 1 GB of mixed lines | 546 (576) | 599 | 867 (975) | 1351 (1631) | 1881 (2473) |

Two tasks lose here, for lines of 100 bytes 0.77 to 0.82 of the speed of `read`: the reading takes 0.87 of the time, but going
through the documents 2.5 times as long. Small texts, with 8 tasks asked for and `f` keeping a number (MB/s; below 512 KB one task):

| | read | 1 task | 8 asked for |
|---|--:|--:|--:|
| 256 KB of lines of 100 bytes / 1 KB | 406 / 671 | 410 / 696 | 410 / 710 |
| 512 KB (2 tasks) | 400 / 683 | 411 / 710 | 487 / 843 |
| 1 MB (4 tasks) | 399 / 687 | 411 / 707 | 868 / 1389 |
| 2 MB (8 tasks) | 401 / 685 | 413 / 702 | 1404 / 2259 |

With 64 KB for each task instead of 256 KB, 128 KB of lines of 1 KB in two tasks took 1.13 times as long as one (626 against
705 MB/s); from 256 KB on two tasks gained.

Peak memory of the process (the text included):

| | read | 1 task | 8 tasks | 8 tasks, `Prod.mk` |
|---|--:|--:|--:|--:|
| documents_1M (104 MB) | 677 MB | 191 MB | 233 MB | 660 MB |
| 1 GB of mixed lines | 3.83 GB | 1.08 GB | 1.16 GB | 3.82 GB |
| 4 lines of 64 MB | 860 MB | 519 MB | 870 MB | 1.10 GB |

`f` is applied as each line is read, so the documents are not all kept, as with `read`. Lines that are read at the same time each need
their memory at once, hence more for 4 long lines.

Varied against over-fitting: lines of 100 bytes, 1 KB and up to 64 MB, mixed lines, 128 KB to 1 GB of text, 1 to 32 tasks, the process
on all cores or on the performance cores only. The results were compared with `LineReader.read` for 1, 2, 3, 8, 13 and 16 tasks on all
files. Not done: reading a file in blocks with several tasks (`Doc.foldLinesOfFile` reads 64 KB at a time); the whole text must be in
memory.

### F4. The other floats with a table of powers of ten

`shortestWord` (F2) takes the floats from 2^(-37) to 2^52. All others went to the search, 170 ns to 9 µs for a number. Now
`zmijFloat?` comes first, by the method of [zmij](https://github.com/vitaut/zmij) (MIT License; the idea only, the code is new). A
table holds the first 128 bits of 617 powers of ten, 10 KB, written out in the source (checked against its
definition, entry by entry, with `decide`: `powersOfTen_eq`). The mantissa times one entry gives the
float in units of a power of ten, with 59 bits after the point, and the entry gives half the distance to the next float. The choice
is the one of F2: a multiple of ten units in the interval, else the nearest unit. The product is short by less than 2^(-58) of a
unit. So where a comparison is closer than that, and for subnormal floats with a mantissa below 128, `zmijFloat?` gives up and the
search decides. So do all floats with the exponent field 2046 or more, from 2^1023 (about 8.99 · 10^307) up: the bounds of
`le_of_multiple` need `e < 971`. An early test sends them to the search at no extra cost; they are about a third of the finite random bit
patterns where `zmijFloat?` gives up. It gives up for 0.2 % of random bit patterns, 0.9 % of the floats in exponents, and for
integers held as floats, many of them exactly half way between two candidates, by binade: none below 2^54, 40 % from 2^54 to
2^56, 28 % from 2^56 to 2^59, 5.6 % from 2^59 to 2^62 (where 64-bit IDs held as doubles are), 1.1 % from 2^62 to 2^66.
Integers from 2^54 to 2^64 are now decided exactly, see [the next subsection](#f4b-integers-from-254-to-264-decided-exactly); above 2^64 the
search still decides. The new code is out of line (`otherFloat?`), so the usual floats do not carry it.
The trial without proof had it inside `append` and lost 3 to 12 % on them.

ns for each number, typed writing / `ofFloat?` alone / canonical text of a tree, the median of two runs of each build on one core,
b51a8d0 against this change:

| | before | after | times |
|---|--:|--:|--:|
| exponents (corpus) | 1496 / 1410 / 1642 | 119 / 63 / 288 | 12.6 / 22 / 5.7 |
| random bit patterns | 2002 / 1875 / 2194 | 124 / 44 / 330 | 16 / 43 / 6.6 |
| above 2^53, up to 10^21 | 479 / 433 / 528 | 75 / 36 / 112 | 6.4 / 12 / 4.7 |
| integers from 2^53 to 2^54 | 173 / 131 / 202 | 65 / 33 / 93 | 2.7 / 4.0 / 2.2 |
| integers from 2^55 to 2^56 | 174 / 133 / 206 | 122 / 87 / 154 | 1.4 / 1.5 / 1.3 |
| powers of ten from 10^(-300) to 10^300 | 1474 / 1409 / 1607 | 100 / 64 / 254 | 15 / 22 / 6.3 |
| 17 digits, exponents from -316 to 300 | 1803 / 1684 / 1964 | 120 / 40 / 293 | 15 / 42 / 6.7 |
| random subnormal floats | 8280 / 8124 / 9348 | 122 / 37 / 1247 | 68 / 220 / 7.5 |
| up to 10^(-9), below 2^(-37) in part | 74 / 26 / 106 | 69 / 22 / 102 | 1.08 |
| canada, decimals_17, unit (F2's range) | 39.4, 44.5, 43.8 | 39.4 to 40.5, 44.6, 43.8 | 1.00 |

`bench.py placement` (typed writing, 7 layouts, 2 or 3 rounds; new time ÷ old time, lowest to highest over the layouts):

| input | new / base | verdict |
|---|--:|---|
| canada | 0.984 to 1.019 | placement; medians 1.002 |
| records | 0.990 to 1.011 | placement; medians 1.001 |
| decimals_17 | 0.985 to 1.022 | placement; medians 1.002 |
| 100,000 floats below 1 (`unit`) | 0.983 to 1.014 | placement; medians 0.996 |
| integers from 2^53 to 2^54 | 0.515 to 0.533 | faster in every layout |
| above 2^53 | 0.148 to 0.153 | faster in every layout |
| exponents | 0.077 to 0.082 | faster in every layout |
| random bit patterns | 0.061 to 0.063 | faster in every layout |
| around 10^(-300) / 10^300 | 0.013 to 0.014 | faster in every layout |

Exactness: the result equals that of the search for 18.8 million random doubles in six families (random bits; 2^(-40) to
2^55; subnormal; short decimals and their neighbours; few bits), for every exponent with seven mantissas, for powers of ten
±2 ulps and for the corpora; the written text of the corpora is byte for byte the same.

Worse: the floats where `zmijFloat?` gives up pay for the attempt before the search, 15 to 30 ns. Integers from 2^55 to 2^56
where it gives up are written in 194 instead of 175 ns (1.11), such floats from the powers of ten, exponents, random bits and
above 2^53 in 523 instead of 495 (1.06), subnormal floats with a mantissa below 128 in 7.49 to 7.57 µs as before. Making the table at
start costs at most 38 µs, measured in the process by building the same lists 200 times (the best time). A first version computed
it there, two times 617 divisions of numbers of up to 1,200 bits, which took 370 µs.

The definition of `ofFloat?` has changed, and its theorems are the same, as for F2: a `csimp` equality would need the proof about
floats inside the library. The proof is about 810 lines (600 to 1,200 were estimated). The errors of the table are bounded in natural
numbers: the entry is `⌊p · 2^(124+h) / S⌋`, and the bounds of F2's `multiple_iff`, split in two, are shown for the units of
`2^(e-2) / 10^k`. The table and the choice of `k` and `h` are checked by `decide` for every exponent, in about one second.

#### F4b. Integers from 2^54 to 2^64 decided exactly

`zmijFloat?` gives up where its product is within 2^(-58) of a unit, and for an integer held as a float the product is exact, so the
comparisons are ties: the integer is on the edge of the interval of the float, or half way between two candidates. The idea that these
could be decided exactly was in F4 (only for 10^0, where the entry of the table is 2^127). `integerFloat?` does it for every integer from
2^54 to 2^64, with no table. The float is `N = m · 2^E` with E from 2 to 11, held in a word. The integers that are rounded to it are those
from `lo = N - B` to `hi = N + H`, where `H = 2^(E-1)` and `B` is `H` or, for `m = 2^52`, `H / 2`; the ends belong to the interval
if `m` is even (rounding half way takes the even float) and not if it is odd. With `u = 10^k`, where `10^k ≤ 2^E < 10^(k+1)` (k from 0 to 3),
the interval holds at most one multiple of `10 u`, and if it does that is the shortest number; else the multiple of `u` nearest to `N` is
taken if it is in the interval; else the search decides. `integerFloat?` is called by `otherFloat?` only where `zmijFloat?` has given up,
so the usual floats carry nothing. The same choice as the search was tested on 14,060,000 floats (every binade from 2^27 to 2^76 with
mantissas next to both ends, multiples of powers of ten and their neighbours, random integers up to 2^64, 3 million random bit patterns), with
no difference, and again on 8,460,000 with another seed.

Where the search still decides, by binade (share of the floats), before and after: from 2^54 to 2^56 40 % and 0 %, from 2^56 to 2^59 27.9 % and 0 %,
from 2^59 to 2^62 5.5 % and 0 %, from 2^62 to 2^64 1.1 % and 0 %, from 2^64 to 2^66 1.1 % and 1.1 % (not covered). Integers above 2^64 that are
round numbers (such as multiples of 10^18) go to the search as before, 460 ns each.

ns for each number, typed writing / `ofFloat?` alone, the median of two runs of each build on one core (100,000 floats for each line, best of 15):

| | before | after | times |
|---|--:|--:|--:|
| 2^54 to 2^55 | 124 / 88.6 | 71 / 39.4 | 1.7 / 2.2 |
| 2^55 to 2^56 | 127 / 90.3 | 73 / 41.5 | 1.7 / 2.2 |
| 2^56 to 2^59 | 115 / 78.8 | 72 / 38 to 41 | 1.6 / 2.0 |
| 2^59 to 2^62 | 80 to 82 / 45 to 47 | 69 to 71 / 36 to 37.5 | 1.2 / 1.25 |
| 2^62 to 2^64 | 71 and 80 / 37 and 44 | 67 and 70 / 35.4 and 35.6 | 1.07 to 1.15 |
| 2^64 to 2^66 | 81 / 44.5 | 78 / 44.5 | 1.0 |
| 64-bit IDs (below 2^62, below 2^63) | 88, 82 / 49.5, 42.6 | 72, 72 / 37.1, 35.5 | 1.2 / 1.3 to 1.35 |
| round numbers, multiples of 1000 times 10^15 | 178 / 153 | 74 / 52 | 2.4 / 3.0 |
| multiples of 1000 times 10^18 (above 2^64) | 497 / 461 | 496 / 463 | 1.0 |
| random bit patterns, exponents (corpus) | 128, 122 / 44, 64 | 123 to 126, 119 to 121 / 44, 63 | 1.0 |
| canada, decimals_17, 100,000 floats below 1 | 44.6, 49.6, 48.7 / 22.9, 22.5, 22.6 | 44.6, 49.4, 48.9 / 23.2, 22.8, 22.7 | 1.00 |

`bench.py placement` (typed writing, 7 layouts, 3 rounds; new time ÷ old time, lowest to highest over the layouts):

| input | new / base | verdict |
|---|--:|---|
| canada | 0.963 to 1.022 | placement |
| decimals_17 | 0.978 to 1.017 | placement |
| 100,000 floats below 1 | 0.991 to 1.014 | placement |
| exponents | 0.973 to 1.032 | placement |
| 100,000 integers from 2^54 to 2^64 | 0.886 to 0.930 | faster in every layout |
| 100,000 integers from 2^54 to 2^58 | 0.613 to 0.634 | faster in every layout |

Floats just outside the new range (integers from 2^53 to 2^54, and from 2^64 to 2^70) were measured about 1 % slower in 6 of 7 layouts
(0.98 to 1.04, about 0.7 ns a float): inside the band of placement, but stated here. The floats that reach the search pay one comparison of the
exponent field more.

Proof: about 570 lines in `json_lib_verif` (`JsonLibVerif/OfFloat.lean`, F4's was about 810), beside 34 lines of code in the library. `integer_shortest` is `units_shortest` for exact
integers: with `S = 2u`, `p = 2^E` and `N' = 2N` the bounds are those of `multiple_iff`, but half the distance `p` is even, so a multiple of
`T` can lie on the edge of the interval. `rounds_edge_iff` says that it is rounded to the float exactly if `m` is even: `multiple_of_le` (as
`multiple_of_lt`, for the ends, by `roundsTo_edge`, which names the case of `Rounded` with an even mantissa) and, for an odd `m`,
`RoundsTo.not_edge_odd` (the even neighbour is as near, and an odd float is not even, `not_even_of_odd`). `integerPick_spec` turns
the words of `integerPick` into natural numbers, `integerFloat?_shortest` those of the bits, and `integerFloat?_none` leaves the zeros,
infinities and NaN to the search. The parity rule for a tie between two candidates, which cannot occur (`N` is a multiple of `2^E` with
`E > k`, so `N` mod `u` is a multiple of `2^k` and cannot be `u / 2`), is in the code and costs nothing.

### S1. Escapes: pieces copied whole

`decodeFrom` (`Internal/Text.lean`) pushed the bytes of a string with escapes one by one, each a call into the runtime, and `ofBytes`
then checked and copied the result. The compiled code takes `decodeFast` in its place, by a theorem marked `csimp`
(`decodeFrom_fast`), so no guarantee changes. `decodeFast` is `decodeWith` with a limit position `lim`, set after the start and after each
escape to `min (k + 8) e`, where `k` is the end of the escape (`limAfter`). Bytes before `lim` are pushed one by one, as before, with one test
(`i < lim`) in place of `i < e`. From `lim` on, `escapeStart` finds the next `\`, the piece before it is copied with `ByteArray.copySlice`
(`appendRange`), and the escape is decoded. The limit is there because a first version, in which every piece was copied whole, lost on texts
full of escapes (`strings_escapes` 1.03 to 1.08 times as long, since each piece of a few bytes cost a search and a call); a counter of
bytes in place of a position was slower again, and a `Nat` slower than a `USize`. The earlier trial without proof (pieces below 12 bytes with
a loop, otherwise `copySlice`) had the same results on the test files, the JSON Test Suite and 60,000 random texts; the in-place version was
left (it needs a proof about a buffer that is overwritten while it is read).

Proof: about 170 lines, beside about 45 of code, in `Internal/Text.lean`, in the library and not in `json_lib_verif`, since `csimp` needs it there.
`decodeFrom_skip`: `decodeFrom` at `i` is `decodeFrom` at `escapeStart a i e` with the bytes between appended, by induction along
`escapeStart`; `appendRange_eq`: `copySlice` at the end of `acc` appends `a.extract i j`; `decodeFrom_eq_with`: equal for every `lim` not beyond
`e`, by strong induction on `a.size - i` (`limAfter_le`). The copy goes only as far as the array (`clampTo`), so that it agrees with
`decodeFrom` also where `e` lies beyond it, which cannot occur in an indexed text. The statements of `ChallengeLib.lean` and `JsonLib.api`
are unchanged.

**The width of the limit.** 8, 12 and 16 bytes were measured on the spacings below (c13033a against each, 7 layouts, reading a tree). With
a wider limit the loss just past the limit goes (an `escapeStart` call and a small `copySlice`, which cost 4 to 8 % at spacings 8 to 12 with
the first version), but the gain of long strings with escapes shrinks too: gsoc-2018 0.735 to 0.775 (8), 0.749 to 0.789 (12), 0.757 to 0.785
(16); at spacing 20 they give 0.908 to 0.954 (8), 0.957 to 1.001 (12) and 1.010 to 1.038, slower (16). 8 has no loss at any
spacing from 5 on, and keeps most. Another form, with the escape decoded in one place only (half the code), was proved too and measured:
spacings 9 to 200 were as good or better, but `twitterescaped` and short strings with one escape were slower by up to 6 % in every layout, so it was left.

Time to read a tree as a part of that of c13033a, with 8 (the range over all layouts; "slower" means in every layout). The files for spacings
are arrays of 500 strings of 4,000 bytes made for this measurement, with an escape (one of `\n \t \" \\ \/ \r \b`, `\u00e9`, `\u0041` or a
surrogate pair) after every N-1 plain bytes:

| | new / base | |
|---|--:|---|
| gsoc-2018 | 0.735 to 0.775 | faster |
| every 1000 bytes | 0.550 to 0.599 | faster |
| every 200 bytes | 0.680 to 0.710 | faster |
| every 100 bytes | 0.737 to 0.778 | faster |
| every 50 bytes | 0.778 to 0.881 | faster |
| every 32 bytes | 0.834 to 0.891 | faster |
| every 24 bytes | 0.870 to 0.927 | faster |
| every 20 bytes | 0.908 to 0.954 | faster |
| every 16 bytes | 0.930 to 0.970 | faster |
| every 12 bytes | 0.968 to 1.023 | placement |
| every 9 bytes | 0.934 to 1.004 | placement |
| every 8 bytes | 0.873 to 0.931 | faster |
| every 5 bytes | 0.990 to 1.027 | placement |
| 20,000 records with `\u00e9` and `\n` in two strings | 0.825 to 0.897 | faster |
| twitter | 0.947 to 1.013 | placement |
| twitterescaped | 0.978 to 1.038 | placement |
| citm_catalog, strings_plain | 0.956 to 1.049, 0.995 to 1.011 | placement |
| very short strings with one escape, 5 to 12 bytes | 0.981 to 1.038 | placement |
| **every 3 bytes** | 1.008 to 1.036 | **slower**, 1 to 4 % |
| **every 2 bytes** | 1.019 to 1.051 | **slower**, 2 to 5 % |
| **strings_escapes** (one character in four is an escape) | 1.029 to 1.062 | **slower**, 3 to 6 % |
| **strings_unicode_escapes** | 1.019 to 1.045 | **slower**, 2 to 5 % |
| **very short strings with one escape**, 0 to 4 and 13 to 40 bytes | 1.019 to 1.053, 1.017 to 1.060 | **slower**, 2 to 6 % |

What gets slower is text in which an escape follows every few bytes, and strings of one escape and a few bytes: there the extra test of the
limit and the larger function cost a little. A run of the first version against 80d5638 on the same inputs gave 1.006 to 1.046 for
`strings_escapes`, so the figures of this run lie 2 to 3 % higher: the base moves between runs. Texts with long strings and few escapes gain up to
1.8 times. The decoded strings are identical to those of master on the test corpora, the files of the JSON Test Suite, the data files of the
benchmarks, and 80,000 random texts (strings, arrays and objects) with all kinds of escapes, surrogate pairs, lone surrogates and a high surrogate
followed by something else, under `.replace`, `.reject` and on access (`str?`, `units?`).
**Depends on:** nothing.

### N2. `.reject` without a search tree for each object

**Why.** With `repeatedNames := .reject` the names of every object go into a search tree of strings (`repeatedName?`), also for
objects of five members. Measured on c127b42, `Json.parseBytes` with `.reject` against the default, µs: records 18,260 against 7,080,
twitter 2,980 against 1,050, citm_catalog 4,010 against 1,470 (c13033a, the same code for this path). This is more than the search
trees: `.reject` also leaves the direct reader of E1 and reads through the index. An earlier trial, which collected the names as
strings, gained 8 to 18 % and was dropped.

**Now.** `refusedChecked?` asks `repeatedNameIn?`, which compares the names where they stand in the text, with no string made and
nothing allocated, for an object of at most 16 entries inside (so at most 8 names) that passes a first look at the index
(`cheapNames`): every name is a string without an escape, and the largest number of bytes that comparing all pairs may read is
small (`m (m + 1) / 2` pairs of the longest name, with its quotation marks, at most 576; eight names of up to 14 bytes, five of up
to 36, three of up to 94). That look decides before any name is compared, so there is no give-up after work has been done: an
object that is not compared costs the look and then the old function from the first name. Then `scanNames` compares each name with
those before it (the index gives the next name with `after`): the lengths, the first two bytes, and then all bytes from the last. Names
without an escape are valid UTF-8, so equal bytes are equal strings (`stringEnd_valid`). Objects with 9 or more names, escapes
or long names take the old path.

An earlier version compared at most the first and last four bytes of a longer name and gave up when they agreed, with the scan
started again from the first name by the old function. A review found that it lost 1.2 to 1.37 where the give-up came late (seven
names compared, then a name that agrees at both ends, or an escape in the last name), and that with 20 names or more it lost 1.46
without the limit on entries. The look at the index replaced the give-up; its cost, 4 to 7 % for an object whose names are too
long, is what is left.

Proof (`repeatedNameIn?_eq`, about 300 lines in `Doc.lean`): `scanNames_spec` follows `repeatedName?` along the names of the
object (`chainList`) and shows that `seen` holds exactly their strings, as long as every name is plain (`PlainName`); `compareNames_spec`
shows that 0 means different bytes and 1 equal bytes; `names_eq_iff` turns equal bytes into equal strings. `cheapNames` has no
proof to carry: whatever it says, the result is the same. No `csimp` is needed: the compiled path already went through
`refusedChecked?`, and `refusedChecked?_eq` is where the new equality enters. Nothing in the interface changes. The helper names are
specific (`nameUAdd`, `sameNameBytes`, …) and in `JsonLib.Internal`.

Time of `Json.parseBytes` with `names=reject`, c127b42 against this change, `bench.py placement` (`--pointer /names=reject`, 7 layouts
of each build); the inputs are made by `bench/scripts/reject_inputs.py` (the reviewer's by `gen.py`, included at its end):

| | time | verdict |
|---|--:|---|
| records, citm_catalog, twitter | 0.82 to 0.84, 0.82 to 0.85, 0.97 to 0.99 | faster in every layout |
| 1, 2, 3, 5, 8 names in each object | 0.81 to 0.84, 0.75 to 0.81, 0.76 to 0.81, 0.78 to 0.81, 0.86 to 0.89 | faster in every layout |
| 8 names of up to 13 bytes (10 to 13), `customer_id`, … (`rec12`) | 0.80 to 0.83 | faster in every layout |
| `id, name, email, status, country, created, item_1_price, item_2_price` | 0.84 to 0.86 | faster in every layout |
| 7 names of 14 bytes that differ in byte 0, the 8th agrees at both ends with the 7th | 0.80 to 0.83 | faster in every layout |
| `field_01_x` to `field_08_x`; 8 names drawn from pools (`key12_xx`, `user_alpha_id`, `name_17_en`) | 0.93 to 0.95; 0.86 to 0.93 | faster in every layout |
| 7-byte, 8-byte names that differ in the middle; short names `a`, `bb`, … | 0.95 to 0.97, 0.95 to 0.98, 0.79 to 0.84 | faster in every layout |
| outer object with small objects inside; 20 levels of small objects | 0.81 to 0.86, 0.91 to 0.97 | faster in every layout |
| 20, 100, 10,000 names; 9-byte names that differ at byte 4 | 0.99 to 1.03, 0.99 to 1.02, 0.98 to 1.02; 0.98 to 1.00 | placement |
| names with an escape: all five of 5, the first of 8 | 0.98 to 1.02, 0.98 to 1.03 | placement |
| a repetition in the last of 40,000 objects of 5 names; in every object; at the second of 8 names | 0.70 to 0.73, 0.70 to 0.74, 0.98 to 1.04 | faster in every layout, placement |
| a repetition in the last object of 20 or 100 names | 1.00 to 1.03 | placement |
| `item_1_price` to `item_8_price` (12 bytes, equal at both ends) | 1.01 to 1.03 | **slower in every layout** |
| 9 names (`field0` to `field8`, not compared) | 1.00 to 1.03 | **slower in every layout** |
| 8 names, the last with an escape | 1.02 to 1.07 | **slower in every layout** |
| 8 names of 28 bytes or of 64 bytes agreeing at both ends | 1.03 to 1.06, 1.01 to 1.05 | **slower in every layout** |
| 8 names of 16 bytes that differ only in the middle, or at byte 1 | 1.02 to 1.08, 1.03 to 1.08 | **slower in every layout** |
| the same, the last repeating the one before | 1.04 to 1.12 | **slower in every layout** |
| 5 names of 36 bytes that differ in the middle, the last repeating the 4th (a rejected text) | 1.13 to 1.15 | **slower in every layout** |
| 5 names of 36 bytes, all different | 1.02 to 1.07 | **slower in every layout** |
| 8 names of 14 bytes that differ in the middle; the same, the last repeating the 7th | 1.00 to 1.05; 1.06 to 1.08 | placement to slower |
| 3 names of 94 bytes | 0.92 to 1.00 | placement |
| an API object of 8 names with one long name, `id, name, screen_name, location, profile_image_url_https, followers_count, default_profile_image, created_at` (fails the budget) | 1.05 to 1.08 | **slower in every layout** |
| 8 names of 15 bytes; 6 names of 30 bytes | 1.03 to 1.07; 1.03 to 1.06 | **slower in every layout** |
| `id, login, node_id, avatar_url, organizations_url`; 6 names with `notification_settings_url` as the longest | 0.76 to 0.79; 0.77 to 0.80 | faster in every layout |

**Worse.** Inside the budget, names that agree at both ends compare at about the speed of the old tree, or slower (5 names of 36 bytes: 1.02 to 1.07, and 1.13 to 1.15 with a repetition; 3 names of 94 bytes: 0.92 to 1.00), so the losses are not only the cost of the look at the index, 4 to 7 % for an object of up to 8 names that fails it (names too long, a
name with an escape found late), plus the old function. The worst valid input stays at 1.08 (8 names of 16 bytes that differ only in the middle); the worst with a repetition is now 1.15 (5 names of 36 bytes, the last repeating the 4th). The realistic case is an API object of 8 names with one long name (`id, name, screen_name, location, profile_image_url_https, followers_count, default_profile_image, created_at`, which fails the budget): 1.05 to 1.08; 8 names of 15 bytes 1.03 to 1.07, 6 names of 30 bytes 1.03 to 1.06. Faster: `id, login, node_id, avatar_url, organizations_url` 0.76 to 0.79, 6 names with `notification_settings_url` as the longest 0.77 to 0.80. An escape in the last name costs 2 to 7 %. Raising the limit to 700 made the 16-byte cases exact
comparisons, which lost more (1.17 to 1.19 for names that differ at byte 1, before the first two bytes were compared first; 1.08 to 1.13
for a repetition); lowering it to 360 gave up `customer_id`-like names (1.03 to 1.09 in place of 0.80). Records gain 16 to 18 %,
citm_catalog 15 to 18 %, twitter 1 to 3 %. An object whose values are arrays or objects usually has more than 16 entries and takes the old path, which is probably why twitter gains only 1 to 3 %. The aim of no loss above 1.05 is not reached for these 16- and 28-byte inputs, whose names agree in
all but one byte; the inputs of the review of the first version that lost 1.2 to 1.37 are now at 0.80 to 0.86 and 1.02 to 1.07.

### F5. All digits of a number written one after another

**Why.** After F3 a long number was still written by a division for each two digits, and the digits of an integer from 16 digits on
by `Nat.repr` (a string made and appended). A trial with small C routines, on a separate branch that is not merged, wrote decimals in 0.63 to 0.74 of the time (canada 0.71 to 0.74,
decimals_17 0.63 to 0.69), and a first C version that
still pushed one character at a time was slower than Lean: the gain comes from writing the digits without a call for each, not from C.
The question was how much pure Lean can get.

**Now.** `pushEight` writes the eight digits of `x < 10^8`, `pushFour` four, as straight-line code of `pushTwo` (divisions by constants that do not
wait for each other, and no recursion). `pushInteger` writes up to six digits as before (`pushTiny`, `pushSix`, inline); from seven digits `pushLarge` splits the
number into its last four or eight digits and a head, which it writes the same way, so integers of 16 to 19 digits no longer take `Nat.repr`.
`pushPoint` writes, for a number with eight or more digits after the point, the last eight at a time (`pushBlocks`) and below that as before
(`pushPairs`), chosen by an inline test, so short decimals pay no call. The equalities for the compiler (`pushDigits_fast`, `pushFixed_fast`) and the lemmas
they use (`pushInteger_eq`, `pushPoint_toList`) are those of F3, with the same statements. Only `Write.lean` changes: +249 and -107 lines, some of them
lemmas that moved; about 45 lines of code and 100 of proof (`pushFour_toList`, `pushEight_toList`, `pushTiny_toList`, `pushSix_toList`,
`pushLarge_toList`, `pushPairs_toList`, `pushBlocks_toList`), all from `toDigits n = toDigits (n / 10^k) ++ lastDigits n k`, `lastDigits_add` and
`lastDigits_mod`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The text written is the same, byte for byte: 53 files (the
benchmark data and 19 more with integers of 1 to 19 digits and decimals of many shapes) as a tree and typed, and 10 million rounds of
random integers (1 to 64 bits, signed, beyond 64 bits), `pushPoint` with 0 to 26 digits after the point (against a meaning made from `Nat.repr`),
and floats of random bits, of 1 to 17 digits and integer-valued, as tree and typed.

`bench.py placement` 7784548 against this change (7 layouts, 3 rounds; ratio of the time, range over layouts):

| input | tree write | typed write |
|---|---|---|
| canada | 0.850 to 0.883, faster | 0.883 to 0.911, faster |
| decimals_17 | 0.808 to 0.873, faster | 0.871 to 0.896, faster |
| citm_catalog | 0.921 to 0.955, faster | (no type in the suite) |
| twitter | 0.966 to 1.040, placement | |
| integers of 1; 2; 1 to 3; 4 to 6 digits | 0.94 to 1.05; 0.98 to 1.05; 0.96 to 1.03; 0.98 to 1.01, placement | 1.00; 1.00; 0.96 to 1.05; 0.98 to 1.02, placement |
| integers of 7; 8; 7 to 10 digits | 0.85 to 0.87; 0.82 to 0.87; 0.83 to 0.87, faster | 0.77 to 0.78; 0.80; 0.79 to 0.85, faster |
| integers of 11 to 19; 16 to 19 digits | 0.81 to 0.84; 0.86 to 0.91, faster | 0.81 to 0.84; 0.82 to 0.87, faster |
| records, lottie, github_events, integers, exponents, gsoc-2018, orders, products | 0.93 to 1.04, placement | 0.93 to 1.02, placement |

Beyond the corpus (100,000 numbers each; tree write, typed write):

| input | tree | typed |
|---|---|---|
| negative integers of 1 to 19 digits | 0.89 to 0.91 | 0.90 to 0.94 |
| decimals with one place | 0.93 to 0.96 | 0.94 to 0.995 |
| two places below 100 | 0.985 to 1.047, placement | 0.98 to 0.99 |
| two places below 100,000 (money) | 0.84 to 0.90 | 0.92 to 0.94 |
| six places | 0.92 to 0.95 | 0.95 to 0.96 |
| nine places below 1 | 0.83 to 0.86 | 0.87 to 0.90 |
| 10 to 12 places | 0.89 to 0.91 | 0.89 to 0.91 |
| 0 to 12 places, mixed | 0.93 to 0.96 | 0.93 to 0.95 |
| 17 digits below 1 | 0.87 to 0.94 | 0.86 to 0.88 |
| 17 digits, wide range of exponents | 0.91 to 0.98 | 0.91 to 0.93 |

No input is slower in every layout. Compared layout by layout, a review measured short numbers written as a tree slightly slower in 5 of
7 layouts: counters of 1 to 3 digits 1.00 to 1.02, percentages with 0, 1 or 3 places 1.01 to 1.03 (the C code for up to six digits is
unchanged, and the old build was fast only in the layouts padded in front of `Write`, so most likely placement): a possible loss of up to
about 3 %. The same review: 13-digit timestamps 0.78 to 0.82 (typed 0.78 to 0.79), ids of 18 to 19 digits 0.85 to 0.93 (typed 0.76 to 0.77),
prices and coordinates 0.93 to 0.97. The gain is about half of that of the C routines (canada 0.71 to 0.74 there, decimals_17 0.63 to 0.69).

**The ceiling.** A `String.push` costs about 1 ns: 17 pushes of one character take 16 ns, and a number of 17 digits takes 30 ns before and
22 to 24 ns after, so about 14 ns of arithmetic and recursion are gone and the pushes stay. Pure Lean has no call that appends several
digits at once; the C routines write them with one check of the capacity.

**Tried and rejected.**
* Appending strings from a table of two, three or four digits (100 to 10,000 strings): an append costs 4 to 5 ns against 1 for a push, and the tables
  of three and four digits are not in the first level of the cache: 0 to 30 % slower than before for every length.
* The eight digits computed in one word by parallel arithmetic on the bytes (SWAR) and then pushed one by one: no faster than the scalar code above
  (22.6 ns for the scalar code and 22.0 for the SWAR code, 17 digits), and a proof about the lanes of a word would be much longer.
* Dividing by `10^f` once for numbers with a point, then writing the integer part and the fraction with their own digits: no gain (27.2 ns
  against 27.5 for 17 digits with 15 after the point; slower for short ones).
* Appending a word of digit bytes in one call: needs `extern`, which is the C trial.
* A writer on `ByteArray`, writing the digits with stores into reserved room: would come near the C numbers, but the whole writer
  and its proofs are on `String`; not tried.
* A first version in which `pushInteger` was itself recursive was 5 to 8 % slower for integers of 1 and 2 digits (no longer inlined), and one where
  `pushPoint` tested for eight digits at each step was 1.3 to 7 % slower for short decimals; the inline test of the final version removes both.

### D3. Routines in C for strings and digits

**Decision.** Strings made from the bytes of the text, and the digits of numbers, are written by four small routines in C
(`json_lib/c/routines.c`), on by default; `lake -R -K pure=true build` builds the library all in Lean. No proposal to Lean core is
made: the largest part of the gain for strings would come from core's own C (`String.fromUTF8` and `ByteArray.validateUTF8` take
one byte at a time, 0.22 and 0.63 ns for each byte of ASCII), but this is left as a note.

*Later: opt-in.* Since #193 the default is the reverse: the library is all in Lean unless a build asks for the fast mode,
`lake -R -K fast=true build` (in a requirement `options = { fast = "true" }`), which compiles and links the routines of D3 to D5 and
of #188. `-K pure=true` still means all in Lean and wins over `fast`. See "The routines in C" in `json_lib/README.md`.

**Why.** A trial on a branch that was not merged (on c127b42) measured small routines in C: making a string from a slice of bytes
gained at every length (26 to 12 ns for 0 to 8 bytes, 268 to 39 ns for 1 KB), finding a byte (`memchr`), comparing names (`memcmp`)
and appending a word of bytes gained 0 to 4 % or lost on short inputs, and were left out. Writing digits gained 26 to 37 % on decimals
before F5; F5 then got about half of it in Lean.

**Now.** `slice` and `extractString` (new: `String.fromUTF8 (a.extract i j) h`, which `scanned?` calls), in `Internal/Text.lean`, and
`pushInteger` and `pushPoint`, in `Internal/Write.lean`. Next to each, `c_routine @[extern "…"] def fC … := f …` and
`c_routine @[csimp] theorem : @f = @fC`. For the digits the lemma is to a copy of the function in which only the call for many digits
goes to the routine (`pushLarge`, from seven digits, and `pushBlocks`, from eight after the point): with fewer, the code in Lean, which
runs without a call, is faster, and it stays exactly as without the routines. The routine's Lean definition is the function itself, so the lemmas are `rfl`
or a case split, and no theorem changes. A command after `c_routine` (`Internal/CRoutine.lean`) is elaborated only when the option
`JsonLib.Internal.cRoutines` is on; `json_lib/lakefile.lean` (in place of the TOML, which cannot read `-K`) sets it and compiles and
links `c/routines.c` unless `-K pure=true`.

*Why the gate is in place.* A `csimp` lemma acts on code compiled after it, and `slice`, `pushInteger` and `pushPoint` are used in
the module that defines them. Moving their definitions to an earlier module, so that a module chosen by Lake sits between definition
and use, would have moved about 60 lines of `Text.lean` (the UTF-8 check that `slice` uses) and 130 lines of proofs in `Write.lean`;
and a second library chosen by Lake makes a cycle of compiled libraries once the library is loaded compiled (below). The gate is one
command of a few lines (an option and an elaborator); the C setting differs from the pure one only by the lines marked `c_routine`.

*The interpreter.* `#eval` and `#guard` in a package that imports the library run its code in the interpreter, which cannot call C
that is not loaded ("could not find native implementation of external declaration"). With the routines, the library is
`precompileLibrary`: Lake builds it also as a shared library and loads it there. This compiles the C of each module a second time in
such packages (`json_lib_verif` builds in 1 min 9 s with it). `lake lean File.lean` loads it too; `lake env lean File.lean` does not,
and `#eval` of code that reaches a routine fails there, as it does in the modules of the library after their `c_routine` lines.

*Tests.* `Routines.lean`, run by `lake test` before `Growth`: 12.4 million comparisons of the four functions with definitions from
Lean core (`String.fromUTF8?`, `toString` of a `Nat`), on every range of arrays up to 70 bytes and beyond, `i > j`, invalid UTF-8 at
every place (lone continuation bytes, cut sequences, overlong forms, surrogates, above U+10FFFF, bytes that never occur), characters of
every length at every place, numbers at every power of ten and 2^64 - 1, 0 to 24 places, strings shared and not, at their capacity;
the routines for digits are also called directly, for the numbers the library gives to the code in Lean. Two faults put in on
purpose made comparisons fail: one bound of the UTF-8 check 658, one step of the digits after the point about 208,000. The first line
of `lake test` says which setting it tests. CI builds and tests both settings.

*LTO.* lean-zip links its small routines with `-flto` (2 to 5 % there). Not tried here: the gain comes from small externs inlined
into loops, and ours each make or fill a string (one allocation or one copy); it would also have to reach the link of every program
that requires the library.

`bench.py placement` master against this change (7 layouts, 3 rounds; ratio of the time, range over layouts): reading against 5b7a57a,
on an earlier state of this change that differs only in the digits; writing against 9904ea6, on the final state:

| input | tree read | tree write | typed read (document) | typed write | read-use (document) |
|---|---|---|---|---|---|
| strings_plain | 0.42 to 0.45 | 0.93 to 0.97 (1) | | | |
| texts_french | 0.67 to 0.70 | | | | |
| texts_short | 0.68 to 0.71 | | 0.65 to 0.68 | placement | 0.76 to 0.78 |
| strings_non_ascii | 0.94 to 0.97 | | | | |
| records | 0.84 to 0.90 | placement | 0.80 to 0.87 | placement | 0.74 to 0.78 |
| orders | | | 0.88 to 0.92 | placement | 0.76 to 0.81 |
| products | | | 0.85 to 0.91 | 0.91 to 0.96 | 0.75 to 0.78 |
| events | | | 0.84 to 0.89 | 0.88 to 0.93 | 0.72 to 0.76 |
| twitter | placement (0.89 to 1.13) | 0.96 to 0.99 | | | |
| citm_catalog | placement | 0.93 to 0.96 | | | |
| decimals_17 | | 0.60 to 0.63 | | | |
| canada | | 0.65 to 0.67 | placement | 0.71 to 0.73 | placement |
| integers (small) | | placement (0.98 to 1.02) | | | |

(1) `write` of strings_plain calls no routine; faster in every layout all the same, so likely the layout of the modules after `Write`.

Beyond the corpus (generated files, master against this change):

| input | tree read | tree write |
|---|---|---|
| 200,000 strings of 0 to 3 letters | 0.76 to 0.81 | placement |
| 50,000 strings of 1 to 30 CJK characters and emoji | 0.70 to 0.71 | placement |
| 60,000 small records (short strings, 1–2 digit numbers) | 0.81 to 0.97 | placement (0.96 to 1.05) |
| 500,000 integers of 1 to 2 digits; of 1 digit | placement | placement (0.97 to 1.01; 0.93 to 1.08) |
| 300,000 decimals like 12.5; 20,000 like 0.7; like 123.456 | placement | placement (0.95 to 1.02; 0.98 to 1.02; 0.98 to 1.02) |
| a document of one decimal: 0.7; 123.456; 12.5 | | placement (0.90 to 1.03; 0.95 to 1.07; 0.92 to 1.08) |
| 20,000 decimals like 12345.678901 (fewer than eight places: Lean, as before) | | placement (0.99 to 1.01) |
| 20,000 floats of 17 digits | | 0.65 to 0.67 |

Typed write of `Array Float` (document): 300,000 decimals like 12.5, 20,000 like 0.7 and like 123.456, `[0.7]`, `[12.5,123.456]`:
placement (0.98 to 1.01, 0.99 to 1.01, 0.99 to 1.01, 0.93 to 1.10, 0.96 to 1.06); 20,000 floats of 17 digits 0.71 to 0.74.

With the routines from the first digit, integers of one or two digits were written 1.06 to 1.31 times as slowly in every layout (a
call and a buffer for one or two characters); hence the routines only for many digits. A first version put an inline test for seven
digits in front of the whole function in Lean (`if u < 10^6 then pushPoint … else` the routine): short decimals, which call no
routine, were then written 1 to 3 % more slowly in most layouts (up to 7.5 % in some), and a document of one decimal 1.04 to 1.14
times as slowly in every layout; without `@[inline]` on the test it was the same. Now the `csimp` lemma is to a copy of
`pushInteger` and `pushPoint` in which only the call for many digits goes to the routine (`pushLarge`, `pushBlocks`): the code for
short numbers is that of before, and they are placement.

Random documents (`bench.py fuzzed`, 200 documents): tree reading median 0.90 (5 %: 0.73, 95 %: 1.01), `Doc.parse` 1.00 (on the
earlier state; reading is the same in the final one). Measured again five times, the worst stay at 1.00 to 1.04, except one document of
19-digit numbers read as a tree, 1.07 twice (reading numbers calls no routine). On the final state against 9904ea6: writing median
0.98 (95 %: 1.03), typed reading 0.88 (worst 0.94); the two documents still above 1 when measured again, 1.03 and 1.05, are placement
(0.997 to 1.025, and 0.96 to 1.08 for one of 246 bytes).

The pure setting against 5b7a57a, tree read and write on strings_plain, texts_french, texts_short, records, twitter, citm_catalog,
decimals_17, canada and integers: placement everywhere, 0.94 to 1.08, no input faster or slower in every layout.

### D4. Three more routines in C, after yyjson

**Decision.** After a study of what makes yyjson fast ([`yyjson-study.md`](yyjson-study.md)), three of its ideas became routines in
C, in the form of D3 (`@[extern]` on the function itself, a `@[csimp]` lemma, behind the `pure` setting): names compared with two
loads of 4 or 8 bytes up to 16 bytes and `memcmp` beyond (`json_lib_equal_from`, for `equalFrom`); strings with something to escape
written with room made once, runs found 16 bytes at a time and escapes from a table (`json_lib_push_string`, for `pushString`; the
lemma `pushString_c` proves that strings without escapes are copied as before); floats read with up to 19 digits in one word, the
exact fast path, and otherwise the method of Eisel and Lemire with the tables in Lean `powersOfTenHigh` and `powersOfTenLow`, which
the routine is given, so there is no second table (`json_lib_float_at`, for `floatAt`; where it does not decide it calls
`floatAtLean`, `floatAt` compiled from Lean before the lemma). Tests in `Routines.lean` (19 million comparisons in all), also run once
with AddressSanitizer and UndefinedBehaviorSanitizer; two faults put in on purpose in the routine for floats (no margin near half-way,
truncation in place of rounding) made 19,798 and 118,657 comparisons fail.

The trials (rough runs on one core, other builds beside; new ÷ old time against 8d7613c; details in the study):

| trial | what | result | kept |
|---|---|---|---|
| A | names compared by `memcmp` in C at every length | about half the gain of A2 | no |
| A2 | names: two loads of 4 or 8 bytes up to 16, `memcmp` beyond | tree read records 0.96, real files 0.96 (twitter 0.89); typed read records 0.87 to 0.88; names of 8 to 40 bytes 0.91 to 0.52 | yes |
| A3 | A2, with names of up to 3 bytes left to Lean | 1.07 to 1.12 on those names | no |
| B | every string written in C, room for `6n` bytes, 8 bytes at a time | 1.2 to 1.7 times as slow on long plain and non-ASCII strings | no |
| B2 | B with room as needed and 16 bytes at a time | still slower on short and non-ASCII strings | no |
| B3 | only strings with escapes written in C | write strings 0.78 (texts_lines 0.31), real files 0.79 (gsoc-2018 0.45); no losses beyond noise | yes |
| C | integers (sign, digits, zeros) written by one routine | integers 0.91, small_containers 1.08 | no |
| D | floats read in C | typed read canada 0.73, records 0.87; arrays of floats 0.21 to 0.83; more than 19 digits 1.01 (see below for the final state) | yes |

`bench.py placement` 8d7613c against the final state c6a269a (7 layouts, padding also in front of `Digits`, `Text` and `Write`;
new ÷ old time, range over layouts): typed read (document) canada 0.77 to 0.82, records 0.86 to 0.92; write texts_lines 0.30 to
0.32, twitter 0.70 to 0.88, all faster in every layout. Tree read (3 rounds) small_containers 0.97 to 1.04 (geometric mean 1.007,
faster in 3 of 7 layouts), integers 0.96 to 1.11 (0.994), nested_100 0.96 to 1.04 (1.002): placement. The loss of about 3 % on
small_containers seen in single layouts of the trial does not survive moving the code; at most about 1 % may be real there (names
of one byte, compared by a call in place of a loop of one step).

A review then found two losses in every layout: zeros (arrays mostly of `0`, `0.0`, `-0.0`, `0e0`: 1.01 to 1.11, only zeros 1.09 to
1.19), which went through the whole routine and then to Lean, and numbers of more than 19 digits (1.013 to 1.041), whose first 19
digits the routine read before it gave up. Now zero in every form is +0.0 at once (as `JsonNumber.zero` gives; never -0.0), and a
number of more than 26 bytes goes to Lean before its digits are read. Typed read of `Array Float`, 852b530 against 8d7613c (7
layouts, 3 rounds): mostly zeros 0.76 to 0.82, only zeros 0.75 to 0.82, floats of 15 digits 0.70 to 0.77, all faster in every
layout; 30 digits (32 bytes) 0.995 to 1.028, placement; 20 digits in 21 bytes (like `1234567890.1234567890`) still 1.015 to 1.051,
slower in every layout, as such numbers are read up to the 20th digit before the routine gives up. Writers do not produce them
(17 digits are enough for any float), so this loss is left.

### D5. Vector instructions in the routines in C: ends of strings, `ofBytes`, the index

**Decision.** Three more routines in C, behind the same setting as D3 (`lake -R -K pure=true build` leaves them out): the end of a
string (`stringEnd`), `ofBytes`, and the index of a document (`indexText`); and the strings of `slice`, `extractString` and `ofBytes`
are now copied and their characters counted in one pass, with UTF-8 checked 32 bytes at a time. They use SSE2 and, where the processor
has it, AVX2, chosen at the first call (CPUID), so no compiler flag is needed (a whole build with `-march=x86-64-v3` was measured
apart and not taken). On other processors the same routines are plain C. An index in two stages, as simdjson makes it, was tried and
rejected. The routine of the writer for strings (`pushString`) was tried as well; it came with D4.

**Step 0: where the time goes.** Before any trial, master (8d7613c) was measured with a sampling profiler of our own (a timer signal
for each thread, `LD_PRELOAD`; `perf` is not available on the machine), and the samples were sorted by function. Times of the final
benchmark run (µs, median), ours against yyjson and simdjson:

| file | tree read | document read (index) | yyjson read | simdjson read | tree write | yyjson write |
|---|---|---|---|---|---|---|
| twitter | 2110 | 793 | 387 | 273 | 820 | 185 |
| citm_catalog | 3246 | 1643 | 1051 | 720 | 1307 | 317 |
| canada | 10825 | 3478 | 3500 | 3238 | 5256 | 3868 |
| strings_plain | 595 | 222 | 1125 | 387 | 395 | 155 |
| size_10MB | 69918 | 27184 | 17670 | 13946 | 36902 | 14411 |
| texts_french | 4776 | 2929 | 3707 | 713 | 567 | 172 |
| strings_non_ascii | 5188 | 3387 | 1925 | 717 | 659 | 175 |
| records | 13497 | 5405 | 3615 | 2763 | 7370 | 2900 |

Shares of the samples:

* index (`Doc.parse`): twitter `go` 27 %, ends of strings 29 %, whitespace 9 %, the copy of the index to its size 17 %, `push` 7 %;
  citm_catalog `go` 36 %, whitespace 20 %, strings 14 %; canada `go` 31 %, digits 45 %; records `go` 49 %, strings 24 %;
  texts_french and strings_non_ascii: ends of strings 97 to 98 % (UTF-8 is checked one character at a time);
* tree read: twitter scanning 21 %, reading straight from the text 22 %, names 18 %, strings 17 %, allocation 17 %; canada numbers
  39 %; size_10MB allocation 40 %; strings_plain the copy of strings 45 % (`make_string` of D3, which clang did not vectorise);
* write: strings_plain `pushString` 56 % and `memcpy` 38 %;
* typed read of records: index 15 %, allocation 31 %, decoding 21 %.

So the ends of strings, whitespace and digits, and the loop of the index, are where vector instructions can help; allocation and
`go`'s own steps are not.

**Trials.** Master here is 8d7613c, before D4; D4 changes names, the writer and floats, which these routines do not touch. Each
trial on a branch, measured with the drivers of `bench.py fuzzed` (5 rounds, the median of each, ratio new / old; groups
as geometric means). Inputs beyond the corpus (`x_…`) were generated for each trial: strings of 1–3, 5–12, 17–20, 31–34, 60–70 and
1–4 KB bytes, CJK text, records with CRLF and tabs, small objects, integers of 1–2 digits.

| trial | what | result | kept |
|---|---|---|---|
| 1 | `stringEnd` in C, 16 bytes at a time with SSE2 | tree read 0.94, document read 0.83; `strings_unicode_escapes` 2.89 (a call for each escape) | changed |
| 2 | strings copied and counted in one pass, UTF-8 32 bytes at a time (AVX2), `ofBytes` in C | with 1, 3 and 9: tree read 0.81, document read 0.81 | yes |
| 3 | escapes from a table, escapes in a row and a closing quotation mark after one without a block | `strings_unicode_escapes` 2.89 → 0.24 | yes |
| 4 | the first block in C of 16 bytes (against 3), or of 16 then 32 (against master) | 16: strings of 17–20 bytes 1.32, texts_short 1.15; 16 then 32: strings of 1–12 bytes 1.22 to 1.25, empty strings 1.24 | no |
| 5 | the first 16 bytes in Lean (`stringEndFast`), the rest in C (`stringEndWithC`) | 2, 3 and 5 against master: tree read 0.80, document read 0.80; strings of 1–12 bytes 0.99 to 1.00, 17–20 0.56, 31–34 0.83, 60–70 0.91; texts_french 0.19, CJK 0.56 (document read) | yes |
| 6 | the index in two stages (simdjson): masks of 64 bytes, then the tokens | against 5: twitter 0.79, citm 0.73, but canada 1.27, strings_plain 3.48, texts_french 1.76, strings of 1–4 KB 3.72 | no |
| 7 | the index in one stage, token after token as `go` goes | against 5: twitter 0.78, citm 0.76, canada 0.80, strings_plain 0.84, texts_french 0.78, records 0.79, size_10MB 0.85 | yes |
| 8 | 7 with the first two digits looked at alone, before a block | against master: document read of integers of 1–2 digits 0.95, `integers` 1.065 | undone in review (below) |
| 9 | `pushString` in C (the writer) | write: scanning 0.70, whole files 0.84 | left to D4 |

Trial 6 found the tokens of 64 bytes at a time at about 7 GB/s, but the masks are made for every byte of long strings and numbers,
which the one stage skips 32 bytes at a time; and clang turned the 64-bit masks back into byte inserts until an empty `asm`
statement stopped it. Trial 1 chose the routine at load time with an indirect function (`ifunc`); that exists only with ELF and the
GNU C library, so the final version tests a variable instead, set at the first call.

All of trials 2, 3, 5, 7 and 8 together, against master (5 rounds, 48 inputs for each mode):

| group | tree read | document read | read-typed |
|---|---|---|---|
| scanning | 0.54 | 0.40 | 0.88 |
| whole files | 0.84 | 0.63 | 1.01 |
| structure | 0.99 | 0.64 | 0.97 |
| typed | 0.99 | 0.82 | 0.93 |
| numbers | 1.00 | 1.03 | |
| size_10MB | 0.98 | 0.81 | 0.97 |
| inputs beyond the corpus | 0.81 | 0.66 | |

**The finished branch.** The trials were written again for the branch, with three changes asked for in review: a level chosen at
run time in place of the indirect function, plain C for other processors, and a buffer on the machine stack for the entries of small
texts (256 entries, texts below about 1.5 KB; and 64 open arrays and objects), in place of `malloc` for every text. Measured against
the trial, two changes of the rewrite each cost 10 to 30 % on some inputs, and were undone: a whitespace loop of 32 bytes followed by
one of 16 even when the first had found the byte (a longer chain from token to token: indented numbers 1.3 times as slow), and a test
of the position (below 2^38) at every token, now made once for the whole text. After that, the branch against the trial: tree read
1.001, document read 1.001, read-typed 1.010 (geometric means of 48, 48 and 7 inputs; worst 1.06, on 200-deep nesting).

Against master (`ab`, 3 rounds; inputs of the corpus and 23 beyond it):

| | tree read | document read | read-typed |
|---|---|---|---|
| all | 0.79 | 0.62 | 0.95 |
| corpus | 0.77 | 0.58 | 0.95 |
| beyond the corpus | 0.81 | 0.66 | |
| twitter | 0.83 | 0.67 | |
| citm_catalog | 1.00 | 0.79 | |
| canada | 1.04 (placement) | 0.65 | 1.01 |
| records | 0.99 | 0.77 | 0.97 |
| size_10MB | 0.99 | 0.79 | 0.97 |
| strings_plain | 0.51 | 0.72 | |
| texts_french | 0.18 | 0.15 | |
| integers | 1.00 | 1.06 | |

The table above and the losses below it were measured before review. **Review found the loss on integers much larger** than the
first measurement said: on generated arrays of 120 to 210 KB, document read of integers of 3 digits 1.44 times as slow as master,
of 6 digits 1.43 to 1.46, of 1 to 5 digits in turn 1.74 to 1.80, in every layout; and the routine at level 0 was faster than at
levels 1 and 2. The cause was the path of a number, not the buffer or the copy (each about 5 %):

* two digits tested alone before a block are branches that the processor guesses wrongly where the lengths vary; and a block from
  the first digit puts its latency on the chain from one number to the next (load, compare, mask, count: 3.6 ns a number, measured
  alone);
* the routine computed `j + (c == '-')`, which clang makes of a test and an addition, and read the first byte again from there: two
  reads of memory more on that chain, found in the machine code. The path of a number took 6.0 ns where the chain of its digits takes
  3.6.

Now (commit "numbers in the index with no branch on their length or sign"): the digits from `j + 1` in a block from the first byte,
at every level (16 bytes with SSE2, two words of eight in plain C), as `digitsEnd` is compiled in Lean; the end of the digits
depends on `j` only; the rules for `-` and `0` are checked with operations on bits and one branch that JSON never takes (a `0`
followed by digits is left to `go`); whether a number begins at a byte is one test of a bit, as a branch on `-` alone made numbers
with and without sign in turn 1.75 times as slow; numbers one after the other in an array have a loop of their own. In the same
review the documents of `bench.py fuzzed` that still lost were indented (a line break and one to three bytes before each value):
whitespace tested two bytes alone and then a block, on the same chain; it now tests four alone, as `skipWs` is compiled in Lean.

Tried and not taken, measured on the index alone against the index in Lean: a block from the first digit without the change of the
first byte (1.2 to 1.4 times as slow as Lean on integers of every length); a third digit tested alone (from review: integers of 3
digits 0.89 to 0.91 but of 1 to 5 digits in turn 1.92 to 2.06); eight bytes in a word at every level (from review: 1.25 to 1.41);
whitespace with 8 or 16 bytes alone (citm 1.17 to 1.27 times as slow: its runs are of 25 to 29 bytes), or 3 (no gain on three of
the four indented documents). The first bytes of a string one by one before the block of 32 at level 2 (asked in review: on strings
of 0 to 3 bytes the index at level 2 was 0.83 to 0.96 of Lean, at level 0 0.54 to 0.61): four bytes made strings of 1 to 3 bytes
1.42 times as slow and of 5 to 20 bytes 1.2 to 1.3; the first byte alone made empty strings 2.25 times as fast but strings of 1 to
20 bytes, small objects, twitter and citm 1 to 5 % slower; neither taken. The earlier claim here that more digits tested alone made
integers of one or two digits 30 to 40 % slower was not reproduced in review (0.96 to 0.98) and is withdrawn.

After review, `bench.py placement` against master (fe49130, before the routines of D5), document read, 7 layouts, 3 rounds: new /
master over all layouts. Generated arrays (`[…]` of 40,000 numbers, 80 to 760 KB; review's files of 100 to 210 KB), the numbers of
the corpus, the four documents of `bench.py fuzzed` that lost before, and others for the rest of the gains:

| input | before review | after |
|---|---|---|
| integers of 1 digit (review; ours) | | 0.756 to 0.800; 0.752 to 0.801 |
| integers of 3 digits (review; ours) | 1.44 to 1.46 | 0.963 to 0.979; 0.963 to 0.978 |
| integers of 6 digits (review; ours) | 1.43 to 1.46 | 0.957 to 0.964; 0.937 to 0.964 |
| integers of 12 digits (review; ours) | | 0.915 to 0.939; 0.984 to 0.989 |
| integers of 15 and 18 digits | | 0.880 to 0.906; 0.568 to 0.675 |
| integers of 1 to 5 digits in turn | 1.74 to 1.80 | 0.874 to 0.908 |
| the same with and without sign | | 0.457 to 0.495 |
| integers of 3 digits after `, ` (review; ours) | 1.12 to 1.26 | 0.738 to 0.851; 0.705 to 0.790 |
| decimals of 1 to 7 digits after the point, with and without sign | | 0.662 to 0.709 |
| `integers` | 1.03 to 1.14 | 0.469 to 0.514 |
| `decimals_17` | | 0.597 to 0.632 |
| canada | | 0.701 to 0.791 |
| fuzzed: 603 B, 1.1 KB, 72 KB, 104 KB (indented) | with the change of numbers alone: 1.21 to 1.32, 1.10 to 1.16, 1.06 to 1.13, 1.08 to 1.12 | 0.732 to 0.814, 0.960 to 1.020 (placement), 0.753 to 0.842, 0.809 to 0.847 |
| twitter; citm_catalog | | 0.675 to 0.701; 0.757 to 0.788 |
| indented (review's pretty); records with CRLF | | 0.882 to 0.951; 0.959 to 0.987 |
| small objects; strings of 0 to 3 bytes (review); 100,000 deep (review) | | 0.629 to 0.676; 0.709 to 0.761; 0.414 to 0.429 |

All faster in every layout but the fuzzed document of 1.1 KB (placement). Tree read, which does not use the index, of `integers`,
`decimals_17`, canada, integers of 3 and of 1 to 5 digits and two fuzzed documents: placement (0.90 to 1.09); twitter 0.81 to 0.84.

**Second review.** It found three more losses, now fixed:

* *Whitespace.* Runs of 4 to 12 bytes before short numbers were 1.11 to 1.14 times as slow as master in every layout (spaces,
  a line break and spaces, `,\r\n\t\t`): after the four bytes alone came a block, on the chain from token to token. Bytes alone
  up to 16 fixed those but lost on long runs (citm_catalog 0.80 → 0.99, whitespace.json 0.87 → 1.12, indented by 8 spaces 0.83 →
  1.04). Now, after the four bytes, one test of the next 16 (are they all whitespace?) chooses the way: a run that ends within them
  is skipped byte by byte, where the processor guesses the end of indentation that comes again and again, and the test is not on
  the chain; only longer runs go to the blocks.
* *Levels 0 and 1* (level 0 is what ARM and Apple silicon get) were much slower than the build without the routines
  (`-K pure=true`) on strings: the index at level 0 10.2 times as slow on strings_plain, 2.5 on gsoc-2018, 1.57 on whitespace.json,
  1.37 on texts_french; at level 1 5.9 on strings_plain and 2.5 on strings_non_ascii. The plain C went byte by byte, where Lean's
  `marks` is made into SSE2 by the compiler; at level 1 clang computed the position of the byte found before it knew that one was
  found (`k + tzcnt(mask | 0x10000)`), so the mask of every block was on the chain of the loop; and a block came right after each
  character of UTF-8. Now the blocks of plain C are written as `marks` is in Lean, which the compiler makes into SSE2 on x86-64 and
  Neon on 64-bit ARM, the same at levels 0 and 1; four bytes of a string are tested alone before the blocks and `utf8End` has no
  loop, as in Lean (`stringEndFast`, `utf8EndFast`); and an empty `asm` statement on the mask keeps the position out of the loop of
  strings and of whitespace (not in the digits, where a second block is rare and it made integers 6 to 9 % slower).
* *Where the routine stops.* A text cut after many numbers (not JSON) was 1.52 to 1.54 times as slow as master, one string of
  3 MB (more than 2^21 bytes, so its entry does not fit in a word) 1.46 to 1.48: the routine called `indexText` from the start.
  Now `go` goes on from the token before (`indexFrom`, exported from Lean), with the entries and the open arrays and objects up to
  there; a long string is not scanned again, as the routine makes its entry in Lean (`stringEntryOf`) and `go` goes on after it.
  The point is the position and the mode of the loop itself, an entry already pushed for the token taken back: in variables of
  its own it made integers 6 % slower. After a long string the rest of the text is indexed by `go`, at the speed of Lean. The
  third review found such a string followed by dense data (100,000 small records, or 1.5 million one-digit numbers) 1.02 to
  1.16 times as slow as master: the array handed to `go` had room for one entry per 8 bytes left, so it grew twice. It now has
  the room `reserved` gives, one entry per byte left in a text of 1 MB or more, and both are at placement against master
  (0.958 to 1.087 and 0.972 to 1.063 over 7 layouts).

The index alone, at a level chosen (`json_lib_index_text_at`) against `indexText` of the pure build of the same commit, best of 7
(ratio; the same programs for both, `ofBytes` likewise):

| file | level 0 before | level 0 | level 1 | level 2 | `ofBytes` at level 0 |
|---|---|---|---|---|---|
| strings_plain | 10.2 | 0.89 | 0.90 | 0.78 | 0.38 |
| gsoc-2018 | 2.5 | 0.79 | 0.79 | 0.74 | 0.38 |
| whitespace | 1.57 | 0.95 | 0.97 | 0.84 | 0.34 |
| texts_french | 1.37 | 0.90 | 0.91 | 0.14 | 0.48 |
| github_events | 1.35 | 0.66 | 0.68 | 0.62 | 0.11 |
| citm_catalog | 1.15 | 0.77 | 0.78 | 0.77 | 0.11 |
| strings_non_ascii | 1.16 | 0.95 | 0.91 | 0.12 | 0.67 |
| twitter | 1.07 | 0.72 | 0.73 | 0.56 | 0.23 |
| canada; records; poet | | 0.73; 0.83; 0.80 | 0.74; 0.83; 0.80 | 0.74; 0.74; 0.32 | 0.38; 0.52; 0.45 |
| integers of 3, 12, 18 digits | | 0.79, 0.98, 0.72 | 0.79, 0.97, 0.69 | 0.79, 0.96, 0.71 | 0.40 |
| 12 spaces before numbers; text cut after integers; one string of 3 MB | | 0.87; 0.99; 0.96 | 0.90; 0.97; 0.99 | 0.92; 0.97; 0.74 | 0.52; 0.38; 0.38 |

None above 1.00 on 36 files (20 of the corpus, 16 others). Measured alone, the index at level 0 moves by up to 15 % from one binary
to another with the same code (code layout: `sp04`, 4 spaces before numbers, 0.85 of Lean at level 0 and 0.69 at level 1 in one
program, the same at both levels in another); `bench.py placement` cannot choose the level.

`bench.py placement` after the second review, fe49130 against 67a5068, document read, 7 layouts, 3 rounds, 76 inputs:

| input | first review | now |
|---|---|---|
| 0 to 16 spaces before numbers (review's 17 files, 10 measured) | sp04 to sp12 1.11 to 1.14 | 0.667 to 0.975; no space 0.935 to 0.955 |
| a line break and spaces (review's nl03, nl05, nl09, nl12, nl16) | 1.11 to 1.14 | 0.709 to 0.978 |
| `,\r\n\t\t` before numbers; 5 spaces before numbers 0 to 99 | 1.14; 1.13 | 0.686 to 0.704; 0.716 to 0.726 |
| indented by 2, 4, 8 (integers; mixed) | | 0.641 to 0.737; 0.686 to 0.848 |
| tabs, tabs and CRLF, rows of mixed whitespace, space before commas | | 0.651 to 0.714, 0.655 to 0.695, 0.643 to 0.854, 0.482 to 0.517 |
| text cut after integers (not JSON); one string of 3 MB | 1.52 to 1.54; 1.46 to 1.48 | 0.982 to 1.023 (placement); 0.729 to 0.742 |
| citm_catalog; twitter; whitespace.json; review's pretty | | 0.757 to 0.811; 0.550 to 0.576; 0.815 to 0.873; 0.667 to 0.714 |
| canada; records; gsoc-2018; github_events | | 0.702 to 0.793; 0.751 to 0.793; 0.724 to 0.766; 0.617 to 0.635 |
| strings_plain; strings_non_ascii; texts_french | | 0.620 to 0.841; 0.117 to 0.123; 0.141 to 0.148 |
| `integers`; `decimals_17` | | 0.478 to 0.521; 0.599 to 0.636 |
| integers of 1, 3, 6, 12 digits (ours) | | 0.761 to 0.811, 0.971 to 0.989, 0.944 to 0.969, 0.976 to 0.994 |
| integers of 3, 6, 12, 15 digits (first review's) | | 0.969 to 0.984, 0.956 to 0.970, 0.932 to 0.951, 0.888 to 0.913 |
| integers of 1 to 5 digits in turn, without and with sign | | 0.877 to 0.916, 0.459 to 0.503 |
| the four fuzzed documents | | 0.728 to 0.856 |
| one integer; tiny array, object, indented text | | 0.879 to 1.062 (placement); 0.617 to 0.848 |
| deep chains of arrays; small objects; records with CRLF | | 0.365 to 0.441; 0.636 to 0.686; 0.709 to 0.744 |

All 76 faster in every layout but two, which are placement: the text cut after integers and the document of one integer.

Losses, measured again after these changes:

* `bench.py placement` after the second review: no input slower in every layout (above); the first review's claim to the same was
  false, as it had not measured whitespace runs of 4 to 12 bytes. Closest: the text cut after integers, 0.982 to 1.023, and one
  integer alone, 0.879 to 1.062 (placement); integers of 3 and 12 digits 0.971 to 0.994, where the index of the routine is about
  as fast as Lean's (both find the end of the digits in one block). A claim made with the first review, that the index at level 0
  was 1.12 times as slow as Lean on integers of 12 digits, understated the losses at level 0 by far (above); now 0.98 of the pure
  build there.
* Whitespace with four bytes alone costs about 3.5 % against two on documents with runs of 7 to 29 bytes (twitter, citm_catalog,
  records with CRLF; the index alone, in a harness of C); these are still 0.65 to 0.78 of master.
* Memory (peak while reading, `bench.py fuzzed`): `Doc.parse` 1.04 to 1.11 on documents of 70 to 130 KB, the same as in the trial:
  the buffer of entries and the array made from it are both alive at the end. Texts below 1.5 KB use no heap for the buffer. Writing
  the entries straight into the array of the result saved the copy and that memory, but made texts with many entries 6 % slower
  (an array of Lean cannot be grown with `realloc`); not taken. Measured before review; the buffer did not change since.

**Portability.** No compiler flag and no indirect function: the level (plain C, SSE2, AVX2) is a variable set once, at the first
call, from CPUID and XGETBV (AVX2 also needs POPCNT, which the copy of strings uses), read and written with relaxed atomic
operations; every vector instruction is under `#if defined(__x86_64__) && defined(__clang__)`. The entry points for the tests take
the level as an argument and change nothing global, so calls from several threads cannot leave a program at a lower level. At
level 0 the blocks are written as `marks` is in Lean, a bit for each byte, so the order of bytes in memory does not matter; the
compiler makes Neon of them for aarch64 (seen in the machine code: `cmeq`, `addp`) and SSE2 for x86-64. Checked:
`routines.c` compiled with the clang of the toolchain and Lean's headers for aarch64-linux-gnu, arm64-apple-macos,
x86_64-apple-macos, riscv64-linux-gnu, x86_64-w64-windows-gnu and, big-endian, powerpc64-linux-gnu and s390x-linux-gnu, without a
warning (`-Wall -Wextra`; objects for aarch64, arm64 macOS and Windows, the clang of the toolchain has no back end for the others);
on x86-64 the tests run every routine at level 0, the plain C that other processors get, as well as at levels 1 and 2.

**Trust.** The index in C is the largest routine so far, so its tests are the largest: `Routines.lean` compares it at every level,
4.0 million times, with a copy of `go` in which the ends of strings are found by a copy of `stringEnd` in Lean, so with no C in the
reference (before review the copy called `stringEnd`, which is compiled to the routine for the ends of strings; see "The routines
in C" in `json_lib/README.md`), and the ends of strings 3.3 million times; 31.3 million comparisons in all with those of D4,
without a failure. Review compared the index with a reference of its own in Python on 760,000 texts at every level, and the UTF-8
check on 70 million cases at the edges of blocks, without a difference. Faults put in on purpose: whitespace that rejects a tab at
level 1 made no comparison fail, rightly, since a text the routine rejects goes to the definition in Lean; a byte 0x0B taken as
whitespace and a surrogate let through by the tables of UTF-8 made 29,031 comparisons fail, at levels 1 and 2; `-01` taken as a
number 3,508, at every level; four bytes of whitespace tested by `> ' '` alone, a slip made while writing the change above,
8,732; and, after the second review, `go` taking over in the mode for a value where it should be the mode for a name, 274,384. The routine tests (31.3 million comparisons, on the code after review) and the fuzzer (`json_lib_fuzz`, 397 tests with 3000
examples each) ran with AddressSanitizer and UndefinedBehaviorSanitizer on `routines.c` (compiled with the system's clang and linked
with the program), without a report, again after the second review; before review, a buffer made too small on purpose was found at once.

### D6. A build for `x86-64-v3`: not adopted

**Decision.** The library is built for any x86-64 processor, as `lake build` does it. A build with `-march=x86-64-v3` (the level that
has AVX2, the 256-bit vector instructions of Advanced Vector Extensions 2) was measured apart, as track A of exploration I (see D7),
and not taken. Its place is beside D5: what it gains is in the same strings and
writer checks, and D5 gets that gain without a flag, by choosing the version of its C routines when the program starts.

**What was measured** (new ÷ old time, the 82 tests of the charts as a geometric mean): 0.974 with the routines
in C and 0.984 all in Lean (`pure`). Long strings gain most, 0.73 to 0.86, in reading and in writing. Every kind of number read is 2 to
10 % slower, and the cause was not found. The loops that scan a text stay at 16 bytes, as they are built from blocks of 16 bytes
(S4); only the checks of the writer and the routine for strings widen. So the flag widens little of the code, and loses on numbers.

**Why not.** A Lean program has one compiled version of its Lean code, which cannot choose between instruction sets at run time;
only a C routine can, by testing the processor at the first call. What the flag gains on strings an AVX2 version
of the C routines, chosen at run time, gains without it, and a binary built with the flag does not run on older processors; that
version went to D5.

### D7. Exploration I: vector instructions and the ideas of yyjson

**What was done.** Three tracks, started from a profile of ours, yyjson and simdjson (step 0 of D5): the index of documents is mostly
its loop, the ends of strings and whitespace; texts that are not ASCII spend 97 % in the ends of strings; reading a tree spends its
time on scanning, names, strings and allocation (a third of it on allocating Lean objects); typed `canada` 70 % on numbers.

| track | what | result | taken |
|---|---|---|---|
| A (D6) | the whole library built for `x86-64-v3` | all 82 tests 0.974 (0.984 pure); long strings 0.73 to 0.86; numbers read 2 to 10 % slower | no |
| B (D5, #134) | C routines with vector instructions (SSE2, AVX2 chosen at run time, plain C elsewhere): ends of strings with UTF-8 checked 32 bytes at a time, strings made and counted in one pass, the index of documents in one pass | document read against master: twitter 0.56, citm_catalog 0.78, canada 0.75, integers 0.50, texts_french 0.14; no input slower in every layout | yes |
| B | the index in two stages, as simdjson makes it | 1.3 to 3.7 times slower on long strings and numbers | no |
| C (D4, #133, [`yyjson-study.md`](yyjson-study.md)) | three routines after yyjson: names compared by words, strings with escapes written with a table, floats read by the fast path and 128-bit powers of ten | tree read records 0.96, real files 0.96 (twitter 0.89); 3 to 11 % on texts with names, up to 2 times for long names; writing strings 0.78, real files 0.79; typed `canada` 0.73, records 0.87 | yes |
| C | `memcmp` for every name; every string written in C; integers written in one call | `memcmp` for every name about half the gain of the words; every string in C 1.2 to 1.7 times as slow on long plain and non-ASCII strings; integers in one call: integers 0.91, small_containers 1.08 | no |

**What stayed out, and why.** Where the time goes was the guide. A flag for the whole build (A) cannot be chosen at run time for Lean
code, and its gain on strings is the gain of B without it. The index in two stages (B) makes a mask for every byte of the long strings
and numbers that one stage skips 32 bytes at a time. Of the ideas of yyjson (one pool of values, strings in place, tables, numbers, the writer; see the study), the three of C were taken; trees
stay about 3 times slower than yyjson, and a third of their time is allocating Lean objects.

**Trust.** The routines of B and C are in C, so they are trusted: each is the `@[extern]` of a Lean definition that is its meaning,
and `Routines.lean` compares the two on tens of millions of inputs, at every level, also with AddressSanitizer and UndefinedBehaviorSanitizer
(D4, D5). They are in only in the fast mode (`-K fast=true`, since #193; before, unless `-K pure=true`).

### W6. An integer below 2^63 written by `pushInteger` at once (#191)

**Why.** The profile of `write` on `integers` (master at #183, macOS, exploratory) put 52 % of the samples in the cases around the
digits: 34 % in `pushParts` (sign, exponent, zeros), 11 % in `pushMany '0' 0` that appends nothing, 7 % in `Int.toNat`. The digits
and the pushes were 32 %, the walk of the tree 14 %. An integer in a tree is a `JsonNumber` with exponent 0, so for almost every
integer the cases decide nothing.

**Now.** `pushPartsFast` is the definition the compiled program runs for `pushParts`. It has the same cases, and in the case
`0 ≤ exp` it first tests for an exponent of 0 and a coefficient of at most 2^63 - 1; then it writes the sign and calls
`pushInteger` on the coefficient as a `UInt64`. The equality for the compiler is `pushParts_fast` (`@[csimp]`), proved from
`pushDigits_fast` in 16 lines. The whole change is about 30 lines of Lean in `Internal/Write.lean`, and no C, so the build all in
Lean (`pure`) gains on integers too. The test sits inside the case `0 ≤ exp`: a first version that tested before all the cases
made `canada` (negative exponents) 1.08 in the pure build. `Routines.lean` checks it at 2^63 - 1 and 2^63, with both signs and -0.

**What was measured** (exploratory: one macOS laptop, 9 alternating rounds of 30 writes, median ratio new ÷ old, range in
brackets):

| `write` | with C routines | pure |
|---|---|---|
| integers | 0.858 (0.853–0.892) | 0.874 (0.792–0.943) |
| small_containers | 0.922 (0.902–0.950) | 0.916 (0.863–1.085) |
| citm_catalog | 0.947 (0.933–1.011) | 1.009 (1.005–1.024) |
| decimals_17 | 1.000 (0.979–1.025) | 1.001 (0.993–1.005) |
| canada | 0.999 (0.950–1.022) | 0.995 (0.974–1.002) |
| records | 0.995 (0.983–1.025) | 0.989 (0.967–1.010) |

`small_containers` is about 0.92 in both builds; `citm_catalog` is 0.95 with the routines in C but about 1 % slower all in
Lean; the rest is unchanged. The text written is the same, byte for byte, on all the data and on 200,000 random numbers. A combined [benchmark] request on
the benchmark machine follows the merge. D7 had measured integers written by one C call (integers 0.91, small_containers 1.08)
and left it; here the same gain on integers comes with Lean only, and small_containers does not get slower.

**Next (O1).** The trial of O1 also wrote runs of scalars in arrays and objects with one C call (`pushRun`); that is W7.

### W7. Runs of scalars written by one call, in the fast mode (#199)

**Why.** After W6 the profile of the compact writer was spread over the walk of the tree, the cases of each value, and a check of
capacity and a store for each piece: on `records` strings 46 %, the walk 26 %, copies 13 %. yyjson writes into one buffer with
room asked once per value. A Lean `String` can be that buffer (`lean_string_push` is an inline exclusivity and capacity check);
a `ByteArray` would cost a copy and a UTF-8 count at the end (`String.ofByteArray` copies and counts, about 0.25 ms per MB).

**Now.** `writePlain` (`Internal/Runs.lean`) is `writeNear` for the compact layout, except that two or more scalars in a row in an
array or object go to `pushRun`, one call that writes the commas, names, colons and values. Its routine in C,
`json_lib_push_run`, reads the values of the tree as the compiler lays out `Json` (see "What has to be trusted" in
`json_lib/README.md`), writes integers eight digits at a time at their place, short strings (32 bytes or fewer) checked by words
of 8 and copied by overlapping stores, longer ones checked by `allCopied` in Lean (the scan in C did not vectorize as well on
ARM), and calls `pushParts` in Lean for a coefficient or exponent that is not a scalar. Room is asked for once per value and grows
as the runtime grows a string (capacity + size + what is asked); before, `with_room` doubled the capacity, so the same change
applies to `json_lib_push_string`, which grows the string with it. `writePlain_eq` proves that `writePlain` writes what
`writeNear` writes, and `write_runs` and `appendTo_runs` (`csimp`, behind `c_routine`) put it in place of `write` and `appendTo`
in the fast mode (`-K fast=true`). All in Lean, the default, nothing changes: `write` still writes with `writeNear`. About 90
lines of Lean code and 170 of proof, no `sorry`; about 235 lines of C.

**What was measured** (exploratory: one macOS laptop, 9 alternating rounds of 30 writes, median ratio new ÷ master):

| `write` | W6 | W6 + W7 |
|---|---|---|
| integers | 0.872 | 0.678 (0.662–0.698) |
| canada | 1.002 | 0.810 (0.798–0.817) |
| decimals_17 | 0.997 | 0.726 (0.709–0.736) |
| records | 0.994 | 0.716 (0.705–0.724) |
| citm_catalog | 0.949 | 0.909 (0.898–0.918) |
| twitter | 0.991 | 0.841 (0.819–0.868) |
| strings_plain | 0.998 | 0.992 (0.978–1.013) |
| small_containers | 0.919 | 0.898 (0.884–0.907) |

`asciiOnly` records 0.72, twitter 0.95; the indented layout and typed `write` are unchanged (0.97 to 1.00). All in Lean, the
default build measures the same as W6 on all eight files.

Peak memory of one write is within 3 % of master (decimals_17 52.3 against 50.9 MB). Over ten writes in one process
decimals_17 keeps 11 MB more (62.0 against 50.9 MB), integers 3.3 MB more (72.1 against 68.8 MB), and records 3.9 MB less
(62.8 against 66.7 MB); the other files are within 2 %. The growth is that of the runtime. Doubling the capacity instead moves
the excess from decimals_17 to canada (canada 65.5 MB, decimals_17 50.4 MB), and capacity + size + 5 lies between. We infer that
this is memory the allocator keeps between writes, depending on where the last growth falls, and not a leak: the excess stays
flat from 10 to 200 writes, and the settings `MIMALLOC_PURGE_DELAY` and arena commit did not change it. It has not been
traced inside the allocator.

A controlled `[benchmark]` run follows the merge: `write` in the compact layout, with `asciiOnly` and indented, and peak memory
over repeated writes on decimals_17 and canada.

**The growth traced (#205).** The controlled run (#205, results #207) found the excess on Linux too: after the first write, the
fast build kept 11.9 MiB more than before W7 on decimals_17 and 6.0 MiB more on records. All in Lean, both versions also grew
by about 12 MiB after the first write on decimals_17 (12.1 MiB, #207). Lean allocates with mimalloc 3. It keeps blocks of up to 512 KiB in pages of 512 KiB or 4 MiB, each page
for blocks of one size. A text being written passes through several of these sizes, one block of each, and leaves each page
empty. The page goes back, and the next write may get a page at another address, which it touches for the first time. The
addresses show it: on decimals_17 the blocks of 119, 238 and 476 KB were each in a page of their own, 4 MiB apart, and at
other addresses in each of the first three writes. Since then (#215) `with_room` makes a new capacity beyond 64 KiB (and below
640 KiB) 640 KiB, past these sizes. The bounds follow the sizes of mimalloc 3; they are to be checked again when Lean updates
its allocator.

Exploratory, on a Mac (growth after the first of 100 writes in one process, MiB; `number-scan` is before W7, `scalar-runs` is
W7, `room-jump` is #215):

| `write` | number-scan | scalar-runs | room-jump |
|---|--:|--:|--:|
| decimals_17 | 0.0 | 8.7 | 0.0 |
| records | 10.7 | 11.1 | 0.0 |
| integers | 9.9 | 9.8 | 0.0 |
| exponents | 10.7 | 12.2 | 0.0 |
| canada | 2.9 | 3.0 | 0.0 |
| small_containers | 5.9 | 7.8 | 6.1 |
| citm_catalog, twitter, strings_plain | ≤ 0.1 | ≤ 0.1 | 0.0 |

The growth that is left on small_containers is that of the runtime: most of its pieces are pushed by Lean, not by `with_room`.
On arrays of decimals and records from 0.1 to 9 MB, the growth is now at most 4.9 MiB, and never more than 0.3 MiB above
number-scan; scalar-runs reached 23 MiB. The indented layout grows its text mostly in Lean (only strings with something to
escape go through `with_room`), and its memory is that of number-scan. Time, median of 7 alternating rounds, room-jump ÷
scalar-runs: compact `write` 0.92 (twitter) to 0.99, indented 0.98 to 1.00.
A controlled run follows the merge.

### T6. A cursor: records of a known shape in one pass (internal, experimental)

**What was done.** `JsonLib.Internal.Cursor`: steps that read a record whose members come in a known order straight from the text,
without the index, and give up at anything else (another order, an unknown member, a name with an escape, a number with a
fraction or exponent where an integer is expected, options that ask for checks it does not make). A name that needs no escape
is compared byte for byte with the text, quote included, without `stringEnd`; that is where most of the time of a member went.
The caller reads a line on which the cursor gives up in the ordinary way, so the answer and every error are those of
`Doc.parseBytes` and a decoder.
The workload is the con-leche benchmark of `performance-followup.md`: the lines of a `lean4export` file, decoded into con-leche's
records.

**What was measured** (exploratory, on a Mac, 14 alternating blocks for each file, the front end of the checker in ms; the
fast path is the earlier adapter that reads each line by `Doc.parseBytes` and a decoder):

| file | con-leche's own reader | JsonLib, parse and decode | JsonLib, cursor |
|---|---|---|---|
| init-prelude | 7 | 14 | 8 |
| grind-ring-5 | 18 | 38 | 18 |

Inside one process, reading every line: 13.7 ms to 6.9 ms and 36.1 ms to 17.3 ms. Reading each line from a copy of it, instead
of in place, costs about 2.4 ms more on grind-ring-5 (20.2 against 17.8). On the three files the records agree with the other path
on every line (63,723, 199,196 and 10,398 lines; one line, the header, goes the ordinary way in each), and a review fuzzed 14.84
million lines with no disagreement, and found the verdicts of the whole checker unchanged. The controlled run on the benchmark
machine is still to do.

**Proof.** Proved: where a reader built from the steps reads a whole text (which `line` does only with options that `fits`),
`Doc.parseBytes` accepts the text and the root has, in order and no others, the members that the reader expected, each value
read as the decoder of its field reads that node (`JsonLibVerif/Cursor.lean`). The statement is member by member; it is not tied
to a decoder of the whole record such as a derived `FromJson`, which agrees where the names are distinct, with no theorem for
it. Not proved: a line read in place inside a larger text (for a reader that ends by `stop`, the bytes after the line are
read only as terminators or white space, and can only cause a refusal, never change a value), and `keyAt` with `Name.is`;
these rest on tests (`ExampleCursor.lean`) and on the fuzzing. A malformed line may be scanned past its end before the
cursor gives up: it costs time, never an answer.

## The ideas

Each has a letter for its subject. "Proof" says what has to be shown; everywhere the new function is proved equal to the old one,
so that no theorem about the library is proved again.


### O1. Objects with the names of the one before

For records `buildFrom` looks up each name in the cache, pushes it into a new array, and compares that array with the last one.
Once the number of children is known (from a count as in M3), the names of the last object of this size can be compared with the text
first; if all agree, no array is made. Gain: about 15 ns a member, 10 to 15 % on records, and one allocation for each object.
Proof: medium, in `Build.lean`. Risk: the count made small containers slower in M3; objects of equal size with different names pay
for a comparison that mostly fails at the first name.

**Done** in [E1](#e1-trees-straight-from-the-text), with the first name in place of the number of children.

### T1. Typed data from a tree

`fromJson?` (`FromTree.lean:21`) writes the tree as a string, copies it into bytes, indexes these and reads. For natural numbers
the string (up to 2 B/B), bytes (1) and index (2.3 and reserve) were the peak. I1 has halved the index. The writing is already
faster (W1). Writing the index together with the text would save the indexing, about a third of the time, but the document then needs
the proof, inside the library, that this is the index of that text. A second reader for trees would double the class `FromJson`
and its laws. **I would leave it** if typed reading from trees stays rare.

### A small one, when its turn comes

* *Cache for small documents*: below 64 entries (1 KB) no names are shared. A program that reads many small documents could keep
  one cache for all; that is a change of the interface, so a question for later.

## Order

Trials without proof come first. A version is proved only if it reaches the gain named here.

| | Trial | Proved if |
|---|---|---|
| **1** | Floats written with products of words in place of a search. It replaces F1 | typed writing of `canada` is 1.5 times as fast, and ordinary floats gain too. **Done**: 3.7 times, see [F2](#f2-floats-written-with-one-product-of-words) |
| **2** | Typed records with fewer allocations: numbers straight from the digits to the value, no array of positions for each object, number arrays reserved; also the techniques of [con-leche](https://github.com/leanprover/con-leche), which reads its one format in a single pass without an index | 10 % less time on `records`. **Reached** (2026-12-17): `records` in 0.87 of the time, numbers in 0.64. **Done** as [T2](#t2-numbers-straight-to-the-value) and [T3](#t3-typed-objects-with-fewer-allocations), except for a single pass without an index |
| **3** | The structure of a text found with bit masks, the method of simdjson. This plan had rejected it as slower without vector instructions, without a measurement | `Doc.parse` is 1.25 times as fast on ordinary files, and small documents lose at most 3 %. **Done** with 16 bytes at a time: [S4](#s4-ends-are-found-16-bytes-at-a-time) |

The ideas from before, all small, rare or expensive:

| | Idea | Gain | Proof | Code |
|---|---|---|---|---|
| 4 | N2 `.reject` without a search tree for each object | records 0.82 to 0.84 with that option | medium | **done**, see [N2](#n2-reject-without-a-search-tree-for-each-object) |
| 5 | O1 names of the object before | 10 to 15 % on records; has the risk seen in M3 | medium | **done** in E1 |
| 6 | T1 typed data from a tree | memory at the peak, rare | medium | |
| 7 | S1 escapes | 1.2 times for long texts with few escapes, else nothing | medium | **done**, see [S1](#s1-escapes-pieces-copied-whole) |

After these trials: [verified assembly](#verified-assembly-later), as far as it still gains something.

## Ready for quick versions

A quick version is a file beside the library, without proofs, that imports it, with a program that compares its results with the
present ones on all test files and random input. Only then is it timed.

Of the older ideas that are left none has had one.

## Verified assembly, later

The loops of the index and one of the writer hardly need it any more:
for `plainEnd`, `skipWs`, `digitsEnd` and `lineEnd` (L2) the C compiler compares 16 bytes at a time (S4), and for `allCopied` 32 (W4). All test the size of the array before they read ahead. Assembly could still use wider registers there, which would show only
in texts with long strings.

The other loops stop at the first byte that differs, and are compiled byte by byte, since the C compiler cannot see that bytes further on may be
read. Each is a function of a byte array and positions, so the assembly replaces exactly one definition:

* `digits64` (`Digits.lean:17`): only for numbers with very many digits. For usual ones eight digits at a time
  did not pay in Lean (S3, P2);
* `escapeStart`, `equalFrom` (`Text.lean:29`, 175): decoding, and finding a member;
* `positionFrom` (`Doc.lean:94`): errors.

These can be tried in Lean first, with `marks` as in S4.

For short strings a call costs more than the loop, as measured before, so each needs a limit by length. The product of two 64-bit
numbers with all 128 bits, used for floats, gains nothing from assembly: the compiler makes one instruction of the four products in `mulHigh`.

**What `asm_extern` allows** (read in its sources on 2026-12-17, commit ffa98ce): arrays can be read but not written, the result is one number, a routine
calls nothing, and of the vector instructions only the basic ones on 16 bytes (SSE2: compare, collect the results as bits, "and", "or", "xor"). There is no AVX2 (instructions on 32 bytes), no
`pshufb`, which the fast checks of UTF-8 need, and no carry-less product. Results that are objects are announced.

**Candidates.** Numbers 1 and 3 are measured (S4, and table E10 of [`library-design.md`](library-design.md)).

| | Idea | Remark |
|---|---|---|
| 1 | Marks for 64 bytes: one bit for each quotation mark, backslash, comma, colon and bracket | **small gain.** With C in place of assembly, the index takes 3 % less time than with S4 for twitter and records, 9 % for citm_catalog and strings of a few words. Instructions on 32 bytes, which `asm_extern` does not have, would gain only for long strings (82 → 51 µs for strings_plain) |
| 2 | Count the values of a text | to reserve the index exactly. Tried in Lean, see S4 and S5: after S5 5 % for twitter only, and a text with an early error is counted whole |
| 3 | The end of long strings | only for texts with long strings |
| 4 | Check a whole text, with "valid" or the first error as the result | large proof |
| later | Write the index, the digits or the escaped strings directly into an array | needs routines that write memory. Only these would help writing |

Assembly does not change the cost of creating Lean objects, which is the main limit for trees.

## What I would not do

* **Reading one text with several threads.** Splitting needs to know whether a position is inside a string; the gain is only for
  single very large texts. Many texts in parallel already give 6 to 7.5 times with 8 cores.
* **Our own memory management, or C code.** It would have to be trusted. The only C I would propose is in Lean itself (L1).
* **Hash tables as objects.** More memory, the order lost, or kept separately; for few members slower.
* **Rounding numbers to floats in the tree.** Faster, but exactness is what this library promises. Who wants floats reads them
  typed.
* **Dropping the check of the UTF-8 in `slice` with a proof inside the library.** A node holds any number, so nothing is known
  about its positions without a check; for ASCII, S2 gets nearly all of the gain. And no `implemented_by`: it is a claim without a proof.
* **Making the machine `run` fast throughout.** After R1 it runs for one token. It is the definition that people read and that the
  proofs are about.

## Doubts

1. *The estimates.* They count allocations and GMP operations at assumed prices. Those that removed large counted costs held (F0, R1,
   W1 to W3); those that traded one small cost for another did not (M1, M3), or gave less (O2). P2 gave a third too. Of what is left, O1 is
   of the second kind.
2. *The gain of O2 and S2 on real records* was small since allocation is the largest part. They were counted later: 15.5 for each
   record, of which 5.5 are needed. T2 and T3 removed five of them, and `records` gained 12 %.
