# Performance: the plan for stage C

Status: third version, 2026-12-17. The first four steps are done (#32 to #35), and O2; their results, and what was tried and
rejected, are under [Done](#done). The other ideas are as the review left them, in a [new order](#order). They were written against
commit d9cacd1, and their line numbers refer to it.

**In short.**

* Numbers, the writer, the memory of small values and the rejection of texts are improved. The two changes to the reservation of memory
  (M1, M3) were tried and lose more than they gain.
* What is left for data in memory is mostly allocation, not computation. The large ideas are an index of half the size (I1), which
  a trial has confirmed and which comes next, and floats read without large integers (P1). Both need large proofs.
* Two smaller ones have much gain for their effort: files with one document in each line (L1, no proof), and texts in pieces (R1 for
  `Reader`, a medium proof).

## Basis, and how far the numbers can be trusted

* *Measured*: everything under [Done](#done), and what the remaining ideas say about the library at 2bf5f23 (one core; memory;
  several cores; JSON Lines).
* *Counted*: how many values and names the test files contain, and what the C code that Lean generates does for each of them.
* *Counted in the review*: instructions of single functions, by stepping through compiled programs. Where this plan gives
  instructions, they come from there.
* *Estimated*: the other gains. They rest on the first two and on rough costs: 20 ns (nanoseconds) to allocate and free a small
  object, 40 to 60 ns for an operation on numbers above 2^63, which Lean hands to GMP, 2 to 3 ns for a call into the runtime such
  as `ByteArray.push`. An estimate can be wrong by a factor of 2. That is what the quick versions without proof are for. Where the
  estimates could be compared: F0, M2 and W1 to W3 gave what was expected or more, R1 more, M1 and M3 less than nothing, O2 a third.
* Two builds with the same machine code for a loop can differ by up to 9 %, because the loop lies at another address. A gain below
  10 % on a single file shows little.

"B/B" is bytes of memory for each byte of text. "Entry" is what the index holds for one value or name: two numbers, 16 bytes.
"Baseline" is the earlier library.

## Where the time and the memory go

This table has only what is still slow or large.

| What | Now | Baseline | Cause |
|---|---|---|---|
| read typed, canada / records | 64 / 149 MB/s | | floats (P1); allocation; the index |
| documents, kept | 2.24 B/B for records | | two numbers for each value and name (I1) |
| tree of natural numbers, kept | 8.0 B/B | 6.9 | 48 bytes for each number above 511 |
| strings with escapes to a tree | 134 MB/s | 132 | byte by byte, checked and copied again (S1) |
| an object with 80,000 different names, each twice | 101-120 ms | 27-50 | four search trees (N1) |
| texts in pieces (`Reader`) | about 50 MB/s | | the machine for everything (R1) |
| `foldLines` by default | 35 MB/s | | one call for each byte (L1) |
| `fromJson?` from a tree, peak | 6.8 B/B (23 for empty strings) | 1.2 (2.7) | text, bytes and index (T1) |

A profile of typed reading of records (#32, samples of the running program), as it is the most common case: the index about 25 %;
allocating and freeing 20 to 25 %; finding the field for each name 20 %, with O2 13 %; checking the UTF-8 of strings again 5 to 6 %,
copying them 2 % (S2). The rest is spread over many functions. So no single change is left that would make this much faster.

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

**F1**, the shortest digits of a float from the interval around it, is *not needed* after this: it would make one function 1.2 to 1.6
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
180 → 23 ms; peak for records 6.2 → 2.3 B/B, for deep nesting 29.7 → 20.0. The part for `Reader` is [still open](#r1-the-indexer-says-where-it-stopped-for-reader).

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

### O2. Fields in order when typed objects are read

The search for the field of a name begins after the field found last and goes outwards from there, so it needs one comparison if the
members come in the order of the fields.

| | before | after |
|---|--:|--:|
| read typed: records / documents_100k / canada, MB/s | 149 / 129 / 64.6 | 156 / 135 / 64.9 |
| 20 fields, in order / reversed / shuffled, ns for an object | 2670 / 2660 / 2660 | 1750 / 2310 / 2780 |
| 50 fields, in order / reversed / shuffled | 12770 / 12830 / 12820 | 4420 / 6070 / 12480 |
| 6 fields, in order / reversed / shuffled | 618 / 620 / 618 | 607 / 678 / 678 |

Expected were 10 to 15 % for records; it is 5 %. Worse: few fields in another order, up to 11 %; a type with two fields 1 to 14 %.
Rejected: to go forwards only and around once (20 fields reversed 3800, 50 fields reversed 22,100), and to keep the old search below 8
fields (records 143 MB/s, as the new loop then only costs).

## The ideas

Each has a letter for its subject. "Proof" says what has to be shown; everywhere the new function is proved equal to the old one,
so that no theorem about the library is proved again.

### R1. The indexer says where it stopped: for `Reader`

**Why slow.** `Reader` uses the machine `run` for everything (`runPiece`, `Reader.lean:34`). For an ordinary byte of a string it allocates
three objects, about 19 ns. So texts in pieces are read at about 50 MB/s at best, with a peak of 8 B/B for natural numbers, against 360
to 700 MB/s for the whole text.

**Change.** Since #35 the indexer `go` returns where it stopped, and `runFrom` is the machine with jumps over strings, digits and
whitespace. `Reader` can use `go` for each piece, and the machine only for the token that the end of the piece cuts.

**Gain.** Near the speed of `Doc.parse`, a factor of 5 or more; the peak remains that of an array that grows. To try first, since it is
nearly free: `runFrom` alone in `runPiece`.

**Proof.** Medium. A number that ends exactly at the end of the piece may go on in the next one, so `go` must be told that more can
follow. `feed` has to test that the bytes so far are fewer than `USize.size`, which `go` needs, and the lemmas about tokens must hold for
a text that goes on.

**Measure:** `read-pieces`, `read-stream`, and `read` on all files, where nothing may change. **Depends on:** the decision on I1,
which says what the index is.

### S1. Escapes: pieces copied whole

**Why.** `decodeFrom` (`Internal/Text.lean:83`) pushes byte by byte, a call into the runtime for each; for each escape it
allocates an object for the character; at the end `ofBytes` checks the result and copies it. strings_escapes: 134 MB/s as a tree,
435 as a document, so 5.2 ns a byte for decoding.

**Change.** Find the next `\` with `escapeStart`, copy the piece with `ByteArray.copySlice` into the result, decode the escape to
a `UInt32` without an object.

**Gain.** That file has an escape every 5 bytes, so the pieces are short: perhaps 1.3 times there. With an escape every 50 bytes
perhaps 2 to 3 times for the strings concerned; but only 312 of 18,099 strings in twitter have one at all, and 1,709 of 34,128 in
gsoc-2018. So: moderate. **Proof.** Medium; `unitsFrom` already goes by pieces and has its lemmas. **Could get worse:** texts with
only `\u` escapes; below about 8 bytes a loop is better than a copy. **Measure:** `read` of the three string files,
twitterescaped. **Depends on:** nothing.

### S2. Strings without escapes in one copy, if the input is a `String`

**Why.** `slice` (`Text.lean:26`) allocates a `ByteArray`, copies, checks the UTF-8 (the encoding of the text) again, allocates
the string and copies again.

**Change.** `Json.parse` gets a `String`, and `String.extract` in its form for raw positions makes a part of it with one
allocation and one copy. It is defined for all positions, so no proof is needed in the library.

**Gain.** About 30 ns a string. A record has three such strings and takes 656 ns, so at most 14 %; twitter 6 % (4,754 strings, 2.3
ms); plain strings of 2,000 bytes perhaps 1.3 times. **Proof.** Medium: the part between two positions of the index begins and
ends at a character. **Could get worse:** nothing for a `String`. For `parseBytes` it would need a second copy of the text, 1 B/B
more at the peak; there it should stay as it is. **Measure:** `read` strings_plain, records, with a `String` as input, which the
suite does not do yet. **Depends on:** nothing.

### N1. Repeated names with one search tree

**Why.** For an object with a repeated name, `mkObject` (`Json.lean:138`) builds a tree of hash values up to the first repetition,
a tree of strings up to it (`distinctKeys`, line 43), a map from strings to positions (`selectMembers`, line 119), and then checks
the result from the start.

**Change.** One map from hash values to positions. At a hit compare the names: equal means repeated; different means a collision,
and then today's way. The result is distinct because its hash values are, so it is not checked again.

**Gain.** One pass with comparisons of numbers instead of four, two of them with strings: about 110 → 35 to 40 ms for 80,000
names. **Proof.** Small to medium: an invariant of a fold, as in `Build.lean` for `selectMembers`. **Could get worse:** nothing
without repetition. **Measure:** `names_twice`, `colliding_names`. **Depends on:** nothing. It is rare in real data, hence not
among the first.

### I1. An index with half the memory

**State: tried without proofs, and worth it; the version with proofs comes next.** Documents of records keep 1.13 B/B instead of 2.25,
`Doc.parse` takes 0.89 of the time (mean of 16 files), twitter and citm_catalog 0.87 and 0.86. Nested arrays with all values used are
9 % slower. Differences from the plan below: 41 bits for the start (texts up to 256 GB) and 22 for the length; what does not fit
becomes a large integer in the same place, so there is no other constant for long texts; and the interface stays, since `Doc.index`
becomes a function with the present numbers and `entry` is computed. So it is not tied to a first release.

**Why.** Two numbers of 8 bytes for each value and name, 2.24 B/B for records, 6 for small containers, when both would fit into
one.

**Change.** One number for each entry: `first + 2^38 · (second − start)`, where for arrays and objects the number of entries
inside takes the place of the second part. 38 bits are enough for texts up to 32 GB (2^35 bytes and 3 bits for the kind); 25 bits
are left for lengths below 32 MB. A longer string or array makes this one number a large one: slower and bigger, but still
correct, since these are natural numbers. For texts above 32 GB another constant.

**Gain.** Half the index: documents of records 2.24 → 1.12 B/B, and half the peak of everything that has an index, also rejection,
`Reader` and `fromJson?`. One `push` and one read in place of two: about 4 ns an entry, 10 to 15 % for `Doc.parse` on records;
fewer cache misses. **Not only inside:** `Doc.index` is public, and so is the meaning of a node's `entry`: it steps by 1 instead
of 2, which `Doc.node?` documents. So it must come before a first release or not at all.

**Proof.** Large. The format is in the machine, `go`, `Doc.valid` and 24 modules of the proofs. The way to limit this: the machine
and `valid` keep the present index as a definition only, the document holds the packed one, and the accessors are proved to read
from it what they would read from the other. Then `Walk`, `First`, `Locate` and the rest stay. The modules `Index`, `Doc`,
`Build`, `Edit`, `Limit` and `Reader` change.

**Could get worse:** code becomes harder to read in one place; texts with one very long array. **Measure:** everything. **Depends
on:** nothing; its prototype comes before `Reader`. *Rejected beside it:* 4-byte numbers in a `ByteArray`
(Lean has no read of 4 bytes there, so four reads and shifts) and a `FloatArray` as a store of 8 bytes (conversion by bits each
time, and proofs about floats for something that is none).

### P1. Reading floats without large integers

**Why.** Typed canada: 343 ns a number, of which the index takes 29. Most of it is `nearestFloat`, for coefficients above 2^53,
with five GMP operations.

**Change.** The method of Eisel and Lemire: the coefficient times a power of ten rounded to 128 bits, from a table, with four
products of `UInt64`; if the result is too near to a boundary, today's way.

**Gain.** About 250 → 30 ns: canada typed 59 → 130 to 180 MB/s. The same table would make F1 several times as fast again, by the
methods known as Ryū and Schubfach. **Proof.** Large: bounds for the table (some 600 entries, by evaluation), and that the cut
product decides. **Could get worse:** the table, 10 KB. Intricate, but the gain is large and other libraries live from it.
**Measure:** `read-typed` canada, decimals_17. **Depends on:** nothing; the lemma about the interval of F1 would help.

### P2. Each digit read once

`number` (`Internal/Digits.lean:81`) goes over the digits three times: to the point, back over zeros, and for the value. One loop
could do all for at most 19 digits. Gain: about 45 → 30 ns a number in a tree, 10 to 20 % on canada and integers. Proof: medium.
Risk: none. Measure: `read` on the number files. Later, with P1.

### O1. Objects with the names of the one before

For records `buildFrom` looks up each name in the cache, pushes it into a new array, and compares that array with the last one.
Once the number of children is known (from a count as in M3), the names of the last object of this size can be compared with the text
first; if all agree, no array is made. Gain: about 15 ns a member, 10 to 15 % on records, and one allocation for each object. Proof: medium, in
`Build.lean`. Risk: the count made small containers slower in M3; objects of equal size with
different names pay for a comparison that mostly fails at the first name.

### D1. Deriving for types with many fields

Found in the review of #34, and older than it: `deriving` takes 1.2 s for 50 fields, 5.3 s for 100, and did not finish for 300. This
is quadratic or worse, and nobody has looked for the cause yet. Generated types of some size occur, so the cause should be found before
a release. Proof: none, as only the generation changes. Measure: the time to compile types with 10 to 300 fields.

### T1. Typed data from a tree

`fromJson?` (`FromTree.lean:21`) writes the tree as a string, copies it into bytes, indexes these and reads. For natural numbers
the string (up to 2 B/B), bytes (1) and index (2.3 and reserve) are the peak. I1 would lower it. The writing is already
faster (W1). Writing the index together with the text would save the indexing, about a third of the time, but the document then needs
the proof, inside the library, that this is the index of that text. A second reader for trees would double the class `FromJson`
and its laws. **I would leave it** if typed reading from trees stays rare.

### L1. `foldLines`: what has arrived, in pieces?

**Not possible in Lean v4.37.0 without code of our own in C.** A stream has `read` and `getLine`. `read n` is C's `fread`: it
returns when `n` bytes are there or the stream ends. `getLine` returns in time, but as a `String`, in which bytes that are not
UTF-8 have been replaced, so a wrong line could be accepted as a right one; and it reads a line of any length, against `maxBytes`.
`Std.Async` offers only sockets, timers and signals. A task that reads ahead does not help, as it waits in the same call.

What can be done: (a) `foldLinesOfFile`, which opens a path itself and reads blocks: 35 → 220 MB/s or more, no proof, and the
common case; (b) ask for a function in Lean that returns the bytes of a line, or what has arrived: about 15 lines of C beside
`getLine`, and then the default has the speed of blocks for everyone; (c) until then say clearly in the documentation when to use
`blocks := true`. I would do (a) and (b).

### Small ones, when their turn comes

* *Maps*: `TreeMap` is copied into an array before it is written (`TreeMap.lean:67`); a fold over the map avoids it. Peak 4.4 →
  about 3. Small proof.
* *Canonical writing* makes a second tree with lists (`Canonical.lean:46`, 90). An array of positions sorted for each object,
  written directly, saves the tree: peak 5.1 → 2 to 3, 16.5 for tiny objects. Medium proof. If the names are sorted already,
  nothing needs sorting: one pass to see this.
* *Cache for small documents*: below 64 entries (1 KB) no names are shared. A program that reads many small documents could keep
  one cache for all; that is a change of the interface, so a question for later.

### Where numbers are flat in the tree

`Json.num neg coeff exp` without the inner object would save 16 of 48 bytes a number, and an allocation. It changes a public type
that users match on, and every proof about trees. After M2 only numbers above 511 gain. **Not now**; before a first release it
must be decided for good, as it cannot be changed later.

## Order

By gain for the effort. Each line is one pull request, with measurements before and after.

| | Idea | Gain | Proof | Code |
|---|---|---|---|---|
| **1** | L1 (a) files with a document in each line, (b) | 6 times for files | none | 10 lines |
| **2** | D1 deriving for many fields: find the cause | types with more than 100 fields can be compiled | none | not known |
| **3** | I1 half the index, with proofs | half the memory of documents, 11 % time | large | one format, interface unchanged |
| 4 | R1 for `Reader` | texts in pieces about 5 times | medium | |
| 5 | P1 floats read | typed floats 2 to 3 times | large | a table |
| 6 | N1 repeated names | 3 times, rare | small to medium | |
| 7 | S2, then S1 strings | at most 10 % on records, with a `String` as input; escapes 1.3 times or more | medium | |
| 8 | P2 each digit read once | 10 to 20 % on numbers in trees | medium | |
| 9 | canonical writing, maps | memory at the peak, rare | medium; small | |
| 10 | O1, T1 | 10 %, or rare; O1 has the risk seen in M3 | medium | |

I1 comes before `Reader`, S1, S2, O1 and T1, since they read the index and would be proved twice. After number 4 the question is whether users need more speed at all; everything below is small,
rare or expensive.

## Ready for quick versions

A quick version is a file beside the library, without proofs, that imports it, with a program that compares its results with the
present ones on all test files and random input. Only then is it timed.

**R1 for `Reader`.** First only `runFrom` in `runPiece`. Then `go` with a flag `more`: a number that ends at the end of the bytes stops
it if `more`, and so does a complete value. After the machine has finished the cut token, `go` takes over as soon as the control is
`value`, `name` or `after`.

**L1 (a).** `IO.FS.Handle.read` in blocks of 64 KB, given to `LineReader`.

## Verified assembly, later

These loops are simple, take most of the time that is left when allocations are gone, and are compiled byte by byte, since the C
compiler cannot see that bytes further on may be read. Each is a function of a byte array and positions, so the assembly replaces
exactly one definition:

* `plainEnd` (all strings) and `skipWs` (`Internal/Scan.lean:47`, 35): the first candidates;
* `digitsEnd`, `digits64` (`Scan.lean:41`, `Digits.lean:17`): 8 digits at once, for numbers with many digits;
* `escapeStart`, `equalFrom` (`Text.lean:29`, 175): decoding, and finding a member;
* `allCopied` (`Internal/Write.lean:23`): writing strings; `lineEnd` (`Lines.lean:24`): JSON Lines; `positionFrom`
  (`Doc.lean:94`): errors.

For short strings a call costs more than the loop, as measured before, so each needs a limit by length. The product of two 64-bit
numbers with all 128 bits, for P1, is one instruction in assembly and four products in Lean. The plan above does not depend on any
of this; it changes what is around these loops, not the loops.

## What I would not do

* **Eight bytes at a time in pure Lean** (tests of whole words by bit tricks). Lean has no read of 8 bytes at any position of a
  `ByteArray` (`toUInt64LE!` is written as eight reads), so eight reads and shifts come first. Assembly does it better.
* **The method of simdjson**, two passes with bit masks: without vector instructions it is slower than one pass.
* **Reading one text with several threads.** Splitting needs to know whether a position is inside a string; the gain is only for
  single very large texts. Many texts in parallel already give 6 to 7.5 times with 8 cores.
* **Our own memory management, or C code.** It would have to be trusted. The only C I would propose is in Lean itself (L1).
* **Hash tables as objects.** More memory, the order lost, or kept separately; for few members slower.
* **Rounding numbers to floats in the tree.** Faster, but exactness is what this library promises. Who wants floats reads them
  typed.
* **Dropping the check of the UTF-8 in `slice` with a proof inside the library.** A node holds any number, so nothing is known
  about its positions without a check; S2 gets most of the gain. And no `implemented_by`: it is a claim without a proof.
* **Making the machine `run` fast throughout.** After R1 it runs for one token. It is the definition that people read and that the
  proofs are about.

## Doubts

1. *The estimates.* They count allocations and GMP operations at assumed prices. Those that removed large counted costs held (F0, R1,
   W1 to W3); those that traded one small cost for another did not (M1, M3), or gave less (O2). Of what is left, O1, S2 and P2 are of
   the second kind.
2. *The gain of O2 and S2 on real records* is small since allocation is the largest part. How many objects the typed reader
   allocates for a record, and whether all are needed, has not been studied.
3. *I1.* It is the only large gain for documents in memory, and the only idea that touches many proofs: 700 to 1,000 lines are
   expected. Why nested arrays became slower in the trial is not known yet.
4. *P1* is the most intricate idea here. It stays only if typed reading of floats matters to users; the gain is limited to data
   like canada.
