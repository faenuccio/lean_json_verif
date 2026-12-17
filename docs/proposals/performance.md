# Performance: the plan for stage C

Status: second version, 2026-12-17, after an independent review. Written against commit d9cacd1; line numbers refer to it. The
measurements exist; these are the ideas, in the order that the review left
([stage C](next-stage.md#stage-c-performance-in-pure-lean), steps 2 and 3). Nothing in the library has changed.

**In short.**

* The largest gain is in numbers: in Lean v4.37.0 every power of natural numbers, even `10^0`, is computed by GMP (the GNU library
  for large integers) and costs about 400 instructions. Writing one float does this 40 times. A table of powers and words of 64
  bits remove most of it.
* The best idea for rejected texts and for texts in pieces is the same: the indexer says where it stopped, and the slow machine
  goes on from there instead of from the beginning. The proof is of medium size.
* Four small changes need almost no proof: the reservation of the index, arrays of the right size, shared constants for small
  values, names that are not counted when a tree is written.
* The largest gain in memory, half of the index, has the largest proof. It should be decided early, since other work touches the
  same definitions, and it changes the interface.

## Basis, and how far the numbers can be trusted

* *Measured*: the reports of the benchmark suite for our library at 2bf5f23 (one core; memory; several cores; JSON Lines). They
  are being repeated because the C libraries came out too slow; our figures hold.
* *Counted*: how many values and names the test files contain, and what the C code that Lean generates does for each of them. I
  have timed nothing for this plan.
* *Counted in the review*: instructions of single functions, by stepping through compiled programs. Where this plan gives
  instructions, they come from there.
* *Estimated*: the other gains. They rest on the first two and on rough costs: 20 ns (nanoseconds) to allocate and free a small
  object, 40 to 60 ns for an operation on numbers above 2^63, which Lean hands to GMP, 2 to 3 ns for a call into the runtime such
  as `ByteArray.push`. An estimate can be wrong by a factor of 2. That is what the quick versions without proof are for.

"B/B" is bytes of memory for each byte of text. "Entry" is what the index holds for one value or name: two numbers, 16 bytes.
"Baseline" is the earlier library.

## Where the time and the memory go

| What | Now | Baseline | Cause |
|---|---|---|---|
| write typed, canada / records | 7.3 / 43.5 MB/s | 42.6 / 68.6 | powers of ten, then shortest digits by trial (F0, F1) |
| reject 1 MB, string not closed | 19.3 ms | 3.1 | machine from the beginning (R1) |
| peak when rejecting records / nested | 7.5 / 29.6 B/B | | a second index that grows from empty (R1) |
| `Doc.parse` twitter, citm_catalog | 12-13 % slower than before the memory fixes | | the index is copied at the end (M1) |
| tree of one-digit numbers, kept | 28 B/B | 24 | 48 bytes for each number (M2) |
| tree of natural numbers, peak / kept | 10.8 / 8.0 B/B | 8.7 / 6.9 | arrays grow by copying (M3), 48 bytes for each number |
| strings with escapes to a tree | 134 MB/s | 132 | byte by byte, checked and copied again (S1) |
| an object with 80,000 different names, each twice | 101-120 ms | 27-50 | four search trees (N1) |
| a shared tree of records, 8 threads | 1.6 times one thread | | reference counts on shared names (W3) |
| `foldLines` by default | 35 MB/s | | one call for each byte (L1) |
| `fromJson?` from a tree, peak | 6.8 B/B (23 for empty strings) | 1.2 (2.7) | text, bytes and index (T1) |

## The ideas

Each has a letter for its subject. "Proof" says what has to be shown; everywhere the new function is proved equal to the old one,
so that no theorem about the library is proved again.

### F0. Powers from a table, words of 64 bits

**Why slow.** `lean_nat_pow` has no fast path: each `10^k` and `2^k` with a variable `k` allocates a large integer, computes and
frees it. `Nat.log2` costs about 260 instructions, a division of small numbers about 10. They stand in all conversions of numbers:

| Where | What |
|---|---|
| `stripPowers` (`Number.lean:49`) | about 10 powers a call, whenever the last digit is 0; in `ofDigits?` this is so for `c` or `c + 1` in one trial of five. The largest part |
| `leading` (`OfFloat.lean:42`) | 4 powers, 1 logarithm |
| `ofDigits?` (line 54) | 1 power a trial |
| `Float.Model.UnpackedFloat.unpack`, from Lean's core | 7 powers |
| `pushFixed`, `isTiny` (`Internal/Write.lean:78`, 92) | 1 or 2 powers, 1 logarithm |
| `toIntUpTo?`, `toNatUpTo?`, `toIntOfBits?` (`Number.lean:144`, 156, 180) | `10^0` for every ordinary integer, and `2^bits` |

**Change.** `powersOfTen` for exponents up to 250 (behind `if h : k < size`, since `getD` would compute the power each time),
shifts for powers of 2, the logarithm and the parts of a float on `UInt64`, and no power at all for the exponent 0. In a
coefficient below 2^64 zeros are stripped by division by 10 on words.

**Gain**, instructions a number:

| | Now | Table and shifts | Words for the parts of a float as well |
|---|---|---|---|
| `ofFloat?`, canada | 33,120 | 14,369 | 8,125 |
| `ofFloat?`, two decimals | 25,638 | | 6,748 |
| write canada from a tree | 2,462 | 1,395 | |
| read `Array Nat` | 1,321 | 917 | |

**Proof.** Small: each new function is equal to the old one; `powersOfTen_get` is there. For `unpack` the bits of a word have to
be compared with those of a bit vector. **Could get worse:** nothing expected; numbers with more than 250 digits or zeros take the
old way. **Measure:** all tasks on the number files. **Depends on:** nothing.

### F1. Shortest digits of a float by comparing integers

*Only if the measurements after F0 still ask for it.* With a table and words this needs 5,009 instructions for canada and 5,659
for two decimals, against 8,125 and 6,748 after F0: 1.6 and 1.2 times.

**Why slow.** `ofFloat?` (`OfFloat.lean:72`) searches the least number of digits between 1 and 17 by bisection (`leastFound`, line
23). Each trial (`ofDigits?`, line 54) makes one or two decimal numbers and converts them back to a float; a trial that fails
always converts both. A number of 17 digits takes the trials 9, 14, 16, 17 and so 7 conversions. A coefficient below 2^53 takes
the fast path of `Float.ofScientific`; this includes many of 16 digits, all those of canada. The others go through `nearestFloat`
(`Number.lean:82`), about five GMP operations. Short numbers are hardly better: 96.87 takes the trials 9, 5, 3, 4, and 5
conversions. Arithmetic: canada has 111,126 numbers in 2.25 MB, so 7.25 MB/s are 2.8 µs a number. A record has 103 bytes and one
float: 2.37 µs typed against 0.39 µs from a tree, so about 2 µs for its float.

**Change.** The decimal numbers that are read as `x` form an interval around it: half the distance to the next float on either
side, with the ends if the mantissa is even. `leading` already computes the 18 leading digits of `x`. The same scaling gives the
half distance, with one more division. Then all is done on numbers below 2^63: the least number of digits is the one for the
largest power `p` of ten of which a multiple lies in the interval.

**Gain.** Two large divisions, about four large products, at most 17 cheap steps; the counts are above. The same function checks
numbers in canonical writing (`Canonical.lean:22`).

**Proof.** To show: a decimal number is read as `x` exactly if it lies in the interval. `toFloat_eq_iff`, `RoundsTo.between`,
`no_tie` and `Rounded.other` in `JsonLibVerif` are most of it. New are the two ends, the case of the mantissa 2^52, where the
lower half is only half as wide, and the subnormal numbers. Medium: 300 to 500 lines.

**Risk.** Wrong at the ends of the interval; the proof excludes it, and the quick version must be compared with the present one on
random floats, powers of 2 and subnormal numbers. **Measure:** `write-typed` canada, records; canonical writing. **Depends on:**
F0.

### R1. The indexer says where it stopped

**Why slow and large.** If `go` (`Internal/Index.lean:128`) fails, it returns `none`, and `parseError` (`Doc.lean:240`) starts the
machine `run` at byte 0. For an ordinary byte of a string the machine allocates three objects (in the generated C of `stepString`:
the control, the state, the result), about 19 ns. It also builds the index again, from an empty array that doubles; while it is
copied, the old and the new array exist together. `positionFrom` then goes over the text once more. `Reader` uses the same machine
for everything (`runPiece`, `Reader.lean:34`), so texts in pieces are read at about 50 MB/s at best, with a peak of 8 B/B for
natural numbers, against 360 to 700 MB/s for the whole text.

**Change.** `go` returns, in place of `none`, the arguments of its last call: mode, position, index, stack. This is a state of the
machine between two tokens. `parseError` runs the machine from there. The machine itself gets one shortcut: in the state "inside a
string" it jumps with `plainEnd` to the next byte that matters. `Reader` uses `go` for each piece, and the machine only for the
token that the end of the piece cuts.

**Gain.** Rejecting takes the first pass up to the error, one token, and the position: for 1 MB without a closing quotation mark
about 0.5 + 0.5 + 1.5 ms instead of 19.3. There is only one index, so the peak falls from 7.5 to about 2.3 B/B for records.
Reading in pieces comes near the speed of `Doc.parse`, a factor of 5 or more; its peak remains that of an array that grows.

**Two pull requests**: first `parseError`, later `Reader`, after the prototype of I1, which decides what the index is.

**Proof.** Medium. `go_eq` and the lemmas `result_*` speak only about texts that are accepted: they forget the error, so they have
to be stated again with it. For `parseError`: where `go` fails, it returns its own arguments, so "the machine from the beginning
gives what the machine gives from there" follows by the induction of `go_eq`. One trap: directly after `[` the machine expects "a
value or `]`", but `go` has only the mode `value`, and the error would come out as "a value". The stack tells the two apart: the
array has no entries yet if its entry is the last in the index; the same holds for `{`. So the state must be made from mode and
stack, and `stepValue_expected` covers the rest. For the shortcut, `result_plainEnd` is there. For `Reader`: a number that ends
exactly at the end of the piece may go on in the next one, so `go` must be told that more can follow. `feed` has to test that the
bytes so far are fewer than `USize.size`, which `go` needs, and the lemmas about tokens must hold for a text that goes on.

**Could get worse.** To return the old arguments, the checks on the next byte must come before `push` (lines 141 and 149); if the
old array were still needed after `push`, Lean would copy it, and the time would be quadratic. `Growth.lean` tests this. The
failing index stays in memory until the machine has finished. **Measure:** the `reject` series, `read-pieces`, `read-stream`, and
`read` on all files, where nothing may change. **Depends on:** nothing.

### M1. The reservation of the index

**Why.** The reservation (`reserved`, `Index.lean:225`) is 2 B/B for texts below 1 MB and 8 B/B above. `tight` (line 215) copies
the result if it has less than 1 B/B. The counts explain all three complaints:

| File | Index needed, B/B | What happens |
|---|---|---|
| twitter (0.63 MB) | 0.69 | copied at the end: 0.44 MB, about 0.08 ms of 0.72, with fresh pages 11 to 15 % |
| citm_catalog (1.7 MB) | 0.59 | copied at the end: 1.0 MB, about the same share |
| canada, gsoc, the records | 1.2, 0.2, 2.3 | not copied, or very little: not slower |
| 1 KB of records | 2.39 | just over the reservation: doubled to 4 B/B, 4.3 KB for 2.5 KB used. With the text this is the 5.2 KB that the suite measures |

**Change.** Below 64 KB reserve 2.5 B/B, which covers records; a denser text grows once. From 64 KB on, count the characters `,`
`:` `[` `{` in three or four samples of 1 KB from different places and reserve 1.25 times what this predicts for the whole. I
computed this with a single sample, the first 4 KB, for the 24 files of the suite between 64 KB and 6 MB: it suffices for all of
them, so no index would grow, but for poet with a margin of only 3 %, hence the samples from several places; and it is at most 1.9
times what is needed, except for gsoc-2018 (2.6 times, of an index of 0.2 B/B). `tight` then copies only if more than half is
unused, so neither for twitter nor for citm_catalog. To be tried first: to change only `tight`, which may be enough.

**Gain.** The 12 to 13 % back; the index of a 1 KB document from 4.3 to 2.7 KB, the whole document from 5.2 to about 3.7. The
count costs at most 4 µs, half a percent of twitter. **Proof.** None: a capacity has no meaning in Lean's logic, and `tight` is
already proved to be the identity. **Could get worse:** a text whose beginning is unlike its rest grows by doubling; a text that
only begins densely reserves too much, but pages that are never touched cost nothing. **Measure:** `read` in document mode on all
files, and the memory of many small documents. **Depends on:** I1 would halve all these numbers.

*Found on the way:* a document from `LineReader` keeps 789 bytes for a line of about 100, against 465 from `Doc.parse`, and 7.8 KB
against 5.2 for 1,000. `Line.extend` (`Lines.lean:67`) appends to an empty array, and appending reserves about twice the size. If
nothing of the line has been read before, `piece.extract i j` alone is exact. One line, no difficulty in the proof.

### M2. Shared constants for small values

**Why.** Each `true` is an object of 16 bytes, each empty string 56, each number 48 (`Json.num` and `JsonNumber`), beside the 8 in
the array. They are made again each time (`scalar`, `Json.lean:155`).

**Change.** Constants for `true`, `false`, `""`, `[]`, `{}`, and a table of the numbers 0 to 255, in lowest terms as everywhere
(10 is `1e1`). Lean does not count references to constants, so they cost nothing with several threads either. A number of at most
three digits without sign, point or exponent is looked up.

**Gain.** Kept memory: one-digit numbers 28 → 4 B/B, empty strings 21 → 3, an array of `true` about 5 → 1.6. In real data: 1,461
of the 2,109 numbers in twitter have at most three digits, 18,117 of 26,069 in lottie; none in citm_catalog or canada. Time: two
allocations less for each, so small_containers (279,307 one-digit numbers in 37 ms) could become 1.3 times as fast.

**Proof.** Small: the table holds at `i` the number `i`, and the constants are equal to what they replace by definition. **Could
get worse:** one comparison for each number; 12 KB in every program. **Measure:** `read` small_containers, array_flat, lottie;
memory of `ones`, `empty_strings`. **Depends on:** nothing.

### M3. Arrays of the right size in the tree

**Why.** `buildFrom` (`Json.lean:182`) starts each array empty. Lean grows an array to 2, 6, 14, 30 … places and copies each time:
an array of 10 is allocated four times, and at the end up to half of it is unused. This explains the peak of 10.8 against 8.0 B/B
for natural numbers.

**Change.** Count the children in the index first (`after` from child to child) and allocate exactly. For an object the count
serves both arrays. An empty container keeps `#[]`, which is a constant, while an array with the capacity 0 would be a new object.

**Gain.** Peak near what is kept, no unused places. Time about even: the count reads one number for each child (1 ns, more if it
is far away), and one or two allocations fewer for each container with more than two elements. **Proof.** None:
`Array.emptyWithCapacity n` is `#[]` by definition. **Could get worse:** many arrays with one or two elements. **Measure:** `read`
canada, records, small_containers, nested; memory of `naturals`. **Depends on:** nothing. The same for `elems?` and for typed
arrays, whose peak is 3 to 4.5 B/B for 1.1 kept.

### W1. Numbers written straight into the output

**Why.** `pushNumber` (`Internal/Write.lean:97`) makes a string for the digits (`Nat.repr`), appends it and drops it. With a
decimal point it computes `10^f`, divides twice and makes two strings (`pushFixed`, line 78). For typed integers
`JsonNumber.ofInt` first removes zeros at the end, and `pushNumber` writes them again.

**Change.** For coefficients below 2^63, digits by division by the constant 10 on `UInt64`, pushed in order by a recursion at most
19 deep, with the point at its place. `Nat`, `Int` and the fixed-size integers go there directly, without a `JsonNumber`.

**Gain.** About 40 → 15 ns for an integer of six digits, 150 → 40 for 17 digits with a point. Writing canada from a tree takes 173
ns a number now, at 117 MB/s: up to 2 times. Integers similar, records 10 %. Part of this gain comes already with F0.
**Proof.** Medium: the digits are those of `Nat.repr` (`WriteNumber.lean` has the statements about digits), and removing and
restoring zeros cancels. **Could get worse:** nothing expected. **Measure:** `write` and `write-typed` on the number files.
**Depends on:** nothing.

### W2. Constant heads of members, and compact text without functions for whitespace

**Why.** `appendMember` (`Internal/Object.lean:37`) goes through every field name byte by byte to see whether it needs an escape,
each time, although the name is a constant: a scan and four calls. `writeFrom` calls the functions of `Space` for every element,
also in compact form, and appends what they give, the empty string (`Internal/Write.lean:152`). For each array inside it passes a
new empty array of names.

**Change.** The deriving handler puts the finished text `"name":` into the program. `Space` gets a mark "nothing", tested once for
each element. The empty array of names becomes one constant.

**Gain.** About 20 → 8 ns a member, so 70 of the remaining 900 ns of a record; about 5 ns for each element of a tree. **Proof.**
Small, but in the deriving handler: each name needs the fact that nothing in it is escaped, by evaluation. **Could get worse:**
compile time of derived instances. **Measure:** `write-typed` records, documents_100k; `write` array_flat. **Depends on:** after
F0, which hides it now.

### W3. Names borrowed when a tree is written

**Why.** `names.getD i ""` (`Internal/Write.lean:153`) takes a reference to the name and gives it back. For a tree used by several
threads both are atomic. Records share one array of names, so all threads change the same counters: two changes for each member,
and about four for each object, as the fields of `Around.cons` are counted as well. `pushNumber` takes its number owned, so this
too is counted up and down. With 8 threads the processor time is 4.9 times that of one.

**Change.** `names[i]` with the proof of the bound that is already there; Lean then borrows the name. `Around` holds the object
instead of its two arrays, so the counter of the shared array is left alone. `pushNumber` borrows its number (`@&`).

**Gain.** If this is the only cause, 8 threads write one shared tree 5 to 7 times as fast as one, as twitter and canada nearly do
already, where fewer names are shared; with one thread a few percent. **Proof.** Small for the first part. Medium for the second:
the measure for termination and `Append.lean` speak about the arrays. **Could get worse:** nothing expected. **Measure:** the
suite's `cores`, shared tree. **Depends on:** do it with W2; both change `writeFrom`.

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
on:** M1 and the first part of R1; its prototype comes before `Reader`. *Rejected beside it:* 4-byte numbers in a `ByteArray`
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
With the number of children known from M3, the names of the last object of this size can be compared with the text first; if all
agree, no array is made. Gain: about 15 ns a member, 10 to 15 % on records, and one allocation for each object. Proof: medium, in
`Build.lean`. Risk: objects of equal size with different names pay for a comparison that mostly fails at the first name. Depends
on M3.

### O2. Fields in order when typed objects are read

`Doc.Node.place` (`Fields.lean:23`) compares each name with the names of the fields from the first on. This is 19 % of the
instructions for reading records. Almost always the members come in the order of the fields: start after the field found last, and
go around once. Gain: one comparison a member instead of half the number of fields, 10 to 15 % on records, more with many fields.
Proof: small to medium; the names of the fields are distinct, so the place does not depend on where the search begins. Risk: none
for members in another order, the number of comparisons is the same on average. Measure: `read-typed` records.

### T1. Typed data from a tree

`fromJson?` (`FromTree.lean:21`) writes the tree as a string, copies it into bytes, indexes these and reads. For natural numbers
the string (up to 2 B/B), bytes (1) and index (2.3 and reserve) are the peak. After M1 and I1 it falls to about 4, and the time
with W1. Writing the index together with the text would save the indexing, about a third of the time, but the document then needs
the proof, inside the library, that this is the index of that text. A second reader for trees would double the class `FromJson`
and its laws. **I would wait**, measure again after the first wave, and leave it if typed reading from trees stays rare.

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
* *Line and column* (`Doc.lean:94`) with `USize` instead of `Nat`: perhaps 1.5 → 0.8 ns a byte. Small proof. With R1.
* *Cache for small documents*: below 64 entries (1 KB) no names are shared. A program that reads many small documents could keep
  one cache for all; that is a change of the interface, so a question for later.

### Where numbers are flat in the tree

`Json.num neg coeff exp` without the inner object would save 16 of 48 bytes a number, and an allocation. It changes a public type
that users match on, and every proof about trees. After M2 only numbers above 255 gain. **Not now**; before a first release it
must be decided for good, as it cannot be changed later.

## Order

By gain for the effort. Each line is one pull request, with measurements before and after.

| | Idea | Gain | Proof | Code |
|---|---|---|---|---|
| **1** | F0 powers and words | `ofFloat?` 4 times; numbers written from a tree 1.8, natural numbers read 1.4 | small | `Number`, `OfFloat`, `Write` |
| **2** | M1, M3, M2 reservation, exact arrays, constants | 12 % on twitter, citm_catalog; 1 KB documents 30 % smaller; small values 28 → 4 B/B | none to small | 40 lines |
| **3** | R1 for `parseError` | rejection up to 8 times; peak 7.5 → 2.3 B/B | medium | `go` changes its result |
| **4** | W1, W2, W3 the writer | 1.2 to 2 times; shared trees 1.6 → about 5 | small to medium | `writeFrom`, `pushNumber` |
| 5 | F1 the interval, if it is still needed | 1.2 to 1.6 times for `ofFloat?` | medium | one function |
| 6 | I1 half the index: prototype, then decide | half the memory of documents, 10 % time | large | one format, public |
| 7 | R1 for `Reader` | texts in pieces about 5 times | medium | |
| 8 | L1 (a), (b) | 6 times for files | none | 10 lines |
| 9 | O2 fields in order | 10 to 15 % of typed records | small to medium | 10 lines |
| 10 | N1 repeated names | 3 times, rare | small to medium | |
| 11 | S1, S2 strings | 1.1 to 2 times | medium | |
| 12 | P1, P2 floats and numbers read | typed floats 2 to 3 times | large; medium | a table |
| 13 | O1, canonical, maps, T1 | 10 % each, or rare | medium | |

After number 4 the library is measured again, and the rest of this list is judged anew: costs will have moved. If I1 is wanted at
all, it should come before S1, S2, O1 and T1, which read the index.

## Ready for quick versions

A quick version is a file beside the library, without proofs, that imports it, with a program that compares its results with the
present ones on all test files and random input. Only then is it timed.

**F0.** `pow10 k := if h : k < powersOfTen.size then powersOfTen[k] else 10^k`, and the functions of the table above with it.
Check in the generated C which `lean_nat_pow` and `lean_nat_log2` are left on the usual paths.

**F1.** For `x = m · 2^e`, with `a`, `b` and the exponent as in `leading`, where `m` is replaced by `4 · m` and `b` by `4 · b`, so
that nothing below is a fraction, and `b` is multiplied by 10 if `a / b` would have 19 digits:

```
h        := a / (2m), exactly: half the distance to the next float, over the same b
h'       := h, but h / 2 if m = 2^52 and e > -1074
q, lo, hi := a / b, (a - h') / b, (a + h) / b, each with its remainder
ok j     := a multiple of 10^j lies in the interval from (a - h') / b to (a + h) / b; the ends count only if m is even
j        := count up from 0 to at most 17 while ok (j + 1); a multiple of 10^(j+1) is one of 10^j, so this finds the largest
answer   := the multiple of 10^j next to x by the rule in `ofDigits?`, or the one on the other side of x if it is outside the interval
```

I checked this method, written in Python with exact integers, against Python's own shortest digits: 200,000 random bit patterns,
all powers of 2 with both neighbours, 50,000 short decimals and 23,000 subnormal numbers gave the same number each time. The
review found no difference on 1.1 million floats. A guess of the number of digits with a check by `ofDigits?`, which the first
version of this plan had as a step before, is dropped: F0 gains more.

**R1.**

```
inductive Outcome | complete (t : Array Nat) | stopped (m : Mode) (i : USize) (t : Array Nat) (st : Stack)
go …            -- as now; every `none` becomes `.stopped m i t st` with the arguments of this call;
                -- lines 141 and 149: test `k < a.usize` before `push`
index a         := the index of `.complete`, else `none`           -- so `Doc.valid` keeps its form
parseFrom       -- on `.stopped`: run a i ⟨control of m, t, st⟩, and the position as now; the control is
                -- `valueOrClose` or `nameOrClose` if the innermost array or object has no entries yet
runFast         -- as `run`, but in the control `.string _ _ .plain` first go to `plainEnd a i`
```

Variants: (a) as above; (b) on failure drop the index and run with an empty one, which needs the lemma that an error does not
depend on the index, and saves memory. For `Reader`: a flag `more`; a number that ends at the end of the bytes is `.stopped` if
`more`, and so is a complete value. After the machine has finished the cut token, `go` takes over as soon as the control is
`value`, `name` or `after`.

**M1.** `reserved` takes the bytes: below 64 KB `5 * n / 16 + 2`; otherwise `c * n / 4096 * 5 / 2 + 64`, where `c` is the number
of `,` `:` `[` `{` in four samples of 1 KB (two numbers an entry, times 1.25), at most `n + 2`. `tight n t` copies if the size is
less than half of what was reserved. Variants: only another condition in `tight`; one sample of 4 KB at the beginning.

**M2 and M3.** In `scalar`: `if k = kTrue then jsonTrue …`; for a number of 1 to 3 digits without other characters
`smallNumbers[value]`. In `buildFrom`, at a container: `let n := children d.index (q + 2) stop'`, then `Array.emptyWithCapacity n`
for `values` and, in an object, for `names`. `children` goes with `after`. Variants: count only if the container has more than 8
entries; take half the number of its entries, without counting, if that is small.

**W1 to W3.** `pushNat out n` for `n < 2^63` by recursion on `UInt64`; the version with the point takes the number of digits after
it and pushes `.` when that many remain. Variants: one digit or two at a time. In `writeFrom`: `names[i]` in place of `getD`;
`sp.none` tested before `first`, `next`, `last`. Check in the generated C that no `lean_inc` of the name is left.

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

1. *The estimates.* They count allocations and GMP operations at assumed prices. I am surest of F0 and R1 (the costs removed are
   large and counted) and of the cause in M1 (the counts fit on every file); least of M3, W2 and O1, where a gain of 10 % can be
   eaten by one more test.
2. *F1.* After F0 the gain is 1.2 to 1.6 times in one function, for 300 to 500 lines of proof. Probably not worth it before W1 and
   P1 have been measured.
3. *I1.* It is the only large gain for documents in memory, and the only idea that touches many proofs. A prototype of `go` and
   the accessors, without proofs, shows the gain cheaply; the decision should follow from it, and be taken before `Reader`,
   strings and the later items.
4. *P1* is the most intricate idea here. It stays only if typed reading of floats matters to users; the gain is limited to data
   like canada.
5. *M2*: whether a table of 256 numbers pays in real data depends on identifiers and counts, which are often larger. The quick
   version should also try 1,024.
6. *Several threads (W3)*: that the shared counters are the cause is deduced from the code and from the processor time; no
   experiment has separated it from the memory traffic. The quick version is that experiment.
