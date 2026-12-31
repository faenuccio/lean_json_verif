# Record of trials

Ideas for JsonLib that were built, measured and not adopted. Each file gives the idea and its expected gain, what was built, how it
was measured, the result as recorded, the decision and its reason, and what would make it worth trying again. Every figure comes
from a committed source, linked in the file.

The full history, in the order the work happened, stays in [`performance.md`](../proposals/performance.md), with the later work in
[`performance-followup.md`](../proposals/performance-followup.md) and [issue #44](https://github.com/faenuccio/lean_json_verif/issues/44).
Codes such as O2, X1 or D5 are the labels of sections in `performance.md` and `performance-followup.md`; the files link to them.
A trial marked **parked** has an item in the [roadmap](../../ROADMAP.md#parked).

Most results here come from rough or local exploratory runs, not from the controlled runs kept in
[`bench/results/`](../../bench/results/). Each file says how its figures were measured.

## Reading

| Trial | Result in short |
|---|---|
| [An index in two stages](two-stage-index.md) | twitter 0.79, citm 0.73, but strings_plain 3.48; the one-stage index was taken |
| [A build for `x86-64-v3`](x86-64-v3-build.md) | 0.974 over the 82 chart tests, numbers read 2 to 10 % slower; the C routines choose AVX2 at run time instead |
| [Verified assembly](assembly.md) (parked) | 1.4 times a Lean loop on long strings; after [S4](../proposals/performance.md#s4-ends-are-found-16-bytes-at-a-time), 3 to 9 % left for reading |
| [A cache of names in the document](document-name-cache.md) | walks 0.77 to 1.00, but 1.19 to 1.21 on 100,000 similar names |
| [Variants of the con-leche adapter](con-leche-adapter-variants.md) | each missed a target or a budget in local screens |

## Writing

| Trial | Result in short |
|---|---|
| [Writer batching for arrays of `UInt64`](writer-batching.md) (parked) | faster locally on short arrays; no benchmark exercises it |

## Numbers

| Trial | Result in short |
|---|---|
| [Each digit read once (P2)](digits-read-once.md) | 2 to 7 %, within the spread between builds; a narrower form was adopted later ([O10](../proposals/performance-followup.md#opportunities-worth-testing)) |
| [A typed float's scan fused with its conversion (O2)](typed-float-fusion.md) | 2.02 % of canada's tokens qualify; the wider form was slower on the whole read |
| [Binary64 floats with exact machine integers (O7)](binary64-tree.md) (parked) | integers faster, floats read +11 % to +64 % and written +52 % to +120 % |

## Strings

| Trial | Result in short |
|---|---|
| [More operations in C](more-c-routines.md) | short strings and names lose to the cost of a call |
| [Faster decoding of escapes (O3)](escape-decoding.md) | 0.967 (0.896–1.167); the control crossed parity |

## Trees

| Trial | Result in short |
|---|---|
| [Lazy strings in the tree (S7)](lazy-strings.md) | reading gains, writing and every access pay it back, and the text is retained |
| [The tree's construction floor (O4)](tree-construction-floor.md) | small_containers 0.925× to 0.949×, citm_catalog over its 3 % budget |

## Typed data

| Trial | Result in short |
|---|---|
| [Members out of order (T5 stage 2b)](members-out-of-order.md) | four proved designs; each lost on nested, sparse or in-order input, or in compile time |
| [Cutting late typed fallback (O6)](typed-fallback.md) | the retries come early on the stock inputs; deferred |
| [Fields found by words, keys or generated loops](typed-name-matching.md) | below the 10 % target on records, or losses elsewhere; length first was taken |

## Memory

| Trial | Result in short |
|---|---|
| [Reserving the index from a prediction (M1)](index-reservation.md) | 12 to 13 % faster, but more memory kept (twitter 44 % more) |
| [Arrays of the right size in the tree (M3)](tree-array-sizes.md) | small containers 5 to 11 % slower, the peak at most 10 % lower |
| [A new representation for retained documents (O5)](retained-document.md) | the existing `Doc` serves selective inspection; deferred |

## Smaller variants inside adopted changes

While an adopted change was built, other forms of it were often measured and left. They are recorded in the section of that
change in `performance.md`:

| Change | What was left |
|---|---|
| [W1 to W3](../proposals/performance.md#w1-w2-w3-the-writer-34), the writer | a table of the integers below 1000; the line start computed once for each container |
| [M2](../proposals/performance.md#m2-shared-constants-for-small-values-and-lines-33), shared small values | a table of 1000 integers: github_events took 1.27 times as long |
| [O2](../proposals/performance.md#o2-fields-in-order-when-typed-objects-are-read-37), fields in order | going forwards only and around once; keeping the old search below 8 fields |
| [I1](../proposals/performance.md#i1-an-index-with-half-the-memory-39), index of half the memory | 4-byte numbers in a `ByteArray`; a `FloatArray` as a store of 8 bytes |
| [L1](../proposals/performance.md#l1-files-with-one-document-in-each-line), JSON Lines | other sizes of blocks; four bytes in each step of the search |
| [R1 for `Reader`](../proposals/performance.md#r1-for-reader-each-piece-read-by-the-indexer-43) | keeping the index from piece to piece; the machine with jumps for everything |
| [W4](../proposals/performance.md#w4-strings-without-an-escape-are-written-many-bytes-at-a-time), strings written | blocks of 64 bytes with an exit after each; eight bytes as one word |
| [S3](../proposals/performance.md#s3-the-end-of-a-string-is-found-eight-bytes-at-a-time-51), ends of strings | words from the first byte on; digits eight at a time in the index |
| [S5](../proposals/performance.md#s5-strings-begin-with-a-block-utf-8-without-a-loop), strings begin with a block | the copy of the index at its end as a loop over `USize`: about 3 % |
| [W5](../proposals/performance.md#w5-the-text-between-two-escapes-is-copied-whole-if-there-are-few), escapes written | no count, or a copy after 16 or 32 characters; other limits of the count |
| [C1](../proposals/performance.md#c1-canonical-texts-and-maps-without-a-copy), canonical texts | a sorted copy of each object, without positions |
| [F2](../proposals/performance.md#f2-floats-written-with-one-product-of-words), floats written | the product only as a guess for the length, checked by the search |
| [F3](../proposals/performance.md#f3-two-digits-for-each-division), two digits at a time | groups of eight digits; the test for 16 digits first |
| [E3](../proposals/performance.md#e3-the-table-of-single-names-only-where-it-pays), tables of names | other sizes and thresholds of the tables; functions aligned to 64 bytes |
| [S1](../proposals/performance.md#s1-escapes-pieces-copied-whole), escapes read | limits of 12 and 16 bytes; the escape decoded in one place only |
| [N2](../proposals/performance.md#n2-reject-without-a-search-tree-for-each-object), `.reject` | an earlier trial that collected the names as strings |
| [F5](../proposals/performance.md#f5-all-digits-of-a-number-written-one-after-another), digits written | tables of two to four digits; eight digits by arithmetic on the bytes; one division by `10^f` |
| [D5](../proposals/performance.md#d5-vector-instructions-in-the-routines-in-c-ends-of-strings-ofbytes-the-index), vector routines | trial 8, the first two digits alone, undone in review; two changes of the rewrite undone; other first-byte, digit and whitespace tests of the index; entries written straight into the result array (texts with many entries 6 % slower) |

## Set aside, then adopted

These were tried and set aside at first, then adopted in another form, so they have no file here:

* The same single check of UTF-8 for `Doc` and typed data, left out in [S6](../proposals/performance.md#s6-strings-in-a-tree-are-checked-once), done as
  [S8](../proposals/performance.md#s8-strings-of-a-document-are-checked-once).
* Typed reading straight from the text without an index, left out in [T3](../proposals/performance.md#t3-typed-objects-with-fewer-allocations) and tried quickly on branch `trial/typed-quick`, done with
  proofs as [T5](../proposals/performance.md#t5-typed-data-straight-from-the-text-a-quick-version-not-proved) (#106, #107, #114).
* Objects with the names of the one before ([O1 of the old plan](../proposals/performance.md#o1-objects-with-the-names-of-the-one-before)), done in
  [E1](../proposals/performance.md#e1-trees-straight-from-the-text).
* The shortest digits of a float from the interval around it ([F1](../proposals/performance.md#f0-powers-from-a-table-words-of-64-bits-32)), done with words as
  [F2](../proposals/performance.md#f2-floats-written-with-one-product-of-words).
* Integers written by one call to C ([D4](../proposals/performance.md#d4-three-more-routines-in-c-after-yyjson) C), whose gain on integers came in Lean as
  [W6](../proposals/performance.md#w6-an-integer-below-263-written-by-pushinteger-at-once-191) (#191, branch `trial/writer-int-fast`).
* Exact tree numbers to `Float` in C ([O9](../proposals/performance-followup.md#opportunities-worth-testing), branch `trial/tofloat`), merged in #188.
* Types with alternatives read faster (#57, closed), replaced by #63 and #70.

Batching whole writer operations ([O1](../proposals/performance-followup.md#opportunities-worth-testing)) was not set aside: it was adopted in part, as W6 (above) and as
[W7](../proposals/performance.md#w7-runs-of-scalars-written-by-one-call-in-the-fast-mode-199), runs of scalars written by one call
in the fast mode (#199, branch `trial/writer-buffer`). [Writer batching](writer-batching.md) is the part that was not.

## Branches

The remote branches named `trial/*` and where each went:

| Branch | Trial |
|---|---|
| `trial/typed-quick` | adopted as T5, with proofs |
| `trial/writer-int-fast` | adopted as W6 (#191) |
| `trial/writer-buffer` | adopted as W7 (#199) |
| `trial/tofloat` | adopted as O9 (#188) |
| `trial/num64` | [binary64 tree (O7)](binary64-tree.md) |
| `trial/exact-int`, `trial/packed-onepass` | extend the O7 harness ([binary64 tree](binary64-tree.md)); no results recorded. The one-pass number scanner of `trial/packed-onepass` (a351dee) looks like a forerunner of the adopted [O10](../proposals/performance-followup.md#opportunities-worth-testing) |
