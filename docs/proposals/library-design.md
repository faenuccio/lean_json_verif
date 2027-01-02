# The design of the JSON library

Status: carried out, 2026-12-17 (Lean v4.37.0). The library is in `json_lib/`, its proofs are in `json_lib_verif/`; §15 says where
they differ from this text, which was written before them and keeps its tense. "Today's", "present" and "old" library mean the
earlier one, last at commit 2bf5f23. The document is step 1 of stage B of
[`next-stage.md`](next-stage.md) and takes the decisions recorded there as given. Where an earlier
proposal differs ([`public-api.md`](public-api.md),
[`arbitrary-exponents.md`](arbitrary-exponents.md), [`spec-coverage.md`](spec-coverage.md)), this
one replaces it. "The specification" is `json_spec/`.

Abbreviations: RFC (Request for Comments); UTF (Unicode Transformation Format); GMP (the GNU
multiple-precision library, which Lean's runtime uses for large numbers); SIMD (single instruction,
multiple data: one instruction on 16 or 32 bytes); SWAR (SIMD within a register: the same idea on 8
bytes in an ordinary 64-bit word); SSE2 (the 16-byte instructions that every x86-64 processor has);
JCS (JSON Canonicalization Scheme, RFC 8785).

## Summary

1. **One foundation: an indexed document.** Reading checks the whole text and writes an *index*, an
   array of small numbers that says where each value starts and ends. Typed data and the tree `Json`
   are computed from text and index. So there is one parser to prove.
2. **The detour through the index costs something, and how much depends on the data.** A tree took 7
   to 13 % longer than when built directly for three large files, about 20 to 40 % longer for many
   small values and for small documents, and nearly three times as long for an array of empty
   arrays. Records cost the same either way; a plain array of small numbers took five times as long
   (§2.2). The prototypes judge each shape separately (§10).
3. **A simple machine defines the parser and computes the errors.** It takes one byte at a time. The
   fast indexer is proved equal to it; when it fails, the simple machine runs again and says where
   and why. No proof about error positions concerns fast code.
4. **The foundation is proved**: `Doc.parse` with the default options is a conforming parser in the
   sense of the specification, its index describes what the text says, and errors are reported at
   the right byte (§3.4).
5. **Fast loops: pure Lean first, then verified assembly** as an option of the same library. Pure
   Lean scans a string at 12 to 22 GB/s, against 0.45 GB/s for today's way with characters. The
   lemma that was missing for these loops is proved since #51 (§3.3).
6. **A tree cannot hold invalid data**: the names of an object are distinct by type and numbers are
   in lowest terms. The writer is total and always strict, without a hypothesis.
7. **Input in pieces comes with the library; data larger than memory is a project of its own**
   (§13).

## 1. What Lean makes cheap and what it makes expensive

All measurements: compiled with `leanc -O3`, pinned to one performance core of the i7-12700, best of
7 to 20 runs, with other jobs running on the machine. They are *rough*: differences below 10 % mean
nothing. The readers in E4 and E6 have no proofs and no options and do not decode escapes, so their
speeds are upper bounds for the real ones; they also use the 8-byte loop, which lacks one proof
(§3.3).

**E1. Scanning 8 MB for the next `"`, `\` or control byte**

| Loop | MB/s |
|---|---|
| `String`, character by character | 450 |
| `ByteArray`, index `Nat`, bound proved | 940 |
| `StateT` over `Except`, index `USize` | 1 370 |
| `ByteArray`, index `USize` | 2 350 |
| `String.getUTF8Byte`, index `USize` | 2 390 |
| `USize`, 8 bytes combined into a `UInt64` and tested together (SWAR) | 10 400 |
| *for comparison:* the runtime's `ByteArray.validateUTF8` (C++) | 1 590 |

The last pure Lean loop reads eight single bytes and combines them with shifts and ors. Its speed
shows that the C compiler does not execute these as eight separate loads. §3.3 has a faster one.

**E2. Storing one node for each of 4 million values**

| Stored | ns per node |
|---|---|
| `Array Nat`, values below 2^63 (kept in the pointer itself) | 1.7; 2.2 when the array grows |
| `FloatArray`, the bits of a `Float` used as a word | 1.8 |
| `ByteArray`, 8 × `uset` in an array of the right size | 2.4 |
| `ByteArray`, 8 × `push` | 13.7 |
| `Array UInt64`, values from 2^63 (each one allocated) | 7.0 |
| an object with two fields | 9.1 |

**E3. Taking a string out of the input**

| ns, for a length of | 8 | 32 | 1000 |
|---|---|---|---|
| `String.Slice`: no copy, but an object, and the input stays in memory | 11 | 11 | 11 |
| `String` extract | 18 | 24 | 265 |
| `ByteArray.extract`, then `String.ofByteArray` (two copies) | 33 | 39 | 292 |
| the same with UTF-8 checked again | 42 | 76 | 968 |
| `String.push` for each character (as today, `Parser.lean:75`) | 33 | 89 | 1560 |

**What follows**

* *An `Array Nat` is an array of scalars as long as the values stay below 2^63.* This makes an index
  cheap, and for the proofs it is an ordinary array of natural numbers.
* *A small `Int` has 32 bits, a small `Nat` 63* (`lean.h:1923`, `:1688`). A coefficient with 17
  digits is a GMP object as an `Int` and costs nothing as a `Nat`. In E4, replacing the `Int` by a
  sign and a `Nat` reduced the time for `canada.json` from 17 to 7 ms.
* *Copying short strings is cheap.* A slice saves 7 to 13 ns and keeps the whole input alive. So
  strings are copied.
* *Reference counts punish a second reference to an array.* The first version of the indexer in E4
  was a hundred times slower on `twitter.json`, because `t.push x |>.push (t.size + 2)` still needs
  the old `t` after the first `push`, which therefore copies the array. No theorem notices this.
  Lean v4.37.0 can: `Array.markLinear` with the environment variable `LEAN_ABORT_ON_NONLINEAR` stops
  at such a copy (tried on this very expression). It was tried on the prototype and is not used in CI
  (continuous integration), see §9.5.
* *Freeing a deep tree is safe, recursion over it is not.* With a stack of 8 MiB, freeing a tree 5
  million levels deep works; a plain recursive function on a tree overflowed between 2 · 10^5 and
  4 · 10^5 levels. So `==`, `hash`, writing and conversion of a `Json` use explicit stacks.
* `USize` needs an argument in the proofs: `a.usize` is `a.size` modulo 2^64. The fast functions
  take the hypothesis `a.size < USize.size`, checked once per document; otherwise the simple
  function runs. For a scanning loop the equality with the `Nat` version took about 15 lines (done,
  axioms `propext`, `Classical.choice`, `Quot.sound` only).

## 2. The form of the data

### 2.1 What others do

| Library | Form | What carries over |
|---|---|---|
| simdjson, [tape](https://github.com/simdjson/simdjson/blob/master/doc/tape.md) | One array of 64-bit words; the opening word of a container holds the index after its end, so it can be skipped; strings decoded into a second buffer | The array with skip pointers. Its 32-bit positions, which limit the size, do not |
| simdjson, [On-Demand](https://github.com/simdjson/simdjson/blob/master/doc/ondemand_design.md) | Values are parsed when asked for, forward only; "don't validate what you don't use" | Decoding on demand. Not the rest: we must reject an invalid text, used or not |
| [serde](https://serde.rs/impl-deserialize.html) | The format drives a *visitor* of the user's type; no tree | Typed reading without a tree. The visitor itself relies on inlining and gives us a second thing to specify |
| serde_json, [`RawValue`](https://docs.rs/serde_json/latest/serde_json/value/struct.RawValue.html) | A piece of checked text kept as text | `Node.source` gives this |
| Dafny [`Std.JSON`](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/src/Std/JSON/JSON.md) | A verified concrete syntax tree whose leaves are views of the input; a separate, unverified conversion to values | Verifying against the text. Its 32-bit sizes and its unverified upper layer do not |

### 2.2 The experiments

**E4. Three readers over the same scanning loops** (MB/s; ms in brackets)

| | `twitter` 0.63 MB | `citm_catalog` 1.73 MB | `canada` 2.25 MB |
|---|---|---|---|
| A. index only | 1770 (0.36) | 1620 (1.07) | 930 (2.4) |
| B. tree, machine with explicit stack | 640 (0.98) | 740 (2.34) | 324 (6.9) |
| C. tree, recursive functions | 590 (1.08) | 660 (2.60) | 287 (7.8) |
| D. index, then tree from the index | 600 (1.05) | 680 (2.54) | 292 (7.7) |
| *today's `Json.parse`* (branch `bench`, 1 December) | 186 (3.4) | 296 (5.8) | 45 (50) |
| size of the index ÷ size of the text | 0.7 | 0.6 | 1.2 |

An explicit stack costs nothing (B against C), also at one million levels with an 8 MiB stack. The
detour through the index costs 7 to 13 % here (D against B), but these files have long strings and
long numbers. With many small values it costs more:

| Input | direct (B) | through the index (D) | more |
|---|---|---|---|
| a document of 95 bytes | 0.46 µs | 0.58 µs | 26 % |
| `["ab",…]`, 5 MB | 25.7 ms | 32.4 ms | 26 % |
| `[[1,2],…]`, 2.4 MB | 27.0 ms | 32.6 ms | 18 to 21 % |
| `[0,1,2,…]`, 2.0 MB | 18.7 ms | 25.7 ms | 34 to 37 % |
| `[[],[],…]`, 3 MB | 6.6 ms | 18.9 ms | 190 % |

**E6. Typed data, without a tree** (ms)

| Input | straight from the text | through the index |
|---|---|---|
| 100 000 records `{"id": …, "name": …, "ok": …}`, 6 MB | 16.3 | 15.5 |
| `Array Nat`, 1 million numbers of one digit, 2 MB | 2.9 | 14.1 |
| 100 000 pairs of decimals, 2.5 MB | 3.8 | 6.8 |

Through a tree the records took 32.9 ms. For them creating strings and objects dominates, so the
index is free. Where the result is hardly more than the numbers themselves, writing the index is the
larger part of the work.

### 2.3 Recommendation

The indexed document is the only thing that the parser produces.

```lean
structure Doc where
  bytes : ByteArray
  index : Array Nat
  options : ReadOptions
  valid : Indexes bytes index              -- a proposition, absent at run time
```

* **An entry is two numbers.** The first is `8 * start + kind`. The second is, for a string or name,
  `2 * end + 1` if it contains an escape and `2 * end` if not; for a number or literal its end; for
  a container the position in the index after its last entry, which is the skip pointer. Entries
  stand in the order of the text, and a name stands before its value.
* **No size limit**: in the logic the entries are natural numbers. At run time a text below 2^60
  bytes keeps them scalar.
* **A node is a number.** `structure Doc.Node (d : Doc)` has a `Nat` and a proof, so the compiler
  represents it by the `Nat` alone. The proof makes every access total: no operation can panic.
* **Nothing is lost.** Repeated names, lone surrogates and the digits of every number are in the
  text.

**Memory.** An entry has 16 bytes, and `n` values need at least `2n - 1` bytes of text, so the index
has at most 8 times the size of the text plus 8 bytes; `[0,1,2,…]` reaches that. While the array
grows, its reserve and the copy to a new place can need up to three times as much for a moment;
counting the commas, colons and brackets first would avoid this. `Json.parse` holds text, index and
the growing tree together. For `[0,1,2,…]` the tree needs about 28 times the text (56 bytes for each
element, from the layout of the objects), so the index adds less than a third to the peak. One
number per entry would halve it (§10). The text stays in memory while the document does; strings
taken out are copies and do not keep it alive.

**The tree** `Json` is for building and changing data. Two choices differ from today:

* *An object is an array of distinct names and an array of values*, not a tree map. The order of the
  text is kept; distinctness is part of the type of the names (`Names`, §7). Today well-formedness
  is a hypothesis of the theorems (`j.WF`, `Theorems.lean:81`), because `Json.obj` holds a raw tree
  map (`Basic.lean:193`). "As many values as names" cannot be put into the type: the kernel rejects
  `Vector Json names.keys.size` in a nested inductive type (tried). So the members are defined as
  the pairs at equal positions, and a surplus on either side is ignored silently. Every function of
  the library makes equal lengths; only a direct use of the constructor `.obj` can fail to.
* *Records with the same names can share one `Names`*, so a thousand records hold their names once.
  This belongs to stage C; the form permits it.

**Alternatives rejected.** *A tree alone*: every reader then pays for all strings and numbers, twice
the time for the records of E6. *Straight into the user's type, with a parser generated for each
type*: nothing gained for records, and each generated parser would have to be proved to accept
exactly the JSON texts, also in fields that it ignores. This does not exclude a few direct readers
in the library for arrays of numbers, each proved equal to the one through the index (§10). *Slices
in the tree*: see §1.

## 3. The machine

### 3.1 States and transitions

```lean
inductive Control where
  | value | valueOrClose | nameOrClose | name | colon | after      -- between tokens
  | string (isName escaped : Bool) (s : StringState)
  | number (s : NumberState)
  | literal (rest : List UInt8)

structure State where
  control : Control
  index : Array Nat            -- what has been written so far
  stack : Stack                -- `array` or `object` with the position of its entry, the innermost first

def step (i : Nat) (b : UInt8) (s : State) : Except Kind State          -- `b` is the byte at `i`
def finish (i : Nat) (s : State) : Except Kind (Array Nat)              -- the text ends here
def run (a : ByteArray) (i : Nat) (s : State) : Except (Nat × Kind) (Array Nat)
```

The machine has no counters for limits; see below.

* `StringState`: plain; after `\`; after `\u` with 0 to 3 digits read; inside a UTF-8 sequence, with
  the range allowed for the next byte (the table of [RFC 3629
  §4](https://www.rfc-editor.org/rfc/rfc3629#section-4)). So UTF-8 is checked by the same machine,
  and the first wrong byte is reported, whether it offends UTF-8 or JSON. Outside strings every byte
  from 0x80 is an error anyway.
* `NumberState`: after `-`; after a leading `0`; in the integer digits; after `.`; in the fraction;
  after `e`; after its sign; in the exponent. A number has no end mark: in the states where it may
  end, a byte that does not continue it is treated as in `after`.
* In `after`, with an empty stack, only whitespace is allowed. The stack is a list on the heap, so
  nesting is limited by memory only.

**Suspending.** A state is a finite piece of data, and `run` on two pieces is `run` on the first and
then on the second. Reading can stop after any byte, also within an escape
or a character (§13).

**Errors.** `step` knows the byte and what it expected, so every syntax error (§7.3) arises in one
place.

**Limits are no part of the machine either.** This differs from the first version of this design, which had a
counter in the state for each. `maxBytes` is checked before anything is read, so it also bounds the
memory for the index, which is proportional to the text. The other three are checked after indexing, and only if
they are set: depth and lengths of strings in the index, digits in the text. So the default pays
nothing, the indexer and its proof are unchanged, and a text that is not JSON is always reported as such,
unless it is longer than `maxBytes`. The price: a text of permitted length that is over another limit is
indexed completely before it is refused. The position is that of the first bracket that is too deep, of
the first digit too many, or of the start of the string that is too long; if several limits are exceeded, the
earliest of these is reported. Limits come before the policies.

**Policies are no part of the machine.** Lone surrogates and repeated names are looked for in the
finished index, and only with the option `reject` (§5). So a text that is not JSON is always
reported as such, and "refused by a policy" is said of JSON texts only. The position is that of the
escape, or of the second of two equal names; if both policies are violated, the earlier position is
reported.

### 3.2 The fast indexer

```lean
def index (a : ByteArray) : Option (Array Nat)
```

It goes from token to token with a loop for each kind (§3.3), a stack of open entries (`Array Nat`),
and tail calls only. It returns `none` for every kind of failure. `Doc.parse` then calls `run` from
the beginning to obtain the error. A text that fails is read twice, which is still linear.

The loops terminate because the position grows. Where that would need a lemma about another
function, the loop tests `i < j`, which costs one comparison and makes the recursion well-founded.
So no function needs `partial_fixpoint`, as all loops of today's parser do (`Parser.lean:91`,
`:106`, `:219`, `:236`, `:278`).

### 3.3 Inner loops

All have the form `@& ByteArray → USize → USize`, a borrowed array and scalars giving a scalar,
which is what `asm_extern` can replace:

| Function | Finds from position `i` |
|---|---|
| `skipWs` | the first byte that is not whitespace |
| `plainEnd` | the first `"`, `\`, control byte or byte from 0x80 |
| `digitsEnd` | the first byte that is not a digit |
| `utf8End` | the first position where UTF-8 is violated, or the end |

The first three have the model `find p a i` on `Nat`, the first position from `i` whose byte
satisfies `p`, and `utf8End` has one of its own; a theorem for each says that model and loop agree.
The writer needs `plainEnd` on the bytes of a `String`, which is the same loop with another way of
reading a byte.

**Each loop has a small module of its own**, with the model, the fast version and the theorem that
they are equal. Nothing else knows how the loop is written.

**Order: pure Lean, then assembly.** After the improvements in pure Lean, verified
assembly ([`asm_extern`](https://github.com/kim-em/asm_extern)) can follow as an option of the same
library: a flag chooses between two modules of the same name. An experiment has tried both, the
scanning loop (`plainEnd` without the bytes from 0x80) and the flag. With the flag unset the package
`asm_extern` is not even required. The assembly took its position as a `UInt64`; `USize`, as in the
form above, is still to be tried.

**E10. The scanning loop in pure Lean and in assembly** (ns for each scan; GB/s in brackets)

| Length in bytes | 8 | 64 | 1 024 | 1 048 576 |
|---|---|---|---|---|
| Lean, `Nat` (the model) | 10.1 | 76 | 1 108 (0.9) | (0.9) |
| Lean, byte by byte, `USize` | 4.0 | 35 | 438 (2.3) | (2.3) |
| Lean, one word of 8 bytes | 2.1 | 6.6 | 84 (12.1) | (12.4) |
| Lean, four words per step | 2.1 | 3.6 | 46 (22.5) | (22.3) |
| SSE2 assembly, verified (16 bytes at a time) | 4.1 | 3.0 | 33 (30.8) | (30.9) |

So assembly gains about 1.4 times over four words per step for long strings, 2.5 times over one word per step, and loses for very short ones, where the call
costs more than the scan; the loop should look at the first bytes in Lean before calling. What the
option costs: x86-64 Linux only, Lean v4.37.0 exactly, and more to trust (`next-stage.md`, stage D). Since these measurements the
library has come to compare 16 bytes at a time in pure Lean (`performance.md`, S4).

*One lemma was missing* (proved in the kernel since #51). Both word loops are proved equal to the model, except that the test of one
word rests on `bv_decide`, which adds an axiom that trusts compiled code
(`…_native.bv_decide.ax_1_5`). The theorems of this repository should not depend on that, so the
lemma needs a proof in the kernel; until then the loop took one byte at a time (2.3 GB/s). The
readers of E4 and E6 use the word loop, so their speeds presuppose this proof.

### 3.4 The proof

There is one machine, which writes the index, and one relation between an index and the grammar:

> `Entry T b es c`: the numbers `es`, which stand in the index from position `b`, describe a value of
> the text `T` that says `c`.

It has one rule for each kind of value, with the grammar relations of the specification for strings
and numbers as premises (`Describes.lean`). It is all that the accessors have to know.

| | Statement | Proof | Lines |
|---|---|---|---|
| `index_eq` | the fast indexer computes what the machine computes, for texts below `USize.size` | each loop ends where the machine leaves the token; then induction on the bytes left | 857 |
| `run_sound` | what the machine accepts is a JSON text that says some `c`, and the index describes `c` | an invariant `Inv w s`: the bytes `w` read so far and the state `s` fit the grammar, and the index describes what is complete; one case for each transition | 963 |
| `run_complete` | it accepts every JSON text | induction on the grammar: from every state in which a value may stand, the machine gets through it | 479 |
| `run_error` | the bytes before the reported position can be continued to a JSON text, with the next byte they cannot | `Inv.viable`: each state that fits the grammar can be completed | 198, with the theorems about the index |
| `overLimit?_eq_none` | no limit is found exceeded exactly if the text is within them in the sense of the specification | the entries of the index are those of the strings and values, each once; for the digits, induction on the text beside `numerals` | 820 |
| `refused?_eq_none`, `refused?_reason` | the options refuse exactly what their treatment refuses, for a reason that is true | the same correspondence of entries | 665 |
| `Doc.parse_conforms`, `Doc.parse_enforces` | for all options `Doc.parse` is a conforming parser (`Parser.Conforms`) with the declared limits, treatment and byte order mark, and refuses what is over a limit (`Parser.Enforces`) | from the above | 592, with the next three |
| `Doc.parse_reason` | the kind of an error is true: not JSON, over that limit, or refused by that option | from the above | |
| `Doc.parse_error` | `run_error` for `Doc.parse`, with the offset of a byte order mark | | |
| `Json.parse_conforms`, `_enforces`, `_reason`, `_error` | the same for the tree, with the policy of its options | `Says.toJson`: the tree of a node is the value that the policy gives | |

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `vcgen` and no monadic reasoning. The small
changes made to the indexer for speed after the proof needed no change of the proof.

That a limit or an option is reported at its *first* violation (theorem 5 in §9.1: `Doc.parse_limit_first`,
`Doc.parse_refused_first`) needed an invariant that `Entry` does not contain: the entries stand in the order of the
text (`Order.lean`). The places are those of nodes of the document that the same text gives without limits and
options; `Walk.lean` shows that its nodes are exactly the entries of the index.

Line and column, and reading in pieces (§13), are done too.

**Comparison.** The proofs about today's parser have 4 098 lines (`JsonLibVerif/Parser/`, `Parsec/`)
and say nothing about the positions of errors. Without limits and options
the table adds up to about 3 400 with them, `feed` and `Describes` included.

## 4. Numbers

**Representation.** In a document a number is its text. In the tree it is `JsonNumber`: sign,
coefficient (`Nat`), exponent (`Int`), in lowest terms. Equal numbers are equal terms, so `==`,
`hash` and `=` agree and `1.0 == 1`. It corresponds one to one to `JsonSpec.Decimal`. `-0` is 0, as
in the specification.

*Lowest terms.* Reading drops the final zeros from the *digits* before they are converted, so no
division is needed. `make` and `ofInt` start from a `Nat`; dividing by 10 again and again would be
quadratic, so they divide by `10^(2^j)` for falling `j`.

**Long numbers** are converted by halves: `high * 10^k + low`, with the powers `10^(18·2^j)`
computed once and blocks of 18 digits in a `UInt64`. These powers are bounded by the number of
digits in the text. Writing uses the same scheme with division.

**E5**

| Digits | Reading: digit by digit (today, `Parser.lean:95`) | by halves | Writing: `Nat.repr` | by halves |
|---|---|---|---|---|
| 1 000 | 0.31 ms | 0.02 ms | 0.39 ms | 0.03 ms |
| 10 000 | 7.9 ms | 0.22 ms | 21 ms | 0.30 ms |
| 100 000 | 530 ms | 3.2 ms | – | 5.3 ms |
| 1 000 000 | – | 42 ms | – | 87 ms |
| 10 000 000 | – | 710 ms | – | 1 620 ms |

Ten times the digits cost 13 to 19 times as much above 10 000 digits. The results agreed with the
slow conversion up to 100 000 digits, and printing gave back the input for every length.

**Comparison** of two numbers: sign, then magnitude (bits plus three times the difference of the exponents), then the
coefficients aligned by a power bounded by their digits.

**Where a power of ten comes from an exponent.** In two places only: the conversion to an integer,
as `1e1000000000` has a thousand million digits, and to `Rat`, where a negative exponent does the
same to the denominator. Parsing computes no such power, so it has no option, limit or error for it.
The conversions come in two forms:

* *Without a limit:* `toInt?`, `toNat?`, `toRat`. This is the default everywhere, and no theorem
  about it has a hypothesis about size. The docstring of each warns: 12 characters of input can take
  400 MB, a few more all memory, so **whoever reads untrusted input sets a limit**. (Changed later, in #200: the
  option `maxZeros` and the limit arguments of the trees are `some 5000` by default; the conversions of
  a single number without a limit keep their names.)
* *With a limit set by the caller:* `toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`. They may append at
  most `maxZeros` zeros. The only additional outcome is the error `tooManyZeros`, and a theorem says
  exactly when it occurs.
* *Typed reading* passes the limit on. `fromString?`, `fromBytes?` and `fromJson?` take it as an
  optional argument next to the options for parsing. The result of a reader is a function of it
  (`Doc.Decode`), and `do` hands it to every nested field, so derived instances do not mention it.
  Only a reader that converts a `JsonNumber` itself has to pass it on.
* *No limit is needed* for `JsonNumber`, which keeps the exponent; for the fixed-size integers
  (`UInt8` … `Int64`), which are out of range as soon as the number is not 0 and the normalised
  exponent exceeds the number of bits; and for `toFloat`.

```lean
theorem toInt?_ok : n.toInt? = .ok i ↔ n.decimal.toRat = i
theorem toIntUpTo?_ok : n.toIntUpTo? b = .ok i ↔ n.decimal.toRat = i ∧ Allows b n.exp.toNat
theorem toIntUpTo?_tooManyZeros : n.toIntUpTo? b = .error (.tooManyZeros z) ↔
    (∃ i : Int, n.decimal.toRat = i) ∧ b = some z ∧ z < n.exp.toNat
theorem toIntUpTo?_size : n.toIntUpTo? (some z) = .ok i → n.coeff < 10 ^ k → i.natAbs < 10 ^ (k + z)
```

`n.decimal` is the number in the sense of the specification, and `Allows b k` says that `k` is
within the limit `b`. These, the same for `Nat` and `Rat`, and the statement for fixed-size integers
are proved (`JsonLibVerif/Number.lean`). The limit is compared with the exponent
in lowest terms: `10^5000` and `1e5000` are one number, and the answer must depend only on the
number. So an integer written out in full may also be over it.

**`Float`.** Core's `Float.ofScientific` is defined in Lean as the rounding of the exact product or
quotient, with a fast path for coefficients below 2^53 and exponents up to 22 in absolute value
(`Init/Data/OfScientific.lean:45`). I compared it with Python on 24 500 numbers, among them 4 500 at
or next to the midpoint of two adjacent floats, the hardest to round: no difference. It takes 2 ns
on the fast path and about 950 ns otherwise (`65.613616999999977`). So:

1. `toFloat` is core's function, with the theorem: the result is a float nearest to the number, the
   even one if there are two, and infinity beyond the range. The theorem is about core's model. (Proved:
   `toFloat_rounds`, `toFloat_overflow`.)
2. In stage C a faster path for up to 19 digits after [Lemire](https://arxiv.org/abs/2101.11408),
   with a proof that it equals the first.

*Writing a float.* For `n` = 1, 2, … 17 take the two decimals of `n` significant digits next to the
exact value, one on each side, and keep those that read back as the same float; stop at the first
`n` with one, and if both do, take the nearer, with equal distance the one with an even last digit.
If none does, write the exact expansion, which every float has, so that "reads back as the same"
holds by construction. If any decimal of `n` digits reads back, one of the two does, because the
numbers that round to a float form an interval; so the result is also the shortest. Rounding to the
nearest `n` digits alone is not enough: at a power of two the interval is not symmetric, and 46
powers of two come out longer than necessary (2^-44 as `5.6843418860808015e-14` instead of
`5.684341886080802e-14`). The rule above agreed with Python's `repr` on all 2 098 powers of two and
on 20 000 random floats; two of these needed the rule about the even digit. Since a float that reads
back from `n` digits does so from `n + 1`, the search can be binary. **Required of stage B:**
`toJson` of a `Float` loses no digit. Today only six decimals survive (`Basic.lean:165`).

## 5. Strings and names

**Decoding.** A string without escapes is copied as a whole. With escapes, the bytes go one
by one into a buffer, each escape decoded. The flag in the index says which case it is.

**Names** are compared after decoding, as sequences of UTF-16 code units; with the option `replace`,
after the replacement. So under `onAccess` the names in `{"\uD800":1,"\uD800":2}` are equal and
those in `{"\uD800":1,"\uDC00":2}` are not, while under `replace`
they are equal in both. A name without escapes
is compared in place, byte by byte, without creating a string.

**Repeated names in large objects.** `String.hash` is a public function without a secret. From its
structure (MurmurHash64A) I built 8 192 different names with *one* hash value, all valid UTF-8:

**E8**

| | `HashMap` | `TreeMap` | all pairs |
|---|---|---|---|
| 8 192 names with equal hashes | 83 ms | 1.4 ms | – |
| 4 / 16 / 64 ordinary names | 0.07 / 0.38 / 1.7 µs | 0.08 / 0.53 / 3.0 µs | 0.04 / 0.45 / 7.7 µs |
| 1 000 / 100 000 ordinary names | 0.035 / 11 ms | 0.110 / 26 ms | 2.2 ms / – |

The `HashMap` is quadratic on the colliding names. The weakness is known for this family of hash
functions ([Aumasson, Bernstein and
Boßlet](https://www.aumasson.jp/siphash/siphashdos_appsec12_slides.pdf)). So: *all pairs up to 16
names; above, a search tree of the hash values, and if two of these are equal, one of the names.*
The cost is at most `n log n` comparisons for every input. Since step N3 of performance.md a table of
the hash values with linear probing comes first; a search in it looks at no more than 64 slots, and at
a repeated hash value, at a full run, or after 4 slots for each name in all, it hands over to the
search trees, so the bound stays.

**Parsing and getting a value out are two steps.** `Doc.parse` checks the text and, by default,
accepts every JSON text, also one with a lone surrogate. The error comes in the second step, and
only if that very string is asked for: `str?` gives it, while its neighbours are read as usual. A
call that does both steps, `fromString?` or `Json.parse`, reports the error itself: `fromString?` if
the type needs that string, `Json.parse` always, as a tree cannot hold it.

**What the accessors do under each policy.** The document keeps all members and all escapes.
`allMembers?`, `units?` (the UTF-16 code units) and `source` never depend on a policy.

| Option | `get?`, `find?`, `members?`, typed readers | `toJson`, `Json.parse` |
|---|---|---|
| repeated names: `keepLast` (default) | the last, at the place of the first | the same |
| `keepFirst` | the first | the same |
| `keepAll` | error `repeatedName` if the name asked for occurs twice; `members?`: if any does | error |
| `reject` | does not occur: `Doc.parse` refused the text | |
| lone surrogates: `onAccess` (default) | error `loneSurrogate` when that string is asked for, or such a name by `members?`; other values are not affected | error |
| `replace` | U+FFFD, also in names, before they are compared | the same |
| `reject` | does not occur: `Doc.parse` refused the text | |

* `get?` distinguishes three answers: the member, `none` (there is none), and an error (ambiguous,
  or not an object). A name with a lone surrogate equals no `String`, so it is never the one asked
  for.
* Derived readers follow the same table. They ignore unknown members, so a repeated unknown name or
  a lone surrogate in an unknown member is no error for them.
* A tree can hold neither two equal names nor a lone surrogate, so for `Json.parse` and `toJson`
  `keepAll` and `onAccess` mean `reject`. Like `JsonSpec.Policy`, both refuse also for a member that
  would not be kept: `{"a":"\uD800","a":1}` gives no tree, although `get?` gives 1.
* The specification's `selectLast` keeps the place of the last occurrence instead of the first; the
  two are equal up to `Value.Equiv`, which is how the theorems are stated.

**Cost of looking up.** `get?` and `at?` go through the members or elements of one container,
skipping their values by the index: linear in their number. `position` is linear in the text before
the node. Derived readers go through the members once, whatever the number of fields. `set` on a
tree copies the names when a new one is added, so an object is built with `mkObj`, not by repeated
`set`. Whoever looks up many names in a large object reads it as a `Std.TreeMap String α`.

## 6. Writing

* **Buffer: a `String`**, with `push` (1.4 ns) and `append`. To append a `String` of 10 bytes to a
  `String` took 3.5 ns, to a `ByteArray` 13 ns, since the string is first copied to bytes.
  `writeBytes` converts at the end, `writeTo` writes the buffer out whenever it exceeds 64 KB.
* **Strings**: a string in which nothing needs an escape is copied as a whole; otherwise it is written
  character by character, or, if it is long and has few escapes, by copying the text between them. Escaped are `"`, `\` and the control characters, with the short forms where they exist.
  `asciiOnly` escapes everything else too.
* **Numbers** in one form that depends only on the number, hence canonical. `write` uses plain
  digits, unless that would append more than 20 zeros or the number is not 0 and below 10^-6 in
  absolute value; then `d.ddde±x`, the sign always written. So 2^200 is written with its 61 digits, and `1e300` does not
  become 301 digits. No power of ten is computed.
* **Deep and long data**: the writer is a loop with a stack of its own. **Required of stage B:** no
  data overflow a stack of 8 MiB, neither deep nor long; today indented writing does on a flat array
  of 100 000 elements.
* **Layouts**: compact and indented are one function, which takes the whitespace to insert as a
  parameter. One theorem covers both: whatever whitespace is inserted, the text has the value of the
  datum in the strict reading.
* **JCS ([RFC 8785](https://www.rfc-editor.org/rfc/rfc8785))**: `writeCanonical` sorts names by
  UTF-16 code units and writes numbers exactly as ECMAScript does, which uses the exponent from
  10^21. It *refuses* a number that differs from the shortest form of its nearest float, because JCS
  covers only those; rounding silently would change data.
* **A document has no writer.** Its text may contain repeated names and lone surrogates, which the
  library never writes. `Node.source` gives the raw text; `toJson` followed by `write` gives strict
  JSON in a new layout, or the error that says why it is impossible. Reformatting without a tree
  would save memory; it can be added when someone needs it, with the same refusals.

*Proved*: validity, value, round trip, for all options; the canonical form follows the
rules of RFC 8785, and is the same for two data exactly if they are equal. `pretty` has no theorem today.

## 7. The interface

The complete list of public names, except `Reader`, JSON Lines (§13.1) and the modules imported on request; §15 says what the library has instead. It
type-checks in Lean v4.37.0 with the bodies left open. Everything is in the namespace `JsonLib`.

### 7.1 Data

```lean
/-- The number `±coeff · 10^exp`, in lowest terms: equal numbers are equal terms. -/
structure JsonNumber where
  neg : Bool
  coeff : Nat
  exp : Int
  reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0
  deriving DecidableEq

/-- The names of an object: distinct by construction, in the order of the text. -/
structure Names where
  keys : Array String
  distinct : keys.toList.Nodup
  deriving DecidableEq

inductive Json where
  | null
  | bool (b : Bool)
  | number (neg : Bool) (coeff : Nat) (exp : Int) (reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0)
  | str (s : String)
  | arr (elems : Array Json)
  /-- The members are the pairs at equal positions. If the lengths differ, the surplus is ignored
  without a warning: build objects with `mkObj` or `set`, and use `obj` to match. -/
  | obj (names : Names) (values : Array Json)
```

Instances of `Json`: `BEq` (equal as JSON, order of members ignored), `EquivBEq`, `Hashable`,
`LawfulHashable`, `Inhabited`, `Repr`, `ToString` (compact), coercions from `String`, `Bool`, `Nat`,
`Int`, and number literals. `JsonNumber`: `DecidableEq`, `Ord`, `Hashable`, `OfNat`, `OfScientific`,
`Neg`, `ToString`, `Repr`. The syntax `json%` stays. There is no `LawfulBEq Json`, because `==`
ignores the order of members.

### 7.2 Options

```lean
/-- `keepAll`: a repeated name is an error when it is looked up. -/
inductive RepeatedNames where | reject | keepFirst | keepLast | keepAll
/-- `onAccess`: an error when that string is asked for; `replace`: each by U+FFFD. -/
inductive LoneSurrogates where | onAccess | reject | replace

/-- `none`: no limit. -/
structure Limits where
  maxBytes : Option Nat := none
  maxDepth : Option Nat := none
  maxDigits : Option Nat := none        -- of one number, its exponent included
  maxStringLength : Option Nat := none  -- of one string or name, in UTF-16 code units

structure ReadOptions where
  repeatedNames : RepeatedNames := .keepLast
  loneSurrogates : LoneSurrogates := .onAccess
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false

inductive Layout where | compact | indent (width : Nat := 2)
structure WriteOptions where
  layout : Layout := .compact
  asciiOnly : Bool := false             -- write other characters as \u escapes
```

### 7.3 Errors

```lean
structure Position where
  offset : Nat                          -- in bytes, from 0
  line : Nat                            -- from 1
  column : Nat                          -- in characters, from 1

inductive Expected where
  | value | valueOrBracket | nameOrBrace | name | colon | commaOrBracket | commaOrBrace
  | digit | hexDigit | escape | literal (rest : String) | stringEnd | endOfInput

inductive LimitKind where | bytes | depth | digits | stringLength

inductive ParseError.Kind where
  | unexpected (expected : Expected) (found : Option UInt8)  -- `none`: the text ends here
  | controlCharacter (found : UInt8)
  | invalidUtf8
  | overLimit (which : LimitKind) (bound : Nat)
  | repeatedName (name : String)        -- a lone surrogate in it is shown as U+FFFD
  | loneSurrogate (unit : UInt16)

structure ParseError where
  pos : Position
  kind : ParseError.Kind

/-- Which of the three reasons it is: not JSON, over a limit, refused by a policy. -/
inductive Failure where | notJson | limit | policy
def ParseError.Kind.failure : ParseError.Kind → Failure

inductive PathSegment where | name (k : String) | index (i : Nat)
inductive JsonKind where | null | bool | number | string | array | object

inductive DecodeError.Kind where
  | wrongType (expected : String) (found : JsonKind)
  | missingField (name : String)
  | unknownField (name : String)
  | outOfRange (type : String)          -- 1.5 as `Nat`, 300 as `UInt8`
  | tooManyZeros (bound : Nat)          -- an integer, but over the limit set by the caller (§4)
  | unknownConstructor (found : String) (expected : Array String)
  | wrongLength (expected found : Nat)
  | notOneName                          -- a constructor with arguments is an object with one name
  | constructorForm (name : String) (needed : Bool)  -- with arguments where it has none, or without
  | repeatedName (name : String)        -- only after parsing with `keepAll`
  | loneSurrogate                       -- only after parsing with `onAccess`
  | notCanonical                        -- only from `writeCanonical`: not the form of a float
  | impossible                          -- no error has this kind (§9.1, theorem 13)
  | custom (message : String)

structure DecodeError where
  path : Array PathSegment := #[]       -- from the root: `servers[2].port`
  pos : Option Position := none         -- of the value at fault; `none`: read from a `Json`
  kind : DecodeError.Kind

inductive ReadError where | parse (e : ParseError) | decode (e : DecodeError)
```

These and `Doc.Error` (§7.4) have `ToString`: `line 3, column 7: expected ',' or ']', found '2'` and
`line 3, column 7, at servers[2].port: expected number, found string`. Line and column are computed only when an error is
reported. A line ends with the byte 0x0A.

### 7.4 Documents

`Except` is used where a value of the wrong kind is an error, `Option` where the answer may be
"there is none".

```lean
/-- A text that has been read: the bytes and the index of its values (§2). Opaque to users. -/
structure Doc where
  bytes : ByteArray
  index : Array Nat
  options : ReadOptions
  -- valid : the index is the one that the machine computes for `bytes`
/-- A value or a name inside `d`. At run time a number. -/
structure Doc.Node (d : Doc) where
  entry : Nat
  -- valid : `entry` is an entry of `d`

/-- An error at a node. Making one costs nothing; `locate` looks up path and position. -/
structure Doc.Error (d : Doc) where
  node : d.Node
  kind : DecodeError.Kind
def Doc.Error.locate {d : Doc} (e : d.Error) : DecodeError

/-- The result of a typed reader: a function of the limit `maxZeros` (§4), which `do` passes on. -/
def Doc.Decode (d : Doc) (α : Type u) : Type u := (maxZeros : Option Nat) → Except d.Error α
instance {d : Doc} : Monad d.Decode where
  pure a _ := .ok a
  bind x f z := x z >>= (f · z)
instance {d : Doc} : MonadLift (Except d.Error) d.Decode := ⟨fun x _ => x⟩
def Doc.Decode.run {d : Doc} {α : Type u} (x : d.Decode α) (maxZeros : Option Nat := none) :
    Except d.Error α := x maxZeros

def Doc.parse (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Doc
def Doc.parseString (input : String) (o : ReadOptions := {}) : Except ParseError Doc
def Doc.root (d : Doc) : d.Node

namespace Doc.Node
variable {d : Doc}
def kind (n : d.Node) : JsonKind
def isNull (n : d.Node) : Bool
def bool? (n : d.Node) : Except d.Error Bool
def str? (n : d.Node) : Except d.Error String
def units? (n : d.Node) : Except d.Error (Array UInt16)
def num? (n : d.Node) : Except d.Error JsonNumber
def int? (n : d.Node) : d.Decode Int       -- `n.int?.run` gives an `Except`
def nat? (n : d.Node) : d.Decode Nat
def float? (n : d.Node) : Except d.Error Float
def elems? (n : d.Node) : Except d.Error (Array d.Node)
def members? (n : d.Node) : Except d.Error (Array (String × d.Node))
def allMembers? (n : d.Node) : Except d.Error (Array (d.Node × d.Node))
def get? (n : d.Node) (name : String) : Except d.Error (Option d.Node)
def at? (n : d.Node) (i : Nat) : Except d.Error (Option d.Node)
def find? (n : d.Node) (path : Array PathSegment) : Except d.Error (Option d.Node)
def source (n : d.Node) : ByteArray
def position (n : d.Node) : Position
def toJson (n : d.Node) : Except d.Error Json
/-- For readers written by hand: an error at this node. -/
def fail {α : Type u} (n : d.Node) (kind : DecodeError.Kind) : Except d.Error α
end Doc.Node
```

`elems?` gives an array of nodes, at run time an array of scalars; `for x in n` goes through the
elements without it.

**How an error gets its path.** An accessor knows only its node, so its error, `d.Error`, is the
node and the reason. `locate` finds the path by going down from the root to the container whose
entries enclose the node, and the position by counting lines. `fromString?` and `fromBytes?` call it
once, at the end, so a reader that tries several alternatives does not pay for errors that it
discards. For a name, which only `allMembers?` gives, the path is that of its object. For a node in a
member that the policy drops, the path has the name of this member, so `find?` follows it into the
member that is kept, and leads to another node or to nothing. The position is right for every node.

### 7.5 The tree

```lean
namespace Json
def parse (input : String) (o : ReadOptions := {}) : Except ParseError Json
def parseBytes (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Json
def mkObj (members : List (String × Json)) : Json
def members (j : Json) : Array (String × Json)
def get? (j : Json) (name : String) : Option Json
def at? (j : Json) (i : Nat) : Option Json
def find? (j : Json) (path : Array PathSegment) : Option Json
def set (j : Json) (name : String) (v : Json) : Option Json
def erase (j : Json) (name : String) : Json
def modify (j : Json) (path : Array PathSegment) (f : Json → Json) : Option Json
def writeBytes (j : Json) (o : WriteOptions := {}) : ByteArray
def writeCanonical (j : Json) : Except DecodeError String
def writeTo (h : IO.FS.Stream) (j : Json) (o : WriteOptions := {}) : IO Unit
end Json

def fromString? (α : Type) [FromJson α] (input : String) (o : ReadOptions := {})
    (maxZeros : Option Nat := none) : Except ReadError α
def fromBytes? (α : Type) [FromJson α] (input : ByteArray) (o : ReadOptions := {})
    (maxZeros : Option Nat := none) : Except ReadError α
def fromJson? {α : Type} [FromJson α] (j : Json) (maxZeros : Option Nat := none) :
    Except DecodeError α
def toJsonString {α : Type} [ToJson α] (a : α) : String
def Doc.Node.field {d : Doc} (n : d.Node) (α : Type) [FromJson α] (name : String)
    (default? : Option α := none) : d.Decode α   -- then `FromJson.onMissing`
```

`mkObj` keeps the last of repeated names; `set`, `modify` return `none` where there is no object or
no such path. Nothing panics, unlike `setObjVal!` today (`Basic.lean:301`). An error of `fromJson?`
has a path but no position, since the user has never seen a text.

### 7.6 Numbers

```lean
inductive ConvertError where
  | notInteger
  | negative                            -- an integer, asked for as `Nat`
  | tooManyZeros (bound : Nat)          -- the number is of the type asked for

namespace JsonNumber
def make (neg : Bool) (coeff : Nat) (exp : Int) : JsonNumber
def ofInt (i : Int) : JsonNumber
def ofFloat? (x : Float) : Option JsonNumber
/-- **Untrusted input:** `1e1000000000` is 12 characters and becomes an integer of about 400 MB; larger
exponents exhaust the memory. Then use `toIntUpTo?`. The theorems do not cover this. -/
def toInt? (n : JsonNumber) : Except ConvertError Int
def toNat? (n : JsonNumber) : Except ConvertError Nat      -- with the same warning
def toRat (n : JsonNumber) : Rat                            -- with the same warning
/-- With at most `maxZeros` zeros written out; `none`: no limit. -/
def toIntUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Int
def toNatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Nat
def toRatUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Rat
def toUInt64? (n : JsonNumber) : Option UInt64   -- and so on, for each fixed-size type
def toFloat (n : JsonNumber) : Float
end JsonNumber
```

### 7.7 Classes

```lean
class FromJson (α : Type u) where
  read : {d : Doc} → d.Node → d.Decode α
  /-- The value of a field of this type that is absent; `none`: the field is required. -/
  onMissing : Option α := none

def Json.write (j : Json) (o : WriteOptions := {}) : String
def Json.appendTo (j : Json) (out : String) : String   -- compact

class ToJson (α : Type u) where
  toJson : α → Json
  /-- Writing without a tree. The last field makes it impossible to write anything else. -/
  append : α → String → String := fun a out => (toJson a).appendTo out
  append_eq : ∀ a out, append a out = (toJson a).appendTo out := by intros; rfl
```

A hand-written reader uses `n.field` or the accessors; both fit into the same `do` block. `int?` and
`nat?` are themselves of type `Doc.Decode`, so that inside a reader they take the limit of the
caller.

Instances of both: the types of §8, and `Std.TreeMap String α` for objects whose names are data.

### 7.8 In use

```lean
structure Server where
  host : String
  port : Nat := 80
  tags : Array String := #[]
  deriving FromJson, ToJson

-- typed data, no tree
#eval fromString? (Array Server) "[{\"host\": \"a\"}, {\"host\": \"b\", \"port\": \"x\"}]"
-- error: line 1, column 39, at [1].port: expected number, found string

-- one value out of a large file; only this value is decoded
def portOf (file : System.FilePath) : IO Nat := do
  let d ← IO.ofExcept (Doc.parse (← IO.FS.readBinFile file))
  match ← IO.ofExcept (d.root.find? #[.name "servers", .index 2, .name "port"]) with
  | some n => IO.ofExcept n.nat?.run
  | none => throw (.userError "no such server")

-- read, change, write
def bump (s : String) : Except String String := do
  let j ← (Json.parse s).mapError toString
  let some j := j.modify #[.name "version"] fun _ => 2 | throw "no field `version`"
  return j.write { layout := .indent }

-- untrusted input
def careful : ReadOptions :=
  { repeatedNames := .reject, limits := { maxBytes := some 1_000_000, maxDepth := some 64 } }

-- an instance by hand, with a condition of its own
instance : FromJson Point where
  read n := do
    let p : Point := { x := ← n.field Float "x", y := ← n.field Float "y" }
    if p.x < 0 then n.fail (.custom "x is negative") else return p
```

**Hidden**, in `JsonLib.Internal`: the machine, the indexer, the inner loops, the form of the index,
the constructors of `Doc` and `Doc.Node`, the writer's stack. Public but not exposed, so that the
proof package reaches them with `import all`; this mechanism was tested in
[`public-api.md`](public-api.md) §2.2. Separate modules, imported on request: `JsonLib.Interop`
(conversion to and from `Lean.Json`) and `JsonLib.Lines` (one document per line).

## 8. Typed data

**One method reads, from a node.** A `Json` is read by writing it and indexing the result
(`fromJson?`), so that no type needs two readers. This costs a pass over the data, in the rarer
case.

**Two methods write**, `toJson` and `append`, and the class contains the proof that they agree.
Deriving generates both. A hand-written instance gives only `toJson`.

**Deriving**

* Structures become objects, constructors as in Lean core: `"c"` without arguments; with arguments
  `{"c": {…}}` if all have names, `{"c": …}` if there is one without a name, and `{"c": […]}`
  otherwise. So data written by core's derived instances can be read.
* *Reading a structure:* one pass over the members stores for each field the node of its value, the
  policy for repeated names deciding which (§5); then the fields are decoded. Decoding at once would
  be wrong: in `{"port": "x", "port": 1}` the first value does not count.
* *A missing field* takes the default value of the structure if it has one, then
  `FromJson.onMissing` (for an `Option` this is the value `none`), and is otherwise the error
  `missingField`. Today it
  is read as `null` and reported as a wrong type (`FromToJson/Basic.lean:288`). A default may depend on
  other fields, `port2 : Nat := port + 1`; the fields are decoded in an order in which this is possible,
  and defaults that depend on each other are refused.
* *An unknown field* is ignored, as by default in [serde](https://serde.rs/container-attrs.html);
  the attribute `@[json_strict]` on the type makes it an error. A name with a lone surrogate is equal to
  no string, so it is unknown. (Changed in #276: an unknown field is now an error by default, and `@[json_allow_unknown]` lets
  a type skip it.)
* *Names in JSON:* `@[json_names kind => "type"]` on the type gives the field `kind` the name `"type"`,
  and likewise constructors (`c => "…"`) and their arguments (`c.x => "…"`). Lean 4.37 allows no attributes
  on fields, so `@[json_name "type"]` on the field itself is not possible.
* *Recursive types:* the generated functions terminate, because an inner node has fewer entries
  below it. Today they are `partial` (`Deriving.lean:187`, `:209`), and nothing can be proved about
  them.
* *Question marks:* as in Lean core, one at the end of the name of a field is left out: the field `shape?` is
  the member `"shape"`, and a member `"shape?"` is an unknown one. An argument of a constructor keeps it, also as in core.
* *Refused, with a message:* two parts with the same name in JSON, also two fields `a` and `a?`, and also if inherited;
  names in `json_names` that do not exist; types defined by mutual recursion, families of types, proofs and parts whose
  type depends on another part. Their readers are written by hand.
* *Proofs:* `deriving FromJsonSpec, FromJsonErrors` in the proof package (§9.1) defines what is right for the
  type and proves that the derived reader does it.
* *A limit that remains:* a recursive user type is read by recursive functions, so its depth is
  bounded by the stack. Data from an untrusted source need `maxDepth`. The library's own types have
  no such bound.
* *Writing* (`deriving ToJson`): the fields in the order of their declaration, the inherited ones as Lean lists them; Lean
  core sorts them by name. A field with a question mark and a type `Option` is left out for `none`, as in core, unless it has a default
  other than `none`: then it is `null`, since the reader would take the default for an absent field. Any other `none` is
  `null`. A recursive type may occur inside `Array`, `List`, `Option`, pairs and derived types that are not recursive
  themselves; other places are refused. For each type a theorem says what its tree is (`instToJsonT.eq`, for a constructor `c`
  `instToJsonT.eq_c`).

**The law**

```lean
/-- Which data come back if they are written, and read with the limit `z` on zeros. -/
class JsonOk (α : Type) where
  Ok : Option Nat → α → Prop := fun _ _ => True

/-- For nodes with fewer than `b` entries from them on. -/
class LawfulJsonBelow (b : Nat) (α : Type) [ToJson α] [FromJson α] [JsonOk α] : Prop where
  /-- `n.Says c`: the node `n` of a document says `c`. `Gives c j`: the value of `c` is that of the tree `j`, up to the
  order of members. -/
  read_toJson {a : α} {d : Doc} {n : d.Node} {c : Content} {z : Option Nat} (h : n.Says c) (hb : n.rest < b) :
    d.options.Gives c (toJson a) → Ok z a → FromJson.read n z = .ok a

/-- Reading back what was written gives the same datum, from whatever text it is read. -/
abbrev LawfulJson (α : Type) [ToJson α] [FromJson α] [JsonOk α] : Prop := ∀ b, LawfulJsonBelow b α

/-- The main consequence, under the default options. -/
theorem fromString?_toJsonString_default {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (a : α)
    (h : Ok none a) (hs : (toJsonString a).utf8ByteSize < USize.size) :
    fromString? α (toJsonString a) = .ok a
```

* *The limit on zeros* matters only for `Nat` and `Int`: `Ok (some m) n` says that `n` has at most `m` zeros at its end. For
  `none` it is true. An earlier version had a function `zeros` next to `Ok`; one predicate is simpler to derive, since
  for a recursive type it is the least relation that holds for a datum if it holds for the parts, like `T.Right`.
* *The bound `b`* serves the induction over recursive types, as in `FromJsonSpec` (§9.1). It does not appear in what
  the user states.
* *`Ok`* makes the law usable for types with exceptions. For `Float` it excludes `-0.0`, which comes
  back as `0.0`; for a structure or array it says that all parts are `Ok`. The infinities and NaN
  (not a number) are written as the strings `"Infinity"`, `"-Infinity"` and `"NaN"`, as in Lean
  core, and come back; Lean has only one NaN. Each instance, also a derived one, comes with a `simp`
  lemma that spells out its `Ok`.
* *Instances:* `Bool`, `Nat`, `Int`, `Float`, `String`, `Unit`, `JsonNumber`, the fixed-size
  integers; `Array`, `List`, `Prod` of lawful types; `Option α` if `α` is lawful and never written
  as `null` (`Option (Option α)` loses a distinction). `deriving LawfulJson` for structures and
  inductive types; it refuses a type with a part that has no instance, and says why. For `Json` (up to `==`) and `TreeMap` (up to equal members) there are theorems of
  the same form.
* *The law does not say that a reader refuses what it should*: a reader giving 44 for `300 : UInt8`
  satisfies it. That is theorem 12 in §9.1.

## 9. Proofs

### 9.1 What the user sees

`d.root.content : Content` and `j.value : Value` are defined in the proof package *through the
public accessors* (`kind`, `num?`, `units?`, `elems?`, `allMembers?`; `Json`'s constructors), so
that a statement can be read without knowing the index. Statements are abbreviated.

| | Theorem | Content |
|---|---|---|
| 1 | `doc_conforms`, `json_conforms` | `Doc.parse` accepts exactly the JSON texts that are within the limits and not refused by the options, and `JsonBytes .none b d.root.content`; equality of names is that of §5. `Json.parse` and `toJson` give the value that the specification's policy assigns. (After a byte order mark, if `skipBom`.) |
| 2 | `parse_default` | with the default options `Doc.parse` accepts every JSON text |
| 3 | `error_kind` | the reason given is true: not JSON, over that limit, or refused by that policy |
| 4 | `error_position` | not JSON: the text before the position can be completed, with the next byte it cannot; or the text ends there, can be completed and is not complete |
| 5 | `limit_position`, `policy_position` | over a limit: the first bracket too deep, the first digit too many, or the start of the first string too long, whichever comes first (§3.1). Refused: the first lone surrogate, or the first name that repeats an earlier one of its object (equality as in §5), whichever comes first |
| 6 | `line_column` | line and column are the numbers of line ends and of characters before the offset, plus one |
| 7 | `write_strict` | for every `j`, layout and option: the output is a JSON text with the value of `j` in the strict reading |
| 8 | `parse_write` | `Json.parse (j.write o) = .ok j'` with `j' == j`, for every `j`, under the default options, if the text is shorter than `USize.size` bytes |
| 9 | `beq_iff` | `a == b ↔ Value.Equiv a.value b.value`; `hash` respects it |
| 10 | `writeCanonical_inj` | for data that are not refused: equal canonical texts ↔ equal data; the text satisfies the rules of RFC 8785; there is one exactly if each number is the shortest form of a float |
| 11 | `toInt?_ok`, `toInt?_error`, `toIntUpTo?_ok`, `toIntUpTo?_tooManyZeros`, the same for `Nat` and `Rat`; `toFloat_nearest`, `compare_iff` | conversions and order, against `Decimal.toRat`; a limit on appended zeros appears only where the caller sets one (§4) |
| 12 | `read_iff`, for each type of the library | a typed reader accepts exactly what it should: `UInt8` gives `k` if and only if the node is a number equal to `k`. For arrays and maps in terms of their parts; deriving generates it for structures: each field is read from the member with its name, or has its default; for inductive types: the constructor is the one named, and its arguments are read |
| 13 | `read_error`, `locate_path` | the kind of a decoding error is true of its node; the node's text starts at the position; for a node reached by `get?`, `at?`, `find?`, `elems?` or `members?`, `find?` with the path leads from the root to the node |
| 14 | `LawfulJson` instances | round trip of typed data |
| 15 | `get?_value`, `get?_iff`, `parse_ordered`, `set_value`, … | the accessors, against content and value; the kept members stand in the order of the first occurrences of their names |
| 16 | `Reader.read_ok`, `Reader.read_eq`, `LineReader.read_eq` | reading in pieces (§13) |

They go into `json_lib_verif/ChallengeLib.lean`, in place of those about the earlier library, and are checked by
`lake comparator`.

**Outside the theorems:** time, memory and the stack. That nothing is quadratic, that nesting does
not overflow the stack and that arrays are not copied is measured and tested, not proved. The
compiler, the runtime and GMP are trusted, as for every Lean program.

### 9.2 Model and fast version

| Component | Model, used in the proofs | Fast version | Link |
|---|---|---|---|
| Parser | `run`, byte by byte | `index` | `index_eq` (§3.4) |
| Inner loops | `find p a i` on `Nat` | `USize`, then words of 8 bytes, now marks for 16 bytes (S4 of `performance.md`); perhaps assembly | one equality each |
| Digits to number | `digitsVal` (specification) | by halves | equality |
| Number to digits | `Nat.toDigits 10` | by halves | equality |
| Decoding strings | `characters` of the units (specification) | bytes into a buffer | equality |
| Repeated names | `selectLast` (specification) | all pairs, or a table of hash values and search trees | equal up to the order of members |
| Writer | recursive function to `List Char` | loop with a stack and a buffer | equality |
| `toFloat` | core's model | fast path (stage C) | equality |

The fast versions are ordinary definitions with a theorem, or use `@[csimp]`, which demands the
theorem. No `implemented_by`, and no `extern` of our own without the option for assembly.

### 9.3 Conformance

The specification provides what this design needs (`JsonSpec/Spec/Conformance.lean`):

* `Doc.parse` conforms, by default with the treatment `keepAll`: a document keeps repeated names and lone
  surrogates. With an option `reject` the treatment refuses them, and with `replace` it replaces lone
  surrogates, since `str?` does. `keepFirst` and `keepLast` act in `get?` and `find?` only: the document still
  lists all members.
* `Json.parse` conforms with the treatment that its options name, `keepAll` and `onAccess` read as
  `reject`.
* The limits are `Limits`: bytes, depth, strings by their UTF-16 code units, and digits as a
  limit on numbers as written. The library also promises to refuse what is over them
  (`Parser.Enforces`).
* The specification has no statement about the reason or the position of an error beyond "not JSON
  is said only of texts that are not JSON". Theorems 3 to 6 go further and are stated here.

### 9.4 Order

Done: the machine, the indexer, all accessors, the conversions of numbers, the tree and its accessors, typed
reading for the types of the library, and for `Doc.parse` and `Json.parse` with all options: conformance, limits, the
kind of an error, the position where a text is not JSON, the first violation of a limit or option; line and column, the
text of a node, kind, path and position of a `DecodeError`, `deriving FromJson` with its proofs; `write`,
`writeBytes`, `writeTo`, `==` and `hash`; `ToJson`, with the shortest form of a `Float`; `writeCanonical`; changing a
tree; `fromJson?`; maps with strings as keys; the order of numbers; `deriving ToJson` and `LawfulJson`; input in pieces and JSON
Lines. What differs from this design is listed in §15.

### 9.5 Risks

| Risk | Answer |
|---|---|
| Limits cost time | Not by default: they are separate passes, run only if set (§3.1). Their cost has not been measured |
| The grammar or conformance changes | Only `Describes`, `Sound`, `Complete` refer to the grammar, and only `parse_conforms` to conformance |
| An array is copied unnoticed, code becomes quadratic | `lake test` measures how the time grows. `LEAN_ABORT_ON_NONLINEAR` does nothing unless the arrays are marked in the library (`Array.markLinear`); the marks stay on the results, so a caller who keeps a tree and changes it would be stopped too. With marks in a copy of the prototype, 557 measurements found no copy in parsing, decoding, trees, pieces and lines |
| A new Lean release changes the compiler or `Array Nat` | The benchmark runs before and after each upgrade |

## 10. Prototypes

Without proofs unless stated, in the `bench/` suite, with all options of the default profile and
escapes decoded. **They are compared by reading a text and using every value** (the task `read-use`:
all strings decoded, all numbers converted), by typed reading, and by building the tree. The time
for the index alone does not count: it only puts the work off. Inputs: the three *whole files*;
*small values*, that is documents of about 100 bytes, `[0,1,2,…]`, `["ab",…]`, `[[1,2],…]`; and long
strings, escapes, 17-digit decimals, deep nesting.

| | Build | Decides | Measurement that decides |
|---|---|---|---|
| **1. Index** | `Doc.parse` with the index of §2.3, accessors, the tree from the index, typed reading for two record types. With the proof that indexer and grammar agree | Whether the foundation holds | Not slower than today's library on any point; the proof is done without a change to the shape of the code |
| **2. Direct tree** | The same machine building `Json` at once, with the same inner loops | Whether the tree needs a reader of its own | The index alone suffices unless the direct tree saves so much that the way through the index takes more than 1.25 times as long on two of the three whole files, or more than 1.5 times on two of the four small values |
| **3. Direct typed** | Readers without an index for small records, `Array Nat`, `Array Float` and `Array (Array Float)` | For each shape separately, whether it gets a direct reader | The way through the index takes more than 1.5 times as long |

**Result of prototype 1** (rough, 2 rounds, with other jobs running; MB/s, against today's library,
commit d037843). It was not slower on any of the 19 points measured. *To be confirmed:* these figures
predate a change of the function that writes a decoded escape (`pushChar`, now with arithmetic instead of bit
operations, for the proof), and `strings_escapes` had no margin.

| `read-use` | today | prototype | | `read-use` | today | prototype |
|---|---|---|---|---|---|---|
| `twitter` | 159 | 314 | | `array_flat` | 105 | 173 |
| `citm_catalog` | 255 | 598 | | `small_containers` | 46 | 48 |
| `canada` | 41 | 275 | | `nested_100` | 53 | 54 |
| `documents_100k` | 82 | 98 | | `object_flat` | 37 | 48 |
| `records` | 86 | 145 | | `strings_escapes` | 130 | 131 |

Typed reading: `records` 78 → 138, `documents_100k` 72 → 118, `canada` 15 → 61. Where hardly more than
small objects are made, the gain is small or none. Memory is higher on five points, by up to twice
(`twitter` 3.4 → 6.7 bytes for each byte of text), probably because the index reserves its space at once
(not tested).

* *If prototype 2 goes against the index*, one number per entry is tried first; if that does not
  suffice, the direct tree is added, proved equal to the one through the index.
* *Prototype 3 does not question the foundation.* A direct reader is a later addition in stage C,
  proved equal to the indexed one, errors included: when it fails, the indexed one runs. E6 suggests
  that arrays of numbers will get one and records will not.
* *`[[],[],…]`* is measured and reported but does not decide: it is far from real data, and still
  read at 158 MB/s.

Within prototype 1:

* *`ByteArray` or `String` as the text.* Strings come out of a `String` 15 ns faster, but
  `asm_extern` is documented for a `ByteArray`, and bytes as input would be copied. Recommended:
  `ByteArray`.
* *UTF-8 checked first or in the string loops.* The runtime's check of the whole text (E1: 1.6 GB/s)
  takes about as long as the index of `twitter` (1.7 GB/s, without any check). Checking only strings
  with a byte from 0x80 should save most of it.
* *Two numbers per entry or one*, with the end found again when needed: at most 4 times the text
  instead of 8, and less to write, which is what costs time for small values; against slower
  access. Not tried; the prototype has two.

## 11. Decisions

**Settled**

* The indexed document is the foundation, subject to the criteria of §10.
* The new package takes the name `JsonLib` when the old one goes (done); until then it was `json_lib_new/`.
* Objects ignore unknown fields by default; `@[json_strict]` makes them an error. (Changed in #276: unknown fields are errors by
  default, and `@[json_allow_unknown]` lets a type skip them.)
* Assembly can follow as an option after the trials in pure Lean (decided on 2026-12-17: left out for now).
* The precise benchmarks come before streaming, except for what is easy (§13).
* Lone surrogates: a document is accepted as it is; the error comes when that string is asked for; a
  tree refuses; nothing is replaced unless asked (§5). Today's library replaces.
* Conversions of numbers have no limit unless the caller sets one (§4).
* The writer loses no digit of a `Float` and does not overflow the stack on long or deep data (§4,
  §6).

## 12. Packages, modules, and who can work in parallel

`json_lib_new/` (package and root module `JsonLibNew`, *namespace `JsonLib`*) and
`json_lib_new_verif/`, until they took over the names `json_lib/` and `json_lib_verif/`. Because the namespace is final from the start, taking over the name changes
only directories and `import` lines. The old and the new library cannot be imported together; the
fuzzer and the benchmark compare them as separate programs, as they do with other libraries. The new
library, like the old one, depends on no package.

| Module | Content | Needs | Group |
|---|---|---|---|
| `Types`, `Options`, `Errors` | §7.1 to 7.3 | – | first, together |
| `Internal.Machine` | states, `step`, `run` | `Types` | Reading |
| `Internal.Scan.*` | one module for each inner loop: model, fast version, equality | – | Reading; then assembly |
| `Internal.Index`, `Doc` | indexer, nodes, accessors | `Machine`, `Scan` | Reading |
| `Number` | conversions both ways, comparison, `Float` | `Types` | Numbers |
| `Internal.Unescape`, `Internal.Names` | strings, repeated names | `Scan` | Strings |
| `Write` | writer, layouts, JCS | `Types`, `Number` (digits) | Writing |
| `Json` | operations on the tree, `==`, `hash` | `Types` | Writing |
| `Reader`, `Lines` | input in pieces, JSON Lines (§13.1) | `Machine`, `Doc` | Reading, after the proof |
| `FromToJson`, `Deriving`, `Elab` | classes, instances, deriving, `json%` | signatures of `Doc`, `Write` | Typed data |
| `Interop` | on request | `Json` | last |

**The interfaces that are fixed first**, as a file of signatures with the models as bodies, so that
everything compiles and can be used at once, slowly:

* `Types`, `Options`, `Errors` as in §7;
* between scanning and the rest: `ByteArray → USize → USize` with the model `find p a i`;
* between reading and numbers: `numberOfText (a : ByteArray) (start stop : Nat) : JsonNumber`, whose
  result denotes the number of that text;
* between reading and strings: `decode (a : ByteArray) (start stop : Nat) (o : LoneSurrogates) :
  Option String`;
* between reading and typed data: the accessors of `Doc.Node` in §7.4;
* between numbers and writing: `JsonNumber.appendTo (n : JsonNumber) (out : String) : String`.

After that, *Reading*, *Numbers*, *Writing* and *Typed data* proceed at the same time, each with its
file in the package of the proofs.

**Moving over** (done)

1. `json_lib_new/` beside the old library; the fuzzer runs on both.
2. When theorems 1 to 9 are proved, the examples, the fuzzer and the benchmark move to the new
   library. The old one gets no more changes. (The benchmark measures a library at any commit, so it keeps the old one.)
3. When typed data are done and the list "Done when" of stage B is satisfied: the old `json_lib/`
   and `json_lib_verif/` are removed, the new directories renamed. The last commit with the old
   library is 2bf5f23.

For users of the old library the root README has a table. `Json.parse` and deriving keep their names; `compress` becomes
`write`, `pretty` becomes `write { layout := .indent }`; errors have types instead of being strings;
pattern matching on `.obj` and `.num` changes.

## 13. Streaming: what it would take

There are two quite different things. §13.1 is done, and its description is that of the result. §13.2 is done for the elements
of one array (`JsonLib.Stream`; the decision and contract are in [`streaming.md`](streaming.md)); its sizes below were estimates.

### 13.1 Input in pieces, then the usual document

The data fit in memory but arrive in pieces, from a network or a pipe.

```lean
inductive Reader             -- waiting for three bytes, if `skipBom`; or the machine's state and the bytes so far
def Reader.start (o : ReadOptions := {}) : Reader
def Reader.feed (r : Reader) (piece : ByteArray) : Except ParseError Reader
def Reader.finish (r : Reader) : Except ParseError Doc
def Reader.read (pieces : List ByteArray) (o : ReadOptions := {}) : Except ParseError Doc
def Doc.parseStream (h : IO.FS.Stream) (o : ReadOptions := {}) : IO (Except ParseError Doc)
```

* *What it gains.* Not memory: the document needs the whole text anyway, and whoever only wants the
  result can collect the pieces and call `Doc.parse`. It finds a syntax error or a text longer
  than `maxBytes` with the piece in which it stands, and works while waiting. (With `skipBom` an error in the first two
  bytes is reported when the third has arrived.) The other limits and the
  policies `reject` are checked on the finished index, so `finish` reports them.
* *Code:* the fast indexer reads each piece, and the machine of §3.1 the token that the end of the piece cuts, with jumps
  (`Internal.Pieces`). This only finds errors early: the index is thrown away after each piece, and `finish` reads the whole
  text once more with `Doc.parse`, which needs less memory than to let an index grow with the text. Together this takes two to three
  times as long as `Doc.parse`. If something is wrong, the machine reads the piece byte by byte and says what it is.
  `feed` appends to the bytes that it has and does not copy them, provided that the old reader is not used again.
* *Theorems,* about 1200 lines: `Reader.read_ok`: the pieces give a document exactly if `Doc.parse` gives one for the whole text, and the same one.
  `Reader.read_eq`: the errors are the same too, wherever the text is cut, if it is not longer than `maxBytes` and
  `USize.size`. Without this condition it is false: `Doc.parse` looks at the length first, and a reader may have
  reported a syntax error before the limit was reached. `Reading.feed_early`, about the internal `Reading`: if a piece is
  accepted, then no error of syntax stands before its end, whatever follows, as long as the whole text is shorter than `USize.size`. With
  `skipBom` a `Reading` begins only when three bytes have arrived, so an error in the first two is reported with the third.

**JSON Lines**, one document per line, covers many files larger than memory.

```lean
structure LineReader         -- the number of the line and its bytes so far
def LineReader.start (o : ReadOptions := {}) : LineReader
def LineReader.feed (r : LineReader) (piece : ByteArray) : Array (Nat × Except ParseError Doc) × LineReader
def LineReader.finish (r : LineReader) : Option (Nat × Except ParseError Doc)
def Doc.foldLines (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β) (o : ReadOptions := {}) (blocks := false) : IO β
def Doc.foldLinesOfFile (path : System.FilePath) (f : β → Nat → Except ParseError Doc → IO β) (init : β) (o : ReadOptions := {}) : IO β
```

* The file is cut at the byte 0x0A, which is never part of a longer UTF-8 sequence and is an error inside a
  string, and each line goes to `Doc.parse`. Between tokens 0x0A is legal JSON, so refusing a
  document that spans several lines is a rule of this format. A byte 0x0D before the line end is
  whitespace. Lines of whitespace only are skipped, and the last line needs no line end.
* Each line comes with its number in the file and its own result, so the caller decides whether to go on after an error.
  Line and column of a position are those in the file.
* The limits are for each line. Of a line over `maxBytes` at most `maxBytes + 4` bytes are kept, which suffice for the error; it is
  reported at the end of the line, so that the next line can be read. A byte order mark is skipped, with `skipBom`, before the
  first line only.
* *Theorem:* `LineReader.read_eq`: wherever the text is cut, the results are those of `Doc.parse` for each line.

### 13.2 Data larger than memory

Neither text nor index can be kept, so results must be given out before the end. `Doc` and
everything built on it, accessors and typed readers, do not apply directly.

| | Elements of one large array, each as a `Doc` | A sequence of events ("object begins", "name", …) |
|---|---|---|
| Code | the machine follows the nesting, keeps the bytes of the current element, and passes them to `Doc.parse` | a token buffer across pieces, decoding of strings and numbers from it, the type of events, a way to pull them |
| Reused | machine, `Doc`, typed readers, deriving | machine, decoding; not the index, the accessors or deriving |
| Theorems | the elements given out are those of the array; after an error, those of a text that can still be completed | the events determine the content and the content the events; the same for a text cut off; then, for each consumer, what it computes |
| Size (estimate) | a tenth of the reading part | a third of the reading part or more, with an interface of its own to design and measure |

Both have weaker guarantees, which no implementation can avoid:

* a value is given out before it is known that the rest is JSON;
* "the last of repeated names wins" and `reject` need the memory of all names of an open object, so
  events can only report repetitions. Inside an element of an array the usual policies hold;
* one string or element may itself be larger than memory, so limits are needed for a bound.

### 13.3 Conclusion

13.1 belongs to the library. **Leave 13.2 until after the precise benchmarks.** Then begin with the elements of a large
array, the common case, and add events only if somebody needs them.

## 14. Not included

Parallel reading; comments, final commas and other extensions of
JSON; JSON Schema; keeping the layout of a document that is changed.

## 15. Where the library differs from this design

State of the library, 2026-12-17. Names in §9.1 that stand for several theorems are not listed; the README gives the real ones.

**Not there**

| Promise | Instead |
|---|---|
| `ParseError.Kind.failure`, the type `Failure` (§7.3) | the constructors of `ParseError.Kind` |

**Different**

* *A document keeps one number for each entry, not two* (§2.3), so the finished index has at most 4 times the size
  of the text, unless the text is nested millions of levels deep (see below). The number holds the
  first of the two and the length of the entry, for a container the number of entries in it; `JsonLib.Internal.Packed` describes it.
  The machine and the proofs keep the two numbers: `Doc.index` gives them, and every accessor is proved to read what stands there.
  An entry behind the first 256 GB of a text, a string of more than two million bytes, a number of more than four million, or a container
  with more than four million entries needs a large natural number, which is slower and takes more memory. In `[[[…]]]` that are all
  arrays but the innermost four million. Reading such a text took 26 bytes for each byte at a depth of 20 million, where two
  numbers for each entry took 20, and 30 at 60 million. `maxDepth` does not prevent this, as it is checked on the finished index;
  `maxBytes` does.
* *A reader that takes a text in pieces reads it twice* (§13.1). The fast indexer looks for errors while the pieces arrive, and keeps no
  index; at the end it reads the whole text and writes the index.
* *The index does not reserve 8 times the text* when the text is short (§2.3). Below 1 MiB it starts with 1 byte for each byte of
  text and grows; above, the unused part of the reserve is never touched, so it takes no memory. An index that is small for its
  text is copied into an array of its size.
* *Little is hidden* (§7.8). Only the constructor of `Doc.Node` is private. All definitions are public and exposed, those of
  `JsonLib.Internal` and the constructor of `Doc` included. The README lists which names are the interface.
* *A node has no proof that it is one of its document* (§2.3, §7.4). `Doc.Node` is a number only. The accessors are total
  nevertheless, since the index gives 0 outside its range. Nodes come from the accessors and from `Doc.node?`, which checks the
  number; only `Internal.node`, or a tactic that uses the private constructor, makes one of any number, and for that the accessors return something arbitrary. The theorems are
  about nodes of the document.
* *The limit on zeros is an option* (§4, §7.4). `maxZeros` is a field of `ReadOptions`, and `Doc.Decode d α` is
  `Except d.Error α`: there is no `run`, and `int?` and `nat?` follow the options of the document. Only functions on a tree take
  the limit as an argument.
* *`Reader` has two theorems* instead of `feed_eq`, since equality of the errors fails for a text over `maxBytes` (§13.1).
* *JSON Lines:* a line over `maxBytes` is reported at its end, not while it is collected. Line and column of a position
  are those in the stream, but `offset` is relative to the line. The module is imported with the library, not on request.
* *`Expected.literal`* does not say what is left of the word (§7.3).
* *`EquivBEq Json` and `LawfulHashable Json`* are in the proof package (§7.1).
* *Maps* have their round trip as a theorem of their own, up to equal members; data that contain maps or a `Json` have none.
* *The challenge file* (§9.1) is `json_lib_verif/ChallengeLib.lean`, compared with the proofs by `scripts/check_library.sh`.
* *The fuzzer* (§12), `json_lib_fuzz/`, also has a model of the library in Python.
* *Records with the same names share one `Names`* already (§2.3 left it to stage C).
* *Elements of a large array* (§13.2; added 2026-12-30) are each read by `fromBytes?` with the element options, not as a `Doc`. Two
  limits of the reader bound the memory, `maxElementBytes` and `maxOtherBytes`, and the other members of the object are returned
  after the array, as `repeatedNames` keeps them. The interface and its contract are in [`streaming.md`](streaming.md); its
  theorems are still to be proved.
* *The order of members* is proved for trees made of a text or a node and for `mkObj`; for `set` and `erase` the members
  themselves are given.

**Added:** `Doc.decode?`, typed data from a document; `Doc.node?`, a node by its number; `Doc.Node.foldElems`, `foldMembers`, `is`; `Reader.read`, `Doc.parseStream`,
`LineReader`, `Doc.foldLines`, `Doc.foldLinesOfFile`; `JsonNumber.isShortest`; `Names.ofKeys?`; `ToJson.ofLean`, `FromJson.ofLean` in `Interop`.
