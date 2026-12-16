# Proposal: the design of the new JSON library

Status: design for review, 2026-12-16, written against d037843 (Lean v4.37.0). It is step 1 of stage
B of [`next-stage.md`](next-stage.md) and takes the decisions recorded there as given. No library
code exists. Where an earlier proposal differs ([`public-api.md`](public-api.md),
[`arbitrary-exponents.md`](arbitrary-exponents.md), [`spec-coverage.md`](spec-coverage.md)), this
one replaces it. "The specification" is `json_spec/` as it is becoming on the branch
`spec-one-meaning` (`Content`, `Policy`, `HasValue`), with conformance as in the draft `Final.lean`
of the review of 16 December.

Abbreviations: RFC (Request for Comments); UTF (Unicode Transformation Format); GMP (the GNU
multiple-precision library, which Lean's runtime uses for large numbers); SIMD (single instruction,
multiple data: one instruction on 16 or 32 bytes); SWAR (SIMD within a register: the same idea on 8
bytes in an ordinary 64-bit word); JCS (JSON Canonicalization Scheme, RFC 8785).

## Summary

1. **One foundation: an indexed document.** Reading checks the whole text and writes an *index*, an
   array of small numbers that says where each value starts and ends. Everything else is computed
   from text and index: typed data, the tree `Json`, reformatting.
2. **The tree and typed data need no parser of their own.** In the experiments, building a tree from
   the index cost 7 to 13 % more than building it directly, and reading records into a structure
   cost the same either way. So there is one parser to prove.
3. **A simple machine defines the parser and computes the errors.** It takes one byte at a time. The
   fast indexer is proved to accept the same texts; when it fails, the simple machine runs again and
   says where and why. No proof about error positions concerns fast code.
4. **The proof rests on one lemma for each transition**: what completes a state after reading byte
   `b` is what completes the next state. Soundness, completeness, the error position and streaming
   all follow. For a small language with nested arrays this is done, in 160 lines (§3.4).
5. **Fast loops in pure Lean go far.** Eight bytes at a time, plain Lean scans a string at about 10
   GB/s, against 0.45 GB/s for today's way with characters. The loops have the form that verified
   assembly needs.
6. **A tree cannot hold invalid data**: the names of an object are distinct by type and numbers are
   in lowest terms. The writer is total and always strict, without a hypothesis.

Five decisions are asked of the owner (§11).

## 1. What Lean makes cheap and what it makes expensive

All measurements: compiled with `leanc -O3`, pinned to one performance core of the i7-12700, best of
7 to 20 runs, with other jobs running on the machine. They are *rough*: differences below 10 % mean
nothing. The readers in E4 and E6 have no proofs and no options and do not decode escapes, so their
speeds are upper bounds for the real ones.

**E1. Scanning 8 MB for the next `"`, `\` or control byte**

| Loop | MB/s |
|---|---|
| `String`, character by character | 450 |
| `ByteArray`, index `Nat`, bound proved | 940 |
| the same with `get!` | 840 |
| `StateT` over `Except`, index `USize` | 1 370 |
| `ByteArray`, index `USize` | 2 350 |
| `String.getUTF8Byte`, index `USize` | 2 390 |
| `USize`, table of 256 entries | 3 190 |
| `USize`, 8 bytes combined into a `UInt64` and tested together (SWAR) | 10 400 |
| *for comparison:* the runtime's `ByteArray.validateUTF8` (C++) | 1 590 |

The last pure Lean loop reads eight single bytes and combines them with shifts and ors. Its speed
shows that the C compiler does not execute these as eight separate loads.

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
  at such a copy (tried on this very expression). CI (continuous integration) runs the tests in that
  way.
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
| [yyjson](https://github.com/ibireme/yyjson/blob/master/doc/DataStructure.md) | One array of fixed-size values (a 64-bit tag and a 64-bit payload), strings in one block | Two words per value in one block |
| [serde](https://serde.rs/impl-deserialize.html) | The format drives a *visitor* of the user's type; no tree | Typed reading without a tree. The visitor itself relies on inlining and gives us a second thing to specify |
| serde_json, [`RawValue`](https://docs.rs/serde_json/latest/serde_json/value/struct.RawValue.html) | A piece of checked text kept as text | `Node.source` gives this |
| Dafny [`Std.JSON`](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/src/Std/JSON/JSON.md) | A verified concrete syntax tree whose leaves are views of the input; a separate, unverified conversion to values | Verifying against the text. Its 32-bit sizes and its unverified upper layer do not |

### 2.2 The experiment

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
detour through the index costs 7 to 13 % (D against B, two rounds).

**E6. 100 000 records `{"id": …, "name": …, "ok": …}` (6 MB) into an `Array` of a structure**

| Way | ms |
|---|---|
| straight from the text, with a hand-written reader | 16.3 |
| through the index (of which the index itself 8.4) | 15.5 |
| through a tree | 32.9 |

The reader that skips the index gains nothing here: it does the same scanning, and creating the
records dominates.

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
* **The text stays in memory while the document does.** The strings taken out are copies, so data
  read into the user's type do not keep it alive.

**The tree** `Json` is for building and changing data. Two choices differ from today:

* *An object is an array of distinct names and an array of values*, not a tree map. The order of the
  text is kept; distinctness is part of the type of the names (`Names`, §7). The kernel accepts
  this, because the proposition speaks about names only and not about the nested type; "as many
  values as names" would not be possible in that way, so the members are defined as the pairs at
  equal positions, whatever the lengths. Today well-formedness is a hypothesis of the theorems
  (`j.WF`, `Theorems.lean:81`), because `Json.obj` holds a raw tree map (`Basic.lean:193`).
* *Records with the same names can share one `Names`*, so a thousand records hold their names once.
  This belongs to stage C; the form permits it.

**Alternatives rejected.** *A tree alone*: every reader then pays for all strings and numbers, twice
the time in E6. *Straight into the user's type, with a parser generated for each type*: no gain in
E6, and each generated parser would have to be proved to accept exactly the JSON texts, also in
fields that it ignores. *Slices in the tree*: see §1. Prototype 3 (§10) checks the second rejection
on the case most favourable to it.

## 3. The machine

### 3.1 States and transitions

```lean
inductive Control where
  | value | valueOrClose | nameOrClose | name | colon | after      -- between tokens
  | string (isName : Bool) (s : StringState)
  | number (s : NumberState)
  | literal (rest : List UInt8) (which : Literal)

structure Machine.State where
  control : Control
  stack : List Container        -- `array` or `object`, the innermost first
  …                             -- the counters that the limits need

def step (l : Limits) : State → UInt8 → Except ParseError.Kind State
def finish : State → Except ParseError.Kind Unit           -- the text ends here
def run (l) (s : State) (bs : List UInt8) : Except (Nat × ParseError.Kind) State
```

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
then on the second, by definition of a fold. Reading can stop after any byte, also within an escape
or a character. Stage E adds what is done with the tokens that are completed; the states do not
change.

**Errors.** `step` knows the byte and what it expected, so every syntax error (§7.3) arises in one
place. A limit is checked where its counter grows, so reading stops as soon as it is exceeded.

**Policies are no part of the machine.** Lone surrogates and repeated names are looked for in the
finished index, and only with the option `reject`. So a text that is not JSON is always reported as
such, and "refused by a policy" is said of JSON texts only, as the draft of conformance demands
(`Failure.Explains`). The position is that of the escape, or of the second of two equal names.

*A change needed in that draft:* it also demands that a text reported as over a limit be JSON to its
end. To know that, the parser would have to read on after the limit, which defeats its purpose.
`limit` should say only that the text exceeds the limit that was set.

### 3.2 The fast indexer

```lean
def index (l : Limits) (a : ByteArray) : Option (Array Nat)
```

It goes from token to token with a loop for each kind (§3.3), a stack of open entries (`Array Nat`),
and tail calls only. It returns `none` for every kind of failure. `Doc.parse` then calls `run` from
the beginning to obtain the error. A text that fails is read twice, which is still linear. (Compiled,
`run` goes through the byte array by position; the list is for the statements.)

The loops terminate because the position grows. Where that would need a lemma about another
function, the loop tests `i < j`, which costs one comparison and makes the recursion well-founded.
So no function needs `partial_fixpoint`, as all loops of today's parser do (`Parser.lean:91`,
`:106`, `:219`, `:236`, `:278`).

### 3.3 Inner loops

All have the form `@& ByteArray → USize → USize`, a borrowed array and scalars giving a scalar,
which is what `asm_extern` can replace in stage D:

| Function | Finds from position `i` |
|---|---|
| `skipWs` | the first byte that is not whitespace |
| `plainEnd` | the first `"`, `\`, control byte or byte from 0x80 |
| `digitsEnd` | the first byte that is not a digit |
| `utf8End` | the first position where UTF-8 is violated, or the end |

The first three have the model `find p a i` on `Nat`, the first position from `i` whose byte satisfies
`p`, and `utf8End` has one of its own; a theorem for each says that model and loop agree. The writer
needs `plainEnd` on the bytes of a `String`, which is the same loop with another way of reading a byte.

*A warning about the proof of the 8-byte loop.* `bv_decide` proves that the test is right in 0.2 s,
but adds an axiom that trusts compiled code (`…_native.bv_decide.ax_1_5`). The theorems of this
repository should not depend on that. The lemma needs a proof in the kernel; until it exists the
loop takes one byte at a time.

### 3.4 Why the proof is manageable

Define, by recursion on the stack and with the relations of the grammar,

> `Rest s r c`: the remaining text `r` completes the state `s` to a JSON text that says `c`.

For the proof a state also carries the contents read so far. The main lemmas:

```lean
theorem rest_step : Rest s (b :: r) c ↔ ∃ s', step s b = .ok s' ∧ Rest s' r c     -- one case per transition
theorem rest_run  : Rest s (w ++ r) c ↔ ∃ s', run s w = .ok s' ∧ Rest s' r c      -- induction on w
theorem rest_init : Rest init w c ↔ JsonBytes w c                                 -- by definition
theorem viable    : ∃ r c, Rest s r c                                             -- every state can be completed
```

* *Conformance*: take `r = []`. Both directions come at once, since `rest_step` is an equivalence.
* *Error position*: if `run` stops at `b` after `w`, then `viable` says that `w` can be completed,
  and `rest_step` that `w ++ [b]` cannot. This is the theorem that `next-stage.md` asks for.
* *Streaming*: `run s (w ++ w') = run s w >>= (run · w')`.

**E7. Tried in full** for the language `V = "0" / "[" "]" / "[" V *("," V) "]"`, stated with
inductive relations as in `JsonSpec.Grammar`: the machine, `rest_step`, `parse w = some c ↔ V w c`,
`viable`, the position of the error and the theorem about pieces. 160 lines, checked in 1.4 s, no
`sorry`, only the three usual axioms, neither `vcgen` nor monadic reasoning. It leaves out objects,
strings, numbers, whitespace and bytes.

**Comparison.** The proofs about today's parser have 4 098 lines (`JsonLibVerif/Parser/`,
`Parsec/`). Soundness and completeness are separate inductions (`sound_all`,
`Parser/Value.lean:708`; `anyCore_complete_aux`, `:1018`), since a triple about `partial_fixpoint`
gives one direction at a time; 769 lines only make `Parsec` usable with `Std.WP` and describe what
remains to be read. Positions of errors are not covered at all. The new proof replaces the triples
by equations. I expect it to be about half as long for more theorems, but that is an estimate from a
small language.

**From the machine to the index.** Let `Indexes a t` say that `t` describes the derivation of the
text `a`: each entry stands at the start of its value, and so on, by recursion on the content. Two
lemmas per token kind (the loop ends where the machine leaves the token, and it fails where the
machine fails) and an induction on the number of bytes left give `index l a = some t ↔ accepted ∧
Indexes a t`. This step has not been tried. It is the main uncertainty of the plan, and prototype 1
includes a first proof of it (§10).

## 4. Numbers

**Representation.** In a document a number is its text. In the tree it is `JsonNumber`: sign,
coefficient (`Nat`), exponent (`Int`), in lowest terms. Equal numbers are equal terms, so `==`,
`hash` and `=` agree and `1.0 == 1`. It corresponds one to one to `JsonSpec.Decimal`. The final
zeros are dropped from the *digits* before they are converted, so no division is needed. `-0` is 0,
as in the specification.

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

**Comparison** of two numbers: sign, then magnitude (digits plus exponent), then the coefficients
aligned by a power bounded by their digits.

**Integers and `Rat`.** The one place where a power of ten comes from an exponent is the conversion
of `1e1000000000` to an integer, whose result has a thousand million digits. The option `maxZeros`
(4300 by default) bounds the zeros *that the conversion appends on account of the normalised
exponent*. The bounded types (`UInt8` … `Int64`) compare the magnitude first and need no option.
*Consequence:* an integer with more than 4300 final zeros, even one written out in full, is refused
unless the option is changed, since `10^5000` and `1e5000` are one number and the answer must depend
only on the number. See decision 3.

**`Float`.** Core's `Float.ofScientific` is defined in Lean as the rounding of the exact product or
quotient, with a fast path for coefficients below 2^53 and exponents up to 22 in absolute value
(`Init/Data/OfScientific.lean:35`). I compared it with Python on 24 500 numbers, among them 4 500 at
or next to the midpoint of two adjacent floats, the hardest to round: no difference. It takes 2 ns
on the fast path and about 950 ns otherwise (`65.613616999999977`). So:

1. `toFloat` is core's function, with the theorem: the result is a float nearest to the number, the
   even one if there are two, and infinity beyond the range. The theorem is about core's model.
2. In stage C a faster path for up to 19 digits after [Lemire](https://arxiv.org/abs/2101.11408),
   with a proof that it equals the first.

*Writing a float:* try 1 to 17 significant digits, correctly rounded, and take the first that reads
back as the same float; if none does, write the exact decimal expansion, which every float has. Then
"reads back as the same" holds by construction, without a theory of shortest digits. Today only six
decimals survive (`Basic.lean:165`).

## 5. Strings and names

**Decoding.** A string without escapes is copied as a whole. With escapes, the pieces between them
are copied and each escape is decoded. The flag in the index says which case it is.

**Lone surrogates.** A `String` cannot hold them. The options are to refuse the text, to replace
each by U+FFFD, or to keep it in the document, where `Node.units?` gives the UTF-16 code units. I
recommend to refuse by default (decision 1). simdjson also treats them [as an error by
default](https://github.com/simdjson/simdjson/blob/master/doc/basics.md).

**Names** are compared after decoding. A name without escapes is compared in place, byte by byte,
without creating a string.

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
names, a `TreeMap` above.* The cost is at most `n log n` comparisons for every input.

**Where the policy acts.** The document keeps all members. `members?`, `get?`, the tree and typed
reading apply the policy; the last value wins by default and stands at the place of the first
occurrence. The specification's `selectLast` keeps the place of the last occurrence; the two are
equal up to `Value.Equiv`, which is how the theorems are stated. The policy `reject` is checked on
the finished index, before `Doc.parse` returns.

**Looking up** a name scans the members of the object, skipping their values by the index. Derived
readers go through the members once, whatever the number of fields. Whoever looks up many names in a
large object turns it into a map.

## 6. Writing

* **Buffer: a `String`**, with `push` (1.4 ns) and `append`. To append a `String` of 10 bytes to a
  `String` took 3.5 ns, to a `ByteArray` 13 ns, since the string is first copied to bytes.
  `writeBytes` converts at the end, `writeTo` writes the buffer out whenever it exceeds 64 KB.
* **Strings**: `plainEnd` finds the next character that needs an escape, and the piece before it is
  copied. Escaped are `"`, `\` and the control characters, with the short forms where they exist.
  `asciiOnly` escapes everything else too.
* **Numbers** in one form that depends only on the number, hence canonical: plain digits if the
  magnitude (digits plus exponent) is in −5 … 21, otherwise `d.ddde±x`. These are the thresholds of
  ECMAScript, which JCS prescribes. No power of ten is computed.
* **Layouts**: compact and indented are one function, which takes the whitespace to insert as a
  parameter. One theorem covers both: whatever whitespace is inserted, the text has the value of the
  datum in the strict reading.
* **[RFC 8785](https://www.rfc-editor.org/rfc/rfc8785)**: `writeCanonical` sorts names by UTF-16
  code units and writes numbers as ECMAScript does. It *refuses* a number that differs from the
  shortest form of its nearest float, because JCS covers only those; rounding silently would change
  data.
* **Reformatting**: `Doc.Node.write` writes from text and index without a tree and never converts a
  number; it copies its digits.

*Proved:* validity, value, round trip, and that the canonical form is the same for two data exactly
if they are equal. `pretty` has no theorem today.

## 7. The interface

The complete list of public names. It type-checks in Lean v4.37.0 with the bodies left open.
Everything is in the namespace `JsonLib`.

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
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  /-- The members are the pairs at equal positions; a name without a value is no member. -/
  | obj (names : Names) (values : Array Json)
```

Instances of `Json`: `BEq` (equal as JSON, order of members ignored), `EquivBEq`, `Hashable`,
`LawfulHashable`, `Inhabited`, `Repr`, `ToString` (compact), coercions from `String`, `Bool`, `Nat`,
`Int`, and number literals. `JsonNumber`: `DecidableEq`, `Ord`, `Hashable`, `OfNat`, `OfScientific`,
`Neg`, `ToString`, `Repr`. The syntax `json%` stays. There is no `LawfulBEq Json`, because `==`
ignores the order of members.

### 7.2 Options

```lean
/-- `keepAll` and `keep` are for `Doc`, which loses nothing; a `Json` refuses what it cannot hold. -/
inductive RepeatedNames where | reject | keepFirst | keepLast | keepAll
inductive LoneSurrogates where | reject | replace | keep   -- `replace`: by U+FFFD

/-- `none`: no limit. -/
structure Limits where
  maxBytes : Option Nat := none
  maxDepth : Option Nat := none
  maxDigits : Option Nat := none        -- of one number, its exponent included
  maxStringBytes : Option Nat := none   -- of one string or name, as written

structure ReadOptions where
  repeatedNames : RepeatedNames := .keepLast
  loneSurrogates : LoneSurrogates := .reject
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  /-- How many zeros a conversion to an integer may append on account of an exponent. -/
  maxZeros : Option Nat := some 4300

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
  | value | valueOrClose | nameOrClose | name | colon | commaOrClose | digit | hexDigit
  | escape | literal (rest : String) | stringEnd | endOfInput

inductive LimitKind where | bytes | depth | digits | stringBytes

inductive ParseError.Kind where
  | unexpected (expected : Expected) (found : Option UInt8)  -- `none`: the text ends here
  | controlCharacter (found : UInt8)
  | invalidUtf8
  | overLimit (which : LimitKind) (bound : Nat)
  | repeatedName (name : String)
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
  | tooManyZeros (bound : Nat)          -- `ReadOptions.maxZeros`
  | unknownConstructor (found : String) (expected : Array String)
  | wrongLength (expected found : Nat)
  | repeatedName (name : String)        -- only after reading with `keepAll`
  | loneSurrogate                       -- only after reading with `keep`
  | custom (message : String)

structure DecodeError where
  path : Array PathSegment := #[]       -- from the root: `servers[2].port`
  offset : Nat := 0                     -- of the value at fault, in bytes
  kind : DecodeError.Kind

inductive ReadError where | parse (e : ParseError) | decode (e : DecodeError)
```

Both have `ToString`: `line 3, column 7: expected ',' or ']', found '2'` and `servers[2].port:
expected Nat, found string`. Line and column are computed only when an error is made.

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
/-- A value inside `d`. At run time a number. -/
structure Doc.Node (d : Doc) where
  entry : Nat
  -- valid : `entry` is the entry of a value of `d`

def Doc.parse (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Doc
def Doc.parseString (input : String) (o : ReadOptions := {}) : Except ParseError Doc
def Doc.root (d : Doc) : d.Node

namespace Doc.Node
variable {d : Doc}
def kind (n : d.Node) : JsonKind
def isNull (n : d.Node) : Bool
def bool? (n : d.Node) : Except DecodeError Bool
def str? (n : d.Node) : Except DecodeError String
def units? (n : d.Node) : Except DecodeError (Array UInt16)
def num? (n : d.Node) : Except DecodeError JsonNumber
def int? (n : d.Node) : Except DecodeError Int
def nat? (n : d.Node) : Except DecodeError Nat
def float? (n : d.Node) : Except DecodeError Float
def elems? (n : d.Node) : Except DecodeError (Array d.Node)
def members? (n : d.Node) : Except DecodeError (Array (String × d.Node))
def allMembers? (n : d.Node) : Except DecodeError (Array (d.Node × d.Node))
def get? (n : d.Node) (name : String) : Option d.Node
def at? (n : d.Node) (i : Nat) : Option d.Node
def find? (n : d.Node) (path : Array PathSegment) : Option d.Node
def source (n : d.Node) : ByteArray
def position (n : d.Node) : Position
def toJson (n : d.Node) : Except DecodeError Json
end Doc.Node
```

`elems?` gives an array of nodes, at run time an array of scalars; `for x in n` goes through the
elements without it.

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
def Doc.Node.write {d : Doc} (n : d.Node) (o : WriteOptions := {}) : String

def fromString? (α : Type) [FromJson α] (input : String) (o : ReadOptions := {}) : Except ReadError α
def fromBytes? (α : Type) [FromJson α] (input : ByteArray) (o : ReadOptions := {}) : Except ReadError α
def fromJson? {α : Type} [FromJson α] (j : Json) : Except DecodeError α
def toJsonString {α : Type} [ToJson α] (a : α) : String
def Doc.Node.field {d : Doc} (n : d.Node) (α : Type) [FromJson α] (name : String) : Except DecodeError α
```

`mkObj` keeps the last of repeated names; `set`, `modify` return `none` where there is no object or
no such path. Nothing panics, unlike `setObjVal!` today (`Basic.lean:301`).

### 7.6 Numbers

```lean
namespace JsonNumber
def make (neg : Bool) (coeff : Nat) (exp : Int) : JsonNumber
def ofInt (i : Int) : JsonNumber
def ofFloat? (x : Float) : Option JsonNumber
def toInt? (n : JsonNumber) (maxZeros : Option Nat := some 4300) : Option Int
def toNat? (n : JsonNumber) (maxZeros : Option Nat := some 4300) : Option Nat
def toRat? (n : JsonNumber) (maxZeros : Option Nat := some 4300) : Option Rat
def toFloat (n : JsonNumber) : Float
end JsonNumber
```

### 7.7 Classes

```lean
class FromJson (α : Type u) where
  read : {d : Doc} → d.Node → Except DecodeError α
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

### 7.8 In use

```lean
structure Server where
  host : String
  port : Nat := 80
  tags : Array String := #[]
  deriving FromJson, ToJson

-- typed data, no tree
#eval fromString? (Array Server) "[{\"host\": \"a\"}, {\"host\": \"b\", \"port\": \"x\"}]"
-- error: [1].port: expected Nat, found string

-- one value out of a large file; only this value is decoded
def portOf (file : System.FilePath) : IO Nat := do
  let d ← IO.ofExcept (Doc.parse (← IO.FS.readBinFile file))
  match d.root.find? #[.name "servers", .index 2, .name "port"] with
  | some n => IO.ofExcept n.nat?
  | none => throw (.userError "no such server")

-- read, change, write
def bump (s : String) : Except ParseError String := do
  let j ← Json.parse s
  return (j.modify #[.name "version"] fun _ => 2).getD j |>.write { layout := .indent }

-- untrusted input
def careful : ReadOptions :=
  { repeatedNames := .reject, limits := { maxBytes := some 1_000_000, maxDepth := some 64 } }

-- an instance by hand
instance : FromJson Point where
  read n := return { x := ← n.field Float "x", y := ← n.field Float "y" }
```

**Hidden**, in `JsonLib.Internal`: the machine, the indexer, the inner loops, the form of the index,
the constructors of `Doc` and `Doc.Node`, the writer's stack. Public but not exposed, so that the
proof package reaches them with `import all`; this mechanism was tested in
[`public-api.md`](public-api.md) §2.2. Separate modules, imported on request: `JsonLib.Interop`
(conversion to and from `Lean.Json`) and later `JsonLib.Lines` (one document per line).

## 8. Typed data

**One method reads, from a node.** A `Json` is read by writing it and indexing the result
(`fromJson?`), so that no type needs two readers. This costs a pass over the data, in the rarer
case.

**Two methods write**, `toJson` and `append`, and the class contains the proof that they agree.
Deriving generates both. A hand-written instance gives only `toJson`.

**Deriving**

* Structures become objects, constructors as in Lean core: `"c"` without arguments, `{"c": {…}}`
  with. So data written by core's derived instances can be read.
* *Reading a structure:* one pass over the members stores for each field the node of its value, the
  last one winning; then the fields are decoded. Decoding at once would be wrong: in `{"port": "x",
  "port": 1}` the first value does not count.
* *A missing field* takes the default value of the structure if it has one, then
  `FromJson.onMissing` (for an `Option` this is the value `none`), and is otherwise the error
  `missingField`. Today it
  is read as `null` and reported as a wrong type (`FromToJson/Basic.lean:288`).
* *An unknown field* is ignored, as by default in [serde](https://serde.rs/container-attrs.html);
  the attribute `@[json_strict]` on the structure makes it an error. `@[json_name "type"]` on a
  field gives its name in JSON.
* *Recursive types:* the generated functions terminate, because an inner node has fewer entries
  below it. Today they are `partial` (`Deriving.lean:187`, `:209`), and nothing can be proved about
  them.
* *A limit that remains:* a recursive user type is read by recursive functions, so its depth is
  bounded by the stack. Data from an untrusted source need `maxDepth`. The library's own types have
  no such bound.

**The law**

```lean
/-- Reading back what was written gives the same datum, from whatever text it is read. -/
class LawfulJson (α : Type u) [ToJson α] [FromJson α] : Prop where
  read_toJson : ∀ (a : α) {d : Doc} (n : d.Node) (j : Json), d.options.maxZeros = none →
    n.toJson = .ok j → (j == ToJson.toJson a) = true → FromJson.read n = .ok a
```

The hypothesis on `maxZeros` concerns only integers with many final zeros (§4); for all others there
is a version without it. Instances: `Bool`, `Nat`, `Int`, `String`, `Unit`, `JsonNumber`, the
fixed-size integers; `Array`, `List`, `Prod` if the components are lawful; `Option α` if `α` is
lawful and never written as `null` (`Option (Option α)` loses a distinction); `Json` up to `==`.
`deriving LawfulJson` for structures and inductive types. `Float` is not an instance: `-0.0` comes
back as `0.0`. It has its own theorem for all others; the infinities and NaN (not a number) are
written as the strings `"Infinity"`, `"-Infinity"` and `"NaN"`, as in Lean core.

## 9. Proofs

### 9.1 What the user sees

`d.root.content : Content` and `j.value : Value` are defined in the proof package. Statements are
abbreviated.

| | Theorem | Content |
|---|---|---|
| 1 | `parse_conforms` | `Doc.parse` and `Json.parse` satisfy `Parser.Conforms` of the specification for the profile that the options describe |
| 2 | `parse_isOk_iff` | accepted ↔ JSON text, within the limits, not refused by a policy; with default limits nothing is refused for its size |
| 3 | `parse_content` | the document says what the text says: `JsonBytes b d.root.content` |
| 4 | `parse_value` | the tree has the value that the policy gives to the text |
| 5 | `error_kind` | the reason given is true: not JSON, over that limit, or refused by that policy |
| 6 | `error_position` | for `notJson`: the text before the position can be completed to a JSON text, with the next byte it cannot |
| 7 | `write_strict` | for every `j`, layout and option: the output is a JSON text with the value of `j` in the strict reading |
| 8 | `parse_write` | `Json.parse (j.write o) = .ok j'` with `j' == j`, for every `j`, under the default options |
| 9 | `beq_iff` | `a == b ↔ Value.Equiv a.value b.value`; `hash` respects it |
| 10 | `writeCanonical_inj` | for data that are not refused: equal canonical texts ↔ equal data; the text satisfies the rules of RFC 8785 |
| 11 | `toInt?_iff`, `toRat?_iff`, `toFloat_nearest`, `compare_iff` | conversions and order, against `Decimal.toRat` |
| 12 | `LawfulJson` instances, `float_roundtrip` | typed data |
| 13 | `get?_iff`, `members_iff`, `set_value`, … | the accessors, against the value |
| 14 | `run_append` | reading in pieces (for stage E) |

They go into a `Challenge.lean` checked by `comparator`, as planned in `TODO.md`.

### 9.2 Model and fast version

| Component | Model, used in the proofs | Fast version | Link |
|---|---|---|---|
| Parser | `Machine.run`, byte by byte | `index` | `index_eq` (§3.4) |
| Inner loops | `find p a i` on `Nat` | `USize`, later 8 bytes, later assembly | one equality each |
| Digits to number | `digitsVal` (specification) | by halves | equality |
| Number to digits | `Nat.toDigits 10` | by halves | equality |
| Decoding strings | `characters` of the units (specification) | copying pieces | equality |
| Repeated names | `selectLast` (specification) | all pairs or `TreeMap` | equal up to the order of members |
| Writer | recursive function to `List Char` | loop with a stack and a buffer | equality |
| `toFloat` | core's model | fast path (stage C) | equality |

The fast versions are ordinary definitions with a theorem, or use `@[csimp]`, which demands the
theorem. No `implemented_by`, and no `extern` of our own without the option of stage D.

### 9.3 Order

1. Machine against the grammar on characters: `rest_step`. It needs `Content`, which exists on
   `spec-one-meaning`.
2. Bytes: the machine on the UTF-8 encoding of a text. It needs the specification's byte layer.
3. `error_kind`, `error_position`, limits. They need the specification's limits, with the change of
   §3.1.
4. `index_eq`, then the accessors of `Doc`.
5. The tree from the document; numbers; strings.
6. Writer. It depends on none of 1 to 5 and can start first.
7. Typed data, after the accessors.

### 9.4 Risks

| Risk | Answer |
|---|---|
| `index_eq` is harder than it looks | First part proved within prototype 1, before the design is final. Otherwise the tested machine can write the index itself, slower |
| `rest_step` has many cases | Strings and numbers get their own small `Rest` relations, proved separately, and one lemma puts them in |
| The specification changes (bytes, limits, conformance) | Only the machine's lemmas refer to the grammar; the rest refers to the machine |
| An array is copied unnoticed, code becomes quadratic | `LEAN_ABORT_ON_NONLINEAR` in CI; growth tests in the benchmark |
| A new Lean release changes the compiler or `Array Nat` | The benchmark runs before and after each upgrade |

## 10. Prototypes

Without proofs unless stated, in the `bench/` suite, with all options of the default profile and
escapes decoded. The inputs are the three whole files, small records, small integers, 17-digit
decimals, long strings, escapes, and deep nesting.

| | Build | Decides | Measurement that decides |
|---|---|---|---|
| **1. Index** | `Doc.parse` with the index of §2.3, accessors, the tree from the index, typed reading for two record types. Also the proof of `index_eq` for arrays, literals and whitespace | Whether the foundation holds | Not slower than today's library on any point; the proof of the part is done without a change to the shape of the code |
| **2. Direct tree** | The same machine building `Json` at once, with the same inner loops | Whether the detour through the index is affordable | The index stays unless the direct tree is faster by more than 25 % on two of the three whole files |
| **3. Direct typed** | A reader for `Array (Array Float)` (`canada`) and for small records, without an index | Whether derived readers should bypass the index | Only if it is faster by more than 40 % on both. Then it becomes a later addition, with the derived readers of the index as its model |

Settled within prototype 1, each by one comparison:

* *`ByteArray` or `String` as the text.* Strings come out of a `String` 15 ns faster, but
  `asm_extern` is documented for a `ByteArray`, and bytes as input would be copied. Recommended:
  `ByteArray`.
* *UTF-8 checked first or in the string loops.* The runtime's check of the whole text (E1: 1.6 GB/s)
  takes about as long as the index of `twitter` (1.7 GB/s, without any check). Checking only strings
  with a byte from 0x80 should save most of it.
* *Two numbers per entry or one* (with the end found again when needed): half the memory against
  slower access.

Because the thresholds are well above the differences in E4 and E6, I expect prototypes 2 and 3 to
confirm the index. They are small, since all three share the loops.

## 11. Decisions for the owner

1. **Lone surrogates by default: refuse or replace?** Recommended: *refuse*. Replacing changes data
   silently, and can make two different names equal (see `JsonSpec.Policy`). It also is a change:
   today's library replaces, and a text with a lone surrogate, which the RFC's grammar admits, would
   be an error unless an option is set.
2. **One foundation.** Is the indexed document accepted as the only thing the parser produces,
   subject to the thresholds in §10?
3. **A default limit for appended zeros.** "No built-in limits" and "never compute 10^n from an
   exponent" meet in the conversion of `1e1000000000` to `Nat`. Recommended: `maxZeros = 4300` by
   default, for this conversion only, never for reading. The alternative is no limit, with 12 bytes
   of input able to exhaust the memory.
4. **Name.** Recommended: the new package takes the name `JsonLib` when the old one goes; until then
   it is `json_lib_new/` (§12).
5. **Objects ignore unknown fields by default**, as serde and Lean core do. Recommended: yes, with
   `@[json_strict]` for a type that should not.

## 12. Packages, modules, and who can work in parallel

`json_lib_new/` (package and root module `JsonLibNew`, *namespace `JsonLib`*) and
`json_lib_new_verif/`. Because the namespace is final from the start, taking over the name changes
only directories and `import` lines. The old and the new library cannot be imported together; the
fuzzer and the benchmark compare them as separate programs, as they do with other libraries. The new
library, like the old one, depends on no package.

| Module | Content | Needs | Group |
|---|---|---|---|
| `Types`, `Options`, `Errors` | §7.1 to 7.3 | – | first, together |
| `Internal.Machine` | states, `step`, `run` | `Types` | Reading |
| `Internal.Scan` | inner loops and their models | – | Reading; later assembly |
| `Internal.Index`, `Doc` | indexer, nodes, accessors | `Machine`, `Scan` | Reading |
| `Number` | conversions both ways, comparison, `Float` | `Types` | Numbers |
| `Internal.Unescape`, `Internal.Names` | strings, repeated names | `Scan` | Strings |
| `Write` | writer, layouts, JCS | `Types`, `Number` (digits) | Writing |
| `Json` | operations on the tree, `==`, `hash` | `Types` | Writing |
| `FromToJson`, `Deriving`, `Elab` | classes, instances, deriving, `json%` | signatures of `Doc`, `Write` | Typed data |
| `Interop`, `Lines` | on request | `Json` | last |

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
file in `json_lib_new_verif/`.

**Moving over**

1. `json_lib_new/` beside the old library; the fuzzer runs on both.
2. When theorems 1 to 8 are proved, the examples, the fuzzer and the benchmark move to the new
   library. The old one gets no more changes.
3. When typed data are done and the list "Done when" of stage B is satisfied: the old `json_lib/`
   and `json_lib_verif/` are removed, the new directories renamed. The last commit with the old
   library gets a tag, for the benchmark.

For users of the old library: `Json.parse` and deriving keep their names; `compress` becomes
`write`, `pretty` becomes `write { layout := .indent }`; errors have types instead of being strings;
pattern matching on `.obj` and `.num` changes.

## 13. Not included

Streaming events (stage E, prepared by §3.1); parallel reading; comments, final commas and other
extensions of JSON; JSON Schema; keeping the layout of a document that is changed.
