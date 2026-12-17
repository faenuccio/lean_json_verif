# Proposal: the next stages, from a complete specification to the best library

Status: second draft, 2026-12-16; what is decided is marked so. It follows the
specification roadmap (`TODO.md`, section 3), whose definition of a conforming parser and
generator is the contract for everything below.

**Aim.** The best support for reading and writing JSON: nothing the RFC allows is out of reach,
every guarantee is proved, and the speed is as close to the best libraries as pure Lean permits,
and beyond that with verified assembly.

| Stage | Content | Depends on |
|---|---|---|
| A | A benchmark suite against Lean core and industry-standard libraries | nothing; can be built beside the specification |
| B | A new representation and implementation without built-in limits | specification PRs 3 and 6; A for measurements |
| C | Performance in pure Lean, as a series of small pull requests | A; B complete and proved |
| D | Verified assembly for the hot loops, as an option of the same library | C |
| E | Streaming: texts larger than memory. What is easy comes earlier, with B | B; the precise benchmarks |

At the end, the results of every step are shown beside those of the reference libraries, and a short report on
the project is written: what verification caught and what it missed, the cost of the proofs, the gain of
each step. Notes for it are made along the way, so that it is not written from memory.

**What guides every decision.** The parser may be flexible, and says how; what is written is always
strictly valid. Nothing is claimed that is not either proved or measured, and the documentation says
which.

**Standing rule: the latest Lean.** Every new release is adopted in its own pull request before
other work continues. (v4.37.0, of 2026-12-14, is in use since PR #12.)

## Stage A: the benchmark suite

**Decided:** in this repository for now, in a directory of its own with its own build, so that no Lean
package depends on it and no user of the library fetches C++ or Rust code.

The first run measures today's library, before stage B changes anything. It is also the first check
that the suite is fair: results for the reference libraries are compared with those their authors
publish.

**What exists** (checked 2026-12-16):

| Suite | State | Use for us |
|---|---|---|
| [nativejson-benchmark](https://github.com/miloyip/nativejson-benchmark) | last change 2022 | The standard files `canada`, `citm_catalog`, `twitter`; its conformance checks |
| [yyjson_benchmark](https://github.com/ibireme/yyjson_benchmark) | last change 2023 | A larger set of files, with a description of what each one stresses |
| [simdjson](https://github.com/simdjson/simdjson), directory `benchmark` | active | Compares several C++ libraries; a model for fair measurement |
| [serde-rs/json-benchmark](https://github.com/serde-rs/json-benchmark) | archived | Separates untyped trees from typed data, for reading and for writing |

None covers what we care about most: exact numbers of any size, adversarial input, or Lean. They
are also tied to one language. **Decided:** we set up our own suite and reuse what is good in these:
their files, yyjson's description of what each file stresses, serde's separation of untyped and typed
data and of reading and writing, and simdjson's way of measuring.

**Libraries to compare with:** simdjson and yyjson (the fastest in C++ and C), RapidJSON and
nlohmann/json (the most used in C++), serde_json (Rust; also with exact numbers), Python's `json` (a
reference everyone knows), Lean core's `Lean.Json`, and ours.

### The benchmark points

Libraries differ in what they are good at: one is built around scanning 32 or 64 bytes at once and
shines on long strings, another avoids allocation and shines on many small values, a third reads into
a given type without a tree, and a library that rounds numbers has less to do than one that does not.
A single number per library would hide this. So each strength gets its own point, with one input that
isolates it, and the standard files show how the strengths combine.

| Group | Point | What it isolates |
|---|---|---|
| Scanning | long plain strings | finding the end of a string, many bytes at once |
| | strings full of escapes; `\u` escapes and surrogate pairs | decoding one character at a time |
| | non-ASCII text in several scripts | UTF-8 checking |
| | much whitespace (indented text) | skipping |
| Structure | many small arrays and objects | allocation and bookkeeping per value |
| | large flat array; large flat object | growth of containers; storing and finding names |
| | the same names repeated in many records | reuse of names |
| | deep nesting | stack or heap |
| Numbers | small integers; 17-digit decimals | the fast paths |
| | 20 to 10^6 digits; large exponents | exactness, and the growth of the cost |
| Size | one million documents of 100 bytes | cost per call |
| | 1 KB to 1 GB of the same data | caches, and linear growth |
| Whole | `twitter`, `citm_catalog`, `canada`, and others of yyjson's set | the combination |

Each point is measured for the tasks that make sense for it: check validity; read into a generic
tree; read into a given type; look up one member of a large document; write from a tree; write from a
given type; write indented; read, change one member and write.

**Adversarial inputs** are a separate table, showing growth and failure rather than speed: long
numbers, deep nesting, many equal names, names that collide in a hash table, unterminated input.

### Fairness and method

* A table says for every library what it does *not* do: rounds numbers, skips UTF-8 validation,
  limits the depth, keeps no duplicates. Where a library has an exact mode, both modes are measured.
* Same input bytes, versions and compiler flags pinned, output checked for correctness.
* **Decided:** all runs on one machine (Intel i7-12700), in two ways:
  * *rough*, while we work: other work pauses for a moment and the points concerned are run. Less
    precise, and enough to decide what to do next;
  * *final*, when the improvements are finished: on a perfectly quiet machine, every point is measured
    again for the reference libraries and for our library at each recorded step, which gives data fit
    for publication. So the suite must be able to build and measure the library as it was at any
    earlier commit.
* The process is pinned to one performance core, since this processor has two kinds of core; the clock
  frequency is fixed if possible. The load of the machine is recorded with every result; a final run
  refuses to start when the machine is busy.
* Each point: several processes, several runs in each, median and spread; also memory, and
  instructions executed, which vary far less than time and make small gains visible.
* Every case has a memory cap (the draft of PR #5 has this part).

### Recording progress

Every run writes its raw data with the commit, the versions, the machine, its load, and whether it is
rough or final. Each performance pull request names its step and adds a rough run. At the end the final
runs give one chart per point: our steps from left to right, and the references as horizontal lines.
A small subset in CI detects large regressions only, since CI machines are noisy.

## Stage B: a library without built-in limits

**Limits today:**

| | Today | Aim |
|---|---|---|
| Exponent | above 4300 rejected | any size, never computing 10^n |
| Digits | any number, in quadratic time | any number, in nearly linear time |
| Nesting | any depth, until the stack overflows | any depth, limited by memory only: an explicit stack on the heap |
| Text size | must fit in memory as a `String` | any size that fits in memory; larger in stage E |
| Strings | a lone surrogate becomes U+FFFD | nothing lost unless the user asks for it |
| Repeated names | the last one is kept | nothing lost; by default the last one is kept |
| Input | `String` | bytes as well, with UTF-8 checked |

By default there is no limit, and every limit is an option the user can set for safety (size, depth,
digits, length of strings). This is the rule of the specification.

**Order of work.** B is the largest stage, and the proofs about the present parser and printer are
replaced with the code. To keep the risk small:

1. *Design*, on paper: the form of the data, the public interface, errors, options. Reviewed before
   any code.
2. *Prototypes* of the candidates below, without proofs, measured with stage A. One is chosen.
3. *Reading*, with proofs: the new parser conforms to the specification. The simple parser of
   today stays in the repository until this is done.
4. *Numbers*: conversions.
5. *Writing*, with proofs.
6. *Typed data*: `ToJson`, `FromJson` and deriving.
7. The old library is removed. (Done; it is last at commit 2bf5f23. "Today's library" in this document is that one.)

**"Doing it better": the form of the data.** A tree of `Json` nodes with a map for each object is
convenient, but builds everything whether it is used or not. Candidates:

1. **An improved tree.** Like today's, with members in order and exact numbers. Familiar; costs an
   allocation for every node.
2. **An indexed document.** The text itself, plus a compact array saying where each value starts and
   ends. Strings and numbers are decoded when they are asked for. Little allocation; numbers of any
   size cost nothing until used. But the text stays in memory as long as any part of it is used, and
   changing a document is harder. This is the idea behind simdjson and Dafny's verified `Std.JSON`.
3. **Straight into the user's type.** `deriving FromJson` generates a reader that never builds a tree.
   This is what serde does, and the fastest way for typed data.

**Recommendation to discuss:** 2 as the foundation, with 1 and 3 built on it, each proved to give the
meaning that the specification assigns to the text. A prototype of each, measured with stage A,
should decide, not opinion.

**Numbers.** A number is kept as coefficient and exponent, both of any size, or as the piece of text
it was written with. Conversions are explicit and say when they fail: exact to `Int`, `Nat` and
`Rat`; to `Float` correctly rounded.

**Repeated names. Decided:** by default what is most common, the last value wins. The RFC says
"Many implementations report the last name/value pair only", and the parsers of Python, JavaScript
(Node), Ruby, Perl and `jq` on this machine all do it. It is also what our library does already. Once
members keep their order, the member stays at the place of its first occurrence, as in Python and
JavaScript. The other policies (reject, first, keep all) are options.

**Writing** has the same care as reading: exact numbers in a short canonical form, output in pieces,
choice of layout, and an option for the canonical form of RFC 8785.

**Prepared for streaming.** The parser is written as a machine with an explicit state (its stack and
position) that can stop at the end of a piece of input and continue with the next. Unlimited nesting
needs the explicit stack anyway, so this costs little now and makes stage E possible.

**Equality.** `==` means equal as JSON: `1.0 == 1`, and objects without regard to order. Today it
compares how numbers are stored.

**Errors.** A failed parse says where (byte, line, column), what was expected, and of which kind it is:
not JSON, over a limit that was set, or refused by a policy. A failed conversion gives the path to the
field (`servers[2].port`) and tells a missing field from one of the wrong type. Theorems: the kind is
true, and the position is the first at which the text can no longer be completed.

**Typed data.** For the built-in and the derived instances, reading back what was written gives the
same datum. Most users meet the library here, and nothing about it is proved today.

**Compatibility. Decided:** `JsonLib.Json` need not be kept, so the best form is chosen freely.
Conversions to and from Lean core's `Json` are offered. The design of the public API
([`public-api.md`](public-api.md)) belongs to this stage;
[`arbitrary-exponents.md`](arbitrary-exponents.md) is superseded by it. Reproducing the layout of a
document that was read is not a goal: it is no part of the RFC.

**Done when:** the new library conforms with no limit set; every adversarial input of stage A grows
in proportion to its length, or nearly; deep nesting works with a stack of 8 MiB; no operation of the
public interface can panic; `toJson` of a `Float` loses no digit; writing, also indented, of a flat
array of 100,000 elements does not overflow that stack (both fail today); and it is no slower than
today's library on any benchmark point, unless the reason is written down.

## Stage C: performance in pure Lean

**When it starts.** Only when the library of stage B is functionally complete and proved.

**First, what to do and in which order.**

1. *Profile* the library on all inputs of the benchmark suite.
2. *Collect ideas*: from the profile, from other libraries, from papers, and from how Lean compiles.
3. *Have the list reviewed independently*, for each idea: the gain to be expected, the difficulty of the proof, and how
   intricate the code becomes. This gives the order.

**Then, for each idea:**

1. quick versions without proofs, compared with each other and with the current code on all inputs;
2. the best one is kept, or none;
3. it is proved equal to the simple code, so that no theorem has to be proved again;
4. a small pull request with this one idea, and the measurements before and after.

An idea that fails is recorded, with what it would have gained. After every few improvements the library is profiled
again, since the costs have moved.

**Likely ideas**, as a starting point:

1. bytes instead of `Char` and `String.Iterator`, which the library of stage B already does; 2. strings without
escapes copied whole; 3. whitespace and literals; 4. digits in blocks, long numbers by halves; 5. fewer allocations,
unique ownership; 6. writing into one buffer; 7. parallel reading of large arrays, if it pays.

**When it ends.** Not at a target: we go on as long as there are ideas for improving it. But an
improvement that makes the code very intricate for little gain is not taken; the pull request then
records what was tried and what it would have gained.

## Stage D: verified assembly

[`asm_extern`](https://github.com/kim-em/asm_extern)
([announcement](https://kim-em.github.io/blog/2026-12-15-programming-languages-are-dead-long-live-lean--assembly/),
15 December 2026) lets compiled code run an x86-64 routine that is proved to compute a given Lean
function. The proof is checked by Lean against a model of the processor.

**What it allows today, by its own documentation:** x86-64 Linux only; routines that call nothing;
arguments that are numbers or borrowed objects such as a `ByteArray`; a number as the result; 16-byte
(SSE2) comparisons, no AVX2 (instructions on 32 bytes); Lean v4.37.0 exactly. It was announced as
"very alpha and experimental"; the manual now calls it version 1.0.

**What fits us:** not a parser, but its inner loops: find the next quotation mark or backslash, skip
whitespace, check UTF-8, find the end of a run of digits. Each takes a byte array and a position and
returns a position. Simple loops of this kind are where simdjson gains most.

**One library, with an option. Decided, if it can be done:** the same package, where a user allows
assembly by a flag. Lake supports this: a project can pass options to a package it requires,

```toml
[[require]]
name = "JsonLib"
options = { asm = "true" }
```

and the package's configuration, then written in Lean instead of TOML, chooses between two modules
that define the same functions: pure Lean, or the same definitions carrying the proved assembly.
Everything else, and every theorem, is the same. Without the flag nothing of the assembly is
built or trusted. An experiment with Lean v4.37.0 and one string-scanning loop confirmed this: the
package `asm_extern` is required only when the flag is set, the compiled library then calls the
assembly, and the same equality theorem holds for both versions. Costs found with the flag on: a small
program grows from 7 MB to 140 MB, the build needs LLVM 15, and `#guard` on such a function fails.

**Conditions:** pure Lean stays the default and the definition. With the flag, more has to be
trusted: the processor model, the assembler, the linker, and Lean's C interface. A user in a critical setting has to be told this plainly.

**When. Decided (2026-12-17):** left out for now; the trials in pure Lean come first. On the string-scanning loop
assembly was 1.4 times as fast as a Lean loop of four words per step, and 2.5 times as fast as one word per step,
for strings of 1,000 bytes and more; it was slower for very short ones ([`library-design.md`](library-design.md) §3.3).
The library now compares 16 bytes at a time in pure Lean, and assembly for 64 would save only
3 to 9 % of the time of the index; the candidates are in [`performance.md`](performance.md#verified-assembly-later).

**Risk:** young, one author, and tied to one Lean version, which conflicts with the rule of always
using the latest Lean. Since it is an option, an upgrade of the library need not wait for it.

## Stage E: streaming

Related and simpler: files with one JSON document per line (JSON Lines), common for logs and large
data sets. They need only the ordinary parser, one line at a time, and can come with stage B.

**How hard is it in Lean?** Reading a file piece by piece is easy; the parser is the matter.

* With the machine of stage B, feeding pieces is natural, and the theorem is clear: feeding the pieces
  one after the other gives the same as parsing the whole text, wherever it is cut, even within an
  escape or a character.
* For data larger than memory a tree or an indexed document does not help, since they need the memory
  anyway. That needs another interface: a sequence of events ("object begins", "name", "number"),
  or the elements of one large array one at a time, which is the common case in practice.

So it is of moderate difficulty, but it is a second way of using the library, with its own design,
proofs and measurements. **Decided:** the precise benchmarks come first, but what is relatively easy
is done earlier. [`library-design.md`](library-design.md) §13 assesses the parts and recommends:

* *with stage B:* a text that arrives in pieces and becomes the usual document, and JSON Lines;
* *after the precise benchmarks:* data larger than memory.

## Working in parallel

Four tracks, each in directories of its own, so that they do not get in each other's way:

| Track | Directory | First | Then |
|---|---|---|---|
| Specification | `json_spec/`, `json_lib_verif/` | roadmap steps 3 and 4 | bytes beside limits and conformance; challenge file; audit |
| Benchmark | `bench/` | the suite and its drivers; first rough run | runs for every step |
| New library | a directory of its own | design, then prototypes without proofs | reading, numbers, writing and typed data side by side |
| Groundwork | CI, experiments | fuzzer in CI; one loop in verified assembly | documentation |

Proofs about the new library wait for the specification (steps 3 and 6). Heavy Lean builds take turns
on the machine, and everything pauses for a measurement. Pull requests are merged one at a time.

## Risks

| Risk | What we do about it |
|---|---|
| The proofs of stage B cost far more than the code | Design for proof: one small machine, specified first; prototypes before proofs; reading, numbers and writing in separate steps |
| The specification still has a gap, and everything is proved against it | Extensive reviews, attempts to satisfy it maliciously, and the tests, before proofs of stage B start; people read it in parallel |
| The fast code differs from the proved code (`implemented_by`, `extern`, assembly) | Only where proved or listed openly; the fuzzer compares the compiled library with the specification's checker |
| A new Lean release breaks proofs or makes code slower | Upgrade at once; run the benchmark before and after |
| Pure Lean stays far behind the C++ libraries | Known early from stage A; the guarantees, not the speed, are then the reason to use it |
