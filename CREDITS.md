# Credits

What this repository took from elsewhere: ideas and methods, data and test files, tools and specifications. Each entry says what was
taken and where it is used. Unless an entry says otherwise, what was taken is an idea, and the code was written for this repository. Libraries that we only
measure against are listed at the end.

## Ideas and methods

* **Eisel and Lemire**, fast reading of floats: D. Lemire, "Number Parsing at a Gigabyte per Second",
  [arXiv:2101.11408](https://arxiv.org/abs/2101.11408). The coefficient is multiplied by the first binary digits of the power of ten,
  from a table, and the upper half of the product decides in most cases. We use powers of 64 bits in place of 128, and fall back
  on the exact way where they do not decide. `wordFloat` in `json_lib/JsonLib/Number.lean`; step P1 of
  [`docs/proposals/performance.md`](docs/proposals/performance.md). The routine in C `json_lib_float_at` in `json_lib/c/routines.c`
  uses the full method, with 128 binary digits of the power, from the tables in Lean `Internal.powersOfTenHigh` and
  `Internal.powersOfTenLow` (`json_lib/JsonLib/OfFloat.lean`), which it is given; where these do not decide it calls the definition
  in Lean.
* **yyjson**, [github.com/ibireme/yyjson](https://github.com/ibireme/yyjson), MIT License, by Y. Yao: for the routines in C in
  `json_lib/c/routines.c`, the way it compares names (length first, then the bytes at once), writes strings (runs of bytes that need
  no escape copied as a whole, escapes from a table) and reads floats (the digits into one word, the exact fast path, then a product
  with 128 bits of the power). [`docs/proposals/yyjson-study.md`](docs/proposals/yyjson-study.md). No code comes from there.
* **zmij**, shortest digits of a float: [github.com/vitaut/zmij](https://github.com/vitaut/zmij), MIT License. That the multiple
  of ten is tried first, before the nearest unit: `Internal.shortestWord` in `json_lib/JsonLib/OfFloat.lean`, step F2. For the
  other floats, its method: the binary value multiplied by the first 128 bits of a power of ten, from a table of 617 entries, and
  the digits and the distance to the next float read off the product. We decide only where the error of the product cannot change
  the result, and fall back on the exact search otherwise. `Internal.zmijFloat?` in the same file; step F4. No text or code
  comes from there.
* **simdjson**, [github.com/simdjson/simdjson](https://github.com/simdjson/simdjson), and G. Langdale and D. Lemire, "Parsing
  Gigabytes of JSON per Second", [arXiv:1902.08318](https://arxiv.org/abs/1902.08318):
  * bit masks: a mark for each of 16 bytes, collected in one number, and the first mark found from its lowest bit. `marks` and
    `lowestBit` in `json_lib/JsonLib/Internal/Marks.lean`, used in `Internal/Scan.lean` and `Internal/Index.lean`; steps S4 and S5.
    The two stages of simdjson were tried for the index in C and not taken (step D5);
  * the [tape](https://github.com/simdjson/simdjson/blob/master/doc/tape.md): one array for the whole text, in which an array or
    object says how far it goes, so that it can be skipped. The index of a document, `json_lib/JsonLib/Internal/Packed.lean`;
    [`docs/proposals/library-design.md`](docs/proposals/library-design.md) §2.1;
  * [On-Demand](https://github.com/simdjson/simdjson/blob/master/doc/ondemand_design.md): values are decoded only when they are asked
    for. `Doc` in `json_lib/JsonLib/Doc.lean`; library-design.md §2.1;
  * its way of measuring, as a model for the benchmark suite in `bench/`; [`docs/proposals/next-stage.md`](docs/proposals/next-stage.md).
* **serde and serde_json**, [serde.rs](https://serde.rs):
  * typed data read without a tree ([`Deserialize`](https://serde.rs/impl-deserialize.html)). `FromJson` and the derived readers,
    `json_lib/JsonLib/FromJson.lean` and `Deriving.lean`; library-design.md §2.1; read straight from the text since step T5,
    `json_lib/JsonLib/Internal/FromText.lean`;
  * an unknown field is ignored by default ([container attributes](https://serde.rs/container-attrs.html)).
    `json_lib/JsonLib/Deriving.lean`; library-design.md §8;
  * [`RawValue`](https://docs.rs/serde_json/latest/serde_json/value/struct.RawValue.html), checked text kept as text.
    `Doc.Node.source` in `json_lib/JsonLib/Doc.lean`;
  * [serde-rs/json-benchmark](https://github.com/serde-rs/json-benchmark): untyped trees and typed data measured apart, for reading
    and for writing. The tasks of `bench/`; next-stage.md.
* **Dafny's `Std.JSON`**,
  [JSON.md](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/src/Std/JSON/JSON.md): a verified reader
  whose results are proved against the text itself (library-design.md §2.1), and numbers as a signed coefficient with an unbounded
  exponent of ten ([Values.dfy](https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/src/Std/JSON/Values.dfy)).
  `JsonNumber` in `json_lib/JsonLib/Number.lean`; [`docs/proposals/arbitrary-exponents.md`](docs/proposals/arbitrary-exponents.md).
* **Haskell's `scientific`**, [Data.Scientific](https://hackage.haskell.org/package/scientific/docs/Data-Scientific.html): no power of
  ten is computed from an exponent outside a conversion with a bound. `json_lib/JsonLib/Number.lean`; arbitrary-exponents.md.
* **Aumasson, Bernstein and Boßlet**, "Hash-flooding DoS reloaded"
  ([slides](https://www.aumasson.jp/siphash/siphashdos_appsec12_slides.pdf)): hash tables of this kind can be made slow with chosen
  keys (DoS: denial of service). So the names of an object are compared in pairs up to 16. Above that a table of hash values is tried
  first: one search looks at no more than 64 slots, all together at no more than 4 for each name and 64, and it hands over to a search
  tree of hash values when two hash values are equal, when a search finds no empty slot, or when that budget is spent.
  `json_lib/JsonLib/Names.lean`; library-design.md §5, steps N1 and N3.
* **Knuth**, The Art of Computer Programming, vol. 3, section 6.4, algorithm L: open addressing with linear probing, for the table
  of hash values of the names of an object. `hashesDistinct` in `json_lib/JsonLib/Names.lean`; step N3.
* **con-leche**, [github.com/leanprover/con-leche](https://github.com/leanprover/con-leche): named in the plan for trial 2
  (performance.md, Order) for reading its one format in a single pass, without an index. Trial 2 left that part out; trees are read in
  one pass since step E1, `json_lib/JsonLib/Internal/Direct.lean`, and typed data, with serde's derived readers as the other model,
  since step T5, `json_lib/JsonLib/Internal/FromText.lean`.
* **Lean core**, [github.com/leanprover/lean4](https://github.com/leanprover/lean4), under the Apache License 2.0 as this repository:
  * the notation `json%` follows that of `Lean.Json`, `json_lib/JsonLib/Literals.lean`;
  * the form of derived data: constructors, a question mark at the end of a field, so that data written by core's `deriving` can be
    read. `json_lib/JsonLib/Deriving.lean` and `DerivingToJson.lean`, which use core's helpers for deriving handlers
    (`Lean.Elab.Deriving`);
  * `UInt64` and `USize` also read from strings, as core and the JSON form of Protocol Buffers do. `json_lib/README.md`;
  * `Float.ofScientific` is the definition of `JsonNumber.toFloat`.
  The earlier library in these directories, up to commit `2bf5f23`, derived its parser and printer from Lean core and kept the
  copyright notices of their authors.
* **Two digits for each division by 100**, a well-known technique: A. Alexandrescu, "Three Optimization Tips for C++", a talk of
  2012 ([transcript](https://engineering.fb.com/2013/03/15/developer-tools/three-optimization-tips-for-c/)), and `digits2`, the
  table of digit pairs of the [{fmt}](https://github.com/fmtlib/fmt) library. We write the two digits of a pair one by one, without
  a table. `pushWord`, `pushPoint` and `pushInteger` in `json_lib/JsonLib/Internal/Write.lean`; step F3. Step F5 writes the last four or
  eight digits one after another in the same way (`pushFour`, `pushEight`); no other source. The routines in C for numbers
  (`json_lib/c/routines.c`, step D3) take the pairs from a table of 200 characters, as {fmt} does.
* **lean-zip**, [github.com/Beneficial-AI-Foundation/lean-zip](https://github.com/Beneficial-AI-Foundation/lean-zip), Apache License
  2.0: a Lean library with small routines in C behind `@[extern]`, compiled by Lake with the C compiler of the toolchain (`buildLeanO`),
  tested against a reference written independently, out-of-range inputs included, and with a stated list of every replacement in the
  compiled code and of the C to be trusted. The same pattern for `json_lib/c/routines.c` (`json_lib/lakefile.lean`, `json_lib/Routines.lean`,
  "The routines in C" in `json_lib/README.md`); step D3. No code comes from there.
* **Keiser and Lemire**, UTF-8 checked many bytes at a time: J. Keiser and D. Lemire, "Validating UTF-8 in less than one
  instruction per byte", Software: Practice and Experience 51(5), 2021, [arXiv:2010.03090](https://arxiv.org/abs/2010.03090). Three
  lookups in tables of 16 entries, by the two halves of the byte before and the high half of the byte itself, give a bit for each kind
  of error the two bytes may show; the third and fourth bytes of a character are recognised from the bytes two and three places
  before. The bits of our three tables were written out from the table of valid bytes of RFC 3629 (§4), not copied; the names
  of the kinds of error (`TOO_SHORT`, `TOO_LONG`, `OVERLONG_3`, …) are the paper's. `utf8_errors` in
  `json_lib/c/routines.c`, used by the ends of strings, `ofBytes` and the index in C; step D5.
* **Langdale and Lemire**, "Parsing Gigabytes of JSON per Second" (above, simdjson): its first stage, the bit masks of 64 bytes of
  where tokens begin with the inside of strings found by a running "exclusive or" of the quotation marks, was tried for the index in
  C on a branch and not taken; the index in C goes from token to token as `go` does, with whitespace, digits and the ends of strings
  found 16 or 32 bytes at a time. `json_lib/c/routines.c`; step D5.
* **Counting bits in parallel**, a well-known method, described as "Counting bits set, in parallel" in Sean Eron Anderson's
  [Bit Twiddling Hacks](https://graphics.stanford.edu/~seander/bithacks.html). `lowestBit` in `json_lib/JsonLib/Internal/Marks.lean`.
* **yyjson_benchmark**, [github.com/ibireme/yyjson_benchmark](https://github.com/ibireme/yyjson_benchmark): its description of what
  each file stresses, for the points of `bench/`; next-stage.md.
* **Mytkowicz, Diwan, Hauswirth and Sweeney**, "Producing Wrong Data Without Doing Anything Obviously Wrong!", ASPLOS 2009,
  [doi:10.1145/1508244.1508275](https://doi.org/10.1145/1508244.1508275): the layout of a program biases measurements, and should be
  varied. `bench.py placement` links a driver again with padding in front of the library; `bench/suite/placement.py`,
  [`bench/README.md`](bench/README.md).

## Data and test files

* **JSONTestSuite** of Nicolas Seriot, [github.com/nst/JSONTestSuite](https://github.com/nst/JSONTestSuite), MIT (Massachusetts
  Institute of Technology) licence. Its directory `test_parsing/` is copied to `json_spec/JsonSpec/Tests/corpus/`, with its licence
  (`LICENSE`) and the commit (`SOURCE.txt`). The theorems of `json_spec/JsonSpec/Tests/` are generated from it, and the fuzzer in
  `json_lib_fuzz/` reads it.
* **"Parsing JSON is a Minefield"** of Nicolas Seriot, [seriot.ch/security/parsing_json.html](https://seriot.ch/security/parsing_json.html):
  the categories of the fixed texts of the fuzzer, `json_lib_fuzz/jsonfuzz/cases.py`.
* **nativejson-benchmark**, [github.com/miloyip/nativejson-benchmark](https://github.com/miloyip/nativejson-benchmark): the files
  `canada`, `citm_catalog` and `twitter`.
* **yyjson_benchmark**: the files `gsoc-2018`, `poet`, `lottie`, `twitterescaped` and `github_events`.

  The benchmark files are downloaded by `bench/` at a fixed commit, with checksums (`bench/sources.toml`), and are not kept in this
  repository: the two repositories are under the MIT licence, but the files come from third parties and carry no licence of their own.
* **RFC 8259**: its grammar, in ABNF, is quoted rule by rule in `json_spec/JsonSpec/Spec/Rfc8259.lean`, and the JSON examples of
  its §13 are tested in `json_spec/JsonSpec/Tests/Values.lean`. ABNF
  definitions and JSON are Code Components in the list of the IETF (Internet Engineering Task Force) Trust
  ([version 3.0](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/)), so they are used under the
  Revised BSD License of §4.c of the [Trust Legal Provisions](https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/).
  Copyright (c) 2017 IETF Trust and the persons identified as authors of the code. All rights reserved. The licence text is in
  [`LICENSES/IETF-Revised-BSD.txt`](LICENSES/IETF-Revised-BSD.txt).
* **RFC 6901**: its grammar, in ABNF, is quoted rule by rule in `json_spec/JsonSpec/Spec/Rfc6901.lean`, and the JSON document
  and pointers of its §5 are tested in `json_spec/JsonSpec/Tests/Rfc6901.lean`. They are Code Components used under the same
  licence. Copyright (c) 2013 IETF Trust and the persons identified as authors of the code. All rights reserved.
* **RFC 8785**: sentences of its §3 are quoted in `json_spec/JsonSpec/Spec/Rfc8785.lean` and `json_spec/RFC8785-COVERAGE.md`,
  and its examples (appendix B, §3.2.2 to §3.2.4) are tested in `json_spec/JsonSpec/Tests/Rfc8785.lean`. It is an Independent
  Submission, not an IETF stream document, so the Revised BSD License for Code Components is not claimed for it; the
  quotations are short and cited, with the section numbers. Copyright (c) 2020 IETF Trust and the persons identified as the
  document authors. All rights reserved.
* **ECMA-262**, 10th edition (June 2019), ECMAScript 2019, of Ecma International: the steps of §7.1.12.1 (NumberToString)
  and its Note 2 are quoted in `json_spec/JsonSpec/Spec/Rfc8785.lean`, which RFC 8785 makes normative for numbers.

## Specifications

* **RFC 8259** (Request for Comments 8259), the standard for JSON (JavaScript Object Notation),
  [rfc-editor.org/rfc/rfc8259](https://www.rfc-editor.org/rfc/rfc8259), and its [errata](https://www.rfc-editor.org/errata/rfc8259).
  What `json_spec/` formalises.
* **RFC 5234**, ABNF (Augmented Backus-Naur Form), the notation of the grammars. `json_spec/JsonSpec/Spec/Rfc5234.lean`;
  [`docs/documentation/grammar.md`](docs/documentation/grammar.md).
* **RFC 3629**, UTF-8 (the 8-bit Unicode Transformation Format), its table of valid bytes (§4). `json_spec/JsonSpec/Spec/`, and the
  checks of `json_lib/JsonLib/Internal/Machine.lean` and `Internal/Index.lean`.
* **RFC 2781**, UTF-16 and its surrogate pairs. `json_spec/JsonSpec/Spec/Utf16.lean`.
* **RFC 8785**, JCS (JSON Canonicalization Scheme), [rfc-editor.org/rfc/rfc8785](https://www.rfc-editor.org/rfc/rfc8785), with
  `Number::toString` of ECMAScript for numbers (ECMA-262, 10th edition, §7.1.12.1): formalised in
  `json_spec/JsonSpec/Spec/Rfc8785.lean` (`json_spec/RFC8785-COVERAGE.md`); `json_lib/JsonLib/Canonical.lean`.
* **RFC 7493**, I-JSON, the input of RFC 8785: `Rfc7493.IsMessage` in `json_spec/JsonSpec/Spec/Rfc8785.lean`.
* **IEEE 754**, binary floating-point numbers, through Lean's `Float`. `json_lib/JsonLib/Number.lean` and `OfFloat.lean`.
* **RFC 7396**, JSON Merge Patch, [rfc-editor.org/rfc/rfc7396](https://www.rfc-editor.org/rfc/rfc7396): its function `MergePatch`
  (section 2) formalised in `json_spec/JsonSpec/Spec/Rfc7396.lean` (`json_spec/RFC7396-COVERAGE.md`), with the examples of its
  sections 1 and 3 and appendix A in `json_spec/JsonSpec/Tests/Rfc7396.lean`. `Json.mergePatch` in
  `json_lib/JsonLib/Edit.lean`, its algorithm (section 2) as a theorem (`Json.mergePatch_obj` in
  `json_lib_verif/JsonLibVerif/TreeAccess.lean`), equal to the function of the specification (`Json.mergePatch_rfc7396` in
  `json_lib_verif/JsonLibVerif/Rfc7396.lean`), and the examples of its appendix A as checks in
  `json_lib_verif/JsonLibVerif/Examples.lean`.
* **RFC 6901**, JSON Pointer, [rfc-editor.org/rfc/rfc6901](https://www.rfc-editor.org/rfc/rfc6901), and its
  [errata](https://www.rfc-editor.org/errata/rfc6901): formalised in `json_spec/JsonSpec/Spec/Rfc6901.lean`
  (`json_spec/RFC6901-COVERAGE.md`); `json_lib/JsonLib/Pointer.lean` (syntax, escapes and evaluation, section 4), for the places of
  strings in the protocol of the benchmark drivers, `bench/drivers/README.md`, and for the places of errors in `examples/Orders.lean`.
* **JSON Lines**, one document in each line. `json_lib/JsonLib/Lines.lean`.

## Tools

* **Lean 4** and **Lake**, [lean-lang.org](https://lean-lang.org), with `lake comparator`, which checks that the challenge files are
  proved, and `leanchecker`.
* **bubblewrap**, the sandbox of `lake comparator`.
* **Hypothesis** and **pytest**, for the fuzzer in `json_lib_fuzz/`.
* **uv**, [docs.astral.sh/uv](https://docs.astral.sh/uv/), and **matplotlib** and **Pillow**, for `bench/` and its charts.
* **Python's** `float` and `repr`, against which reading and writing floats were compared while the library was designed.
* **doc-gen4**, [github.com/leanprover/doc-gen4](https://github.com/leanprover/doc-gen4), which makes the API reference of the
  documentation site, and **Verso**, [github.com/leanprover/verso](https://github.com/leanprover/verso), whose manual genre
  shows the theorems of `json_lib_verif/ChallengeLib.lean` on the page of the guarantees; both under the Apache License 2.0, used as tools
  (`docs/site/`). The workflow that publishes the site follows GitHub's starter workflow for Pages
  ([actions/starter-workflows](https://github.com/actions/starter-workflows/blob/main/pages/static.yml)), with the actions
  `configure-pages`, `upload-pages-artifact` and `deploy-pages`.

## Compared with

The benchmarks of `bench/` measure our library beside these. Nothing of them is in this repository; `bench/` downloads them at a fixed
commit or version with a checksum (`bench/sources.toml`, `bench/drivers/rust/Cargo.lock`), or for yojson takes the versions named there
from opam, which checks what it downloads, and builds them with drivers of our own.

* [simdjson](https://github.com/simdjson/simdjson), [yyjson](https://github.com/ibireme/yyjson),
  [RapidJSON](https://github.com/Tencent/rapidjson) and [nlohmann/json](https://github.com/nlohmann/json), in C and C++;
* [serde_json](https://github.com/serde-rs/json), in Rust;
* Python's [`json`](https://docs.python.org/3/library/json.html);
* Lean core's `Lean.Json`, and the earlier library of this repository;
* measured only when named, see `bench/README.md`: [yojson](https://github.com/ocaml-community/yojson) with
  [ppx_deriving_yojson](https://github.com/ocaml-ppx/ppx_deriving_yojson), in OCaml, with the compiler from
  [opam](https://opam.ocaml.org/); the `JSON` of [Node](https://nodejs.org/), which is that of V8; and
  [Jackson](https://github.com/FasterXML/jackson) 3, in Java, on the JDK [Eclipse Temurin](https://adoptium.net/).
