# lean_json_verif

A JSON library for Lean 4, `JsonLib`, together with its formal verification against
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259) (Request for Comments 8259, the standard for JSON), for the
toolchain `leanprover/lean4:v4.37.0`.

The [documentation site](https://faenuccio.github.io/lean_json_verif/) has every guarantee in one sentence with its
statement in Lean, and the API reference.

[Write all production software in Lean!](docs/reports/report-2027-01.md) is our January 2027 report on building,
verifying and benchmarking JsonLib.

## What is proved

* *About the library.* Its parsers and writers conform to the RFC, for all options; the writer puts whitespace exactly
  where the layout of the options says; `toFloat` rounds to the nearest float and keeps the sign; errors are true and
  say where a text goes wrong; typed data are read rightly and come back after writing:
  [`json_lib_verif/ChallengeLib.lean`](json_lib_verif/ChallengeLib.lean) states the theorems, and
  [`json_lib/README.md`](json_lib/README.md#proved) explains them.
* *About the specification.* Every JSON text says exactly one thing, the checker is right, conforming parsers with the
  same declaration agree on the texts that both accept, if the rounding of numbers that they declare leaves no choice,
  and more: [`json_spec/ChallengeSpec.lean`](json_spec/ChallengeSpec.lean) states the main theorems in one short file.

## What has to be trusted

That the definitions of the specification, in [`json_spec/JsonSpec/Spec/`](json_spec/JsonSpec/Spec), say what the RFC
says. The grammar and what it means are in one file, [`Rfc8259.lean`](json_spec/JsonSpec/Spec/Rfc8259.lean); what a
parser and a generator are (§9, §10) is in [`Conformance.lean`](json_spec/JsonSpec/Spec/Conformance.lean); and JSON
Pointer (RFC 6901), its grammar and what a pointer refers to, is in
[`Rfc6901.lean`](json_spec/JsonSpec/Spec/Rfc6901.lean). For the
library there are in addition the definitions in which its theorems are stated, listed in the last section of
[`ChallengeLib.lean`](json_lib_verif/ChallengeLib.lean). The proofs need not be read: Lean's kernel checks them, and
it is trusted, with its three standard axioms. For what a compiled program rests on, see
[`json_lib/README.md`](json_lib/README.md#what-has-to-be-trusted).

## How to check it

```
(cd json_spec && lake comparator)
bash json_lib_verif/scripts/check_library.sh
```

The first command checks the theorems about the specification, the second those about the library: that exactly the
statements in the two files above are proved, with no axioms but the three standard ones of Lean. Both need Linux with
`bubblewrap`, the second also Python. CI (continuous integration) runs them on every change. Without `bubblewrap`,
`lake build` in `json_spec` or `json_lib_verif` has Lean check all proofs, but does not compare them with these files. Run
`lake` inside a package directory: there is no Lake configuration at the root.

## Four packages

| Package | Directory | Contents | Dependencies |
|---|---|---|---|
| `JsonLib` | `json_lib/` | The library: documents that are decoded where they are read, trees, typed data with deriving handlers, options and limits, errors with path and position, texts in pieces and JSON Lines, the `json%` notation. One module is not imported by the root: `JsonLib.Interop` (conversions to and from core's `Lean.Json`). | none |
| `JsonSpec` | `json_spec/` | The specification: the grammar of RFC 8259, rule by rule, with what each rule means beside it; the policies by which software makes a value of it; the reference checker `JsonSpec.check` with the proofs that it is sound and complete, and the theorems generated from the JSONTestSuite corpus. The definitions a reader must trust are in `json_spec/JsonSpec/Spec/`. | none |
| `JsonLibVerif` | `json_lib_verif/` | The verification: the theorems about `JsonLib` in the terms of `JsonSpec`, the deriving handlers that prove the same for a user's types, and the examples of the guide, checked with `#guard`. | `JsonSpec` and `JsonLib` (by path) |
| `JsonFuzz` | `json_lib_fuzz/` | A fuzzer that compares `JsonLib` with an independent implementation in Python and with the reference checker, through a small Lean server. | `JsonSpec` and `JsonLib` (by path) |
| (no Lean package) | `bench/` | Benchmarks of `JsonLib`, at any commit, beside Lean core's `Lean.Json` and libraries in C, C++, Rust and Python; see [`bench/README.md`](bench/README.md). | its own build; nothing depends on it |

Only `JsonLib` is needed to use the library, and only `JsonSpec` to reuse the specification.

## Using the library

Add to the `lakefile.toml` of your project

```toml
[[require]]
name = "JsonLib"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib"
rev = "master"
```

and write `import JsonLib` (a commit may replace the branch name). The requirement brings no other package into your
workspace. [The guide](json_lib/README.md#guide) shows how to read, change and write JSON. The conversions to core's
`Lean.Json` are not imported by the root module; write `import JsonLib.Interop` to obtain them.

By default the library is all in Lean: only Lean (its kernel, compiler, runtime and core library) and the specification are
trusted ([what has to be trusted](json_lib/README.md#what-has-to-be-trusted)). The optional C routines can improve performance.
When enabled, Lake compiles and links `json_lib/c/routines.c`. The build also trusts these routines and the memory layouts
they rely on: of `Json` (for runs of scalars) and of `Stack`, `Indexed` and `Mode` (for the index). They are reviewed and tested
against their definitions in Lean but not proved; see [the routines in C](json_lib/README.md#the-routines-in-c). To have it, add
`options = { cRoutines = "true" }` to the requirement (in a `lakefile.lean`: ``require JsonLib from git ... with NameMap.empty.insert `cRoutines "true"``),
and run `lake -R build` once, so that Lake reads the options again.

## If you used the earlier library

Until commit `2bf5f23` these directories held another library, also named `JsonLib`, whose parser and printer derived from Lean
core's. With `rev = "2bf5f23"` you keep it; it gets no more changes. The one that replaces it has the same namespace, but
another interface:

| Earlier | Now |
|---|---|
| `j.compress` | `j.write`; for typed data directly `toJsonString x`, with `WriteOptions` as a second argument |
| `j.pretty`; `toString j` (indented) | `j.write { layout := .indent }`; `toString j` (compact) |
| `Json.parse s` with an error `String` | `Json.parse s` with a `ParseError`; `toString` gives its message |
| `Json.parse s >>= fromJson?` | `fromString? α s`, without a tree; `fromJson?` still reads a tree, but the old expression does not compile, since the two errors have different types |
| `j.getObjVal? k`, `j.getArrVal? i` | `j.get? k`, `j.at? i`, which return an `Option` |
| `j.getObjValAs? α k`, `j.getStr?`, … | `j.str?`, `bool?`, `nat?`, `int?`, `elems?`, `kind` of the tree; `fromJson?`; or a document (`Doc`) with `get?`, `str?`, … |
| `j.setObjVal! k v` | `j.set k v`, an `Option`; also `erase`, `modify` |
| `.num ⟨mantissa, exponent⟩`, `.obj map` | `.num n` makes a number from `n : JsonNumber` (made by `JsonNumber.make`); a `match` takes it apart as `.number neg coeff exp _`, and `j.num?` gives the `JsonNumber`; `j.members`, `Json.mkObj` |
| `JsonNumber.fromFloat? x` | `JsonNumber.ofFloat? x`, which loses no digit |
| `json% {a : $(e)}` | the same; also `json% {"a": (e)}`, and `(e)` for a name |
| an instance with `fromJson? j := …` | an instance with `read n := …` on a node, see [the guide](json_lib/README.md#readers-and-writers-by-hand) |
| an instance of core's classes is used automatically | `instance : ToJson T := .ofLean`, `instance : FromJson T := .ofLean` |
| `h.readJson n`, `h.writeJson j` | `Doc.parseStream h`, which reads to the end of the stream; `j.writeTo h` |

`deriving ToJson, FromJson` stays, and the form of the data is the same, with the exceptions listed first here.

A number of a tree holds its parts itself, without a `JsonNumber` inside, so a `match` on `.num n` fails with

```
Invalid pattern(s): `n` is an explicit pattern variable, but it only occurs in positions that are inaccessible to pattern matching:
  number .(n.1) .(n.2) .(n.3) ⋯
```

Write `| .number neg coeff exp _ => …`, which makes no object, or `match j.num? with | some n => …`, which makes the `JsonNumber`
`n` (one allocation).

**What changes the meaning of data that are already stored:**

* `UInt64` and `USize` are written as numbers; the earlier library wrote them as strings. By default only numbers are read. With the
  option `digitStrings := true` strings are read too, so data that it wrote with such fields are read as before. But it reads only
  strings, so **it does not read such fields from data written now**.
* **Data that Lean core wrote.** Four defaults refuse what core accepts or writes:
  * `"a": null` for a field `a : Option Nat` that is `none`, which core writes: `null` is an error, and `none` is left out. The
    attribute `@[json_null_as_none]` on the type reads both `null` and absence as `none`, as core does.
  * Unknown members, which core ignores, are errors, unless the type has `@[json_skip_unknown]`.
  * A repeated name in an object, of which core keeps the last member, is an error, unless the options say
    `repeatedNames := .keepLast`.
  * An integer written otherwise than in plain digits (below) is refused, unless the options say `integers := .whole`.
* **The default of a field counts when the field is absent.** An absent `port : Nat := 80` was an error, and is now 80. A field of
  a type `Option` with a default other than `none`, as `b : Option Nat := some 3`, is refused by deriving, unless the type has
  `@[json_null_as_none]`; with it, an absent `b` is `some 3` (it was `none`), and a field `e? : Option Nat := some 7` that core
  left out for `none` is read as `some 7`, without an error.
* **An integer is read only in plain digits** by default, as `-?(0|[1-9][0-9]*)` without `-0`: `1.0`, `1e3` and `-0` are refused as a
  `Nat`, an `Int` or another integer type, with the error `notPlainInteger`. The option `integers := .whole` reads every number whose
  value is an integer, as `1.0` and `100e-2`, within the option `maxZeros` (and never more than `2^32 - 1` zeros). `==` on trees
  compares numbers by value, so `1.0 == 1`, which was not so. A tree keeps no form of its numbers, so `fromJson?` reads its
  integers by value, within its argument `maxZeros`.
* An absent argument of a constructor is treated like an absent field; it was an error. An absent field of type `Json` is an error; it
  was `null`.
* A constructor `a` without arguments is read only from `"a"`, no longer from `{"a": 1}`. A structure without fields, or
  with fields of types `Option` only, is read only from an object; it was read from any value.
* A tree refuses a lone surrogate, which was replaced, unless the option `loneSurrogates := .replace` is given.

**What is written differently, with the same meaning:** the members of an object keep their order and are no longer sorted; a float has
all its digits (`0.3333333333333333`, not `0.333333`); an integer is written in plain digits up to 5000 zeros at its end (the
option `maxZeros` of `WriteOptions`), and with an exponent beyond (`1e+5001`).

**What is missing:**

* `deriving` refuses types defined by mutual recursion, families of types, types without constructors, parameters in `Type u`, a
  default `:= by …`, and two fields `n` and `n?`; `deriving ToJson` also a recursive type inside another recursive type with
  parameters.
* `mergeObj` has a counterpart in `Json.mergePatch` (RFC 7396), which merges objects in depth and removes a member whose new value
  is `null`. There is no counterpart for `getTag?`, `opt`, `Structured` and the line width of `pretty`, nor for the instances for
  `Empty`, `String.Slice`, `System.FilePath`, `Lean.Name`, `Lean.NameMap`, and for reading a `Std.TreeMap` with another order than `compare`.

Exponents have no limit. For texts from others, set limits: see [Options and untrusted input](json_lib/README.md#options-and-untrusted-input).

## Using the specification

The same requirement with `name = "JsonSpec"` and `subDir = "json_spec"`, then
`import JsonSpec` for the grammar, the checker and the theorems, or `import JsonSpec.Spec` for the
definitions alone. This brings no other package into your workspace, and does not build the corpus
theorems. What has to be believed is the directory [`json_spec/JsonSpec/Spec/`](json_spec/JsonSpec/Spec).

## Using the verification

The same requirement with `name = "JsonLibVerif"` and `subDir = "json_lib_verif"`, then `import JsonLibVerif`. It is needed only
for theorems about your own types and programs; [the guide](json_lib/README.md#what-is-proved-for-your-type) shows how. This
brings `JsonSpec` and `JsonLib` into your workspace, and nothing else.

## Findings

The verification of the earlier library, which derived from Lean's core library, turned up a defect in both: `compress` could
print a number that is not JSON and that the parser rejects, for instance on the input `0.00000000000`. See
[`docs/findings/compress-zero-numbers.md`](docs/findings/compress-zero-numbers.md). Lean core has fixed it since.

## Documentation

The [JsonLib guide](https://faenuccio.github.io/lean_json_verif/usage/) groups operations and their guarantees by task.
The site also has an API reference for `JsonLib`, `JsonSpec`, and `JsonLibVerif`. CI builds it for every pull
request, as the artifact `site` of the workflow Documentation, and publishes it from `master` at
[faenuccio.github.io/lean_json_verif](https://faenuccio.github.io/lean_json_verif/). To build it locally (the first time
takes about 6 minutes with 8 threads):

```
bash docs/site/build.sh
```

and open `docs/site/.lake/build/site/index.html` through a web server, for instance
`python3 -m http.server -d docs/site/.lake/build/site`, as the pages load their data with `fetch`.

Explanations of the design, findings about `Lean.Data.Json`, and proposals are in [`docs/`](docs/README.md). What is open is
in [`ROADMAP.md`](ROADMAP.md).

## Credits

Ideas, methods, data and tools taken from elsewhere, and where they are used, are listed in [`CREDITS.md`](CREDITS.md).

## Licence

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The notation
`json%` follows that of the Lean core library, which is under the same licence. The test corpus in `json_spec/JsonSpec/Tests/corpus/` is third-party
material under the MIT (Massachusetts Institute of Technology) licence; see
[its own licence file](json_spec/JsonSpec/Tests/corpus/LICENSE). The grammar and the examples of RFC 8259 that are quoted are under the Revised BSD License of the IETF Trust; see
[`LICENSES/IETF-Revised-BSD.txt`](LICENSES/IETF-Revised-BSD.txt).
