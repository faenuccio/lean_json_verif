# lean_json_verif

A JSON library for Lean 4, `JsonLib`, together with its formal verification against the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259), for the toolchain
`leanprover/lean4:v4.37.0`.

## What is proved

* *About the library.* The parser and the compact printer of `JsonLib` conform to the RFC, with the choices that the
  RFC leaves to software stated in a declaration:
  [`json_lib_verif/ChallengeLib.lean`](json_lib_verif/ChallengeLib.lean) states the theorems, and
  [`json_lib_verif/README.md`](json_lib_verif/README.md) explains them.
* *About the specification.* Every JSON text says exactly one thing, the checker is right, conforming parsers with the
  same declaration agree on the texts that both accept, if the rounding of numbers that they declare leaves no choice,
  and more: [`json_spec/ChallengeSpec.lean`](json_spec/ChallengeSpec.lean) states the main theorems in one short file.

## What has to be trusted

That the definitions of the specification, in [`json_spec/JsonSpec/Spec/`](json_spec/JsonSpec/Spec), say what the RFC
says. The grammar and what it means are in one file, [`Rfc8259.lean`](json_spec/JsonSpec/Spec/Rfc8259.lean); what a
parser and a generator are (§9, §10) is in [`Conformance.lean`](json_spec/JsonSpec/Spec/Conformance.lean). For the
library there are in addition [the definitions in which its theorems are
stated](json_lib_verif/README.md#what-has-to-be-trusted). The proofs need not be read: Lean's kernel checks them, and
it is trusted, with its three standard axioms.

## How to check it

```
(cd json_spec && lake comparator)
bash json_lib_verif/scripts/check_library.sh
```

The first command checks the theorems about the specification, the second those about the library: that exactly the
statements in the two files above are proved, with no axioms but the three standard ones of Lean. Both need Linux with
`bubblewrap`, the second also Python and the network. CI (continuous integration) runs them on every change. Without
`bubblewrap`, `lake build` in `json_spec` or `json_lib_verif` has Lean check all proofs, except two in `json_spec` that
need much memory (see [its README](json_spec/README.md#how-to-check-it)), but does not compare them with these files. Run `lake` inside a package directory: there is no Lake configuration at the root.

## Four packages

| Package | Directory | Contents | Dependencies |
|---|---|---|---|
| `JsonLib` | `json_lib/` | The library: the types `Json` and `JsonNumber`, the parser, the printers, the classes `ToJson` and `FromJson` with their instances and deriving handlers, the `json%` notation, and streams. One opt-in module, not imported by the root: `JsonLib.Interop` (conversions to and from core's `Lean.Json`). | none |
| `JsonSpec` | `json_spec/` | The specification: the grammar of RFC 8259, rule by rule, with what each rule means beside it; the policies by which software makes a value of it; the reference checker `JsonSpec.check` with the proofs that it is sound and complete, and the theorems generated from the JSONTestSuite corpus. The definitions a reader must trust are in `json_spec/JsonSpec/Spec/`. | none |
| `JsonLibVerif` | `json_lib_verif/` | The verification: the theorems relating the parser and the compact printer of `JsonLib` to the grammar of `JsonSpec`, and the usage examples, checked with `#guard`. | `JsonSpec` and `JsonLib` (by path) and Batteries |
| `JsonFuzz` | `json_lib_fuzz/` | A property-based fuzzer (in Python) comparing `JsonLib` with the reference checker, through a small Lean server. | `JsonLibVerif` (by path) |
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

(a tag may replace the branch name) and write `import JsonLib`. The conversions to core's
`Lean.Json` are not imported by the root module; write `import JsonLib.Interop` to obtain them.
The requirement brings no other package into your workspace. Usage examples, one file per topic,
with the idioms needed alongside core's `Lean.Json`, are in
[`json_lib_verif/JsonLibVerif/Examples/`](json_lib_verif/JsonLibVerif/Examples/README.md).

## Using the specification

The same requirement with `name = "JsonSpec"` and `subDir = "json_spec"`, then
`import JsonSpec` for the grammar, the checker and the theorems, or `import JsonSpec.Spec` for the
definitions alone. This brings no other package into your workspace, and does not build the corpus
theorems. What has to be believed is the directory [`json_spec/JsonSpec/Spec/`](json_spec/JsonSpec/Spec).

## Using the verification

The same requirement with `name = "JsonLibVerif"` and `subDir = "json_lib_verif"`, then
`import JsonLibVerif.Theorems` for the main theorems, or `import JsonLibVerif` for everything.
This brings `JsonSpec`, `JsonLib` and Batteries into your workspace.

## Findings

The verification turned up a defect in the Lean core library, from which the printer of `JsonLib`
derives: `compress` can print a number that is not JSON and that the parser rejects, for instance
on the input `0.00000000000`. See
[`docs/findings/compress-zero-numbers.md`](docs/findings/compress-zero-numbers.md), where it is
reproduced against the toolchain's own code. JsonLib's printer is fixed, so its printer theorems
need no hypothesis on numbers.

## Documentation

Explanations of the design, findings about `Lean.Data.Json`, and proposals are in [`docs/`](docs/README.md). What is open is
in [`TODO.md`](TODO.md).

## Licence

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE). Parts of
`json_lib/` derive from the Lean core library, under the same licence, and keep the copyright
notices of their authors. The test corpus in `json_spec/JsonSpec/Tests/corpus/` is third-party
material under the MIT (Massachusetts Institute of Technology) licence; see
[its own licence file](json_spec/JsonSpec/Tests/corpus/LICENSE).
