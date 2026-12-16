# lean_json_verif

A JSON library for Lean 4, `JsonLib`, together with its formal verification against the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259), for the toolchain
`leanprover/lean4:v4.37.0`.

**What is proved.** The parser and the compact printer of `JsonLib` conform to the RFC, with the choices that the RFC
leaves to software stated in a declaration; see
[`json_lib_verif/README.md`](json_lib_verif/README.md#jsonlib-conforms-to-rfc-8259).

## Four packages

The repository holds four Lake packages, each in a directory of its own.

| Package | Directory | Contents | Dependencies |
|---|---|---|---|
| `JsonLib` | `json_lib/` | The library: the types `Json` and `JsonNumber`, the parser, the printers, the classes `ToJson` and `FromJson` with their instances and deriving handlers, the `json%` notation, and streams. One opt-in module, not imported by the root: `JsonLib.Interop` (conversions to and from core's `Lean.Json`). | none |
| `JsonSpec` | `json_spec/` | The specification: what every JSON text says, as relations that follow the grammar of RFC 8259 rule by rule; the policies by which software makes a value of it; the reference checker `JsonSpec.check` with the proofs that it is sound and complete, and the theorems generated from the JSONTestSuite corpus. This is the part a reader must trust. | none |
| `JsonLibVerif` | `json_lib_verif/` | The verification: the theorems relating the parser and the compact printer of `JsonLib` to the grammar of `JsonSpec`, and the usage examples, checked with `#guard`. | `JsonSpec` and `JsonLib` (by path) and Batteries |
| `JsonFuzz` | `json_lib_fuzz/` | A property-based fuzzer (in Python) comparing `JsonLib` with the reference checker, through a small Lean server. | `JsonLibVerif` (by path) |
| (no Lean package) | `bench/` | Benchmarks of `JsonLib`, at any commit, beside Lean core's `Lean.Json` and libraries in C, C++, Rust and Python; see [`bench/README.md`](bench/README.md). | its own build; nothing depends on it |

Only `JsonLib` is needed to use the library, and only `JsonSpec` to reuse the specification;
`JsonLibVerif` is what one builds to check the claims. The theorems proved and the axioms used
are described in [`json_lib_verif/README.md`](json_lib_verif/README.md); the specification and
its corpus in [`json_spec/README.md`](json_spec/README.md); the modules of the library in
[`json_lib/README.md`](json_lib/README.md).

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

Explanations of the notions and design of the project, and the findings about `Lean.Data.Json`,
are collected in [`docs/`](docs/README.md); its README explains how the documents are arranged.

## Building

```
cd json_lib && lake build
cd json_spec && lake build
cd json_lib_verif && lake build
```

`lake` must be invoked inside a package directory, since elan reads the package's
`lean-toolchain` from the current directory; there is no Lake configuration at the root. The
second command builds the specification, the proofs about its checker and the corpus theorems,
except `JsonSpec.Tests.Deep`, whose two theorems need 16.5 GB of memory and are built on demand
with `lake build JsonSpec.Tests.Deep`. Each of the sixteen corpus modules needs under 2 GB; Lake
builds as many modules in parallel as the machine has cores, so on a machine with many cores and
little memory the parts may be built one at a time by name, as `lake build JsonSpec.Tests.Part1`.
The third command builds the base and the specification as dependencies (without the corpus
theorems), Batteries, and everything in the verification package.

## Licence

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE). Parts of
`json_lib/` derive from the Lean core library, under the same licence, and keep the copyright
notices of their authors. The test corpus in `json_spec/JsonSpec/Tests/corpus/` is third-party
material under the MIT (Massachusetts Institute of Technology) licence; see
[its own licence file](json_spec/JsonSpec/Tests/corpus/LICENSE).
