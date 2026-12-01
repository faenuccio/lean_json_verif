# lean_json_verif

A JSON library for Lean 4, `JsonLib`, together with its formal verification against the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259), for the toolchain
`leanprover/lean4:v4.37.0-rc1`.

## Two packages

The repository holds two Lake packages, each in a directory of its own.

| Package | Directory | Contents | Dependencies |
|---|---|---|---|
| `JsonLib` | `json_lib/` | The library: the types `Json` and `JsonNumber`, the parser, the printers, the classes `ToJson` and `FromJson` with their instances and deriving handlers, the `json%` notation, and streams. Two opt-in modules, not imported by the root: `JsonLib.Interop` (conversions to and from core's `Lean.Json`) and `JsonLib.Grammar` (the grammar of RFC 8259 with its reference checker, the specification against which the library is verified). | none |
| `JsonLibVerif` | `json_lib_verif/` | The verification: the proofs that the grammar's checker is sound and complete, the theorems relating the parser and the compact printer to the grammar, the theorems generated from the JSONTestSuite corpus, and the usage examples, checked with `#guard`. | `JsonLib` (by path) and Batteries |
| `JsonBench` | `json_lib_bench/` | Benchmarks of the parser and the printers against core's `Lean.Json`, compiled to native code; see [`json_lib_bench/README.md`](json_lib_bench/README.md). | `JsonLib` (by path) |

Only `JsonLib` is needed to use the library; `JsonLibVerif` is what one builds to check the claims.
The theorems proved, the corpus and the axioms used are described in
[`json_lib_verif/README.md`](json_lib_verif/README.md); the modules of the library in
[`json_lib/README.md`](json_lib/README.md).

## Using the library

Add to the `lakefile.toml` of your project

```toml
[[require]]
name = "JsonLib"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib"
rev = "jsonlib"
```

(a tag may replace the branch name) and write `import JsonLib`. The grammar and the conversions
to core's `Lean.Json` are not imported by the root module; write `import JsonLib.Grammar` or
`import JsonLib.Interop` to obtain them. The requirement brings no other package into your
workspace. Usage examples, one file per topic, with the idioms needed alongside core's
`Lean.Json`, are in
[`json_lib_verif/JsonLibVerif/Examples/`](json_lib_verif/JsonLibVerif/Examples/README.md).

## Using the verification

The same requirement with `name = "JsonLibVerif"` and `subDir = "json_lib_verif"`, then
`import JsonLibVerif.Theorems` for the main theorems, or `import JsonLibVerif` for everything
except the heavy corpus module. This brings `JsonLib` and Batteries into your workspace.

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
cd json_lib_verif && lake build
```

`lake` must be invoked inside a package directory, since elan reads the package's
`lean-toolchain` from the current directory; there is no Lake configuration at the root. The
second command builds the base as a dependency, Batteries, and everything in the verification
package except `JsonLibVerif.SpecTests.Deep`, whose two theorems need 16.5 GB of memory and are
built on demand with `lake build JsonLibVerif.SpecTests.Deep`. Each of the sixteen corpus modules
needs under 2 GB; Lake builds as many modules in parallel as the machine has cores, so on a
machine with many cores and little memory the parts may be built one at a time by name, as
`lake build JsonLibVerif.SpecTests.Part1`.
