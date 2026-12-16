# `JsonLib`

A JSON library for Lean 4, designed as a component for other projects. It has no dependencies.
Its parser and its compact printer are verified, in the sibling package `JsonLibVerif` of this
repository, against the grammar of RFC 8259 as formalised in the sibling package `JsonSpec`; see
[`../json_lib_verif/README.md`](../json_lib_verif/README.md) and
[`../json_spec/README.md`](../json_spec/README.md).

## Requiring the package

```toml
[[require]]
name = "JsonLib"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib"
rev = "master"
```

A tag may replace the branch name.

## Modules

| Module | Contents |
|---|---|
| `JsonLib` | The root: imports every module below except the opt-in one. |
| `JsonLib.Basic` | The types `Json` and `JsonNumber`, adapted from Lean core; a number is kept exactly, as a mantissa and an exponent. |
| `JsonLib.Parser` | `Json.parse`, a recursive-descent parser over `Std.Internal.Parsec`, declared with `partial_fixpoint` so that it has defining equations. |
| `JsonLib.Printer` | The printers: `Json.compress` (compact) and the indented `render` and `pretty`. |
| `JsonLib.Stream` | Reading and writing JSON values on streams. |
| `JsonLib.FromToJson` | The classes `ToJson` and `FromJson` and their instances for the basic types and containers. |
| `JsonLib.Elab` | The `json%` notation. |
| `JsonLib.Deriving` | The deriving handlers for `ToJson` and `FromJson`. |
| `JsonLib.Interop` (opt-in) | Conversions to and from core's `Lean.Json` and `Lean.JsonNumber`, and low-priority instances letting a type with a core instance be used with this library's classes. Imports `Lean.Data.Json`. |
| `JsonLib.TreeMapWf`, `JsonLib.Parsec.Order` | Internal: well-founded recursion through `Std.TreeMap.Raw`, and the order-theoretic instances on `Parsec` that `partial_fixpoint` requires. |

The opt-in module is compiled with the library but not imported by the root module:
`import JsonLib` gives the library alone, `import JsonLib.Interop` adds the conversions.

## What is verified

The theorems of `JsonLibVerif` concern `Json.parse` and `Json.compress`: the parser accepts
exactly the JSON texts of the RFC, within its limits on numbers, and returns the value of the
text, where each lone surrogate is read as U+FFFD and of several members with the same name the last is
kept; the compact printer writes a text that contains neither, with the value of its datum;
and parsing the printed text gives back an equivalent datum. The indented printers, the `ToJson` and
`FromJson` instances and deriving handlers, the `json%` notation, the streams and the
conversions of `JsonLib.Interop` are not the subject of theorems.

## Building

```
lake build
```

inside this directory compiles the library together with the opt-in module.
