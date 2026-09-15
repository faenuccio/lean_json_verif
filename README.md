# lean_json_verif

A formal verification, in Lean 4 (toolchain `leanprover/lean4:v4.34.0-rc1`), of the JSON
parser and printers of the Lean core library `Lean.Data.Json` against the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259).

## Structure

| Library | Directory | Contents |
|---|---|---|
| `JsonSpec` | `JsonSpec/` | The inherent notion of JSON according to RFC 8259: values, the grammar as derivation relations with denotations, the equivalence of values. Independent of any implementation; see `JsonSpec/README.md`. |
| `JsonImpl` | `JsonImpl/` | A copy of the parser (`Lean/Data/Json/Parser.lean`), the printers (`Lean/Data/Json/Printer.lean`) and the number printer (`Lean/Data/Json/Basic.lean`) of the toolchain, in which the `partial` definitions are re-declared with `partial_fixpoint` so that they possess defining equations. The data types `Lean.Json` and `Lean.JsonNumber` are those of the toolchain. |
| `LeanJsonVerif` | `LeanJsonVerif/` | The theorems relating `JsonImpl` to `JsonSpec`. |

## Why a copy

A `partial def` is compiled to an opaque constant without defining equations, so that nothing
can be proved about it. The recursive functions of the parser (`strCore`, `natCore`,
`natCoreNumDigits`, and the mutual block `arrayCore`, `objectCore`, `anyCore`) and the
work-list loop of the printer (`compress.go`) are therefore copied and declared with
`partial_fixpoint`, which requires the order-theoretic instances of `JsonImpl/ParsecOrder.lean`
on `Std.Internal.Parsec`. The auxiliary `JsonNumber.countDigits` is declared by well-founded
recursion. The text of every copied definition is otherwise identical to the toolchain's; this is
checked by

```
python3 scripts/check_copy.py
```

which permits only differences in imports, namespaces, the modifiers `private` and `partial`,
and the termination annotations, with one recorded exception: in `render`, the `let`-bound
function `renderKV` of the toolchain is inlined into the fold over the object, because Lean's
preprocessing of well-founded definitions does not unfold `let` bindings and the termination
proof needs to know that the recursive call is made on a member of the object. The two bodies
are definitionally equal. The correspondence cannot be a theorem, because the originals have no
equations; in addition to the textual check, the executable

```
lake exe lean_json_verif tests/corpus
```

runs the toolchain's parser and printers and the copies on a corpus of valid and invalid texts
and reports any disagreement.

## Building

```
lake build
```
