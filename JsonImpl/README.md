# `JsonImpl`: an equation-bearing copy of the JSON parser and printers of Lean

This library is a copy of three files of the Lean core library `Lean.Data.Json`, made so that the
functions in them can be reasoned about. The data types `Lean.Json` and `Lean.JsonNumber` are
those of the toolchain; only functions are copied.

## Why a copy is needed

In Lean, a `partial def` is compiled to an opaque constant: it has no defining equations, so no
theorem can be proved about its behaviour. The parser of `Lean.Data.Json` uses `partial` for its
recursive functions, and the printer uses it for the work-list loop of `compress` and for the
recursion of `render`. Each such function is re-declared here either with `partial_fixpoint`,
which defines it as a least fixed point in a suitable partial order and provides its equations as
theorems, or by well-founded recursion. The text of every copied definition is otherwise kept
identical to the toolchain's (see "How the copy is checked" below).

## Files

| File | Copy of | Contents |
|---|---|---|
| `Parser.lean` | `Lean/Data/Json/Parser.lean` | The parser: `strCore`, `str`, `natCore`, `natCoreNumDigits`, `natNonZero`, `natNumDigits`, `natMaybeZero`, `nat`, `numWithDecimals`, `exponent`, `num`, the mutual block `arrayCore`/`objectCore`/`anyCore`, `any`, `parse`. |
| `Printer.lean` | `Lean/Data/Json/Printer.lean` | The printers: `escapeTable`, `escapeAux`, `needEscape`, `escape`, `renderString`, `render`, `pretty`, the work-list types `CompressWorkItemKind`/`CompressWorkItemQueue` with their operations, and `compress`. |
| `Number.lean` | `Lean/Data/Json/Basic.lean` (two declarations) | The number printer `JsonNumber.toString` and its helper `countDigits`. |
| `ParsecOrder.lean` | — (not a copy) | Order-theoretic instances on `Std.Internal.Parsec` (a flat order with a fixed error as bottom, and monotonicity of `bind`) so that parsers can be defined with `partial_fixpoint`. |
| `TreeMapWf.lean` | — (not a copy) | Lemmas for well-founded recursion through `Std.TreeMap.Raw`, the representation of JSON objects. |
| `toolchain.diff` | — (generated) | The unified diff between the three copied files and the toolchain sources, produced by `scripts/diff_copy.sh`. |

## The differences, file by file

The complete diff is in [`toolchain.diff`](toolchain.diff). Apart from the header comments,
imports and namespaces, it consists of the following.

### `Parser.lean`

* The six `partial def`s `strCore`, `natCore`, `natCoreNumDigits`, `arrayCore`, `objectCore`
  and `anyCore` become `def … partial_fixpoint`. Their bodies are unchanged.
* The helpers `hexChar`, `finishSurrogatePair`, `escapedChar`, `lookahead` and `numSign` are not
  recursive and do not depend on any partial definition, so they are not copied but brought into
  scope from the toolchain with `open Lean.Json.Parser (…)`. The copied functions therefore call
  the toolchain's own versions of them.
* Everything is placed in `namespace JsonImpl.Json.Parser` and `JsonImpl.Json` instead of
  `Lean.Json.Parser` and `Lean.Json`.

### `Printer.lean`

* `render` becomes a definition by well-founded recursion on `sizeOf`, with a `termination_by` and
  a `decreasing_by` clause that uses `Std.TreeMap.Raw.sizeOf_lt_of_mem_toList` from
  `TreeMapWf.lean`. This required the only change to a function body in the library: in the
  object case the toolchain binds a local function `renderKV` with `let` and applies it inside a
  fold over the object; here the body of `renderKV` is written in place of the application. The
  two expressions are definitionally equal. The change is needed because Lean's preprocessing of
  well-founded definitions does not unfold `let` bindings, so that with the original text the
  termination proof could not learn that the recursive call is made on a member of the object.
* `compress.go`, the work-list loop, becomes `partial_fixpoint`.
* Every `private` modifier is dropped, so that the verification can refer to the helpers.
* Six aliases `@[match_pattern] abbrev null := @Lean.Json.null` (and likewise for `bool`, `num`,
  `str`, `arr`, `obj`) are added at the top, so that the pattern matches of the copied code, which
  are written inside `namespace Lean.Json` in the original, need no change.
* The instances `ToFormat Json` and `ToString Json` at the end of the original file are omitted,
  so that importing this library does not alter the behaviour of `toString` on `Lean.Json`.
* Note: in `render`, the number case reads `s.toString`. Dot notation resolves this to the
  toolchain's `Lean.JsonNumber.toString`, not to the copy in `Number.lean`; the high-priority
  `ToString JsonNumber` instance of `Number.lean` applies only to the class function `toString`,
  which is what `compress` uses. Consequently `compress` is fully equation-bearing, while
  `render` and `pretty` still depend on the toolchain's opaque `countDigits`. The verification
  therefore targets `compress`.

### `Number.lean`

* Only two declarations of `Lean/Data/Json/Basic.lean` are copied: `countDigits`, which is
  `private partial` in the toolchain and is here defined by well-founded recursion on its
  argument, and `JsonNumber.toString`, copied verbatim but now referring to the total
  `countDigits`. Everything else in that file (the data types, `normalize`, `lt`, `shiftl`,
  `shiftr`, …) is used from the toolchain. The large size of this part of the diff is simply the
  rest of the toolchain file, which is not copied.
* An instance `instance (priority := high) : ToString JsonNumber := ⟨JsonImpl.JsonNumber.toString⟩`
  is added so that, in files importing this library, the copied printer refers to the copied
  number printer.

## How the copy is checked

The correspondence between a copied function and its original cannot be a theorem, because the
original has no equations. It is checked in two ways.

1. **Textually.** `python3 scripts/check_copy.py` compares each copied declaration with the
   toolchain's text and permits only the differences listed above: the header comment,
   `import`/`open`/`namespace`/`end`/`section` lines, the modifiers `private` and `partial`, the
   termination annotations, the listed extra lines, and the single recorded substitution in
   `render`. Any other difference fails the check. The script is run in CI.
2. **Behaviourally.** `lake exe lean_json_verif tests/corpus` runs the toolchain's parser and
   printers and the copies on a corpus of valid and invalid texts (`tests/corpus/`) and reports
   any disagreement in acceptance, in the parsed value, or in the printed output. It is also
   run in CI.

To regenerate the diff after a change, run

```
bash scripts/diff_copy.sh
```

and to verify that the committed diff is current, `bash scripts/diff_copy.sh --check` (run in
CI). The script locates the toolchain sources under `~/.elan` from the version named in
`lean-toolchain`.
