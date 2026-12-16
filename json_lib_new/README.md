# `JsonLibNew`: prototype of the new library

The design is in [`docs/proposals/library-design.md`](../docs/proposals/library-design.md). The namespace is
`JsonLib`, as in the library that it is to replace, so the two cannot be imported together. The package
depends on nothing. Its theorems are in the package [`json_lib_new_verif`](../json_lib_new_verif), against the
specification [`json_spec`](../json_spec) of RFC 8259 (Request for Comments 8259, the standard for JSON).

```lean
import JsonLibNew
open JsonLib

#eval fromString? (Array (String × Nat)) "[[\"a\", 1], [\"b\", \"x\"]]"
-- error: [1][1]: expected number, found string
```

| Module | Contents |
|---|---|
| `Internal.Machine` | the parser as a machine that takes one byte at a time, writes the index, and says where and why a text is refused |
| `Internal.Scan`, `Internal.Index` | the fast indexer |
| `Doc` | `Doc.parse` and the accessors: values are read from text and index when they are asked for |
| `Internal.Text`, `Internal.Digits` | strings and numbers from the text |
| `Number` | `JsonNumber` and its conversions |
| `Json` | the tree and `Json.parse` |
| `FromJson` | typed reading, without a tree |
| `Types`, `Options`, `Errors` | |

**Untrusted input.** Conversions to `Nat`, `Int` and `Rat` have no limit unless the caller sets one:
`1e1000000000` is 12 characters and becomes an integer of about 400 MB, and larger exponents exhaust the
memory. Give `fromString?` and `fromBytes?` the argument `maxZeros`, or use `toIntUpTo?` and its
companions.

## Proved

No `sorry`; the axioms are `propext`, `Classical.choice`, `Quot.sound`.

* `Doc.parse_conforms`, `Doc.parse_enforces`: with the default options `Doc.parse` is a conforming JSON parser in
  the sense of the specification. It accepts exactly the JSON texts shorter than `USize.size` bytes, and the
  document says what the text says, repeated names and lone surrogates included.
* `Doc.parse_error`: the bytes before the reported offset can be continued to a JSON text, and with the next
  byte they cannot; or the text ends there too early.
* `Doc.Node.Says` relates a node to what it says. For such a node: `kind`, `isNull`, `bool?`, `elems?`, `at?`,
  `foldElems`, `allMembers?`, `foldMembers`.
* Conversions of a `JsonNumber`: `toInt?`, `toNat?`, `toRat`, the forms with a limit, `toUInt64?`, `toInt64?`.
* The names of an object in a tree are distinct, by the type `Names`.

## Not proved

* Strings: `str?`, `units?`, the decoding of escapes, the comparison of names, and so `get?`, `find?`.
* Numbers: that `num?` gives the number in the text; that `toFloat` gives the nearest float (compared with
  Lean's `Float.ofScientific` on 400 000 numbers: no difference); that `make` and `ofInt` give the number meant.
* `int?`, `nat?`, `float?`, which rest on `num?`.
* The tree: `toJson`, `Json.parse`, and what the options for repeated names do.
* Typed reading: `FromJson`, `fromString?`, `fromBytes?`.
* The options `reject` and `skipBom` of `Doc.parse`.
* Errors: that the *kind* of an error is right, line and column, the path and position of a `DecodeError`;
  `source`, `position`.

The functions without a theorem are tried on small inputs in `JsonLibNewVerif/Examples.lean`.

## Not there yet

Limits (`Limits` in the design; only the size that the machine can address is checked), `members?`, writing,
deriving, instances of `Json` such as `==` and `hash`, changing a tree, input in pieces.

To be fulfilled when writing is added: `toJson` of a `Float` loses no digit, and no data, deep or long,
overflow a stack of 8 MiB.
