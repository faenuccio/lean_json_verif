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

* `Doc.parse_conforms`, `Json.parse_conforms`: whatever the options, `Doc.parse` and `Json.parseBytes` are conforming
  JSON parsers in the sense of the specification. With the default options `Doc.parse` accepts exactly the
  JSON texts shorter than `USize.size` bytes, and the document says what the text says, repeated names and lone
  surrogates included. `Json.parseBytes` returns the value of the text under the policy that the options name; by
  default the last of repeated names wins, and a lone surrogate is an error.
* The options are declared in the terms of the specification (`Doc.declaration`, `Json.declaration`): limits,
  `reject`, `replace`, `skipBom`. `Doc.parse_enforces`, `Json.parse_enforces`: what is over a limit is refused.
* `Doc.parse_reason`, `Json.parse_reason`: the kind of an error is true. The text is not JSON, or is over the limit
  named, or an option refuses it and it has a lone surrogate or a repeated name.
* `Doc.parse_error`, `Json.parse_error`: where a text is not JSON, the bytes before the reported offset can be
  continued to a JSON text, and with the next byte they cannot; or the text ends there too early.
* `toJson` (`Says.toJson`): the tree of a node is the value that the policy gives to what the node says, and an error
  exactly if it gives none.
* `Doc.Node.Says` relates a node to what it says. For such a node: `kind`, `isNull`, `bool?`, `elems?`, `at?`,
  `foldElems`, `allMembers?`, `foldMembers`.
* Strings: `str?` returns the string that the text denotes, escapes decoded. Where a surrogate stands alone, it is
  replaced by U+FFFD if the option `loneSurrogates` is `replace`; otherwise `str?` is an error, and this is the only
  error on a string (`SaysString.str?_error`). `units?` returns the code units, always. `get?` and `find?` compare
  decoded names.
* Numbers: `num?` returns exactly the number in the text, however long. `int?` and `nat?` return it if it is an
  integer, or a natural number, and needs no more zeros than the limit, if there is one; otherwise the error says
  which of the two failed. `make` and `ofInt` give the number meant.
* Conversions of a `JsonNumber`: `toInt?`, `toNat?`, `toRat`, the forms with a limit, `toUInt64?`, `toInt64?`.
* The names of an object in a tree are distinct, by the type `Names`.

## Not proved

* `float?` and `toFloat`: that the result is the nearest float (compared with Lean's `Float.ofScientific` on
  400 000 numbers: no difference).
* `Json.get?`, `Json.at?`, `Json.members` on a tree.
* Typed reading: `FromJson`, `fromString?`, `fromBytes?`.
* That a violation of a limit or an option is reported at the first place, and the name in `repeatedName`.
* Errors: the kind of a `DecodeError` in general, line and column, the path and position of a `DecodeError`;
  `source`, `position`.

The functions without a theorem are tried on small inputs in `JsonLibNewVerif/Examples.lean`.

## Not there yet

`members?`, writing, deriving, instances of `Json` such as `==` and `hash`, changing a tree, input in pieces.

To be fulfilled when writing is added: `toJson` of a `Float` loses no digit, and no data, deep or long,
overflow a stack of 8 MiB.
