# `JsonLibNew`: prototype of the new library

The design is in [`docs/proposals/library-design.md`](../docs/proposals/library-design.md). The namespace is
`JsonLib`, as in the library that it is to replace, so the two cannot be imported together. The package
depends on nothing. Its theorems are in the package [`json_lib_new_verif`](../json_lib_new_verif), against the
specification [`json_spec`](../json_spec) of RFC 8259 (Request for Comments 8259, the standard for JSON).

```lean
import JsonLibNew
open JsonLib

#eval fromString? (Array (String × Nat)) "[[\"a\", 1], [\"b\", \"x\"]]"
-- error: line 1, column 18, at [1][1]: expected number, found string

structure Server where
  host : String
  port : Nat := 80
  deriving FromJson, ToJson

#eval (fromString? Server "{\"host\": \"a\"}").map (·.port)
-- Except.ok 80
#eval toJsonString ({ host := "a" } : Server)
-- "{\"host\":\"a\",\"port\":80}"
```

| Module | Contents |
|---|---|
| `Internal.Machine` | the parser as a machine that takes one byte at a time, writes the index, and says where and why a text is refused |
| `Internal.Scan`, `Internal.Index` | the fast indexer |
| `Doc` | `Doc.parse` and the accessors: values are read from text and index when they are asked for |
| `Internal.Text`, `Internal.Digits` | strings and numbers from the text |
| `Number` | `JsonNumber` and its conversions |
| `Compare` | the order of `JsonNumber` |
| `Json` | the tree and `Json.parse` |
| `Edit` | building and changing a tree: `mkObj`, `find?`, `set`, `erase`, `modify` |
| `Literals` | number literals, coercions to `Json`, and `json%` |
| `Write`, `Internal.Write` | `Json.write`, `appendTo`, `writeBytes`, `writeTo` |
| `Equal` | `==` and `hash` of trees |
| `FromJson` | typed reading, without a tree |
| `FromTree` | `fromJson?`: typed data from a tree |
| `Deriving`, `Fields` | `deriving FromJson` for structures and inductive types, and what the derived readers consist of |
| `OfFloat` | `JsonNumber.ofFloat?`: the shortest number for a float |
| `ToJson`, `Internal.Append` | typed writing, without a tree |
| `DerivingToJson`, `Internal.Object` | `deriving ToJson`, and what the derived writers consist of |
| `Fixed` | reading and writing of the smaller integers and `Unit` |
| `TreeMap` | reading and writing of `Std.TreeMap String α` |
| `Canonical` | `Json.writeCanonical`, after RFC 8785 (JCS, JSON Canonicalization Scheme) |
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
* `Doc.parse_limit_first`, `Doc.parse_refused_first`, `Json.parse_refused_first`: such an error is reported at the first
  place in the text that violates a limit, or an option, and a repeated name is shown as it is there. The places are
  described by the nodes of the document that the text gives without limits and options (`Doc.Contains`).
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
* The order of `JsonNumber` is that of the numbers (`compare_lt`, `compare_eq`, `compare_gt`, `lt_iff`, `le_iff`), so it is
  total, and only equal numbers compare as equal (`Std.TransOrd`, `Std.LawfulEqOrd`).
* `toFloat` and `float?`: the result is the number rounded to the nearest float, with two nearest the even one, and an
  infinity beyond the range (`toFloat_rounds`, `toFloat_overflow`). The theorem is about the model of `Float` in Lean's
  core library; that compiled code agrees with it is trusted. The reader of `Float` also takes the strings `"Infinity"`,
  `"-Infinity"` and `"NaN"`.
* Typed reading: `JsonMeans α` says for each type of the library which data are right for which content, and
  `FromJsonSpec α` that the reader returns only these, and returns one wherever there is one. `fromBytes?_ok`,
  `fromBytes?_exists`, and the same for `fromString?`, say it for a text.
* `fromJson?_ok`, `fromJson?_exists`: the same for a tree, by its value. `fromJson?_toJson`: what `toJson` gives is read
  back, for the types with `LawfulJson`. Its errors have no position (`fromJson?_pos`).
* Derived readers: a field `shape?` is the member `"shape"`, as in Lean's core library; a member `"shape?"` is ignored, or
  refused with `@[json_strict]`. Two fields `a` and `a?` are refused. `deriving FromJsonSpec` defines what is right for the type, `T.Right`, and proves that the derived
  reader does it; `deriving FromJsonErrors` proves that its errors are true. What is right for a structure is the
  conjunction of `MeansField` over its fields, and with `@[json_strict]` also that there are no other members
  (`ReadOptions.Only`); for an inductive type there is one case for each constructor. The proofs are made anew for each
  type, so deriving can fail, but it cannot prove something false. `JsonLibNewVerif/ExampleReader.lean` shows what is
  generated, and the same for a reader written by hand with `field`; `ExampleTypes.lean` has types of all kinds.
* Line and column (`position_text`): one plus the number of line feeds before the offset, and one plus the number of
  characters after the last of them. A carriage return alone ends no line. `position_bytes` says what is counted in any
  bytes, `position_inside` what happens inside a character.
* The text of a node (`Says.stands`): it starts at `start`, `source` is this text without white space around it, and
  `position` is its line and column.
* Errors of typed reading (`FromJsonErrors α`, for each type of the library): the node is one of the document and the
  kind is true of it (`Doc.Error.Holds`). The kind `custom` is for readers written by
  hand and claims nothing. The kind `impossible`, in derived readers of recursive types, never occurs.
* The path of an error (`Leads.locate_value`, `Leads.locate_name`, `locate_position`): it consists of the names and
  indices on the way from the root to the node, for a name those of its object; the position is that of the node. For a
  node reached by `elems?`, `at?`, `get?` or `find?`, `find?` with this path gives the node (`Reached.find?_locate`).
* The names of an object in a tree are distinct, by the type `Names`, and there are as many values
  (`Json.parseBytes_balanced`, `toJson_balanced`). `Json.get?`, `Json.at?` and `Json.members` return what stands in the
  value of the tree.
* Changing a tree, for every tree: `mkObj` gives the value of the members with the last of repeated names
  (`mkObj_value`), in the order in which the names first occur (`mkObj_names`). `set_members`, `set_value`,
  `erase_members`, `erase_value`: the members afterwards, in order. `find?_value`: what stands at the end of the path in
  the value. `find?_modify`: `modify` changes what is at the end of the path, and nothing to the side of it; it is `none`
  exactly if the path does not exist (`modify_eq_none`). All of them keep the numbers of names and values equal.
* Writing, for every tree and all options: `Json.write_strict`, `writeBytes_strict`: the text is JSON, and its value in
  the strict reading is that of the tree. `write_conforms`, `writeBytes_conforms`: a conforming JSON generator that
  declares nothing. `writeTo_eq`: `writeTo` puts the same text in pieces, in order. `write_ascii`: with `asciiOnly`
  nothing beyond U+007F. `Json.text_valueText` holds for whatever whitespace is inserted, so a new layout needs
  only the proof that it inserts nothing else.
* `Json.parse_write`: what was written is read back as an equal tree, if the text is shorter than `USize.size` bytes.
* `Json.beq_iff`: `a == b` exactly if `a` and `b` are the same JSON value, whatever the order of members.
  `Json.hash_eq`: then their hashes are equal.
* Floats: `JsonNumber.ofFloat?` gives a number that `toFloat` turns into the same float (`ofFloat?_toFloat`), at most 17
  digits long (`ofFloat?_digits`); no number with fewer digits does this (`ofFloat?_shortest`), and none that is no longer
  is nearer (`ofFloat?_nearest`, also for the choice between two equally near). The exception is -0.0, which becomes 0.
* Typed writing: `ToJson` contains the proof that writing without a tree gives the text of the tree.
  `fromString?_toJsonString`: for every type with `LawfulJson`, what `toJsonString` writes is read back as the same
  datum, if the text is shorter than `USize.size` bytes and `Ok` holds for the datum: it has no `-0.0`, and with a limit on
  zeros no integer with more of them at its end. There are instances for all types that have both `ToJson` and
  `FromJson`, except `Json` (for which there is `Json.parse_write`) and `Option (Option α)`.
* Derived writers: `deriving ToJson` also proves that the text written without a tree is that of the tree, and what the tree
  is (`instToJsonT.eq`). A field `a? : Option α` is left out for `none`, unless its default is another value.
  `deriving LawfulJson` proves `LawfulJson T`, with `simp` lemmas that say what `Ok` is for the type (`T.ok`, `T.ok_c`). It refuses
  types with a part that may not come back: `Option (Option α)`, maps, `Json`.
* `Std.TreeMap String α`: the map has for each string what is right for the member with this name, which the option for
  repeated names chooses (its `JsonMeans`). A map that is written is read back with the same members
  (`fromString?_toJsonString_treeMap`, `fromJson?_toJson_treeMap`). It is no `LawfulJson`, since the trees of two maps with
  the same members can differ in shape; so there is no theorem yet for data that contain such maps.
* `Json.writeCanonical`: where two trees have canonical texts, these are equal exactly if the trees are
  (`writeCanonical_inj`). The text is JSON with the value of the tree (`writeCanonical_strict`) and follows the rules of
  RFC 8785, which `CanonicalText` states (`writeCanonical_canonical`). There is one exactly if each number is the shortest
  form of a float (`writeCanonical_exists`); otherwise the path of the error leads to a number that is not
  (`writeCanonical_error`).

## Not proved

* For a recursive type inside another recursive type with parameters, the reader is derived, but not its proofs; the writer
  is not derived.
* That the derived reader keeps to the stack: a recursive type is read by a recursive function. Give `maxDepth` for texts
  from others. The same holds for the derived writer.
* Errors: which of several errors a reader returns. For a node in a member that the option for repeated names drops,
  `find?` with the path of the error may lead to another node or to nothing.
* That the text of a part lies inside the text of the array or object.

The functions without a theorem are tried on small inputs in `JsonLibNewVerif/Examples.lean`.

No theorem says anything about time. `lake test` measures each function for an input and for one four times as long, also
for texts that are refused at their end, and fails if the second takes more than ten times as long (`Growth.lean`).

## Not there yet

`members?`, `FromJsonErrors` for `Std.TreeMap`, input in pieces.

That no data overflow a stack of 8 MiB when they are written (also by `writeCanonical`), compared or hashed was tried on
400 000 nested arrays and objects and on an array of 1 000 000 elements. Indentation makes a text grow with the square of
the depth: the nested data were written with `indent 0`.
