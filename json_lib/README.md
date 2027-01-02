# `JsonLib`

A JSON library for Lean 4. It depends on nothing. The design is in
[`docs/proposals/library-design.md`](../docs/proposals/library-design.md). Its theorems are in the package [`json_lib_verif`](../json_lib_verif), against the
specification [`json_spec`](../json_spec) of RFC 8259 (Request for Comments 8259, the standard for JSON).

* [Guide](#guide): how to read, change and write JSON
* [Public names](#public-names)
* [Modules](#modules)
* [The main guarantees, and how to check them](#the-main-guarantees-and-how-to-check-them)
* [Proved](#proved), [Not proved](#not-proved), [Not there yet](#not-there-yet)
* [What has to be trusted](#what-has-to-be-trusted)

## Guide

The examples are taken from [`JsonLibVerif/Guide.lean`](../json_lib_verif/JsonLibVerif/Guide.lean), where they are
compiled; `#guard` there fails the build if a result is not the one stated.

The library needs Lean v4.37.0, the version in `lean-toolchain`. In the `lakefile.toml` of your project:

```toml
[[require]]
name = "JsonLib"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib"
rev = "master"

# only for theorems about your own types
[[require]]
name = "JsonLibVerif"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib_verif"
rev = "master"
```

There is no release yet; a commit may replace the branch name. If you used the library that had this name until commit `2bf5f23`,
see [what has changed](../README.md#if-you-used-the-earlier-library).

By default the library is all in Lean: what runs is what the theorems are about, compiled by Lean, and nothing else has to be
trusted but Lean itself (its kernel, compiler, runtime and core library) and the specification ([what has to be
trusted](#what-has-to-be-trusted)). The optional C routines can improve performance, especially for long strings and numbers.
When enabled, the routines replace their Lean implementations and are trusted along with the layouts in
memory that they rely on, of `Json` (the two routines for runs of scalars) and of `Stack`, `Indexed` and `Mode` (the routine for
the index): reviewed and tested against their definitions, not proved ([the routines
in C](#the-routines-in-c)). To have it, add `options = { cRoutines = "true" }` to the requirement of `JsonLib` above; in a
`lakefile.lean`:

```
require JsonLib from git "https://github.com/faenuccio/lean_json_verif" @ "master" / "json_lib"
  with NameMap.empty.insert `cRoutines "true"
```

Lake compiles the C with the C compiler of the Lean toolchain; nothing else is needed. It reads the options of a requirement only
when it configures the workspace, so after a change of them run `lake -R build` once.

A program needs

```lean
import JsonLib
open JsonLib
```

and for theorems also `import JsonLibVerif`. Where `open Lean` is in force too, `Json`, `FromJson` and `ToJson` are ambiguous,
since Lean's core library has types with these names: write `deriving JsonLib.FromJson, JsonLib.ToJson`.

There are three ways to read a text: as typed data, as a document (`Doc`), from which single values are taken, and as a
tree (`Json`), which can be changed. All three check the whole text first.

### Typed data

```lean
structure Server where
  host : String
  port : Nat := 80
  tags : Array String := #[]
  deriving FromJson, ToJson, Repr, BEq

#guard fromString? Server "{\"host\": \"a\", \"tags\": [\"x\"]}" matches .ok { host := "a", port := 80, tags := #["x"] }
#guard toJsonString ({ host := "a" } : Server) = "{\"host\":\"a\",\"port\":80,\"tags\":[]}"
```

A field that is absent takes its default value; a field of type `Option` becomes `none`; otherwise the absence is an
error. A member whose name is of no field is an error too. Errors say where they are:

```lean
/-- The text of an error. -/
def message {ε α : Type} [ToString ε] : Except ε α → String
  | .ok _ => "no error"
  | .error e => toString e

#guard message (fromString? (Array Server) "[{\"host\": \"a\"}, {\"host\": \"b\", \"port\": \"x\"}]") =
  "line 1, column 39, at [1].port: expected number, found string"
#guard message (fromString? Server "{\"host\": \"a\", \"port\": null}") =
  "line 1, column 23, at port: expected number, found null"
#guard message (fromString? Server "{\"host\": \"a\", }") = "line 1, column 15: expected a name, found '}'"
```

`null` at a field with a default is an error, as the second example shows, not absence.

Inductive types have the form that Lean's core library gives them. A type may be recursive.

```lean
inductive Shape where
  | dot
  | circle (radius : Nat)
  | group (parts : Array Shape)
  deriving FromJson, ToJson

#guard toJsonString (Shape.group #[.dot, .circle 2]) = "{\"group\":{\"parts\":[\"dot\",{\"circle\":{\"radius\":2}}]}}"
```

`@[json_names]` gives fields and constructors other names in JSON, and `@[json_skip_unknown]` lets a type skip the members
whose names are of no field. Both are inherited, and both must stand before `deriving`; a late one is an error.
One `json_names` has to give all names of a type: a second one is an error too. If two parents of a structure give a field
different names, its own `json_names` has to name the field. A name that only one parent gives counts.

A field of type `Option α` is `none` if its member is absent, and `some x` if the member is there and is read as `x` of type
`α`. So `null` is an error, unless `α` itself reads it: for `Option (Option Nat)` absence is `none` and `null` is `some none`.
The writer leaves out a field that is `none` and writes `some x` as `x`, so that what it writes is read back. Such a field
cannot have a default other than `none`, which the reader would never take; deriving refuses one. The same holds for an
argument of a constructor with a name. `@[json_null_as_none]` on a type gives the form of Lean core: both `null` and absence
are `none` (absence takes the default, if there is one), and `none` is written as `null`, except in a field with a question
mark at the end of its name and no default other than `none`, which is left out. As in Lean core, a question mark at the end of the name of a
field is left out in JSON. An argument of a constructor keeps its question mark: `{"c": {"x?": 1}}` for `c (x? : Option Nat)`.
An `Option` elsewhere, in an array or as an argument without a name, is `null` for `none`. A default `:= by …` is refused;
`:= (by …)` is accepted.

```lean
@[json_names kind => "type"]
structure Item where
  kind : String
  size? : Option Nat
  deriving FromJson, ToJson

#guard toJsonString ({ kind := "a", size? := none } : Item) = "{\"type\":\"a\"}"
#guard message (fromString? Item "{\"type\": \"a\", \"Size\": 1}") = "line 1, column 15: unknown field \"Size\""
#guard message (fromString? Item "{\"type\": \"a\", \"size\": null}") =
  "line 1, column 23, at size: expected number, found null"

@[json_null_as_none, json_skip_unknown]
structure Loose where
  size : Option Nat
  deriving FromJson, ToJson

#guard fromString? Loose "{\"size\": null, \"other\": 1}" matches .ok { size := none }
#guard toJsonString ({ size := none } : Loose) = "{\"size\":null}"
```

Both attributes may also be given to a type of another module, with `attribute [json_skip_unknown] T`, before its instances are
derived. `@[json_skip_unknown]` does not pass to the types of fields: each type decides for its own members. A name given twice in
one object is an error by default, in every type; with `repeatedNames := .keepLast` the last one counts (see
[the options](#options-and-untrusted-input)).

```lean
@[json_skip_unknown]
structure Child where
  port : Nat := 0
  deriving FromJson

structure Parent where
  child : Child
  deriving FromJson

#guard fromString? Parent "{\"child\": {\"prot\": 9}}" matches .ok { child := { port := 0 } }
#guard message (fromString? Parent "{\"prot\": 9, \"child\": {}}") = "line 1, column 2: unknown field \"prot\""
#guard message (fromString? Parent "{\"child\": {\"port\": 1, \"port\": 2}}") = "line 1, column 23: repeated name \"port\""
#guard fromString? Parent "{\"child\": {\"port\": 1, \"port\": 2}}" { repeatedNames := .keepLast } matches
  .ok { child := { port := 2 } }
```

An object whose names are data is read as a map:

```lean
#guard (fromString? (Std.TreeMap String Nat) "{\"b\": 1, \"a\": 2}").toOption.map (·.toList) = some [("a", 2), ("b", 1)]
#guard message (fromString? (Std.TreeMap String (Array Nat)) "{\"a.b\": [true]}") =
  "line 1, column 10, at \"a.b\"[0]: expected number, found Boolean"
```

The last line shows how the path of an error writes a name that is empty or could be misread: in quotation marks, as in `"a.b".c`.

There are instances for `Bool`, `Nat`, `Int`, `Float`, `String`, `Unit` (an empty object), `JsonNumber`, `Json`, the integers
of fixed size, and `Array`, `List`, `Option`, pairs and `Std.TreeMap String` of types that have one. The infinities and NaN ("not a
number") are the strings `"Infinity"`, `"-Infinity"` and `"NaN"`.

**Integers above 2^53.** JavaScript, and other programs that keep every number as a float, round them. So many programs write
integers of 64 bits as strings, Lean core and the JSON format of Protocol Buffers among them. `UInt64` and `USize` are written
as numbers here, and read from a number; with the option `digitStrings := true` also from the string of its digits:

```lean
#guard toJsonString (18446744073709551615 : UInt64) = "18446744073709551615"
#guard (fromString? (Array UInt64) "[18446744073709551615, 7]").toOption = some #[18446744073709551615, 7]
-- the string of the digits, as core writes it, only with `digitStrings := true`
#guard message (fromString? UInt64 "\"18446744073709551615\"") = "line 1, column 1: expected number, found string"
#guard (fromString? (Array UInt64) "[18446744073709551615, \"18446744073709551615\"]" { digitStrings := true }).toOption =
  some #[18446744073709551615, 18446744073709551615]
#guard message (fromString? UInt64 "\"18446744073709551616\"" { digitStrings := true }) = "line 1, column 1: not a value of type UInt64"
#guard message (fromString? UInt64 "\"007\"") = "line 1, column 1: expected number, found string"
```

The string has to be what `toString` gives: no sign, space, exponent or zero in front. This belongs to the conversion from a JSON value to
these two types only. In a document or a tree `"123"` is a string and `123` a number, `nat?` and `num?` take no strings, and
the other integer types are read from numbers only. If JavaScript is to read what you write, give the structure a field of type `String` and
fill it with `toString n`, or make a type of your own: with an instance of `ToJson` that writes a string, and one of `FromJson` that
reads a `UInt64` (a derived one would expect an object).

**The stack.** The derived readers and writers of a recursive type are recursive functions, so very deep data overflow the
stack. Set `maxDepth` for texts from others (see below); `some 1000` is safe, since with the usual stack of 8 MiB types of up to
six fields were read and written at a depth of 40 000. Documents, trees and the types of the library have no such bound.

### A document

`Doc.parse` takes a string and `Doc.parseBytes` bytes, as `Json.parse` and `Json.parseBytes` do. A node (`d.Node`) is a
value in the document `d`. Nothing is decoded before it is asked for. `Except` stands for "the value is not of this
kind", `Option` for "there is none".

```lean
/-- The port of the third server. Only this value is decoded. -/
def thirdPort (d : Doc) : Except String Nat := do
  let some port ← (d.root.decodeAt? Nat #["servers", 2, "port"]).mapError toString
    | throw "no such server"
  return port

/-- `f` for the document in a text. -/
def onDoc {α : Type} (s : String) (f : Doc → Except String α) (o : ReadOptions := {}) : Except String α := do
  f (← (Doc.parse s o).mapError toString)

#guard onDoc "{\"servers\": [1, 2, {\"port\": 80}]}" thirdPort matches .ok 80
#guard message (onDoc "{\"servers\": [1, 2, {\"port\": true}]}" thirdPort) =
  "line 1, column 29, at servers[2].port: expected number, found Boolean"
#guard message (onDoc "{\"servers\": []}" thirdPort) = "no such server"

def total (d : Doc) : Except String Int := sum.mapError (toString ·.locate)
where
  sum : d.Decode Int := do
    let mut s := 0
    for n in d.root do s := s + (← n.int?)
    return s

#guard onDoc "[1, 2, -5]" total matches .ok (-2)
#guard message (onDoc "[1, 2.5]" total) = "line 1, column 5, at [1]: expected an integer of type Int in plain digits (option integers)"
#guard message (onDoc "[1, 2.5]" total { integers := .whole }) = "line 1, column 5, at [1]: not a value of type Int"

/-- The names of the members whose value is an object. -/
def sections (d : Doc) : Except String (Array String) := do
  let ms ← d.root.members?.mapError (toString ·.locate)
  return ms.filterMap fun (name, n) => if n.kind == .object then some name else none

#guard onDoc "{\"b\": {}, \"a\": 1, \"c\": {}}" sections matches .ok #["b", "c"]
```

To take one value at a path (strings for names, numbers for indices):

* `n.decodeAt? α path` for typed data: `none` if a name or index on the way does not exist, and an error for a value that is no
  `α` (`null` included, unless `α` is an `Option`), for a name looked up in something that is no object, an index in something
  that is no array, and, under `.keepAll`, a name that is repeated.
* `n.find? path` for the node there, with the same errors, and nothing decoded.
* `n.lookup? path` where those errors do not matter: it gives `none` for them too.

```lean
/-- The port of the server, if there is one. -/
def serverPort (d : Doc) : Except String (Option Nat) := (d.root.decodeAt? Nat #["server", "port"]).mapError toString

#guard onDoc "{\"server\": {\"port\": 80}}" serverPort matches .ok (some 80)
#guard onDoc "{\"server\": {}}" serverPort matches .ok none
#guard message (onDoc "{\"server\": [80]}" serverPort) = "line 1, column 12, at server: expected object, found array"
#guard onDoc "{\"server\": [80]}" (fun d => pure (d.root.lookup? #["server", "port"]).isNone) matches .ok true
```

`n.source` is the text of a node, `n.position` its line and column, `allMembers?` gives all members, repeated names
included, and `size` counts the elements, or the members as they are written, repeated names included. `n.decode? α` reads
typed data from any node. A JSON Pointer (RFC 6901), such as `/servers/2/port`, is read by `Pointer.parse?` and written by
`toString`; `n.atPointer? p` and `j.atPointer? p` find what it points to, where each token is a name in an object and an index in
an array. `Pointer.root` is the empty pointer, the whole document. `e.pointer` is the place of a `DecodeError` as a pointer. A
pointer in a URI fragment (`#/a/b`, RFC 6901, section 6) is not read: decode the fragment first. Pointers follow the
specification of RFC 6901 in `json_spec/JsonSpec/Spec/Rfc6901.lean`, with two deviations that the guarantees state: under
`keepFirst` or `keepLast` a repeated name finds the member that is kept, where the RFC leaves the member undefined and says
that evaluation fails (under `keepAll` it is an error, as the RFC says); and under `loneSurrogates := .replace` a name with a
lone surrogate, read as U+FFFD, can be found by a pointer that by the RFC matches nothing. `get?` and `at?` go through the
members or elements one after the other (with `keepFirst` `get?` stops at the first match); whoever looks up many names in a
large object reads it as a map, or takes `members?`. A document is the choice for a few lookups in a text: it is parsed in a
quarter to a half of the time of a tree, but each lookup takes longer. Beyond about 50 to 2,000 lookups in the same text (fewer
for elements far into a large array) a tree is faster. `d.decode? α` reads typed data from a document, as `d.root.decode? α`.

An error of an accessor (`d.Error`) is only a node and a reason; `locate` computes the path and the position.

### A tree

```lean
def bump (s : String) : Except String String := do
  let j ← (Json.parse s).mapError toString
  let some j := j.modify #[.name "version"] fun _ => 2 | throw "no field `version`"
  return j.write { layout := .indent }

#guard bump "{\"name\":\"x\",\"version\":1}" matches .ok "{\n  \"name\": \"x\",\n  \"version\": 2\n}"

def page (title : String) (sizes : Array Nat) : Json :=
  json% {"title": (title), "sizes": (sizes), "draft": false, "scale": 1.5}

#guard (page "t" #[1, 2]).write = "{\"title\":\"t\",\"sizes\":[1,2],\"draft\":false,\"scale\":1.5}"
#guard (Json.mkObj [("a", 1), ("b", "x"), ("a", 2)]).write = "{\"a\":2,\"b\":\"x\"}"
#guard (Json.parse "{\"a\": 1.0, \"b\": 2}").toOption == (Json.parse "{\"b\": 2, \"a\": 1}").toOption
#guard (fromJson? Server (json% {"host": "a", "port": 1})) matches .ok { host := "a", port := 1, .. }
#guard (Json.parse "{\"b\": 1e2, \"a\": \"é\"}").toOption.map (·.writeCanonical.toOption) = some (some "{\"a\":\"é\",\"b\":100}")
#guard message (json% {n: 9007199254740993}).writeCanonical = "n: the number is not the shortest form of a floating-point number"
```

`writeCanonical` gives the text that RFC 8785 prescribes for signatures: each number is written as the shortest form of the
nearest binary64 float. Where that would change the value, as for the integer 9007199254740993 (2^53 + 1), it gives an error
instead. So it takes exactly the numbers that are the shortest form of a float, and does not round. A program that turns
every number into a float first would write 9007199254740992 for that integer; `write` writes it unchanged.

The canonical text does not certify the text it came from. With `repeatedNames := .keepLast` `{"a":true,"\u0061":false}`
is read as `{"a":false}`, since the escape `\u0061` is `a` and the last member is kept; the default options refuse it. To
canonicalize bytes received from others, read them strictly, and write the tree:

```lean
def canonicalize (input : ByteArray) : Except String String :=
  match Json.parseBytes input { repeatedNames := .reject, loneSurrogates := .reject } with
  | .error e => .error (toString e)
  | .ok j => j.writeCanonical.mapError toString
```

A repeated name, a lone surrogate and a byte order mark are then refused while the text is read. A number that is not the
shortest form of a float is the error `notCanonical` of `writeCanonical`. When both steps succeed, the result is the
canonical form of the bytes by the specification of RFC 8785 (`Json.canonicalizes`, `JsonLibVerif/Rfc8785.lean`).

To change a tree (a path for a tree is an array of `.name k` and `.index i`):

* `j.set name v` adds the member `name`, or replaces its value; `none` if `j` is no object. Adding searches the names one by one, so
  build a large object with `mkObj`.
* `j.modify path f` changes a value that is there; `none` if the path does not exist, so it never adds one.
* `j.mergePatch patch` makes several changes at once (RFC 7396); a member whose value in the patch is `null` is removed.

```lean
#guard (json% {a: {b: 1}}).modify #[.name "a", .name "b"] (fun _ => 2) == some (json% {a: {b: 2}})
#guard (json% {a: 1}).modify #[.name "b"] (fun _ => 2) == none
#guard (json% {a: 1}).set "b" 2 == some (json% {a: 1, b: 2})
#guard (json% {a: 1, b: 2}).mergePatch (json% {b: null}) == json% {a: 1}
```

In `json%` a term stands in parentheses, or after `$`, and names need no quotation marks: `json% {title: $title}`.

The members keep the order of the text. `==` ignores it, and compares numbers by value, so two equal trees may be written
differently; `writeCanonical` sorts the names. `find?` returns `none` where there is no such path. `str?`, `bool?`, `nat?`,
`int?` and `elems?` give a part of a tree, or `none` for a value of another kind, and `kind` says which kind it is; `nat?` and
`int?` take `maxZeros` as a second argument. In `mergePatch`, a patch that is no object replaces the target. The result has the
members of the target in their order, each merged member in its place, and then the new names in the order of the patch
(this is the function of RFC 7396 exactly, `merge_patch_rfc7396`); the time is linear in the sizes of target and patch.
`fromJson?` reads typed data from a tree and `toJson` makes a tree of them. A tree keeps each number by its value and not by
its form, so `fromJson?` reads its integers by value, as with `integers := .whole`, with the limit `maxZeros` as its last
argument; strings of digits are not read as `UInt64` or `USize`.

```lean
#guard (json% {a: 1, b: {c: 2, d: 3}}).mergePatch (json% {b: {c: null}, e: [true]}) == json% {a: 1, b: {d: 3}, e: [true]}
#guard (json% {port: 8080}).get? "port" >>= (·.nat?) == some 8080
```

`write` takes `WriteOptions`. So does `toJsonString x o`, for typed data; with options other than the default it writes through
the tree. `writeBytes` gives bytes, `writeTo` writes to a stream.

| Option | Default | Others |
|---|---|---|
| `layout` | `compact`: no whitespace | `indent w`: each element and member on a line of its own, `w` spaces further in |
| `asciiOnly` | `false`: characters as they are | `true`: from U+0080 on as `\u` escapes |
| `maxZeros` | 5000, as `ReadOptions.maxZeros`: an integer in plain digits with up to 5000 zeros at its end, else with an exponent | `none`: always in plain digits; `some z`: up to `z` zeros |

### Options and untrusted input

| Option | Default | Others |
|---|---|---|
| `repeatedNames` | `reject`: error | `keepLast`: the last counts; `keepFirst`; `keepAll`: error when the name is looked up |
| `loneSurrogates`, as in `"\ud800"` | `onAccess`: error when that string is asked for | `reject`: error; `replace`: by U+FFFD |
| `limits` | none | `maxBytes`, `maxDepth`, `maxDigits`, `maxStringLength` |
| `integers` | `plain`: an integer only in plain digits, `-?(0\|[1-9][0-9]*)`, not `-0` | `whole`: every number whose value is an integer |
| `maxZeros` | 5000 | with `integers := .whole`, the most zeros that a conversion to an integer writes out; `none`: no limit but 2^32 - 1 (see below) |
| `digitStrings` | `false`: `UInt64` and `USize` only from a number | `true`: also from the string of its digits, such as `"18446744073709551615"` |
| `skipBom` | `false`: a byte order mark is an error | `true` |

A tree cannot hold repeated names or lone surrogates, so for `Json.parse` `keepAll` and `onAccess` mean `reject`. Of the two errors,
the one earlier in the text is reported, with one exception: under `repeatedNames := .reject` and `loneSurrogates := .onAccess`,
both defaults, a repeated name is found while the text is read, and a lone surrogate only when the tree is built, so a repeated name
is reported before a lone surrogate that stands before it.

```lean
def careful : ReadOptions where
  loneSurrogates := .reject
  limits := { maxBytes := some 1_000_000, maxDepth := some 64 }
  integers := .whole
  maxZeros := some 100

#guard message (Json.parse "{\"a\": 1, \"a\": 2}" careful) = "line 1, column 10: repeated name \"a\""
#guard message (Json.parse ("".pushn '[' 100) careful) = "line 1, column 101: expected a value or ']', found the end of the text"
#guard message (Json.parse ("".pushn '[' 100 ++ "".pushn ']' 100) careful) = "line 1, column 65: more than 64 levels of nesting"
#guard message (fromString? Nat "1e1000000000" careful) =
  "line 1, column 1: the integer would need more than 100 zeros after its digits (maxZeros)"
```

**Places of errors.** The offset of a `ParseError` is that of the first byte after which no JSON text can follow (or the end
of the text). The column counts characters: one plus the number of bytes since the last line feed that start one, that is, are
not `0x80` to `0xBF`; in bytes that are not UTF-8 each such byte counts, so `E2 82` cut short counts as one. A lone surrogate
refused by `loneSurrogates := .reject` is reported at the `\` of its escape.

**Memory.** Set `maxBytes` for input from others. It is checked before the parser reads or copies the bytes, also where a byte
order mark is skipped; a `String` (`Doc.parse`, `Json.parse`, `fromString?`) is first turned into bytes, which is one full copy.
For `parseBytes` and `fromBytes?` the limit applies to bytes already in memory, so bound what you read or receive first, as
[`examples/Orders.lean`](../examples/Orders.lean) does; `maxBytes` then bounds the work of the parser. `Reader` refuses a piece
that would go beyond the limit before it appends it, so it keeps at most the limit; `Doc.parseStream` reads each piece of 64 KB
from the stream before it feeds it, so it reads at most one piece beyond the limit. `Doc.foldLines` and `LineReader` keep at
most `maxBytes + 4` bytes of a line (and with `blocks := true` one block of 64 KB), but read a line that is too long to its end
before they report it.

**The index, proved and measured.** `maxBytes` is the only limit checked before the text is indexed; the other limits are
checked when the index is complete, so `maxDepth`, `maxDigits` and `maxStringLength` protect the program that uses the document
but do not bound the memory for the index. (A text that is not JSON is reported as such before any of them, wherever the error
stands; `maxBytes` comes before both.) What bounds the index is the length of the text. Proved (`index_size`): the index that
the indexer returns for a text of `n` bytes has at most `n` entries, and where it stops at an error, at most as many arrays and
objects are open as there are entries (for a text that is JSON the depth is 0 by definition, so this says something only where
the indexer stops), whether the text is JSON or not. The proof keeps these bounds as an invariant of each
step, and since the indexer only appends entries, no index it holds on the way is larger than the one it returns. A document has
at most one node for each byte (`doc_nodes`). Not proved, but read from the code: in the default build an entry is one word of
an array (8 bytes), and a big number of about 32 bytes more for an array or object with 2^22 entries or more inside it, for a
string or number of 2^21 or 2^22 bytes or more, and for any value or name that begins at 2^38 bytes or later; an open array or
object is a cell of 24 bytes. For a text of 1 MiB (2^20 bytes) or more room for `n + 2` words is reserved at once and the array never grows (the
operating system provides only the part that is written); a shorter text starts with `n / 8 + 1` words, and the array doubles,
the old copy held while the new one is filled. The routine of the fast mode keeps entries and open arrays in buffers of its own
that double, and copies the entries into an array at the end ([sizes](../docs/documentation/routines.md#sizes-and-offsets)).
So indexing a text of `n` bytes takes at most about `32 n` bytes beyond the text in the default build, and `48 n` in the fast
mode; with `maxBytes := some m`, a fixed bound for every request. The peaks reach these bounds only for arrays that are opened
and never closed; for common documents they are a few bytes for each byte. Peak resident memory of `Doc.parseBytes` beyond
that of reading the file, in bytes for each byte of a text of 40 MB (measured on one machine, Apple Silicon, macOS):

| text | default | fast mode |
|---|---|---|
| `[[[…[` never closed (not JSON) | 32.1 | 48.1 |
| `[[[…]]]`, 20 million deep | 28.7 | 34.3 |
| `{"a":{"a":…0}}`, 6.7 million deep | 10.4 | 13.1 |
| `[1,1,…,1]`, 20 million numbers; also cut, or wrong at the end | 4.0 | 8.0 |
| `[[],[],…]` | 2.7 | 5.3 |
| records of 48 bytes (`{"id":…,"name":…,"tags":[…]}`) | 1.5 | 3.0 |

**Numbers.** Reading a text is harmless: a number is kept exactly as a `JsonNumber`, a coefficient and an exponent, and
`JsonNumber`, `Float` and the integers of fixed size take time that grows with the length of the text only. By default
(`integers := .plain`) an integer is read only from plain digits, and nothing is written out: `1e3`, `1.0` and `-0` are refused with
the error `notPlainInteger`, whatever the type (`node_integer_plain`). With `integers := .whole` a conversion to
`Int` or `Nat` writes out the zeros of the exponent, and the option `maxZeros` limits how many: by default 5000, more than
the 4300 digits to which Python limits the conversion of a text to `int`. It counts in every conversion from a text or a
document, `int?`, `nat?`, `decode?` and `fromString?` included; for a tree the last argument of `fromJson?`, `Json.int?` and
`Json.nat?` has the same default. A number with more zeros is refused with the error `tooManyZeros`, "the integer would need
more than 5000 zeros after its digits (maxZeros)"; it is never cut or rounded. Zeros that stand in the text count too, so a
limit of 0 refuses also `80`. That much is proved (`node_integer_limit`): which numbers are refused, and that the others give
exactly their integers. What the integers cost in memory is not, and is measured: with the default an integer takes at most
about 2 KB more than its digits, but `maxZeros` bounds each number and not their sum, so an array of such numbers, decoded as
integers, takes about 450 bytes for each byte of its text (321 MB were measured for 100000 of them, a text of 700 KB).

**A budget for all integers.** `fromBytesWithin?`, `fromStringWithin?` and `Doc.Node.decodeWithin?` take a budget for the zeros
of all numbers of the value together. Before anything is decoded they add up the zeros of each number in it, in the order of the
text, in the unit of `maxZeros` (`Doc.Node.zeros`: `1e5000` needs 5000, `80` one, `12` and `1.5` none). If the sum comes to more
than the budget, the error is `expansionBudget` at the number where it does; otherwise the result is that of `fromBytes?` or
`decode?`. That is proved (`typed_within`, `node_decode_within`), and so is what is added up: the zeros of every number that the
value says, over all its elements and members (`Content.zeros`). Every number of the value counts, also one that the type skips,
one under a name that is repeated, and one read as a `Float` or a `JsonNumber`. Two things follow by construction and are not
stated as theorems: when the budget is exceeded the reader of the type does not run, so no integer is computed; and, as the
digits of the coefficients stand in the text, the integers that the reader computes from the numbers of the value have in all
at most the budget more digits than the text has bytes, if it converts each number once. The readers of the library and the
derived ones do. A reader written by hand is charged the same way inside these functions, but the budget covers only numbers
of the value converted through the conversions of its nodes: not a node converted twice, not numbers outside the node that
it reaches from the root or by a lookup (under `decodeWithin?` on a part of a document), and not integers it makes otherwise,
such as from the digits in a string or with `JsonNumber.toInt?`, which has no limit. With a budget of 10000 the text above is
refused at its third number, in about 1 ms (measured). They are slower than `fromBytes?`: about 2× on 8 MB of records and up
to about 3.4× on arrays of plain integers (measured). The time goes to two things: reading through the index, where
`fromBytes?` reads straight from the text, which is most of it on records; and the extra pass over the numbers, which is most
of it on plain integers, where one that ends in 0 takes a slower path. Called directly, outside these functions,
`fromBytes?`, `decode?`, `int?` and `nat?` have no budget, only `maxZeros`. Each call has a budget of its own; for many
documents, such as lines, subtract the `zeros` of each from what is left.

```lean
#guard message (fromStringWithin? (Array Int) "[1e5000, 1e5000, 1e5000]" 10000) =
  "line 1, column 18, at [2]: the numbers up to here would need more than 10000 zeros after their digits in all (budget)"
#guard (fromStringWithin? (Array Int) "[1e5000, 1e5000]" 10000 { integers := .whole }).toOption.map (·.size) = some 2
```

`maxZeros := none` is no limit but one, for texts that are trusted: then `1e1000000000`, 12 characters, becomes an integer of about
400 MB (more is needed while it is computed), and larger exponents exhaust the memory. More than 2^32 - 1 zeros, as in
`1e5000000000`, are refused with `tooManyZeros` in any case, since `Nat.pow` would panic, which cannot be caught and ends the
program. For larger numbers keep the
`JsonNumber`: it is compared, hashed and written exactly, without its zeros being written out; `isInteger` says whether it is
an integer, and `integerDigits` how many digits it would have. For a single number `toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`
and `toLeanUpTo?` take the limit, and `toInt?`, `toNat?`, `toRat` and `toLean` have none. There is no conversion to `Rat` from
a text.

`-0` and `-0.0` are read as the float 0.0, because as numbers they are 0. `-1e-400` is not 0 and is rounded to -0.0.

`write` puts a number in a form that depends on its value only: all its digits, with no exponent, unless that takes more zeros
at the end than the option `maxZeros` of `WriteOptions` allows (by default 5000, as `maxZeros` of `ReadOptions`: `1.2e21` is
`1200000000000000000000`, `1e5001` is `1e+5001`) or its absolute value is below 10^-6 with more than six places (`1e-7`, `-1e-7`).
With `maxZeros := none` in `WriteOptions` an integer is always written in plain digits, with `some 0` never with zeros at the end (`1000` is
`1e+3`), and `some 20` is the rule of the earlier versions. So an integer written with the default is read back by the default
reader, in plain digits, whenever it has at most 5000 zeros at its end. A number whose value is 0, as `0e5`, `-0` or `0.0e-30`, is written `0`. `writeCanonical`
follows ECMAScript instead, which writes an exponent from 10^21 on (`1.2e+21`).

### Streams

`Doc.parseStream` reads one text from a stream. `Reader` takes a text in pieces, for example from a network: `start`, `feed` for
each piece, `finish`. It gives the same as `Doc.parseBytes` for the whole text, and reports an error of syntax as soon as the
piece with it arrives; only the memory is not less. It takes two to three times as long as `Doc.parseBytes`, since it
reads each piece when it arrives, to find an error, and the whole text once more at the end. Pieces below about 1 KB cost more, and
below 16 bytes the text is read byte by byte, at 20 to 40 MB/s.

JSON Lines, one text in each line, can be larger than memory. `Doc.foldLinesOfFile` goes through the lines of a file,
`Doc.foldLines` through those of a stream, and `LineReader` takes them in pieces. Empty lines are skipped, and an error ends
only its line. The line and the column of a position are those in the stream; `offset` is counted from the beginning of the
line. With `skipBom` only the first line may begin with a byte order mark. For input from others set the limit `maxBytes`: it
holds for each line, and of a line that is too long only `maxBytes + 4` bytes are kept while it is read to its end (see
**Memory** above); a line without a limit needs about three times its length while it arrives.

| Where the lines are | Use | MB/s (all in Lean, #38), lines of 100 bytes / 1 KB |
|---|---|--:|
| in a file | `Doc.foldLinesOfFile` | 304 / 417 |
| in a stream that ends by itself, such as a pipe | `Doc.foldLines h f init (blocks := true)` | not measured; the same code |
| in a stream that stays open, where the other side may wait for an answer | `Doc.foldLines h f init` | 37 / 41 |
| in pieces that the program has | `LineReader` | 278 / 373 |
| in memory, as a whole, on several cores | `LineReader.readParallel a f` | 2103 / 3651 with 8 tasks, see below |

`Doc.foldLines h f init` asks for every byte alone, so that each line is given as soon as its end has arrived; Lean has no function
that returns what has arrived and keeps the bytes as they are. With `blocks := true` a line may come only when 64 KB have arrived.
The same lines, each already a `ByteArray` in memory, are parsed at 417 / 504 MB/s (i7-12700, one core, documents). All of them keep
one line in memory, and those with blocks also one block of 64 KB; `LineReader` gives the documents of all lines that end in a piece
at once. If reading fails, the lines that ended before have been given, and the failure is an error in `IO`.

A text that is in memory as a whole, such as a file read with `IO.FS.readBinFile`, can be read by several cores.
`LineReader.readParallel a f` cuts it after the ends of lines into pieces for up to 8 tasks (`tasks`), and applies `f` to the number and
the result of each line in its task; the results come in the order of the lines. It gives exactly what `LineReader.read [a]` gives, with
`f` applied (the guarantee `lines_parallel`). Each piece but the last has at least 256 KB, so a text below 512 KB is read without a task.
Let `f` keep only what the program needs, the decoded data for example: what the tasks give is shared by threads, so its reference
counts are changed by atomic instructions, and to go through all documents afterwards costs as much time again as reading them
(`Prod.mk` keeps the pairs). Objects that `f` captures are shared by all tasks in the same way: reading `tbl[n % 8]!` from an array
made at run time gave 744 MB/s with 8 tasks instead of 1220. Read only numbers and other scalars from them, or copy them inside `f`.
Each piece has an operating system thread of its own; the pieces are limited by `tasks` and by the size, not by the number of
cores, so a very large `tasks` starts hundreds of threads, and needs more memory (100 MB of short lines: 239 MB with 8 tasks, 349 MB
with 64).

| MB/s (all in Lean, #112), i7-12700, `f` keeps a number | 1 task | 2 | 4 | 8 |
|---|--:|--:|--:|--:|
| 1 000 000 lines of 100 bytes | 414 | 727 | 1310 | 2103 |
| 100 000 lines of 1 KB | 693 | 1218 | 2307 | 3651 |
| 1 GB of mixed lines, up to 100 KB | 763 | 1435 | 2778 | 5096 |

Typed lines give each line as a value of a type `α` with `FromJson`, or its error: `foldLinesOfFile α path f init o` for a file,
`foldLines α h f init o blocks` for a stream and `readLinesParallel α a f o tasks` for a text in memory, with `tasks := 1` for no
task. They give `f` exactly what the loops over documents give, with each document decoded by `Doc.decode?` (the guarantee
`lines_typed`): the same values, the same errors, and positions with the line of the whole text. Where a line lies inside one
piece and the options allow it (no limits, `repeatedNames` and `loneSurrogates` not `.reject`, and with `skipBom` not the first
line), the reader from the text of the instance reads the line in place, with no copy and no index; where it does not read the
whole line, the line is read as `Doc.foldLines` reads it. The checks for a blank line and for white space after the value look at
no byte beyond the line, so runs of blank lines take time in proportion to their length. `fromSlice? α a start stop o` is the same
for one part of a text, with no `skipBom`: it gives what `fromBytes? α (a.extract start stop) o` gives (`slice_bytes`), and reads
the part in place where it can. That reading in place gives the value of
the copy is proved for the reader of every instance, derived, of the library or written by hand (`slice_text`).

| ns for each line, 200 000 records (Apple M5 Pro, all in Lean) | 4 fields, 45 bytes | 10 fields, 168 bytes |
|---|--:|--:|
| `readLinesParallel α a f {} 1` | 86 | 224 |
| `foldLines α h f init (blocks := true)` | 90 | 229 |
| `readLinesParallel α a f` (8 tasks) | 23 | 47 |
| `LineReader.readParallel a f {} 1`, then `Doc.decode?` | 228 | 498 |
| `Doc.foldLines` in blocks, then `Doc.decode?` | 233 | 505 |
| `fromBytes?` on a copy of each line, ends known | 83 | 221 |
| `fromSlice?` on each line, ends known | 71 | 207 |
| a cursor written by hand, ends known | 70 | 193 |

With the routines in C the typed lines take 76 and 161 ns, the documents 192 and 412 ns. Where the options do not allow the reader
from the text, typed lines take as long as the documents and `Doc.decode?`.

`Doc.parseStream` waits for the end of the stream; where it stays open, use one line for each text and `Doc.foldLines`.

Pieces from another source than an `IO.FS.Stream`, such as a socket: `Reader.readSource`, `LineReader.foldSource` and
`ArrayReader.foldSource` take them from an action `next`, in any monad, until it gives an empty piece. `Doc.parseStream`,
`Doc.foldLines` and `foldArray` are these loops with reads of the stream (the guarantees `pieces_io`, `lines_io`,
`stream_io`), and given the pieces of a list, if no piece in it is empty, each loop gives what its reader gives for the list
(`pieces_source`, `lines_source`, `stream_source`).

One large array can also be larger than memory: the text itself (`ArrayAt.root`), or the value of one member of an object
(`ArrayAt.member "features"`, as in a GeoJSON FeatureCollection). `foldArrayOfFile α path f init o` goes through its elements as
values of `α` (`Json` for trees), `foldArray` through those of a stream that ends, and `ArrayReader` takes the text in pieces cut
anywhere (`start`, `feed`, `finish`; `read` for a list of pieces). Each element is found by a scan that follows strings and
brackets, and then read alone by `fromBytes?`; what lies between and around the elements is checked byte by byte, so the text is
checked as by `Doc.parseBytes`, and errors have their place in the whole text. Where the text is cut does not matter: the
pieces give the same elements, other members and errors as the text in one piece, and `f` gets the same calls (the guarantees
`stream_pieces` and `stream_pieces_fold`, for a text shorter than `USize.size`). When the reader reads the whole text,
`Doc.parseBytes` accepts it, and the elements are those of the target array, each read alone from its bytes (the guarantee
`stream_agree`), and the other members those of the root, as `repeatedNames` keeps them (`stream_agree_others`). For the
array at the root, the converse holds: a text that `Doc.parseBytes` accepts, whose elements are within `maxElementBytes` and
decoded by their instance, the reader reads to its end, with these elements (the guarantee `stream_agree_root`). For the
array in a member, the converse holds too when, in addition, the root is an object whose names `str?` reads, the target name
is there once with an array as its value, each other value can be read as a `Json` tree, and the other members are within
`maxOtherBytes` (the guarantee `stream_agree_member`). Both are proved
for `read`, the fold that collects every element, and reaches `foldArray` through the equivalence of #197; it says nothing
about a callback that stops early. `f` may stop
with `.done`: the result is then `StreamEnd.stopped`, and nothing after that element has been read but the byte that ends a
number; for `f` in `Id`, the text up to that element, with the array closed, is accepted by `Doc.parseBytes` with no
limit on the bytes (the guarantee `stream_stop`). When the reader refuses the text with an error of syntax that also says a
text is not JSON, or because it is longer than `maxBytes`, `Doc.parseBytes` refuses it too (the guarantee `stream_errors`,
which does not say that the two errors are the same).
`StreamEnd.complete` comes only after the end of the text, with the other members of the object, as `repeatedNames`
keeps them. Before that, `f` may have had the elements of a text that is then refused: to change something only for a complete
text, keep the changes aside until `complete`.

`StreamOptions` bounds an element (`maxElementBytes`, 16 MiB) and the other members together (`maxOtherBytes`, 1 MiB); `read` gives
the `ReadOptions`, whose `maxBytes` and `maxDepth` hold for the whole text. The reader holds one piece (for `foldArray`, a block of
64 KB), one element and the other members. An error is the first refusal in the order of the text, where an element counts as
one: `Doc.parseBytes`, which checks the whole text first, may report a later error of another kind. The contract is in
[the proposal](../docs/proposals/streaming.md#contract).

```lean
def pieces : List ByteArray := ["[1, 2".toUTF8, "0, ".toUTF8, "3]".toUTF8]

#guard (Reader.read pieces).toOption.bind (fun d => (d.decode? (Array Nat)).toOption) = some #[1, 20, 3]

#guard (ArrayReader.read Nat ["{\"type\": \"A\", \"items\": [1, ".toUTF8, "2]}".toUTF8] { target := .member "items" }).toOption.map (·.1)
  == some #[1, 2]

/-- Add up the elements of `features`, each a number, in a file. -/
def sumFeatures (path : System.FilePath) : IO Nat := do
  match ← foldArrayOfFile Nat path (fun sum x => pure (.yield (sum + x))) 0 { target := .member "features" } with
  | .ok (.complete sum _ _) => return sum
  | .ok (.stopped sum _) => return sum
  | .error e => throw (.userError (toString e))

/-- Add up the lines of a stream, each an array of numbers. -/
def sumLines (h : IO.FS.Stream) : IO Nat :=
  Doc.foldLines h (init := 0) fun sum _ r => do
    match r with
    | .error e => throw (.userError (toString e))
    | .ok d => match d.decode? (Array Nat) with
      | .ok xs => return sum + xs.sum
      | .error e => throw (.userError (toString e))

/-- The sum of each line, an array of numbers, or `none`; up to 8 tasks parse and decode the lines. -/
def lineSums (a : ByteArray) : Array (Nat × Option Nat) :=
  LineReader.readParallel a fun n r => (n, r.toOption.bind fun d => (d.decode? (Array Nat)).toOption.map (·.sum))

#guard lineSums "[1,2]\n\n[3]\n[\"4\"]".toUTF8 = #[(1, some 3), (3, some 3), (4, none)]

/-- The same, with typed lines: each line is read as `Array Nat`, in place where it can be. -/
def lineSumsTyped (a : ByteArray) : Array (Nat × Option Nat) :=
  readLinesParallel (Array Nat) a fun n r => (n, r.toOption.map (·.sum))

#guard lineSumsTyped "[1,2]\n\n[3]\n[\"4\"]".toUTF8 = #[(1, some 3), (3, some 3), (4, none)]
```

### Changing over from `Lean.Json`

What changes on the wire, and in your files:

* `UInt64` and `USize`: Lean core writes them as strings and reads only strings. Here they are written as numbers, which core does
  not read; numbers and strings are both read.
* Unknown members: Lean core ignores them; here they are errors, unless the type has `@[json_skip_unknown]`.
* Repeated names: Lean core keeps the last member of a name; here a repeated name is an error, unless the options say
  `repeatedNames := .keepLast`.
* A field or named argument of a type `Option`: Lean core writes `none` as `null`, except in a field with a question mark at
  the end of its name, which it leaves out, and reads both `null` and absence as `none`. Here `none` is left out and `null` is
  an error, unless the type has `@[json_null_as_none]`, which gives the form of core. Core reads what is written here for a
  field, but not for an argument of a constructor, which it needs to be there.
* With `@[json_null_as_none]`, a field `a? : Option Nat := some 7`: Lean core leaves it out when it is `none`, and reads an
  absent field as `none`. Here `none` is written as `null`, and an absent field takes its default, so a field that core left
  out for `none` is read as `some 7`, without an error. Without the attribute such a default is refused.
* An instance made by `.ofLean` (below) writes and reads as Lean core does, `UInt64` included.
* Where both `Lean` and `JsonLib` are open, write `deriving JsonLib.FromJson, JsonLib.ToJson`.

`import JsonLib.Interop` gives `Json.toLean` and `Json.ofLean`, and instances for types that have those of Lean's core library:

```lean
structure Old where
  x : Nat
  deriving Lean.ToJson, Lean.FromJson

instance : ToJson Old := .ofLean
instance : FromJson Old := .ofLean

#guard toJsonString ({ x := 1 } : Old) = "{\"x\":1}"
#guard (Json.ofLean (json% {"b": 1.0, "a": 2}).toLean).write = "{\"a\":2,\"b\":1}"
```

Apart from the differences above, deriving with `@[json_null_as_none]` gives the form of Lean core, and reads what core writes
as the same datum. `some none`, for `Option (Option α)`, is then written as `null` by both libraries, and both read `none`;
without the attribute a field of this type is left out for `none`, and `null` is `some none`, so that it comes back. Lean core writes a float with six decimals,
so the digits after them are lost there.

The value stays the same. Lost are the order of the members, since an object of `Lean.Json` is a map, and the form of the
numbers: the zeros of `1e1000000000` are written out (`toLeanUpTo?` sets a limit), and 1.0 is 1. Errors of an instance made by
`.ofLean` are the messages of Lean's reader, at the position of the whole datum. Neither tree holds repeated names.

### Readers and writers by hand

```lean
structure Point where
  x : Float
  y : Float

instance : FromJson Point where
  read n := do
    let p : Point := { x := ← n.field Float "x", y := ← n.field Float "y" (default? := some 0) }
    if p.x < 0 then n.fail (.custom "x is negative") else return p

instance : ToJson Point where
  toJson p := json% {"x": (p.x), "y": (p.y)}

#guard toJsonString #[({ x := 0.1, y := 2 } : Point)] = "[{\"x\":0.1,\"y\":2}]"
#guard message (fromString? (Array Point) "[{\"x\": -1}]") = "line 1, column 2, at [0]: x is negative"
```

`field` goes through the members each time, a derived reader only once for all fields.

The class `FromJson` has one more field, `fromText`, which is internal: a reader straight from the text, proved to agree with
`read`, that `fromBytes?` tries first. An instance written by hand, as above or as `⟨read, onMissing⟩`, leaves it out and gets one
that always gives up, so that its text is read by way of the index, as before. The library's instances for `Bool`, `String`,
`Nat`, `Int`, `Float` and for arrays, lists, options and pairs of these have a reader of their own, and so have derived structures
and derived types with alternatives that are not recursive; a constructor with several arguments without names is read by way of the
index. An object whose members, unknown ones aside, are not in the order in which the fields are read, or have
names with escapes, is read by way of the index; that order is the one of the declaration, except that a field whose default depends
on later fields comes after them. Under `repeatedNames := .reject`, the default, an unknown member in a type with
`@[json_skip_unknown]` sends the object by way of the index too, since a member that is skipped could repeat a name; this
reader shows, where it gives a value, that no object in the text has a repeated name.
An instance made from one of these with another `read`, `{ inst with read := … }`, needs `fromText := Internal.FromText.giveUp`
too, since the reader of `inst` agrees with the old `read` only; without it Lean refuses the instance.

### A cursor for records of a known shape (internal, experimental)

`JsonLib.Internal.Cursor` is not part of the interface: it may change or go without notice. It is for a program that reads many
small records whose members come in a known order, such as the lines of an export, and wants them read in one pass over the
text, without the index. A reader is written in continuation-passing style from `obj`, `field`, `optField` and `close`, with
readers of values such as `natAt`, `intAt` and `natsAt` and, from `JsonLib.Internal` (so with `open JsonLib.Internal`),
`stringFromText` and `boolFromText`; `line` runs it on one line of a larger text. The cursor gives up (`none`) on anything
outside the shape it expects: another order of members, an unknown member, a name with an escape, a number with a fraction or
exponent where `natAt` or `intAt` stands, and options that ask for more than it checks (`line` tests `fits`), among them the
default `repeatedNames := .reject`: a caller of the cursor passes another choice, such as `.keepLast`. The caller then
reads that line in the ordinary way, with `Doc.parseBytes` and a decoder, which is also the answer for every error. The flag
`first` of `field` and `optField` must be `true` exactly for the first member of an object: elsewhere it skips the check of
the comma. An example with tests is `JsonLibVerif/ExampleCursor.lean`.

What is proved (`JsonLibVerif/Cursor.lean`): where a reader built from these steps reads a whole text, `Doc.parseBytes`
accepts the text, and the members of the root are, in order and no others, those that the reader expected, each value read
as the decoder of its field reads that node. This is member by member, not a statement about a decoder of the whole record
such as a derived `FromJson`. On a line inside a larger text, `line` reads the line as it reads a copy of it
(`line_inside` and `line_extract` in `JsonLibVerif/CursorLine.lean`, and `lineUnchecked_inside` after one test of `fits`): the
bytes after the line are read only as terminators or white space, so that they can only cause a refusal. This holds for every
reader that reads in a part of a text as in the text (`Local`), which is proved for the steps, for `natAt`, `intAt`, `natsAt`,
`listAt`, `exact` and `skip`, and, as part of every instance of `FromJson`, for the readers from the text of the library and of
derived types. `keyAt` with `Name.is`, which a caller uses to dispatch on a
name, finds a member where `key` finds it, and only there (`keyAt_key`, `nameAt_keyAt` in `JsonLibVerif/CursorKeyAt.lean`). A caller that
skips unknown members with `keyAt` and `skipAt` has to refuse repeated names itself.

### What is proved for your type

The proof package `JsonLibVerif` derives theorems for a type with derived reader and writer.

```lean
deriving instance FromJsonSpec, FromJsonErrors, LawfulJson for Server

/-- What was read is right for the text. -/
theorem server_read {s : String} {x : Server} (h : fromString? Server s = .ok x) :
    ∃ c, JsonSpec.JsonText s.toList c ∧ Means {} c x := fromString?_ok h

/-- What was written is read back, with the default options, which read integers in plain digits whatever their size. The
condition `hw`: each number of the tree has at most 5000 zeros at its end, so that the writer puts its integers in plain digits. -/
theorem server_back (x : Server) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : (toJson x).ZerosWithin (some 5000)) :
    fromString? Server (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp) hs hw
```

* `FromJsonSpec`: the reader returns exactly what is right for the text. What that is, `Means`, is defined from the fields, as
  `Server.Right` (printed below). `FromJsonErrors`: the kinds of its errors are true.
* `LawfulJson`: what is written comes back, for data with `Ok z x`, where `z` is the limit on zeros with which they are read
  (`ReadOptions.zerosAllowed`: `none` with the default `integers := .plain`, which reads integers whatever their size, and the
  limit of `maxZeros` with `.whole`). `simp` knows what `Ok` is for the types of the library and for derived types. For most
  types it does not depend on `z`; for `Int` and `Nat` with a limit `some z` it says that the number has at most `z` zeros at
  its end, so with the default options a type with such fields comes back for all data, as `server_back` shows.

`fromString?_ok` holds for all options `o`, with `o.textIn s` in place of `s.toList`: the characters of `s`, without a byte order mark
at the beginning if `o` skips it.

```lean
/--
info: def Guide.Server.Right : ReadOptions → JsonSpec.Content → Server → Prop :=
fun o c x =>
  o.Only c #["host", "port", "tags"] ∧
    MeansField o c "host" absent x.host ∧
      MeansField o c "port" (some 80) x.port ∧ MeansField o c "tags" (some #[]) x.tags
-/
#guard_msgs in
#print Server.Right
```

`o.Only c names` says that `c` is an object with no member of another name; a type with `@[json_skip_unknown]` leaves it
out. The third argument of `MeansField` is the value for an absent member. If the type stands in a `module`, derive in a section with
`@[expose]`; otherwise other modules see the name `Server.Right`, but not what it says.

**Read what `Ok` says for your type.** It is part of the statement: with an instance of `JsonOk` written by hand that is
false for all data, `LawfulJson` says nothing. For derived types it says that all parts are `Ok`, and it excludes only
`-0.0`, and with a limit the integers with more zeros at their end.

```lean
inductive Colour where
  | red | green
  deriving FromJson, ToJson, LawfulJson

structure Pixel where
  colour : Colour
  level : Float
  deriving FromJson, ToJson, LawfulJson

/-- A float comes back unless it is `-0.0`. -/
theorem pixel_back (x : Pixel) (h : x.level ≠ -0.0) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : (toJson x).ZerosWithin (some 5000)) :
    fromString? Pixel (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp [h]) hs hw

/-- If `simp` does not close a part, the cases are distinguished by hand. -/
example (x : Pixel) (h : x.level ≠ -0.0) : Ok none x := by
  have hc : Ok none x.colour := by cases x.colour <;> simp
  simp [hc, h]
```

For a recursive type `Ok` needs a short induction:

```lean
deriving instance LawfulJson for Shape

theorem shape_ok : ∀ x : Shape, Ok none x
  | .dot | .circle _ => by simp
  | .group parts => by
    simp only [Shape.ok_group, ok_array]
    exact fun x _ => shape_ok x

/-- The same for a recursive type, where `Ok` needs an induction. -/
theorem shape_back (x : Shape) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : (toJson x).ZerosWithin (some 5000)) :
    fromString? Shape (toJsonString x) = .ok x := fromString?_toJsonString_default x (shape_ok x) hs hw
```

`deriving LawfulJson` refuses types with parts that may not come back: `Option (Option α)` in an array, an argument without a
name or a type with `@[json_null_as_none]`, where both kinds of nothing are `null` (a field of a derived type without the
attribute comes back, since `none` is left out); maps, which come back with the same members but maybe as another tree; and `Json`, where the order of members may
change.

## Public names

All names are in the namespace `JsonLib`. Everything in `JsonLib.Internal` and `JsonLib.Deriving`, and what the last paragraph
lists, can change without notice. Lean does not hide it, since the proofs need it.

The public names, each with its type (for a theorem, its statement), are listed in [`api/JsonLib.api`](api/JsonLib.api), and
CI fails if the library no longer gives that list. After a change of the interface, update it with

```
cd json_lib && lake build && lake env lean --run scripts/api_dump.lean > api/JsonLib.api
```

and the change shows in the diff of the pull request.

| | |
|---|---|
| Typed data | `FromJson` (`read`, `onMissing`), `ToJson` (`toJson`, `append`, `append_eq`), `fromString?`, `fromBytes?`, `fromSlice?`, `fromJson?`, `toJsonString`; `deriving FromJson, ToJson`, `@[json_names]`, `@[json_skip_unknown]`, `@[json_null_as_none]` |
| Documents | `Doc` (`bytes`, `options`), `Doc.parse`, `Doc.parseBytes`, `Doc.parseStream`, `Doc.root`, `Doc.node?`, `Doc.decode?` |
| Nodes, `Doc.Node` | `entry`, `kind`, `isNull`, `bool?`, `str?`, `units?`, `num?`, `int?`, `nat?`, `float?`, `elems?`, `foldElems`, `for x in n`, `at?`, `members?`, `allMembers?`, `foldMembers`, `get?`, `find?`, `lookup?`, `decodeAt?`, `decode?`, `size`, `isString`, `source`, `position`, `toJson`; for readers by hand `field`, `fail`, `wrongType` |
| Results | `Doc.Decode`, `Doc.Error` (`node`, `kind`), `Doc.Error.locate` |
| Streams | `Reader` (`start`, `feed`, `finish`, `read`, `readSource`), `LineReader` (`start`, `feed`, `finish`, `read`, `readParallel`, `foldSource`), `Doc.foldLines`, `Doc.foldLinesOfFile`, `foldLines`, `foldLinesOfFile`, `readLinesParallel`; `ArrayReader` (`start`, `feed`, `finish`, `foldPieces`, `read`, `foldSource`, `Fed`), `foldArray`, `foldArrayOfFile`, `ArrayAt`, `StreamOptions`, `StreamError`, `StreamEnd` |
| Trees, `Json` | `null`, `bool`, `number`, `str`, `arr`, `obj`; `num`, `num?`, `kind`, `bool?`, `str?`, `nat?`, `int?`, `elems?`; for proofs `casesNum` (what `cases` gives: a case `num n`), `num_or_not`, and the simp lemmas `num_inj`, `num?_num`, `number_eq_num`, `forall_ne_num`, `JsonNumber.forall_ne`, `num_ne_null` and the like; `parse`, `parseBytes`, `mkObj`, `members`, `get?`, `at?`, `find?`, `set`, `erase`, `modify`, `mergePatch`, `write`, `writeBytes`, `writeTo`, `appendTo`, `writeCanonical`, `isNull`; `==`, `hash`, coercions and literals, `json%`; `Names` (`keys`, `distinct`), `Names.ofKeys?` |
| Numbers, `JsonNumber` | `neg`, `coeff`, `exp`, `reduced`; `make`, `ofInt`, `ofFloat?`, `zero`, `toInt?`, `toNat?`, `toRat`, `toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`, `toUInt8?`, `toUInt16?`, `toUInt32?`, `toUInt64?`, `toUSize?`, `toInt8?`, `toInt16?`, `toInt32?`, `toInt64?`, `toISize?`, `toFloat`, `isShortest`; `compare`, `<`, `≤`, coercions from `Nat` and `Int`; `ConvertError` |
| `JsonLib.Interop` | `Json.toLean`, `Json.toLeanUpTo?`, `Json.ofLean`, the same three for `JsonNumber`, `ToJson.ofLean`, `FromJson.ofLean` |
| Options | `ReadOptions`, `RepeatedNames`, `LoneSurrogates`, `Limits`, `WriteOptions`, `Layout` |
| Errors | `ParseError`, `DecodeError`, `ReadError`, their `Kind`, `Position`, `PathSegment`, `LimitKind`, `Expected`, `JsonKind`; `ToString` for all errors; `ParseError.Kind.describe` and `DecodeError.Kind.describe`, the message without the place (for people: the texts may change); `DecodeError.pointer`, the place as a JSON Pointer |
| JSON Pointer (RFC 6901) | `Pointer` (`tokens`), `Pointer.root`, `Pointer.parse?`, `toString`, `Pointer.ofPath`, `Json.atPointer?`, `Doc.Node.atPointer?` |

In the proof package: `JsonMeans` (`Means`), `FromJsonSpec`, `FromJsonErrors`, `JsonOk` (`Ok`), `LawfulJson`, `NeverNull`, and the
theorems named under [Proved](#proved). `deriving FromJsonSpec, FromJsonErrors, LawfulJson` gives instances of all six. The instances
`EquivBEq Json` and `LawfulHashable Json` are there too.

**Internal, though outside `Internal`.** Some names are public only because public definitions, derived code or the proofs
use them, and cannot move into `JsonLib.Internal`: while the library is `@[expose]` a public definition cannot use a private
name, and fields and constructors cannot move. They are marked `@[json_internal]` where they are defined (for fields and
constructors, `attribute [json_internal]` after the structure); [`JsonLib/Internal/Tag.lean`](JsonLib/Internal/Tag.lean) says
what the mark means. Most are parts of `Doc` and `Doc.Node` (`Doc.packed`, `Doc.Node.slot`, `Doc.Node.place`, the `…Fast` and
`…Slow` functions), what derived readers consist of, the fields of `LineReader` and the constructors of `Reader`. A marked
name and the names below it are left out of [`api/JsonLib.api`](api/JsonLib.api) and of the API reference;
`lake env lean --run scripts/api_dump.lean --marked` lists them.
Helpers that nothing public needs are in the namespace `JsonLib.Internal` (for example `Internal.Json.treeOptions`,
`Internal.JsonNumber.signed`, `Internal.Names.empty`, `Internal.Doc.Node.rest`), which is not part of the interface.

## Modules

| Module | Contents |
|---|---|
| `Internal.Machine` | the parser as a machine that takes one byte at a time, writes the index, and says where and why a text is refused |
| `Internal.Packed` | the index that a document keeps: one number for each value and name |
| `Internal.Scan`, `Internal.Index` | the fast indexer |
| `Internal.Resume` | the reason why a text is refused, from where the indexer stopped |
| `Internal.Pieces` | one more piece of a text, read by the indexer, with the machine for the tokens that are cut |
| `Doc` | `Doc.parseBytes` and the accessors, `find?` and `lookup?` included: values are read from text and index when they are asked for |
| `Members` | `members?` and `for x in n` |
| `Internal.Text`, `Internal.Digits` | strings and numbers from the text |
| `Internal.Words` | powers, logarithms and products by machine words |
| `Number` | `JsonNumber` and its conversions |
| `Compare` | the order of `JsonNumber` |
| `Names` | whether the names of an object are distinct, and which of the members with equal names are kept |
| `Json` | the tree, `Json.parse`, and the accessors `get?`, `at?`, `str?`, `bool?`, `nat?`, `int?`, `elems?`, `kind` |
| `Edit` | building and changing a tree: `mkObj`, `find?`, `set`, `erase`, `modify`, `mergePatch` (RFC 7396) |
| `Literals` | number literals, coercions to `Json`, and `json%` |
| `Write`, `Internal.Write` | `Json.write`, `appendTo`, `writeBytes`, `writeTo` |
| `Internal.Decimal` | lemmas about decimal digits and strings of digits, for the proofs of the writer |
| `Equal` | `==` and `hash` of trees |
| `FromJson` | typed reading, without a tree; `decode?` and `decodeAt?` of a node |
| `Pointer` | JSON Pointer (RFC 6901): `Pointer`, `parse?`, `toString`, `ofPath`, `atPointer?` of a tree and of a node, `DecodeError.pointer` |
| `FromTree` | `fromJson?`: typed data from a tree |
| `Deriving`, `Fields` | `deriving FromJson` for structures and inductive types, and what the derived readers consist of |
| `OfFloat` | `JsonNumber.ofFloat?`: the shortest number for a float |
| `ToJson`, `Internal.Append` | typed writing, without a tree |
| `DerivingToJson`, `Internal.Object` | `deriving ToJson`, and what the derived writers consist of |
| `Fixed` | reading and writing of the smaller integers and `Unit` |
| `Reader` | `Reader`, `Doc.parseStream`: texts that arrive in pieces |
| `Lines` | `LineReader`, `Doc.foldLines`, `Doc.foldLinesOfFile`: JSON Lines |
| `Stream` | `ArrayReader`, `foldArray`, `foldArrayOfFile`: one array, element by element |
| `TreeMap` | reading and writing of `Std.TreeMap String α` |
| `Canonical` | `Json.writeCanonical`, after RFC 8785 (JCS, JSON Canonicalization Scheme) |
| `Interop` | conversion to and from `Lean.Json`; only with `import JsonLib.Interop` |
| `Internal.CRoutine` | `c_routine`: whether the routines in C replace their definitions (only in the fast mode, `lake -R -K cRoutines=true build`) |
| `Types`, `Options`, `Errors` | |

## The main guarantees, and how to check them

[`ChallengeLib.lean`](../json_lib_verif/ChallengeLib.lean) states the main theorems in one file, without the proofs. Its last
section says which definitions have to be read to understand them. From the root of the repository,

```
bash json_lib_verif/scripts/check_library.sh
```

has `lake comparator` check that the proof package proves exactly these statements, with no axioms but the three standard ones of
Lean. It needs Linux with `bubblewrap`, and Python. CI (continuous integration) runs it with `--paranoid`, so that all the kernels
that come with Lean check the proofs.

[`json_lib_fuzz/`](../json_lib_fuzz) tests the compiled library on random texts, options and cuts into pieces. It compares it with
an independent implementation in Python: the verdict, the kind and the place of errors, values, positions, the order of members,
and the bytes written, also by `writeCanonical`. Verdict and value are compared with the checker of the specification too.

```
(cd json_lib_fuzz && lake -R build && uv run pytest --examples 1000)   # lake -R -K cRoutines=true build: the fast mode
(cd json_lib_fuzz && .lake/build/bin/json_server FILE)   # what the library and the checker say to one text
```

`Doc.parseStream`, `Doc.foldLines` and `foldArray` are loops over any monad (`Reader.readSource`, `LineReader.foldSource`,
`ArrayReader.foldSource`) that take their pieces from reads of the stream. Given the pieces of a list, if no piece in it is empty,
each loop is proved to give what its reader gives for this list; that a read gives the next bytes of the stream is only tested. Of
`ArrayReader`, it is proved that the cuts do not matter, and that the elements and the other members of a text it reads to its end
are those of `Doc.parseBytes`.

## Proved

No `sorry`; the axioms are `propext`, `Classical.choice`, `Quot.sound`.

* `Doc.parse_conforms`, `Json.parse_conforms`: whatever the options, `Doc.parseBytes` and `Json.parseBytes` are conforming
  JSON parsers in the sense of the specification. With the default options `Doc.parseBytes` accepts exactly the
  JSON texts shorter than `USize.size` bytes in which no name is repeated in an object (`doc_accepts`), and with
  `repeatedNames := .keepAll` all of them (`doc_accepts_all`); the document says what the text says, lone surrogates
  included. `Json.parseBytes` returns the value of the text under the policy that the options name; by default a
  repeated name and a lone surrogate are errors.
* The options are declared in the terms of the specification (`Doc.declaration`, `Json.declaration`): limits,
  `reject`, `replace`, `skipBom`. `Doc.parse_enforces`, `Json.parse_enforces`: what is over a limit is refused.
  The declarations do not say too little. If the limits admit two short texts (`ReadOptions.AdmitsShort`), no other treatment and no other choice on the byte order mark describes what the
  parsers do (`Doc.choices_forced`, `Json.choices_forced`), and other limits that they keep to and enforce admit the same texts
  (`Doc.limits_forced`, `Json.limits_forced`).
* `Doc.parse_reason`, `Json.parse_reason`: the kind of an error is true. The text is not JSON, or is over the limit
  named, or an option refuses it and it has a lone surrogate or a repeated name.
* `Doc.parse_found`, `Json.parse_found`: for a text that is not JSON, the error is true also in what it says about its place. `found`
  is the byte there, or `none` at the end; `controlCharacter b` names the byte there, which is below 0x20; with `invalidUtf8` the
  bytes up to and including this one begin no text in UTF-8, so the text is not UTF-8 (`Doc.parse_invalidUtf8`).
* `Doc.parse_limit_first`, `Doc.parse_refused_first`, `Json.parse_refused_first`: such an error is reported at the first
  place in the text that violates a limit, or an option, and a repeated name is shown as it is there. The places are
  described by the nodes of the document that the text gives without limits and options (`Doc.Contains`). For `maxBytes` the place
  is the first byte too many (`Doc.parse_limit_bytes`); only a text of `USize.size` bytes or more without such a limit is reported
  at its beginning.
* `Doc.parse_error`, `Json.parse_error`: where a text is not JSON, the bytes before the reported offset can be
  continued to a JSON text, and with the next byte they cannot; or the text ends there too early.
* `Internal.indexText_size`, `Internal.go_size` (`IndexSize.lean`): the index that the indexer returns for a text of `n` bytes
  has at most `n` entries, and where it stops at an error at most as many open arrays and objects as entries (for a complete
  index the depth is 0 by definition), whether the text is JSON or not; the proof keeps the bounds as an invariant of each step, and the indexer only appends entries, so no index on
  the way is larger than the one returned. A document has at most one node for each byte (`Doc.node?_lt`). What that costs in memory is measured, not proved (see
  [Options and untrusted input](#options-and-untrusted-input)).
* `toJson` (`Says.toJson`): the tree of a node is the value that the policy gives to what the node says, and an error
  exactly if it gives none.
* Nodes: the constructor of `Doc.Node` is private, so that nobody makes a node by accident of a number that is none. This is no
  protection against intent: a tactic, `by constructor; exact k`, gets around it. For such a node the accessors return
  something arbitrary, and no theorem says what. `Doc.node?` checks the number: it gives exactly the nodes of the document
  (`node?_eq_some`), whose entries are the even numbers below twice the number of its values and names (`exists_contains_iff`).
* `Doc.Node.Says` relates a node to what it says. For such a node: `kind`, `isNull`, `bool?`, `elems?`, `at?`,
  `foldElems`, `allMembers?`, `foldMembers`. `for x in n` is the loop over `elems?` (`forIn_eq`). `members?` gives the names
  that occur, each once, in the order in which they first occur, each with the node that `get?` gives for it
  (`Says.members?_ok`); it is an error only for a node that is no object, a name with a lone surrogate, or a repeated name under
  `keepAll` (`members?_exists`, `members?_holds`).
* Strings: `str?` returns the string that the text denotes, escapes decoded. Where a surrogate stands alone, it is
  replaced by U+FFFD if the option `loneSurrogates` is `replace`; otherwise `str?` is an error, and this is the only
  error on a string (`SaysString.str?_error`). `units?` returns the code units, always. `get?` and `find?` compare
  decoded names.
* Numbers: `num?` returns exactly the number in the text, however long. `int?` and `nat?` return it if it is an
  integer, or a natural number, and needs no more zeros than the limit, if there is one; otherwise the error says
  which of the two failed. `make` and `ofInt` give the number meant.
* Conversions of a `JsonNumber`: `toInt?`, `toNat?`, `toRat`, the forms with a limit, and `toUInt8?` … `toISize?`, which give the
  integer exactly if the number is one in the range of the type.
* The order of `JsonNumber` is that of the numbers (`compare_lt`, `compare_eq`, `compare_gt`, `lt_iff`, `le_iff`), so it is
  total, and only equal numbers compare as equal (`Std.TransOrd`, `Std.LawfulEqOrd`).
* `toFloat` and `float?`: the result is the number rounded to the nearest float, with two nearest the even one, and an
  infinity beyond the range (`toFloat_rounds`, `toFloat_overflow`). The float has the sign of the number, so a negative
  number that is rounded to zero, such as `-1e-400`, becomes -0.0 (`toFloat_sign`). The theorem is about the model of
  `Float` in Lean's core library; that compiled code agrees with it is trusted. The reader of `Float` also takes the
  strings `"Infinity"`, `"-Infinity"` and `"NaN"`.
* Typed reading: `JsonMeans α` says for each type of the library which data are right for which content, and
  `FromJsonSpec α` that the reader returns only these, and returns one wherever there is one. `fromBytes?_ok`,
  `fromBytes?_exists`, `fromString?_ok` and `fromString?_exists` say it for a text. For `UInt64` and `USize` the content is a number with
  this value, or the string of its digits (`IsNatOrDigits`).
* Strings: `fromString?_ok`, `fromString?_exists`, `Doc.parse_ok`, `Doc.parse_exists`, `Json.parse_ok` and
  `Json.parse_exists` hold for all options. The text is `o.textIn s`.
* `fromJson?_ok`, `fromJson?_exists`: the same for a tree, by its value. `fromJson?_toJson`: what `toJson` gives is read
  back, for the types with `LawfulJson`. The last two hold for trees whose text is shorter than `USize.size` bytes. Errors of `fromJson?` have no position (`fromJson?_pos`).
* Derived readers: a field `shape?` is the member `"shape"`, as in Lean's core library; a member `"shape?"` is refused, or
  ignored with `@[json_skip_unknown]`. Two fields `a` and `a?` are refused. An argument `x?` of a constructor is the member `"x?"`. `deriving FromJsonSpec` defines what is right for the type, `T.Right`, and proves that the derived
  reader does it; `deriving FromJsonErrors` proves that its errors are true. What is right for a structure is the
  conjunction of `MeansField` over its fields and, without `@[json_skip_unknown]`, that there are no other members
  (`ReadOptions.Only`). A field of a type `Option α` is read as `Internal.OptionField α`, which is `none` for an absent
  member and reads the type `α` for a member that is there; with `@[json_null_as_none]` it is read as `Option α`; for an inductive type there is one case for each constructor. The proofs are made anew for each
  type, so deriving can fail, but it cannot prove something false. `JsonLibVerif/ExampleReader.lean` shows what is
  generated, and the same for a reader written by hand with `field`; `ExampleTypes.lean` has types of all kinds.
* Line and column (`position_text`): one plus the number of line feeds before the offset, and one plus the number of
  characters after the last of them. A carriage return alone ends no line. `position_bytes` says what is counted in any
  bytes, `position_inside` what happens inside a character.
* The text of a node (`Says.stands`): it starts at `start`, `source` is this text without white space around it, and
  `position` is its line and column.
* Errors of typed reading (`FromJsonErrors α`, for each type of the library): the node is one of the document and the
  kind is true of it (`Doc.Error.Holds`). What that means for each kind is said by `Doc.Error.IsTrue`, as a claim about
  the document, not about the type: `wrongType` says that the value is of none of the kinds in the message, but not that
  those are all that is accepted; `missingField` that the object has no such member; `unknownField` only that it has
  this one; `constructorForm` that this name stands there as a string that is a value, or as the name of a member, not
  that there is such a constructor. The texts that `wrongType` and `outOfRange` name have to be those of the library.
  The kind `custom` is for readers written by hand and claims nothing. The kind `impossible` is not true of any value,
  so it is excluded here. It can occur only with a hand-written reader inside a recursive type that leaves its node.
* The path of an error (`Leads.locate_value`, `Leads.locate_name`, `locate_position`): it consists of the names and
  indices on the way from the root to the node, for a name those of its object; the position is that of the node. For a
  node reached by `elems?`, `at?`, `get?`, `members?` or `find?`, `find?` with this path gives the node (`Reached.find?_locate`).
* The names of an object in a tree are distinct, by the type `Names`, and there are as many values
  (`Json.parseBytes_balanced`, `toJson_balanced`). `Json.get?`, `Json.at?` and `Json.members` return what stands in the
  value of the tree.
* Looking up in a document gives what looking up in the tree gives (`Navigate.lean`, guarantee `node_child_tree`): for a node
  with a tree (`toJson`), `get?`, `at?` and `find?` lead to a node whose tree is `==` to what `Json.get?`, `Json.at?` and
  `Json.find?` give, or to none where the tree has none (`Says.find?_toJson`, `SameResult`). Where the tree has none the
  document may give an error instead; for `get?` and `at?` only if the tree is no object or no array (`Says.get?_error`,
  `Says.at?_error`). The same for the elements of an array (`Says.elems?_toJson`), and for `str?`, `num?`, `bool?` and
  `isNull`, which give exactly what stands in the tree (`Says.str?_toJson` and so on). The `size` of an array is that of the
  tree (`Says.size_toJson`); that of an object counts the members as they are written, those with repeated names included,
  so it can be more than the tree has (`Says.size_object`). `Doc.parse_toJson`: the tree of `Json.parseBytes` is that of the
  root of the document.
* Typed data from a node and lookups by a path (`Lookup.lean`): for a node that says a content, `n.decode? α` returns what is
  right for it, and something wherever something is right (`decode?_ok`, `decode?_exists`); on a value of the document its errors
  are true (`decode?_error`), and so are those of `find?` (`Says.find?_holds`). `lookup?` finds exactly what `find?` finds
  (`lookup?_eq_some`), the node says what the content has at the end of the path (`lookup?_says`), and it is `none` only where
  the content has nothing there or the path does not fit it (`lookup?_eq_none_iff`). `decodeAt?` gives `none` exactly where the
  content has nothing there (`decodeAt?_none_iff`), and otherwise what `decode?` gives for it (`decodeAt?_ok`, `decodeAt?_exists`);
  its errors are true (`decodeAt?_error`). The main ones are guarantees in `ChallengeLib.lean`, from `node_decode_right` to
  `node_decode_at_error`.
* JSON Pointer (`Pointer.lean`): `Pointer.parse?` reads back what `toString` writes, and a pointer that is read is written as the
  text it was read from (`Pointer.parse?_toString`, `Pointer.toString_parse?`); `Json.atPointer?_step`: what a pointer finds in a
  tree, token by token, as RFC 6901 says; `Json.atPointer?_ofPath`, `Doc.Node.atPointer?_ofPath`: the pointer of a path finds
  what `find?` finds with the path; `Pointer.toString_push`: the text, token by token, with its escapes;
  `Doc.Node.atPointer?_step`: what a pointer finds in a document, token by token; `Doc.Node.atPointer?_error`: an error comes
  only from a name repeated under `.keepAll`. Tokens that are long numbers take time about linear in their length
  (`Internal.digitsValue_eq`). Guarantees `pointer_text`, `pointer_escapes`, `pointer_step`, `pointer_node` and
  `pointer_path`. Against the specification of RFC 6901 (`json_spec/JsonSpec/Spec/Rfc6901.lean`), in `PointerSpec.lean`:
  `pointer_parse_rfc`, `Pointer.parse?` reads exactly the texts of the grammar, with their decoded tokens;
  `pointer_toString_rfc`, `toString` writes a text of the grammar; `pointer_tree_rfc`, `Json.atPointer?` evaluates as
  section 4 says; `pointer_doc_rfc`, so does `Doc.Node.atPointer?`. Two deviations are stated there: under `keepFirst` or
  `keepLast` a repeated name finds the member that is kept, where the RFC leaves the member undefined and evaluation
  fails (`keepAll` gives an error, which is the specification's `fail`); and under `loneSurrogates := .replace` the
  statement for documents does not hold, hence its hypothesis `hs`: a name with a lone surrogate, read as U+FFFD, can be
  found by a pointer that by the RFC matches nothing.
* Texts in pieces, wherever they are cut: `Reader.read_ok`: the pieces give a document exactly if `Doc.parseBytes` gives one for the
  whole text, and the same. `Reader.read_eq`: the errors are the same too, if the text is not longer than `maxBytes` and
  `USize.size`. (For a longer text `Doc.parseBytes` reports only its length; a reader may have found another error before.)
* JSON Lines: `LineReader.read_eq`, `mem_read`: wherever the text is cut, each line (`splitLines`, with `splitLines_spec` and
  `splitLines_unique`) gives what `Doc.parseBytes` gives for it alone, in order; only lines of white space are left out (`skipped_iff`).
  Every position, those of decoding errors included, has the number of the line as its line (`read_line`).
  `foldPiece_eq`: the function that `Doc.foldLines` applies to each piece gives on what `LineReader.feed` gives.
  `readParallel_eq`: with several tasks the results are those of `LineReader.read`, in the same order; the text is cut after 0x0A
  (`results_cut`, `splitLines_newline`) and each task numbers its lines on from the lines before (`newlines_eq`).
* One array in pieces: `ArrayReader.read_join`, `foldPieces_join`: wherever the text is cut, `read` gives the same elements and
  other members, or the same error, as for the text in one piece, and `foldPieces` makes the same calls of `f` in any lawful
  monad, if the text is shorter than `USize.size` (`feed_append`: feeding `a ++ b` is feeding `a`, then `b`).
* One array, element by element, against the document: `StreamAccept.read_root_decode` and `StreamMember.read_member_decode`:
  when `read` reads one piece shorter than `USize.size` to its end, `Doc.parseBytes` accepts it with the same options; the
  target array is the root, or the value of the one member of the root with the target name, as `str?` reads names; and its
  elements, read alone from their bytes by `fromBytes?` with the options of the elements, give the values returned. On the
  way: `StreamTrace.read_root` and `read_member` (what the reader has read, token by token), `elems_placed` (where the elements
  of an array stand in the index of a document, `Placement.lean`), `Internal.Machine.run_append` (a value read alone and inside
  a text gives the same index, shifted, `IndexShift.lean`).
* One array, the other members, against the document: `StreamOthers.read_others`: when `read` reads one piece shorter than
  `USize.size` to its end, there are no other members for the array at the root; for the array in a member, the members of the
  root with another name, as `str?` reads names, give in their order the names and the values, each read alone from its bytes
  by `fromBytes?` as a `Json`, of which `repeatedNames` keeps those returned (`keepFirst`: the first of each name; `keepLast`:
  the last, at its own place; `reject` and `keepAll`: all). On the way: `keepOthers_kept` (what the reader keeps, by the rule)
  and `StreamMember.member_setup` (the members of the root, their names and the bytes of their values).
* The loops that read a stream (`StreamLoop.lean`): `Doc.parseStream`, `Doc.foldLines` and `foldArray` are, by definition,
  `Reader.readSource`, `LineReader.foldSource` and `ArrayReader.foldSource` with reads of the stream as the source of the pieces
  (`pieces_io`, `lines_io`, `stream_io`; `Doc.foldLinesOfFile` and `foldArrayOfFile` call them on the file). These loops are
  written once for any monad, with `repeatM` of Lean's core, which unfolds in a monad with `Lean.Order.MonadTail`. Given the
  pieces of a list by a state monad, and then an empty piece, each gives what its reader gives for the list, if no piece is
  empty: `Reader.read` (`pieces_source`), the lines of `LineReader.read`, given to `f` in order (`lines_source`), and the calls
  of `f` and the end of `foldPieces` (`stream_source`). `lines_source` and `stream_source` hold in every lawful monad with
  `MonadTail`, `IO` among them; `pieces_source`, whose loop calls no function with effects, is stated in `StateM`. So the
  theorems on the readers hold for the loops, given the bytes of the stream in pieces.
* Typed lines and parts of a text (`Guarantees.lean`, `JsonLib/Lines.lean`, `JsonLib/FromJson.lean`): `foldLines`,
  `foldLinesOfFile` and `readLinesParallel` give what `Doc.foldLines`, `Doc.foldLinesOfFile` and `LineReader.read` give, with
  each document decoded by `Doc.decode?` (`lines_typed`), so `lines`, `lines_position` and `lines_source` hold for them too;
  `fromSlice?` gives what `fromBytes?` gives for the copy of the part (`slice_bytes`). Their compiled code reads a line or a part
  in place, by theorems marked `csimp`, which rest on `slice_text`: for the reader from the text of every instance, if it reads a
  value from `start` that ends by `stop`, followed by white space only, `fromBytes?` gives this value for the copy. This needs
  that the reader reads in a part of a text as in the text (`Internal.Local`), which is a field of `Internal.FromText`: the
  library proves it for its instances, and `deriving FromJson` for each derived type, with no obligation for the user.
* The order of members in the tree of a text (`Json.parse_ordered`, `Says.toJson_ordered`): in every object that in which the names
  first occur, whichever of the members with a name is kept.
* Changing a tree, for every tree: `mkObj` gives the value of the members with the last of repeated names
  (`mkObj_value`), in the order in which the names first occur (`mkObj_names`). `set_members`, `set_value`,
  `erase_members`, `erase_value`: the members afterwards, in order. `find?_value`: what stands at the end of the path in
  the value. `find?_modify`: `modify` changes what is at the end of the path, and nothing to the side of it; it is `none`
  exactly if the path does not exist (`modify_eq_none`). All of them keep the numbers of names and values equal.
* Writing, for every tree and all options: `Json.write_strict`, `writeBytes_strict`: the text is JSON, and its value in
  the strict reading is that of the tree. `write_conforms`, `writeBytes_conforms`: a conforming JSON generator that
  declares nothing. `writeTo_eq`: `writeTo` puts the same text in pieces, in order. `write_ascii`: with `asciiOnly`
  nothing beyond U+007F. `Json.write_layout`: the text is exactly that of the model `Json.layoutText`, which says where
  each layout puts line breaks and spaces, and nowhere else. `Json.text_valueText` holds for whatever whitespace is
  inserted, so a new layout needs the proof that it inserts nothing else, and, for `write_layout`, its case in
  `Layout.gap` and `Layout.afterColon` of the model.
* `Json.parse_write`: what was written is read back as an equal tree, if the text is shorter than `USize.size` bytes.
* `Json.beq_iff`: `a == b` exactly if `a` and `b` are the same JSON value, whatever the order of members.
  `Json.hash_eq`: then their hashes are equal.
* Floats: `JsonNumber.ofFloat?` gives a number that `toFloat` turns into the same float (`ofFloat?_toFloat`), at most 17
  digits long (`ofFloat?_digits`); no number with fewer digits does this (`ofFloat?_shortest`), and none that is no longer
  is nearer (`ofFloat?_nearest`); if another one is as near, the last digit of the one given is even. The exception is -0.0, which
  becomes 0.
* Literals: `5` and `1.5` as a `JsonNumber` are these numbers (`JsonNumber.ofNat_toRat`, `ofScientific_toRat`, `neg_toRat`), and as
  a `Json` the trees of them (`Json.ofNat_eq`, `ofScientific_eq`). `json%` is only a notation: `Literals.lean` in the proof
  package shows for an example what it stands for.
* Typed writing: `ToJson` contains the proof that writing without a tree gives the text of the tree.
  `fromString?_toJsonString`: for every type with `LawfulJson`, what `toJsonString` writes is read back as the same
  datum, if the text is shorter than `USize.size` bytes and `Ok` holds for the datum: it has no `-0.0`, and with a limit on
  zeros no integer with more of them at its end. There are instances for all types that have both `ToJson` and
  `FromJson`, except `Json` (for which there is `Json.parse_write`), maps (see below) and `Option (Option α)`.
* Trees (`TreeAccess.lean`): `str?`, `bool?` and `elems?` give their part exactly for a value of their kind, `kind` says the
  kind (`kind_eq`), and `int?`, `nat?` an integer exactly for a number that is this integer, within `maxZeros`
  (`int?_eq_some`, `nat?_eq_some`). `mergePatch_obj`: JSON Merge Patch, member by member, as RFC 7396, section 2, says;
  `mergePatch_not_obj`: a patch that is no object replaces the target. `toJsonString_eq`: `toJsonString` with options writes
  the tree of `toJson` with these options. Guarantees `tree_accessors`, `tree_integer`, `merge_patch_replace`, `merge_patch`
  and `typed_write_options`.
* JSON Merge Patch against RFC 7396 (`Rfc7396.lean`): `Json.mergePatch_rfc7396`, the value of `target.mergePatch patch` is
  `Rfc7396.mergePatch` of the values of target and patch, the function of section 2 of the RFC as
  `json_spec/JsonSpec/Spec/Rfc7396.lean` transcribes it, exactly, the order of the members included; so it says more than
  `merge_patch`, which leaves the order unsaid. It has no hypothesis, since the names of a tree are distinct. Guarantee
  `merge_patch_rfc7396`.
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
  (`writeCanonical_error`). Against the specification of RFC 8785 in `json_spec`: the text is the canonical text of the
  tree's value with its numbers rounded to binary64 (`writeCanonical_rfc8785`), and with the strict options the text of
  some bytes is their canonical form (`Json.canonicalizes`).

* `Lean.Json` (`JsonLib.Interop`): `toLean` and `ofLean` keep the value (`Json.toLean_same`, `ofLean_same`; `SameJson` says what
  the same value is: equal numbers, the same elements, the same names with the same values). A tree comes back as an equal
  one (`Json.ofLean_toLean`). `toLeanUpTo?` is an error only for a number with more zeros than the limit (`toLeanUpTo?_error`).
  For `ofLean` the maps in the tree must be search trees (`Proper`), as all are that its functions make.

## Not proved

* For a recursive type inside another recursive type with parameters, the reader is derived, but not its proofs; the writer
  is not derived.
* That the derived reader keeps to the stack: a recursive type is read by a recursive function. Give `maxDepth` for texts
  from others. The same holds for the derived writer.
* Errors: that what a text that is not JSON is said to need (`expected`) is all that could stand there. Which of several errors a
  reader returns. For a node in a member that the option for repeated names drops,
  `find?` with the path of the error may lead to another node or to nothing.
* That the text of a part lies inside the text of the array or object.
* The cursor (`JsonLib.Internal.Cursor`, internal and experimental) is proved in `JsonLibVerif/Cursor.lean`, `CursorLine.lean` and
  `CursorKeyAt.lean`, but has no guarantee in `ChallengeLib.lean`, since it is not part of the interface. Reading in place, which
  typed lines and `fromSlice?` do, has one (`slice_text`). Not proved, and not true: that a reader gives up on a malformed line
  within its own bytes; it may scan on into the following lines before it gives up.
* The streams themselves: that `IO.FS.Stream.read` gives the next bytes of the stream, and an empty piece only at its end, and
  that `Internal.readLinePiece` (a `partial def`), from which `Doc.foldLines` without `blocks` takes its pieces, gives them up
  to the end of a line. The loops of `Doc.parseStream`, `Doc.foldLines` and `foldArray` are proved for pieces given by a
  state monad from a list with no empty piece (`pieces_source`, `lines_source`, `stream_source`), not for a stream: Lean's
  logic does not describe what a read in `IO` returns. Nor is it proved that a loop ends: a stream need not end.
* Streams of one array (`ArrayReader`, `foldArray`, `foldArrayOfFile`): of the guarantees planned in
  [`streaming.md`](../docs/proposals/streaming.md#proofs-and-measurements), pieces is proved (`stream_pieces`,
  `stream_pieces_fold`: the cuts do not matter), and agreement (`stream_agree`: a text that the reader reads to its end is
  accepted by `Doc.parseBytes`, and the elements are those of the target array; `stream_agree_others`: the other members are
  those of the root, kept as `repeatedNames` says), and stop (`stream_stop`: if `f` stops the fold, the bytes up to the last
  element, with the array closed, are accepted by `Doc.parseBytes`, and nothing after them was read but the byte that ends a
  number), and errors in a first form (`stream_errors`: an error of syntax, of a kind that also says a text is not JSON, or over
  `maxBytes`, is a refusal of `Doc.parseBytes` too), and the converse of agreement for the array at the root
  (`stream_agree_root`: if `Doc.parseBytes` accepts the text, the root is an array, and each element is within
  `maxElementBytes` and decoded by its instance, the reader reads the whole text and returns these elements), and for the array in a member (`stream_agree_member`:
  the same, when also the names are read by `str?`, the target name is there once with an array as its value, each other value
  can be read as a `Json` tree, and the other members are within `maxOtherBytes`; each of these hypotheses is a refusal of the
  reader). Not proved: errors in full (the same kind and position, and the refusals of JSON texts by the options inside an element).
  `foldArray` and `foldArrayOfFile` are their loop `ArrayReader.foldSource` with reads of the stream (`stream_io`); the loop is
  proved for a list of nonempty pieces (`stream_source`), not for what the stream returns (see the bullet on streams above).
  `ExampleArrayStream.lean` compares `ArrayReader` with a reference built on `Doc.parseBytes` under every cut, and checks stops
  and one file. The fuzzer compares `ArrayReader` whole, in pieces and `foldArray` on a stream with each other, and with the
  reference on random texts and options: in full where the reference accepts the text, the verdict alone where it refuses it.

The functions without a theorem are tried on small inputs in `Examples.lean`, `ExampleStream.lean` and `ExampleArrayStream.lean` of
the proof package, and by the fuzzer.

No theorem says anything about time. `lake test` measures the functions whose time depends on the size of the input,
for an input and for one four times as long, also for texts that are refused at their end, and fails if the second takes more
than ten times as long, also when measured again and then for four and sixteen times the size, so that a slower step when
the input leaves the cache of the processor does not count as a failure; this catches every sum of powers of the size that fails
for the first pair. Where sixteen times the size would pass the largest size of the case (`for`, `foldElems` and `at?` on many
objects, whose index leaves the cache of the CI machines there, `at?` on every text, and the names of the same hash), it is
measured instead for a quarter of the size and the size with each run repeated, and fails there above 6.4 times as long (`Growth.lean`). That catches
every time `a·m + b·m²` that fails for the first pair, but not every higher power: a cubic time that is 10 to 28 times as long
for four times the size passes it.
It also fails if the loops that should take many bytes at a time do not, which depends on the C
compiler: Lean 4.35 to 4.37 on x86-64 are known to be right, Lean 4.34 and before, gcc and builds without optimisation are not. `lake exe arithmetic` counts the calls of the functions for large integers (GMP) when usual numbers
are read and written, and fails if there are more than the number given for each case (`Arithmetic.lean`). The count does not depend
on the speed of the machine.

## Not there yet

A round trip for data that contain maps or a `Json`: `LawfulJson` demands the same datum, and these come back only as an
equal one, maybe in another shape or order. It needs a law up to an equality for each type. What differs from the design is
listed in its §15.

## What has to be trusted

The theorems are about the definitions as Lean's logic sees them. That a compiled program does the same rests on the following,
which no theorem covers.

* **Lean's kernel**, which checks the proofs, and the **specification** `json_spec`, which says what JSON is.
* **The compiler and the runtime**: the translation to C, the C compiler, reference counting, and the updates in place.
* **In the fast mode only, the routines in C of the library**, thirteen functions, five of them with vector instructions;
  [see below](#the-routines-in-c). By default they are neither compiled nor linked, and the library is all in Lean. The library has
  no `implemented_by`, no `extern` but these (left out by default), and six `export`s, the definitions in Lean that the routines
  call back: the two for floats, two with which Lean's index goes on where the routine for the index stops, and two that the
  routine for runs of scalars calls (`pushParts` and `allCopied`).
* **In the fast mode only, layouts in memory**: of `Json`, which the two routines for runs of scalars (`json_lib_scalar_end`,
  `json_lib_push_run`) read, and of `Stack`, `Indexed` and `Mode`, which the routine for the index (`json_lib_index_text`) builds
  and passes; [see below](#the-routines-in-c).
* **Replacements in Lean's core library.** Where the compiled program takes another version of a function (`csimp`), a theorem
  proves the two equal. Core replaces operations
  by C code: those of `Nat` and `Int`, for large numbers with the library GMP (GNU Multiple Precision Arithmetic Library); of
  `UInt8` to `USize`, and of the signed integers; `Bool.toUInt8`; of `Array`, `ByteArray` and `String`, among them `ByteArray.validateUTF8`,
  `ByteArray.copySlice`, `String.decEq`, `String.compare` and `String.hash`. Others are replaced by faster Lean code that is marked
  `unsafe`: `Array.foldlM`, `foldrM`, `mapM`, `anyM` and `attachWith`, and `Nat.repr`.
* **`Float`.** The theorems are about the model `Float.Model` in core. A compiled program calculates with the processor: here
  `UInt64.toFloat`, `*`, `/`, `<`, negation, `Float.ofBits` and `toBits`. That these follow the standard IEEE 754, as the model does,
  is trusted.
* **Streams**: that `IO.FS.Stream.read` returns the bytes of the stream in order, and an empty piece only at its end, and that
  `Internal.readLinePiece` (a `partial def`) returns them up to the end of a line. The loops of `Doc.parseStream`,
  `Doc.foldLines` and `foldArray` are proved for a list of nonempty pieces (`pieces_source`, `lines_source`,
  `stream_source`); they loop by `repeatM` of Lean's core, which the compiled program runs as `repeatM.erased`
  (`implemented_by`), a recursion of the same body.
* **Memory and the stack.** In the logic both are unlimited. A program that runs out of one is stopped; it does not return a
  wrong result. So is a program in which `Nat.pow` gets an exponent of 2^32 or more, which a number converted with
  `maxZeros := none` can cause (see [Options and untrusted input](#options-and-untrusted-input)).

### The routines in C

Enable the optional C routines with `lake -R -K cRoutines=true build` in `json_lib/` or
`options = { cRoutines = "true" }` in a requirement. By default, JsonLib uses the Lean implementations. See the [build
setup](#guide) and the trust assumptions above.

`json_lib/c/routines.c`, about 1450 lines, about 1140 of them code. Each routine is `@[extern]` on a definition in Lean that is
the function of the library it replaces, and a `@[csimp]` lemma, proved by `rfl` or by a case split, puts it in place of that
function in the code compiled after it. So the theorems are about the definitions in Lean, which they do not see change, and what
is trusted is that each routine gives what its definition gives, for every input:

| routine | must equal | where | what it does |
|---|---|---|---|
| `json_lib_slice` | `slice a i j` | `JsonLib/Internal/Text.lean` | the bytes from `i` to `j` as a string, or `""` if they are not UTF-8: checked and copied once |
| `json_lib_extract` | `extractString a i j h`, that is `String.fromUTF8 (a.extract i j) h` | `JsonLib/Internal/Text.lean` | the same for bytes known to be UTF-8 (strings the scanner has checked) |
| `json_lib_push_digits` | `pushInteger out u` | `JsonLib/Internal/Write.lean` | the digits of a `UInt64`, two for each division, written at once; used from seven digits on |
| `json_lib_push_point` | `pushPoint out u f` | `JsonLib/Internal/Write.lean` | `u · 10^(-f)` with `f` digits after the point; used from eight digits after the point on |
| `json_lib_equal_from` | `equalFrom a i s j` | `JsonLib/Internal/Text.lean` | whether the bytes of a name `s` from `j` on stand in `a` from `i` on (a byte beyond the end of `a` is 0, positions wrap around): two loads of 4 or 8 bytes up to 16 bytes, `memcmp` beyond |
| `json_lib_push_string` | `pushString ascii out s` | `JsonLib/Internal/Write.lean` | a string with its quotation marks and escapes: room made once, the runs that need no escape found 16 bytes at a time and copied, each escape from a table; used only for strings with something to escape (`pushString_c` proves that the rest are copied as before) |
| `json_lib_float_at` | `floatAt a i e`, that is `(number a i e).toFloat` | `JsonLib/Internal/Digits.lean` | the float nearest to a number of the text: up to 19 digits into one word, then one operation of the processor where the word and the power of ten are exact as floats, otherwise the method of Eisel and Lemire with the tables `powersOfTenHigh` and `powersOfTenLow` of `JsonLib/OfFloat.lean`, which it is given; zero (also -0) is +0.0 at once; near half-way, for more than 19 digits or 26 bytes, exponents of more than six digits, powers beyond the tables (`q` above 324 or below -292), subnormal numbers and beyond the largest float it calls `floatAt` compiled from Lean (`floatAtLean`) |
| `json_lib_float_of` | `floatOf neg c x`, so also `JsonNumber.toFloat` (`toFloat_c`) | `JsonLib/OfFloat.lean` | the float nearest to `±c · 10^x`, for the numbers of a tree: where `c` is a small natural number (below 2^63, not 0) and `x` a small integer, the same rounding as `json_lib_float_at` (one function, `float_of_word`, serves both); otherwise, and where that does not decide, it calls `floatOf` compiled from Lean (`floatOfLean`) |
| `json_lib_of_bytes` | `ofBytes b` | `JsonLib/Internal/Text.lean` | the bytes as a string, or `""` if they are not UTF-8; ends the decoding of strings with escapes |
| `json_lib_string_end` | `stringEnd a i esc` | `JsonLib/Internal/Index.lean` | the end of a string and whether it has an escape, UTF-8 checked; called after the first 16 bytes, which Lean looks at (`stringEndWithC`) |
| `json_lib_index_text` | `indexText a` | `JsonLib/Internal/Index.lean` | the index of a document (`Doc.parse`), token after token as `go` makes it; where a token is not right or its entry does not fit in a word, `go` goes on from the token before (`indexFrom`) |
| `json_lib_scalar_end` | `scalarEnd values n i` | `JsonLib/Internal/Runs.lean` | the first position from `i` on, below `n` and the size, that holds an array or object: the tag of each value, without a call |
| `json_lib_push_run` | `pushRun ascii isObject names values i j out` | `JsonLib/Internal/Runs.lean` | the elements (or members) from `i` to `j - 1` of an array (or object) that are not arrays or objects, in the compact layout, by one call: commas, names and colons, `null`, `true`, `false`, numbers as `pushParts` writes them in the usual form (`writeCanonical` writes the form of ECMAScript in Lean; the digits eight at a time at their final place; a coefficient or exponent that is not a scalar goes to `pushParts` in Lean), strings as `pushString` (up to 32 bytes looked at by words of 8 and copied by overlapping stores, longer ones checked by `allCopied` in Lean, those with something to escape as `json_lib_push_string`); room is asked for once for each value and grows as the runtime grows a string (from 64 KiB, at once to 640 KiB). `writePlain` uses it for two or more such values in a row; `writePlain_eq` proves that `writePlain` writes what `writeNear` writes. Only in the fast mode (`write_runs`); all in Lean, the default, `write` stays `writeNear` |

For each routine, what the C assumes of its inputs and of the runtime, the theorem about the definition it replaces, its checks
with their counts, and the lines and branches of `routines.c` that the checks run: [the routines in
C](../docs/documentation/routines.md).

They use only `lean.h` (allocation of a string, an array, a constructor, their fields), `malloc`, `realloc` and `free`, and change a
string in place only when it is not shared and has room, as `String.push` does. When a string needs more room, they grow it as
the runtime does (`string_ensure_capacity`): to its capacity plus the size wanted; a new capacity beyond 64 KiB (and below
640 KiB) becomes 640 KiB, past the sizes that the allocator keeps in shared pages (see `with_room`). Strings made by `slice`, `extractString`
and `ofBytes` are copied and their characters counted in one pass.

*The layouts in memory (fast mode only).* `json_lib_scalar_end` and `json_lib_push_run` read the values of a tree
directly, so they rely on how the compiler lays out the constructors of `Json`, which no header states: `null` is the scalar
`lean_box(0)`; the other constructors are objects with the tags 1 to 5 in the order of the declaration (`bool`, `number`, `str`,
`arr`, `obj`); `bool` has no object field and its value as a byte at offset 0 of the scalar area; `number` has the object fields
`coeff` (a `Nat`) and `exp` (an `Int`), in this order (the proof is erased), and `neg` as a byte after them, at offset
`2 * sizeof(void*)`; `str` has the `String` as its one field. These are the rules of the compiler for constructors (object fields
first, in order, then scalars by decreasing size) and what the code it generates for `pushScalar` reads. The coefficient is taken
as a machine word only if it is a scalar (below 2^63), and the exponent only if it is a scalar `Int`; anything else goes to
`pushParts`. `Routines.lean` checks each constructor by itself (in arrays and objects, first and not first, with every text before
it, negative and non-negative numbers, coefficients and exponents that are not scalars), every shape of number and class of
string, and about 30,000 random trees, deep and wide, against `writeValue`, which has no runs; a change of the layout makes these
checks fail. At compile time the routines check only what `lean.h` states: that an object field is one pointer, and that the tags
up to `JSON_OBJ` are below `LeanMaxCtorTag`; Lean does not generate a header for `Json`. A comment by `inductive Json`
(`JsonLib/Types.lean`) says that reordering its constructors or the fields of `number` means updating these constants. The routine
for the index (`json_lib_index_text`) relies on the layouts of three more types, which no header states either. Where `go` takes
over, it builds the open arrays and objects as a `Stack`: `Stack.nil` is the scalar `lean_box(0)`, `array` has tag 1 and `object`
tag 2, each with the entry as a boxed `Nat` and the rest as fields. It returns a whole text as `Indexed.complete`, tag 0 with one
field, and passes the `Mode` as a byte in the order `value`, `after`, `name`. The comparisons of the index check the result and
the stack of every text that is not JSON.

*Vector instructions.* Five routines look at many bytes at a time. On x86-64 they use SSE2 (16 bytes), which every such processor
has, and AVX2 (32 bytes, with POPCNT), where the processor has it: which, is decided at the first call with the instruction CPUID
and kept in a variable that each routine reads; no compiler flag is needed, and a program built on one machine runs on another.
Exactly:

* the ends of strings (`json_lib_string_end`, and in the index): AVX2 with the UTF-8 check in the same block at level 2; at levels
  0 and 1 four bytes alone and then blocks of 16 written in plain C, which the compiler makes into SSE2 (below);
* the index (`json_lib_index_text`): whitespace after four bytes tested alone, then up to 16 more one by one if the run is not
  longer, otherwise SSE2 or AVX2; digits 16 bytes at a time with SSE2 at levels 1 and 2;
* the copy of a string with the count of its characters (`copy_count`, for `slice`, `extractString` and `ofBytes`): AVX2 only, plain
  C at levels 0 and 1;
* the UTF-8 check of `slice` and `ofBytes` (`is_utf8`): AVX2 only, plain C at levels 0 and 1 (there is no SSE2 version).

At level 0, on other processors (ARM, Apple silicon) and with other compilers, the same routines are plain C: byte by byte, blocks
of 16 bytes in the form of `marks` in Lean (`JsonLib/Internal/Marks.lean`), which the compiler makes into vector instructions
where the processor has them, as it does for the code in Lean (Neon on 64-bit ARM, SSE2 on x86-64), for the ends of strings,
whitespace and digits; or eight bytes at a time in a word (the copy, and 16 ASCII bytes of the UTF-8 check). Run at level 0 on
x86-64, the index is at least as fast as in the build without the routines on the 36 files measured (D5 in
`docs/proposals/performance.md`); it was not measured on an ARM processor. The UTF-8 check of 32 bytes is that
of Keiser and Lemire (see `CREDITS.md`), with tables written out from RFC 3629. The index in C goes from token to token as `go`
does: whitespace, digits and the ends of strings are found many bytes at a time, and the entries are packed as `go` packs them
(`JsonLib/Internal/Packed.lean`) into a buffer on the machine stack for small texts. The digits of a number are found by a block
from the first byte, with no branch on their length or sign, so that numbers of different lengths in turn cost what equal ones
cost. Where a token is not right, or its entry does not fit in a word, `go`, the definition in Lean, goes on from the token before
(`indexFrom`), with the entries and the open arrays and objects up to there; so the positions and stacks of a text that is not JSON
are always Lean's.

*Tests.* `lake test` compares each with Lean core or with its definition on 32 million inputs (`Routines.lean`): every range of arrays up to
70 bytes and beyond their end, `i > j`, empty ones, invalid UTF-8 (bytes that never occur, continuation bytes alone, cut sequences,
overlong forms, surrogates, above U+10FFFF) at every place, characters of every length at every place, the length and size of the
result; every number of digits and power of ten, `2^64 - 1`, 0 to 24 digits after the point, after strings shared or not, at and
around their capacity; names of every length up to 40 at every place, with one byte changed, cut by the end of the array, at
positions that wrap around; every character below U+0080, characters of every length at every place and random texts written with
and without `asciiOnly`, against a second definition of the escapes (lowercase hexadecimal digits, the two halves of a surrogate
pair above U+FFFF, the length of the result); floats from a million random numbers of 1 to 50 digits with exponents up to ±400,
every power of ten from 10^-350 to 10^350, integers and decimals half-way between two floats and their neighbours, and edge cases
(zero and -0, the smallest subnormal and half of it, the smallest normal float, the largest float and the first number that rounds
to infinity, 19 and 20 digits, exponents of more than six digits, zero in every form), each also after a prefix and before a
suffix, and texts that are not numbers, the same 64 bits as `floatAt` compiled from Lean; and `floatOf` and `toFloat`, of both signs,
for coefficients of every size up to beyond 2^64 at every exponent from -380 to 380 and beyond the range of `Int` in a word,
values half-way between two floats and their neighbours, and a million random coefficients and exponents, the same 64 bits as
`floatOf` compiled from Lean. The routines
for digits and for strings are also called directly, so also on the inputs that the library gives to the code in Lean
(fewer than seven digits, fewer than eight after the point, strings with nothing to escape). CI runs the fuzzer (`json_lib_fuzz`) in both modes,
with them and all in Lean; the other packages are built and tested all in Lean, the default. CI also runs `Routines.lean` and a
random differential fuzzer with the routines compiled with AddressSanitizer and UndefinedBehaviorSanitizer and the assertions of
`lean.h`, each array or string that a routine borrows copied to memory of exactly its size that AddressSanitizer sees
(`json_lib/scripts/routines_sanitize.sh`, `json_lib/c/guard.c`); any report fails it. The copies are shallow: the objects inside a
borrowed array (the names and the values of a run, the boxed `UInt64` of the tables of powers of ten) stay in the memory of
Lean's allocator, which AddressSanitizer does not see, and so does the text that a routine writes (`out`).

`ofBytes`, the ends of strings and the index are compared with their definitions, or with copies of them that the routines do not
replace, at every level the processor has (plain C, SSE2, AVX2), each through a test entry point in `c/routines.c` that runs it at
a level chosen (an argument; nothing global changes). The index is compared with a copy of `go` in which the ends of strings are
found by a copy of `stringEnd` in Lean, so with no C in the reference: 4.0 million comparisons of the index, on random JSON texts
and the same with a byte changed, removed or added (some at every place, and cut at every place), every class of UTF-8 error and
every escape at every place of a block of 16 and 32 bytes, runs of whitespace and digits of every length, every pair of numbers
right and wrong with every separator in an array, every text of up to five of JSON's own bytes, nesting up to 100,000 deep, and
entries that just fit in a word and just do not, also where `go` takes over inside arrays, objects and names; and 3.3 million of the ends of strings from every position. Faults put in on
purpose made comparisons fail: a byte taken as whitespace and a surrogate let through in the tables 29,031, `-01` taken as a number
3,508, whitespace skipped without testing each byte 8,732, `go` taking over in the wrong mode 274,384.

Without `cRoutines`, the default, the commands marked `c_routine` are left out and `c/routines.c` is neither compiled nor linked
(`JsonLib/Internal/CRoutine.lean`): the library is all in Lean. `-K pure=true` (`options = { pure = "true" }`) says the same
explicitly, and wins over `cRoutines` if both are given; scripts from before the routines were opt-in use it. The first line of
`lake test` says which mode it tests (`routines in C: on` or `off`); all in Lean, `Routines.lean` checks the definitions against
the second definitions written there. CI builds and tests both modes.

Lake keeps the options it was last configured with, in both directions: after `lake -R -K cRoutines=true build`, a plain `lake build`
still has the routines, and after a build without them, `lake -K cRoutines=true build` without `-R` still has none. `-R` makes Lake read
the options again: `lake -R build` for all in Lean, `lake -R -K cRoutines=true build` for the routines. A requirement is the same: after
its options change, `lake -R build` once in the project that has it.

`#eval` and `#guard` run the code of the library in the interpreter, which calls a routine in C only if the library is loaded
compiled. In a package that requires it, Lake builds and loads it so (`precompileLibrary`), and `lake lean File.lean` does as well;
`lake env lean File.lean` does not, and with the routines there it stops with "Could not find native implementation of external
declaration 'JsonLib.Internal.extractStringC'" (or `sliceC`, `ofBytesC`, `pushIntegerC`, `pushPointC`, `equalFromC`, `pushStringC`,
`floatOfC`, `floatAtC`, `scalarEndC`, `pushRunC`, `stringEndC`, `indexTextC`). In the modules of the library itself,
`#eval` of code that reaches a routine fails the same way after its `c_routine` lines. Use `lake lean`, or the default, all in Lean.

### The stack

That no data overflow the stack was tried with 1 000 000 nested arrays, 1 000 000 nested objects, both in turn, an array and an object with
1 000 000 members, a string of 10 MB and 1 000 000 lines: reading, also with limits and in pieces of one byte and more; `toJson`,
`members?`, `elems?`, `locate`, `fromJson?` for `Json`; writing, also by `writeCanonical`; `==`, `hash`, `find?`, `modify`; and the
conversion to `Lean.Json` and back. All pass with a stack of 8 MiB, and also with 1 MiB. Whoever repeats this sets
`LEAN_STACK_SIZE_KB=8192`: Lean runs a program in a thread of its own, on which `ulimit -s` has no effect. Indentation makes a
text grow with the square of the depth, so the nested data were written with `indent 0`.
