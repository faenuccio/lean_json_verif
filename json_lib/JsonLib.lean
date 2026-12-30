module

public import JsonLib.Internal.Machine
public import JsonLib.Internal.Packed
public import JsonLib.Internal.Marks
public import JsonLib.Internal.Scan
public import JsonLib.Internal.Index
public import JsonLib.Internal.Text
public import JsonLib.Internal.Digits
public import JsonLib.Internal.NumberScan
public import JsonLib.Number
public import JsonLib.Compare
public import JsonLib.OfFloat
public import JsonLib.Types
public import JsonLib.Options
public import JsonLib.Errors
public import JsonLib.Doc
public import JsonLib.Members
public import JsonLib.Reader
public import JsonLib.Lines
public import JsonLib.Json
public import JsonLib.Internal.Entries
public import JsonLib.Internal.Direct
public import JsonLib.Internal.DirectProof
public import JsonLib.Read
public import JsonLib.Edit
public import JsonLib.Pointer
public import JsonLib.Equal
public import JsonLib.Internal.Write
public import JsonLib.Write
public import JsonLib.Internal.FromText
public import JsonLib.FromJson
public import JsonLib.FromTree
public import JsonLib.Fields
public import JsonLib.Internal.FromFields
public import JsonLib.Internal.FromVariants
public import JsonLib.Internal.Cursor
public import JsonLib.Deriving
public import JsonLib.DerivingToJson
public import JsonLib.Internal.Append
public import JsonLib.ToJson
public import JsonLib.Internal.Object
public import JsonLib.Fixed
public import JsonLib.TreeMap
public import JsonLib.Literals
public import JsonLib.Canonical
public import JsonLib.Stream

/-!
# JsonLib

A JSON library for Lean 4, with proofs that it follows RFC 8259 (Request for Comments 8259, the standard for JSON). It
depends on nothing. `import JsonLib` and `open JsonLib`; the conversions to and from `Lean.Json` are in `JsonLib.Interop`.

There are three ways to read a text. All three check the whole text first, so that a text is either refused with an error
that gives its place, or read.

* **Typed data.** `deriving FromJson, ToJson` on your types; `fromString? α s` reads a value of type `α`, and
  `toJsonString x` writes one. `fromBytes? α b` reads bytes, and `fromJson? α j` a tree. An error says where and why: a
  `ParseError` gives the place in the text, a `DecodeError` the place in the value (a path, or `DecodeError.pointer` for
  a JSON Pointer).
* **A document**, `Doc`. `Doc.parse s` checks the text and writes a compact index; values are decoded only when asked for.
  From `d.root`, a node, `get?`, `at?`, `find?`, `lookup?` and `atPointer?` reach the nodes inside, `str?`, `num?`, `nat?`
  and the like read a node, and `n.decode? α` or `n.decodeAt? α path` read it as typed data. For a stream: `Reader`, and
  `LineReader` for one value on each line.
* **A tree**, `Json`, which can be changed. `Json.parse s` reads it; `get?`, `at?`, `find?`, `atPointer?`, `str?`, `nat?`
  and the like look into it; `set`, `erase`, `modify` and `mergePatch` (RFC 7396) change it; `write`, `writeCanonical`
  (RFC 8785) and `writeTo` write it. `json% {"a": [1, 2.5, (x)]}` is a tree in the notation of JSON.

`ReadOptions` set limits for input that is not trusted, and what to do with repeated names and lone surrogates;
`WriteOptions` choose the layout.

**What is proved**: [the guarantees](../guarantees/), the statements that the proof package proves about these names, in
one page; the README of the repository says how to check them. Names in `JsonLib.Internal` and `JsonLib.Deriving` are not
part of the interface, and may change without notice.
-/
