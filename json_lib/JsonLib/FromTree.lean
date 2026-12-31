/-
# From a tree to typed data

A type needs only one reader, which reads from a node of a document. A tree is written and indexed for it, which costs one
pass over the data.
-/
module

public import JsonLib.FromJson
public import JsonLib.Write

@[expose] public section

namespace JsonLib

/-- Read a datum of type `α` from a tree: `fromJson? Config j`. This writes the tree to bytes and indexes them for the decoder.
An error gives a path without an original source position. If you have the original input bytes or a document node, use
`fromBytes?` or `Doc.Node.decode?` directly.

A tree whose text has `USize.size` bytes or more cannot be read; it does not fit into the memory either.

`maxZeros` limits the conversions to `Int` and `Nat`, by default to 5000 zeros, as `ReadOptions.maxZeros`. **Untrusted
input**: with `none`, a short number can become a very large `Int` or `Nat`, or end the program. -/
def fromJson? (α : Type) [FromJson α] (j : Json) (maxZeros : Option Nat := some 5000) : Except DecodeError α :=
  match Doc.parseBytes j.writeBytes { maxZeros } with
  | .ok d =>
    match FromJson.read d.root with
    | .ok x => .ok x
    | .error e => .error ⟨d.pathTo e.node.slot 0 #[] d.packed.size, none, e.kind⟩
  | .error _ => .error { kind := .custom "the tree is too large to be read" }

end JsonLib
