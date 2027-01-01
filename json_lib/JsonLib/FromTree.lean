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

/-- Decode a JSON tree by writing it to UTF-8 and indexing the result. Decode errors give a path without an original
source position. If the original input bytes or a document node are available, use `fromBytes?` or `Doc.Node.decode?`.

A tree does not say how its numbers were written, so its integers are read by their value (`integers := .whole`): `1e3` is
the integer 1000. Strings of digits are not read as `UInt64` or `USize`. The generated text must be shorter than `USize.size`.
`maxZeros` caps the zeros appended per `Int` or `Nat` conversion and defaults to 5000. Keep a limit if you do not control the
input. -/
def fromJson? (α : Type) [FromJson α] (j : Json) (maxZeros : Option Nat := some 5000) : Except DecodeError α :=
  match Doc.parseBytes j.writeBytes { integers := .whole, maxZeros } with
  | .ok d =>
    match FromJson.read d.root with
    | .ok x => .ok x
    | .error e => .error ⟨d.pathTo e.node.slot 0 #[] d.packed.size, none, e.kind⟩
  | .error _ => .error { kind := .custom "the tree is too large to be read" }

end JsonLib
