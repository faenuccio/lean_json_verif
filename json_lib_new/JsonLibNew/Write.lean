/-
# Writing

The text is strict JSON for every tree and all options: no name is repeated in an object, no surrogate stands
alone, and numbers are written exactly. A document has no writer; `Doc.Node.toJson` gives its tree.
-/
module

public import JsonLibNew.Internal.Write
public import JsonLibNew.Options

@[expose] public section

namespace JsonLib

/-- A new line, `n` spaces further to the right than the first. -/
def Internal.lineAt (n : Nat) : String := pushMany ' ' n "\n"

/-- The whitespace of a layout. -/
def Layout.space : Layout → Internal.Space
  | .compact => ⟨fun _ => "", fun _ => "", fun _ => "", "", false⟩
  | .indent w =>
    let line (depth : Nat) : String := Internal.lineAt (depth * w)
    ⟨line, line, line, " ", false⟩

namespace Json

/-- The text of a tree. -/
def write (j : Json) (o : WriteOptions := {}) : String :=
  Id.run (Internal.writeValue pure o.layout.space o.asciiOnly j "")

/-- Append the compact text of a tree. -/
def appendTo (j : Json) (out : String) : String :=
  Id.run (Internal.writeValue pure Layout.compact.space false j out)

/-- The text of a tree in UTF-8. -/
def writeBytes (j : Json) (o : WriteOptions := {}) : ByteArray := (j.write o).toUTF8

/-- Write a tree to a stream, in pieces of a little more than 64 KB; a longer string is one piece. -/
def writeTo (h : IO.FS.Stream) (j : Json) (o : WriteOptions := {}) : IO Unit := do
  let flush (out : String) : IO String :=
    if 65536 < out.utf8ByteSize then do h.putStr out; return "" else return out
  h.putStr (← Internal.writeValue flush o.layout.space o.asciiOnly j "")

instance : ToString Json := ⟨fun j => j.write⟩

end Json

end JsonLib
