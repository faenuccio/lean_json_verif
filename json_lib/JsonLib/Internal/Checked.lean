/-
# Strings of a document are checked once

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The end of every string in the index of a document is what `stringEnd` gives (`index_strings`, in `JsonLib.Internal.Ends`), and a
string without escapes is valid UTF-8 (`stringEnd_valid`): it is read without a second check (`Doc.Node.strChecked?`).
-/
module

public import JsonLib.Internal.Ends
public import JsonLib.Doc
public meta import JsonLib.Internal.Tag

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib

open Internal

/-- A string of a document ends where `stringEnd` says. -/
@[json_internal] theorem Doc.stringEnd_eq (d : Doc) (p : Nat) (h : kindAt d.packed p = kString) :
    stringEnd d.bytes (startAt d.packed p + 1).toUSize false = stringAt d.packed p :=
  (index_strings d.small d.valid p h).symm

namespace Doc.Node

variable {d : Doc}

@[json_internal] theorem stringEnd_node (n : d.Node) (h : n.code = kString) : stringEnd d.bytes (n.start + 1).toUSize false = n.second :=
  Doc.stringEnd_eq d n.slot h

/-- `str?`, as it is compiled: a string without escapes is not checked a second time. -/
@[json_internal, inline] def strChecked? (n : d.Node) : Except d.Error String :=
  if h : n.code = kString then
    match scanned? d.bytes d.replaces (n.start + 1).toUSize n.second (stringEnd_node n h) with
    | some s => .ok s
    | none => n.fail .loneSurrogate
  else n.wrongType "string"

@[json_internal, csimp] theorem str?_checked : @str? = @strChecked? := by
  funext d n
  unfold str? strChecked?
  split
  · next h => rw [scanned?_eq _ _ _ _ (stringEnd_node n h)]; rfl
  · rfl

end Doc.Node

end JsonLib
