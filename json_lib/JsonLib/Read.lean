/-
# Reading a tree

`Json.parseBytes` is defined by way of the index: the text is indexed, and the tree is built from the index. The compiled
program reads the tree straight from the text instead (`JsonLib.Internal.direct`), where the options allow it, and takes the way
of the index only where `direct` gives no tree: where the text is not JSON, or the options refuse something in it. That both give
the same tree is proved (`JsonLib.Internal.parseBytes_of_directOf`).
-/
module

public import JsonLib.Internal.DirectProof
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib.Json

open Internal

/-- `parseBytes`, by `direct` where it gives a tree. -/
def _root_.JsonLib.Internal.Json.parseBytesFast (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Json :=
  if directFits input o then
    match directOf input o with
    | some j => .ok j
    | none => parseBytes input o
  else parseBytes input o

@[json_internal, csimp] theorem parseBytes_fast : @parseBytes = @Internal.Json.parseBytesFast := by
  funext a o
  unfold Internal.Json.parseBytesFast
  split
  · next hf =>
    split
    · next j h => exact parseBytes_of_directOf hf h
    · rfl
  · rfl

/-- Read a tree from a text. By default the last of repeated names counts, and a lone surrogate is an error. -/
def parse (input : String) (o : ReadOptions := {}) : Except ParseError Json := parseBytes input.toUTF8 o

end JsonLib.Json
