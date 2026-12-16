/-
# Examples: texts that arrive in pieces
-/
module

public import JsonLibNew
public meta import JsonLibNew

public meta section

namespace JsonLib.ExampleStream

/-- The bytes in pieces of `n` bytes, the last one shorter. -/
def pieces (n : Nat) (a : ByteArray) : List ByteArray :=
  (List.range (a.size / n + 1)).map fun i => a.extract (n * i) (n * i + n)

def outcome : Except ParseError Doc → String
  | .ok d => s!"{repr d.index} {repr d.bytes.toList} {d.offset}"
  | .error e => s!"{e.pos.offset} {e}"

/-- Cut in every way into pieces of equal length, and into two, the text gives what it gives as a whole. -/
def agrees (a : ByteArray) (o : ReadOptions := {}) : Bool :=
  let whole := outcome (Doc.parse a o)
  (List.range (a.size + 1)).all fun i =>
    outcome (Reader.read (pieces (i + 1) a) o) = whole &&
    outcome (Reader.read [a.extract 0 i, .empty, a.extract i a.size] o) = whole

def bom : ByteArray := ⟨#[0xEF, 0xBB, 0xBF]⟩

def samples : List ByteArray := [
  "{\"a\": [1, -2.5e3, \"\\ud83d\\ude00 é€😀\"], \"a\": {\"b\": null}}".toUTF8, " \n[true, false]\r\n".toUTF8, "12".toUTF8,
  "".toUTF8, "  ".toUTF8, "[1,\n 2,\n x]".toUTF8, "[1, 2".toUTF8, "[1] 2".toUTF8, "\"\\ud800\"".toUTF8, "[[[]]]".toUTF8,
  "[\"a\x01\"]".toUTF8, "tru".toUTF8, "[1,]".toUTF8, ⟨#[0x22, 0xC3, 0x22]⟩, ⟨#[0x22, 0xE2, 0x82]⟩, ⟨#[0xEF]⟩, ⟨#[0xEF, 0xBB]⟩,
  bom, bom ++ "[1]".toUTF8, bom ++ "[1".toUTF8, bom ++ bom ++ "1".toUTF8]

#guard samples.all (agrees ·)
#guard samples.all (agrees · { skipBom := true })
#guard samples.all (agrees · { repeatedNames := .reject, loneSurrogates := .reject, limits := { maxDepth := some 2 } })

def failure (ps : List String) (o : ReadOptions := {}) : String :=
  match Reader.read (ps.map String.toUTF8) o with
  | .ok _ => "no error"
  | .error e => toString e

#guard failure ["[1,\n", " x", "]"] = failure ["[1,\n x]"]
-- The text is over the limit and not JSON: in pieces, what comes first is reported; `Doc.parse` looks at the length first.
#guard failure ["[x", ",1,2,3]"] { limits := { maxBytes := some 5 } } = failure ["[x"]
#guard failure ["[x,1,2,3]"] { limits := { maxBytes := some 5 } } = failure ["[1,1", ",2,3]"] { limits := { maxBytes := some 5 } }

/-- What `Doc.parseStream` returns for a stream with these bytes. -/
def streamed (a : ByteArray) (o : ReadOptions := {}) : IO String := do
  let buffer ← IO.mkRef { data := a : IO.FS.Stream.Buffer }
  return outcome (← Doc.parseStream (.ofBuffer buffer) o)

/-- info: true -/
#guard_msgs in #eval do
  let long := ("[" ++ ",".intercalate ((List.range 30000).map toString) ++ "]").toUTF8
  return (← (long :: samples).allM fun a => return (← streamed a) = outcome (Doc.parse a))

end JsonLib.ExampleStream
