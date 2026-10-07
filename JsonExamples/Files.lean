/-
# Reading and writing files and streams

A JSON file is read with `IO.FS.readFile` and `Json.parse`, and written with `Json.compress` (or
`Json.pretty`) and `IO.FS.writeFile`. `JsonLib.IO.FS.Stream.readJson`/`writeJson` work on
streams (standard input and output, pipes, sockets).
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace JsonExamples.Files

structure Settings where
  theme : String
  fontSize : Nat
  deriving ToJson, FromJson, BEq, Repr

/-- Write settings to a file, in compact form. -/
def save (path : System.FilePath) (s : Settings) : IO Unit :=
  IO.FS.writeFile path (toJson s).compress

/-- Write settings to a file, indented for humans. -/
def savePretty (path : System.FilePath) (s : Settings) : IO Unit :=
  IO.FS.writeFile path ((toJson s).pretty ++ "\n")

/-- Read settings from a file. `IO.ofExcept` turns a parse or decode error into an `IO` error. -/
def load (path : System.FilePath) : IO Settings := do
  let text ← IO.FS.readFile path
  IO.ofExcept (Json.parse text >>= fromJson?)

/-- Save and load back, in a temporary file. -/
def roundTrip (s : Settings) (pretty : Bool) : IO Settings :=
  IO.FS.withTempFile fun _ path => do
    if pretty then savePretty path s else save path s
    load path

#eval do
  let s : Settings := { theme := "dark", fontSize := 12 }
  unless (← roundTrip s false) == s do throw (IO.userError "compact round trip failed")
  unless (← roundTrip s true) == s do throw (IO.userError "pretty round trip failed")

/-! ## Streams -/

/-- Write a value to a stream and read it back, using an in-memory buffer as the stream. -/
def streamRoundTrip (j : Json) : IO Json := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let h := IO.FS.Stream.ofBuffer buf
  JsonLib.IO.FS.Stream.writeJson h j
  let bytes := (← buf.get).data
  let h' := IO.FS.Stream.ofBuffer (← IO.mkRef { data := bytes })
  JsonLib.IO.FS.Stream.readJson h' bytes.size

#eval do
  let j := json% { a : [1, 2, 3], b : "x" }
  unless (← streamRoundTrip j) == j do throw (IO.userError "stream round trip failed")

end JsonExamples.Files
