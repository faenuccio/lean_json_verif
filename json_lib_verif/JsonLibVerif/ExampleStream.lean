/-
# Examples: texts that arrive in pieces, and files
-/
module

public import JsonLib
public meta import JsonLib
public import JsonLibVerif.Lines
public meta import JsonLibVerif.Lines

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
  let whole := outcome (Doc.parseBytes a o)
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

/-! ### Tokens that are cut -/

/-- Every kind of token, cut at every place by `agrees`. -/
def tokens : List ByteArray := [
  "[-0.5e+10 , 12E-3,-0,0.25,100]".toUTF8, "-12.50e+07".toUTF8, "[10\t]".toUTF8, "{\"a\\u00e9\\n\" : \"\\\\\\\"\"}".toUTF8,
  "[ null , true,false ]".toUTF8, "{ \"k\" :{ } ,\"é€😀\": [ ] }".toUTF8, "[[1,[2]],{\"a\":[{}]}]".toUTF8]

/-- The text, and the texts that come from it by putting a byte of `by_` in the place of one of its bytes. -/
def spoiled (a : ByteArray) (by_ : List UInt8) : List ByteArray :=
  a :: (List.range a.size).flatMap fun i => by_.map (a.set! i)

/-- How many of the pieces are accepted: by `Reader`, by `pass` (which `Reader` does not use for short pieces), and by the machine that
reads byte by byte and keeps its index. -/
def accepted (ps : List ByteArray) : Nat × Nat × Nat := Id.run do
  let mut r := Reader.start
  let mut fast := 0
  for p in ps do
    match r.feed p with
    | .ok r' => r := r'; fast := fast + 1
    | .error _ => break
  let mut a := ByteArray.empty
  let mut c : Internal.Control × Internal.Stack := (.value, .nil)
  let mut quick := 0
  for p in ps do
    let i := a.size.toUSize
    a := a ++ p
    match Internal.pass a i c.1 c.2 with
    | some c' => c := c'; quick := quick + 1
    | none => break
  let mut s := Internal.State.init
  let mut n := 0
  let mut slow := 0
  for p in ps do
    match Internal.runPiece p n 0 s with
    | .ok s' => s := s'; n := n + p.size; slow := slow + 1
    | .error _ => break
  return (fast, quick, slow)

/-- In pieces of every length the text gives what it gives as a whole, and an error is found with the piece in which it stands. -/
def agreesEarly (a : ByteArray) : Bool :=
  let whole := outcome (Doc.parseBytes a)
  (List.range (a.size + 1)).all fun i =>
    let ps := pieces (i + 1) a
    let (fast, quick, slow) := accepted ps
    outcome (Reader.read ps) = whole && fast = slow && quick = slow

#guard (samples ++ tokens).all agreesEarly
#guard tokens.all (agrees ·)
-- `0`, `-`, `.`, `e`, `"`, `\`, `,`, `]`, `}`, `:`, a space, `x`, and the first byte of a longer sequence
#guard tokens.all fun a => (spoiled a [0x30, 0x2D, 0x2E, 0x65, 0x22, 0x5C, 0x2C, 0x5D, 0x7D, 0x3A, 0x20, 0x78, 0xC3]).all agreesEarly

def failure (ps : List String) (o : ReadOptions := {}) : String :=
  match Reader.read (ps.map String.toUTF8) o with
  | .ok _ => "no error"
  | .error e => toString e

#guard failure ["[1,\n", " x", "]"] = failure ["[1,\n x]"]
-- The text is over the limit and not JSON: in pieces, what comes first is reported; `Doc.parseBytes` looks at the length first.
#guard failure ["[x", ",1,2,3]"] { limits := { maxBytes := some 5 } } = failure ["[x"]
#guard failure ["[x,1,2,3]"] { limits := { maxBytes := some 5 } } = failure ["[1,1", ",2,3]"] { limits := { maxBytes := some 5 } }

/-- What `Doc.parseStream` returns for a stream with these bytes. -/
def streamed (a : ByteArray) (o : ReadOptions := {}) : IO String := do
  let buffer ← IO.mkRef { data := a : IO.FS.Stream.Buffer }
  return outcome (← Doc.parseStream (.ofBuffer buffer) o)

/-- info: true -/
#guard_msgs in #eval do
  let long := ("[" ++ ",".intercalate ((List.range 30000).map toString) ++ "]").toUTF8
  return (← (long :: samples).allM fun a => return (← streamed a) = outcome (Doc.parseBytes a))

/-! ## JSON Lines -/

def lines (a : ByteArray) (o : ReadOptions := {}) : List String := render (LineReader.read [a] o)
where render (rs : Array (Nat × Except ParseError Doc)) : List String := rs.toList.map fun (n, r) => s!"{n}: " ++ match r with
  | .ok d => String.fromUTF8! d.root.source
  | .error e => toString e

-- Blank lines are skipped and counted; the last line needs no end; an error ends only its line.
#guard lines "1\n\n[2]\r\n \t\r\n{\"a\":3}".toUTF8 = ["1: 1", "3: [2]", "5: {\"a\":3}"]
#guard lines "1\n2\n".toUTF8 = ["1: 1", "2: 2"]
#guard lines "".toUTF8 = [] && lines "\n\n".toUTF8 = []
#guard lines "[1,\n2]\n3".toUTF8 =
  ["1: line 1, column 4: expected a value, found the end of the text", "2: line 2, column 2: expected the end of the text, found ']'",
   "3: 3"]
#guard lines "[1,2,3]\n[1]\n          \n  \n".toUTF8 { limits := { maxBytes := some 4 } } =
  ["1: line 1, column 5: more than 4 bytes", "2: [1]", "3: line 3, column 5: more than 4 bytes"]
-- A byte order mark may stand before the first line only.
#guard lines (bom ++ "1\n2".toUTF8) { skipBom := true } = ["1: 1", "2: 2"]
#guard (lines ("1\n".toUTF8 ++ bom ++ "2".toUTF8) { skipBom := true }).length = 2
#guard lines (bom ++ " \n2".toUTF8) { skipBom := true } = ["2: 2"]

#guard splitLines [49, 10, 10, 50] = [[49], [], [50]] && splitLines [10] = [[], []] && splitLines [] = [[]]

def agreesLines (a : ByteArray) (o : ReadOptions := {}) : Bool :=
  (List.range (a.size + 1)).all fun i =>
    lines.render (LineReader.read (pieces (i + 1) a) o) = lines a o &&
    lines.render (LineReader.read [a.extract 0 i, .empty, a.extract i a.size] o) = lines a o

def sampleLines : ByteArray := bom ++ "{\"a\": 1}\n\n[1, 2, 3, 4]\r\n             \n\"é😀\"\nx\n 5 ".toUTF8
#guard agreesLines sampleLines && agreesLines sampleLines { skipBom := true }
#guard (List.range 14).all fun n => agreesLines sampleLines { skipBom := true, limits := { maxBytes := some n } }

/-- What `Doc.foldLines` gives for a stream with these bytes, line by line and in blocks. -/
def folded (a : ByteArray) (o : ReadOptions := {}) (blocks : Bool) : IO (List String) := do
  let buffer ← IO.mkRef { data := a : IO.FS.Stream.Buffer }
  return lines.render (← Doc.foldLines (.ofBuffer buffer) (fun rs n r => return rs.push (n, r)) #[] o blocks)

/-- info: true -/
#guard_msgs in #eval show IO Bool from do
  let long := ("[1]\n[" ++ ",".intercalate ((List.range 30000).map toString) ++ "]\n\n2").toUTF8
  (samples ++ [sampleLines, long]).allM fun a => [{}, { skipBom := true, limits := { maxBytes := some 9 } }].allM fun o => do
    return (← folded a o false) = lines a o && (← folded a o true) = lines a o

/-- A stream that gives what `read` asks for, and fails if that is more than has arrived: one that stays open would wait. -/
def openStream (a : ByteArray) : IO IO.FS.Stream := do
  let buffer ← IO.mkRef { data := a : IO.FS.Stream.Buffer }
  return { IO.FS.Stream.ofBuffer buffer with
    read := fun n => do
      let b ← buffer.get
      if b.data.size < b.pos + n.toNat then throw <| .userError "waiting"
      (IO.FS.Stream.ofBuffer buffer).read n }

/-- The lines that have arrived are given before anything more is asked for. -/
def given (a : ByteArray) : IO (List String) := do
  let out ← IO.mkRef #[]
  try Doc.foldLines (← openStream a) (fun _ n r => out.modify (·.push (n, r))) () catch _ => pure ()
  return lines.render (← out.get)

/-- info: ["1: 1", "3: [2]"] -/
#guard_msgs in #eval given "1\n\n[2]\n[3]".toUTF8

/-- info: "1: 10, 2: line 2, column 2, at [0]: not a value of type Nat, 4: 32, 5: line 5, column 2: expected a value or ']', found the end of the text, " -/
#guard_msgs in #eval show IO String from do
  let buffer ← IO.mkRef { data := "[1,2,3,4]\n[-1]\n\n[32]\n[".toUTF8 : IO.FS.Stream.Buffer }
  Doc.foldLines (.ofBuffer buffer) (init := "") fun s n r => return s ++ s!"{n}: " ++ (match r with
    | .ok d => match d.decode? (Array Nat) with | .ok x => toString (x.foldl (· + ·) 0) | .error e => toString e
    | .error e => toString e) ++ ", "

/-! ## Files -/

/-- A tree is written to a file in one piece and read back, from the bytes of the file and as a stream. -/
def throughFile (j : Json) (o : WriteOptions) : IO Bool :=
  IO.FS.withTempFile fun h path => do
    j.writeTo (.ofHandle h) o
    h.flush
    let bytes ← IO.FS.readBinFile path
    h.rewind
    let streamed ← Doc.parseStream (.ofHandle h)
    return (Json.parseBytes bytes).toOption == some j &&
      (streamed.toOption.bind (·.root.toJson.toOption)) == some j

/-- info: true -/
#guard_msgs in #eval do
  let long : Json := .arr ((Array.range 30000).map fun n => json% {"n": (n), "é": [null, 0.5]})
  return (← throughFile long {}) && (← throughFile long { layout := .indent }) && (← throughFile (json% "😀") {})

/-- What `Doc.foldLinesOfFile` gives for a file with these bytes. -/
def foldedFile (a : ByteArray) (o : ReadOptions := {}) : IO (List String) :=
  IO.FS.withTempFile fun h path => do
    h.write a
    h.flush
    return lines.render (← Doc.foldLinesOfFile path (fun rs n r => return rs.push (n, r)) #[] o)

/-- Texts of which the lines begin, end or are cut where a block of 64 KB ends. -/
def atBlocks : List ByteArray :=
  let block := 65536
  -- two bytes for each character: in one of the two texts the end of the block cuts a character
  let long (before : String) : String := before ++ "\"" ++ "".pushn 'é' 100000 ++ "\"\n\r\n[2]"
  let filled (n : Nat) (rest : String) : String := "".pushn ' ' n ++ rest
  [long "", long " ", filled (block - 1) "\n1\n", filled (block - 2) "1\n2", filled (block - 1) "1\n2\n", filled (block - 2) "1\r\n2\r\n",
    filled (3 * block) "\n\n\nx", "".pushn '\n' (block + 1) ++ "1"].map String.toUTF8 ++
  -- a byte that is not UTF-8 in a line between two others
  ["1\n\"".toUTF8 ++ ⟨#[0xFF]⟩ ++ "\"\n2\n".toUTF8]

/-- info: true -/
#guard_msgs in #eval show IO Bool from do
  (samples ++ [sampleLines] ++ atBlocks ++ atBlocks.map (bom ++ ·)).allM fun a =>
    [{}, { skipBom := true }, { skipBom := true, limits := { maxBytes := some 70000 } }].allM fun o => do
      let expected := lines a o
      return (← foldedFile a o) = expected && (← folded a o false) = expected && (← folded a o true) = expected

/-- info: ["1: 1", "2: [2]", "4: [3]"] -/
#guard_msgs in #eval foldedFile "1\n[2]\r\n\n[3]".toUTF8

/-- A stream that gives `first` and then fails. -/
def brokenStream (first : ByteArray) : IO IO.FS.Stream := do
  let buffer ← IO.mkRef { data := first : IO.FS.Stream.Buffer }
  return { IO.FS.Stream.ofBuffer buffer with
    read := fun n => do
      let b ← (IO.FS.Stream.ofBuffer buffer).read n
      if b.isEmpty then throw <| .userError "broken"
      return b }

/-- info: (["1: 1"], "broken") -/
#guard_msgs in #eval show IO (List String × String) from do
  let out ← IO.mkRef #[]
  try
    Doc.foldLines (← brokenStream "1\n[2".toUTF8) (fun _ n r => out.modify (·.push (n, r))) () (blocks := true)
    return ([], "no error")
  catch e => return (lines.render (← out.get), toString e)

-- a file that is not there, and a directory
/-- info: true -/
#guard_msgs in #eval show IO Bool from do
  let fails (path : System.FilePath) : IO Bool := do
    try Doc.foldLinesOfFile path (fun _ _ _ => return) (); return false catch _ => return true
  IO.FS.withTempDir fun dir => return (← fails (dir / "absent")) && (← fails dir)

/-! ## Typed JSON Lines -/

structure Point where
  x : Nat
  y : Nat := 0
  deriving FromJson

def point : Nat × Except ReadError Point → String
  | (n, .ok p) => s!"{n}: ({p.x}, {p.y})"
  | (n, .error e) => s!"{n}: {e}"

def pointLines : ByteArray := "{\"x\":1,\"y\":2}\n\n {\"y\":4, \"x\":3} \r\n{\"y\":1}\n[1]\n{\"x\":5}".toUTF8

-- Each line is decoded; errors have the line of the whole text in their positions, as with `Doc.foldLines` and `Doc.decode?`.
/-- info: ["1: (1, 2)", "3: (3, 4)", "4: line 4, column 1: missing field \"x\"",
  "5: line 5, column 1: expected object, found array", "6: (5, 0)"] -/
#guard_msgs in #eval (readLinesParallel Point pointLines Prod.mk).toList.map point

-- The same from a stream, line by line and in blocks, and from a file.
/-- info: true -/
#guard_msgs in #eval show IO Bool from do
  let want := (readLinesParallel Point pointLines Prod.mk).toList.map point
  let stream (blocks : Bool) : IO (List String) := do
    let h := IO.FS.Stream.ofBuffer (← IO.mkRef { data := pointLines })
    return (← foldLines Point h (fun acc n r => return acc.push (n, r)) #[] (blocks := blocks)).toList.map point
  let file ← IO.FS.withTempFile fun h path => do
    h.write pointLines; h.flush
    return (← foldLinesOfFile Point path (fun acc n r => return acc.push (n, r)) #[]).toList.map point
  return (← stream false) == want && (← stream true) == want && file == want

-- A part of a text: a copy need not be made.
#guard match fromSlice? Point pointLines 16 33 with | .ok p => p.x == 3 && p.y == 4 | .error _ => false
#guard match fromSlice? Point pointLines 0 5 with | .error (.parse _) => true | _ => false

end JsonLib.ExampleStream
