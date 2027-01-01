/-
# The examples of the guide

The code in the guide in `json_lib/README.md` is taken from here, where it is compiled and its results are checked.
Like `ExamplePlain.lean` this file is not a module, as most programs that use the library.
-/
import JsonLibVerif
import JsonLib.Interop

open JsonLib

namespace Guide

/-! ## Typed data -/

structure Server where
  host : String
  port : Nat := 80
  tags : Array String := #[]
  deriving FromJson, ToJson, Repr, BEq

#guard fromString? Server "{\"host\": \"a\", \"tags\": [\"x\"]}" matches .ok { host := "a", port := 80, tags := #["x"] }
#guard toJsonString ({ host := "a" } : Server) = "{\"host\":\"a\",\"port\":80,\"tags\":[]}"

/-- The text of an error. -/
def message {ε α : Type} [ToString ε] : Except ε α → String
  | .ok _ => "no error"
  | .error e => toString e

#guard message (fromString? (Array Server) "[{\"host\": \"a\"}, {\"host\": \"b\", \"port\": \"x\"}]") =
  "line 1, column 39, at [1].port: expected number, found string"
#guard message (fromString? Server "{\"host\": \"a\", \"port\": null}") =
  "line 1, column 23, at port: expected number, found null"
#guard message (fromString? Server "{\"host\": \"a\", }") = "line 1, column 15: expected a name, found '}'"

inductive Shape where
  | dot
  | circle (radius : Nat)
  | group (parts : Array Shape)
  deriving FromJson, ToJson

#guard toJsonString (Shape.group #[.dot, .circle 2]) = "{\"group\":{\"parts\":[\"dot\",{\"circle\":{\"radius\":2}}]}}"

@[json_names kind => "type"]
structure Item where
  kind : String
  size? : Option Nat
  deriving FromJson, ToJson

#guard toJsonString ({ kind := "a", size? := none } : Item) = "{\"type\":\"a\"}"
#guard message (fromString? Item "{\"type\": \"a\", \"Size\": 1}") = "line 1, column 15: unknown field \"Size\""
#guard message (fromString? Item "{\"type\": \"a\", \"size\": null}") =
  "line 1, column 23, at size: expected number, found null"

@[json_null_as_none, json_allow_unknown]
structure Loose where
  size : Option Nat
  deriving FromJson, ToJson

#guard fromString? Loose "{\"size\": null, \"other\": 1}" matches .ok { size := none }
#guard toJsonString ({ size := none } : Loose) = "{\"size\":null}"

@[json_allow_unknown]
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

#guard (fromString? (Std.TreeMap String Nat) "{\"b\": 1, \"a\": 2}").toOption.map (·.toList) = some [("a", 2), ("b", 1)]
#guard message (fromString? (Std.TreeMap String (Array Nat)) "{\"a.b\": [true]}") =
  "line 1, column 10, at \"a.b\"[0]: expected number, found Boolean"

#guard toJsonString (18446744073709551615 : UInt64) = "18446744073709551615"
#guard (fromString? (Array UInt64) "[18446744073709551615, 7]").toOption = some #[18446744073709551615, 7]
-- the string of the digits, as core writes it, only with `digitStrings := true`
#guard message (fromString? UInt64 "\"18446744073709551615\"") = "line 1, column 1: expected number, found string"
#guard (fromString? (Array UInt64) "[18446744073709551615, \"18446744073709551615\"]" { digitStrings := true }).toOption =
  some #[18446744073709551615, 18446744073709551615]
#guard message (fromString? UInt64 "\"18446744073709551616\"" { digitStrings := true }) = "line 1, column 1: not a value of type UInt64"
#guard message (fromString? UInt64 "\"007\"") = "line 1, column 1: expected number, found string"

/-! ## A document -/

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

/-- The port of the server, if there is one. -/
def serverPort (d : Doc) : Except String (Option Nat) := (d.root.decodeAt? Nat #["server", "port"]).mapError toString

#guard onDoc "{\"server\": {\"port\": 80}}" serverPort matches .ok (some 80)
#guard onDoc "{\"server\": {}}" serverPort matches .ok none
#guard message (onDoc "{\"server\": [80]}" serverPort) = "line 1, column 12, at server: expected object, found array"
#guard onDoc "{\"server\": [80]}" (fun d => pure (d.root.lookup? #["server", "port"]).isNone) matches .ok true

#guard onDoc "{\"a\": {\"b\": [ 1.50 ]}, \"c\": 2}" (fun d => do
  let some n ← (d.root.get? "a").mapError (toString ·.locate) | throw "no member"
  return (String.fromUTF8! n.source, toString (← (d.decode? (Std.TreeMap String Json)).mapError toString).size)) matches
    .ok ("{\"b\": [ 1.50 ]}", "2")

/-! ## A tree -/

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

def canonicalize (input : ByteArray) : Except String String :=
  match Json.parseBytes input { repeatedNames := .reject, loneSurrogates := .reject } with
  | .error e => .error (toString e)
  | .ok j => j.writeCanonical.mapError toString

#guard canonicalize "{\"b\": [1, 2.50], \"\\u0061\": \"x\"}".toUTF8 matches .ok "{\"a\":\"x\",\"b\":[1,2.5]}"
#guard canonicalize "{\"a\": true, \"\\u0061\": false}".toUTF8 matches .error _
#guard (Json.parse "{\"a\": true, \"\\u0061\": false}" { repeatedNames := .keepLast }).toOption.map (·.writeCanonical.toOption) = some (some "{\"a\":false}")

#guard (json% {a: {b: 1}}).modify #[.name "a", .name "b"] (fun _ => 2) == some (json% {a: {b: 2}})
#guard (json% {a: 1}).modify #[.name "b"] (fun _ => 2) == none
#guard (json% {a: 1}).set "b" 2 == some (json% {a: 1, b: 2})
#guard (json% {a: 1, b: 2}).mergePatch (json% {b: null}) == json% {a: 1}

#guard (json% {a: 1, b: {c: 2, d: 3}}).mergePatch (json% {b: {c: null}, e: [true]}) == json% {a: 1, b: {d: 3}, e: [true]}
#guard (json% {port: 8080}).get? "port" >>= (·.nat?) == some 8080

/-! ## Options and untrusted input -/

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

#guard message (fromStringWithin? (Array Int) "[1e5000, 1e5000, 1e5000]" 10000) =
  "line 1, column 18, at [2]: the numbers up to here would need more than 10000 zeros after their digits in all (budget)"
#guard (fromStringWithin? (Array Int) "[1e5000, 1e5000]" 10000 { integers := .whole }).toOption.map (·.size) = some 2

/-! ## Streams -/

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

def streamOf (s : String) : BaseIO IO.FS.Stream := return .ofBuffer (← IO.mkRef { data := s.toUTF8 })

/-- info: 10 -/
#guard_msgs in #eval show IO Nat from do sumLines (← streamOf "[1,2]\n\n[3]\n[4]")
/-- error: line 2, column 2, at [0]: expected number, found string -/
#guard_msgs in #eval show IO Nat from do sumLines (← streamOf "[1,2]\n[\"3\"]\n[4]")


/-! ## Changing over from `Lean.Json` -/

structure Old where
  x : Nat
  deriving Lean.ToJson, Lean.FromJson

instance : ToJson Old := .ofLean
instance : FromJson Old := .ofLean

#guard toJsonString ({ x := 1 } : Old) = "{\"x\":1}"
#guard (Json.ofLean (json% {"b": 1.0, "a": 2}).toLean).write = "{\"a\":2,\"b\":1}"

/-! ## Readers and writers by hand -/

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

/-! ## What is proved for a type -/

deriving instance FromJsonSpec, FromJsonErrors, LawfulJson for Server

/-- What was read is right for the text. -/
theorem server_read {s : String} {x : Server} (h : fromString? Server s = .ok x) :
    ∃ c, JsonSpec.JsonText s.toList c ∧ Means {} c x := fromString?_ok h

/-- What was written is read back, with the default options, which read integers in plain digits whatever their size.
(INTERIM: `hw`, that the integers of the text are written in plain digits, is to be proved from the writer.) -/
theorem server_back (x : Server) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Server (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp) hs hw

/--
info: def Guide.Server.Right : ReadOptions → JsonSpec.Content → Server → Prop :=
fun o c x =>
  o.Only c #["host", "port", "tags"] ∧
    MeansField o c "host" absent x.host ∧
      MeansField o c "port" (some 80) x.port ∧ MeansField o c "tags" (some #[]) x.tags
-/
#guard_msgs in
#print Server.Right

inductive Colour where
  | red | green
  deriving FromJson, ToJson, LawfulJson

structure Pixel where
  colour : Colour
  level : Float
  deriving FromJson, ToJson, LawfulJson

/-- A float comes back unless it is `-0.0`. -/
theorem pixel_back (x : Pixel) (h : x.level ≠ -0.0) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Pixel (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp [h]) hs hw

/-- If `simp` does not close a part, the cases are distinguished by hand. -/
example (x : Pixel) (h : x.level ≠ -0.0) : Ok none x := by
  have hc : Ok none x.colour := by cases x.colour <;> simp
  simp [hc, h]

deriving instance LawfulJson for Shape

theorem shape_ok : ∀ x : Shape, Ok none x
  | .dot | .circle _ => by simp
  | .group parts => by
    simp only [Shape.ok_group, ok_array]
    exact fun x _ => shape_ok x

/-- The same for a recursive type, where `Ok` needs an induction. -/
theorem shape_back (x : Shape) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Shape (toJsonString x) = .ok x := fromString?_toJsonString_default x (shape_ok x) hs hw

/-- info: 'Guide.shape_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shape_back

end Guide
