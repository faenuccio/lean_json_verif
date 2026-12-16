/-
# Examples

Small inputs, for the functions that have no theorem yet, and for the readers of `ExampleReader.lean`.
-/
module

public import JsonLibNew
public meta import JsonLibNew
public import JsonLibNewVerif.ExampleReader
public meta import JsonLibNewVerif.ExampleReader

public meta section

namespace JsonLib.Examples

open Json

partial def render : Json → String
  | .null => "null"
  | .bool b => toString b
  | .num n => s!"{n.signed}e{n.exp}"
  | .str s => s.quote
  | .arr vs => "[" ++ ",".intercalate (vs.toList.map render) ++ "]"
  | j => "{" ++ ",".intercalate (j.members.toList.map fun (k, v) => k.quote ++ ":" ++ render v) ++ "}"

def tree (s : String) (o : ReadOptions := {}) : String :=
  match Json.parse s o with
  | .ok j => render j
  | .error e => toString e

/-! ## Values -/

#guard tree " [null, true , false,[],{} ] " = "[null,true,false,[],{}]"
#guard tree "[[[[1],2],{\"a\":[3]}],4]" = "[[[[1e0],2e0],{\"a\":[3e0]}],4e0]"
#guard tree "\"plain\"" = "\"plain\""
#guard tree "\"a\\n\\u00e9\\ud83d\\ude00/\\/z\"" = "a\né😀//z".quote
#guard tree "\"é😀\"" = "é😀".quote

/-! ## Numbers -/

#guard tree "[0,-0,0.0,0e5,10,1200,1.50,0.001,-12.5e3,1e-2,1E+2,100e-2]" =
  "[0e0,0e0,0e0,0e0,1e1,12e2,15e-1,1e-3,-125e2,1e-2,1e2,1e0]"
#guard tree "1234567890123456789" = "1234567890123456789e0"
#guard tree "12345678901234567890" = "1234567890123456789e1"
#guard tree "12345678901234567890123456789012345678.90123456789012345678901234567890123456789" =
  "1234567890123456789012345678901234567890123456789012345678901234567890123456789e-41"
#guard tree "1e1000000000000000000000" = "1e1000000000000000000000"
#guard (Json.parse (String.ofList (List.replicate 1000 '7'))).toOption.any fun
  | .num n => n.coeff == 7 * ((10 ^ 1000 - 1) / 9)
  | _ => false
#guard (JsonNumber.make true 120000 (-3)).coeff = 12 ∧ (JsonNumber.make true 120000 (-3)).exp = 1
#guard (JsonNumber.ofInt (-(10 ^ 5000) * 7)).exp = 5000

/-! ## Limits -/

#guard tree "[[1]]" { limits := { maxDepth := some 2 } } = "[[1e0]]"
#guard tree "[0,[[1]]]" { limits := { maxDepth := some 2 } } = "line 1, column 5: more than 2 levels of nesting"
#guard tree "[-12.5e3,\"1234567\"]" { limits := { maxDigits := some 4 } } = "[-125e2,\"1234567\"]"
#guard tree "[1,12345]" { limits := { maxDigits := some 4 } } = "line 1, column 8: more than 4 digits in a number"
#guard tree "{\"abc\":\"\\u0061bcd\"}" { limits := { maxStringLength := some 3 } } =
  "line 1, column 8: more than 3 UTF-16 code units in a string"
#guard tree "[\"\\u0061bc\"]" { limits := { maxStringLength := some 3 } } = "[\"abc\"]"
#guard tree "[1,2]" { limits := { maxBytes := some 4 } } = "line 1, column 5: more than 4 bytes"
#guard tree "\uFEFF[1]" { limits := { maxBytes := some 3 }, skipBom := true } = "[1e0]"
-- a text that is not JSON is reported as such; of several violations of limits the first is reported
#guard tree "[[[1" { limits := { maxDepth := some 2 } } = "line 1, column 5: expected ',' or ']', found the end of the text"
#guard tree "[123,[[1]]]" { limits := { maxDepth := some 2, maxDigits := some 2 } } =
  "line 1, column 4: more than 2 digits in a number"

/-! ## Repeated names and lone surrogates -/

#guard tree "{\"a\":1,\"b\":2,\"a\":3}" = "{\"a\":3e0,\"b\":2e0}"
#guard tree "{\"a\":1,\"b\":2,\"a\":3}" { repeatedNames := .keepFirst } = "{\"a\":1e0,\"b\":2e0}"
#guard tree "{\"a\":1,\"\\u0061\":3}" { repeatedNames := .reject } = "line 1, column 8: repeated name \"a\""
#guard tree "{\"a\":1,\"a\":3}" { repeatedNames := .keepAll } = "line 1, column 8: repeated name \"a\""
#guard tree "[1,\"x\\ud800\"]" = "line 1, column 6: lone surrogate (code unit 55296)"
#guard tree "\"x\\ud800\\ud83d\\ude00\"" { loneSurrogates := .replace } = "\"x\uFFFD😀\""
#guard (Doc.parseString "{\"\\ud800\":1,\"\\udc00\":2}" { repeatedNames := .reject }).isOk
#guard !(Doc.parseString "{\"\\ud800\":1,\"\\uD800\":2}" { repeatedNames := .reject }).isOk
#guard !(Doc.parseString "{\"\\ud800\":1,\"\\udc00\":2}"
  { repeatedNames := .reject, loneSurrogates := .replace }).isOk

/-! ## Errors of syntax -/

#guard tree "[1,\n 2 3]" = "line 2, column 4: expected ',' or ']', found '3'"
#guard tree "{\"é\" 1}" = "line 1, column 6: expected ':', found '1'"
#guard tree "" = "line 1, column 1: expected a value, found the end of the text"
#guard tree "[01]" = "line 1, column 3: expected ',' or ']', found '1'"
#guard tree "\uFEFF1" = "line 1, column 1: expected a value, found byte 239"
#guard tree "\uFEFF1" { skipBom := true } = "1e0"

/-! ## Typed data -/

structure Server where
  host : String
  port : Nat := 80
  tags : Array String := #[]
  note : Option String
  deriving DecidableEq

/-- The entries of the values of the fields, 0 for those not found: what deriving is to generate. -/
structure Server.Slots where
  host : Nat := 0
  port : Nat := 0
  tags : Nat := 0
  note : Nat := 0

instance : FromJson Server where
  read n := do
    let s ← n.foldMembers (fun (s : Server.Slots) k v => do
      if k.is "host" then return { s with host := ← k.choose s.host v }
      else if k.is "port" then return { s with port := ← k.choose s.port v }
      else if k.is "tags" then return { s with tags := ← k.choose s.tags v }
      else if k.is "note" then return { s with note := ← k.choose s.note v }
      else return s) {}
    return {
      host := ← n.fieldAt String "host" s.host
      port := ← n.fieldAt Nat "port" s.port (some 80)
      tags := ← n.fieldAt (Array String) "tags" s.tags (some #[])
      note := ← n.fieldAt (Option String) "note" s.note }

def servers (s : String) (z : Option Nat := none) : String :=
  match fromString? (Array Server) s {} z with
  | .ok xs => ", ".intercalate (xs.toList.map fun x => s!"{x.host}:{x.port}{x.tags}{x.note}")
  | .error e => toString e

#guard servers "[{\"host\":\"a\"},{\"x\":[{}],\"port\":1e3,\"host\":\"b\",\"tags\":[\"c\"],\"note\":\"d\"}]" =
  "a:80#[]none, b:1000#[c](some d)"
#guard servers "[{\"host\":\"a\",\"port\":\"x\",\"port\":1}]" = "a:1#[]none"
#guard servers "[{\"host\":\"a\"},{\"port\":\"x\",\"host\":\"b\"}]" = "[1].port: expected number, found string"
#guard servers "[{\"port\":1}]" = "[0]: missing field \"host\""
#guard servers "[{\"host\":\"a\",\"port\":1.5}]" = "[0].port: not a value of type Nat"
#guard servers "[{\"host\":\"a\",\"port\":1e5000}]" = s!"a:{10 ^ 5000}#[]none"
#guard servers "[{\"host\":\"a\",\"port\":1e5}]" (some 4) = "[0].port: more than 4 zeros to write out"
#guard servers "[{\"host\":\"a\"" = "line 1, column 13: expected ',' or '}', found the end of the text"

/-! ## Nodes -/

def at? (s : String) (path : Array PathSegment) : Option String := do
  let d ← (Doc.parseString s).toOption
  let n ← (← (d.root.find? path).toOption)
  return s!"{String.fromUTF8! n.source} {n.position.line}:{n.position.column}"

#guard at? "{\"a\":[1,\n {\"b]\" : [\"]\", 2]}]}" #[.name "a", .index 1] = some "{\"b]\" : [\"]\", 2]} 2:2"
#guard at? "{\"a\":[1,\n {\"b]\" : [\"]\", 2]}]}" #[.name "a", .index 1, .name "b]", .index 0] = some "\"]\" 2:11"
#guard at? "{\"a\":1}" #[.name "b"] = none

/-! ## The two readers of `ExampleReader.lean` -/

def server (s : ExampleReader.Server) : String := s!"{s.host} {s.port} {s.note}"

/-- The result of both readers, and whether they agree. -/
def twoWays (s : String) (r : RepeatedNames := .keepLast) : String × Bool :=
  let show' (x : Except ReadError String) := match x with | .ok t => t | .error e => toString e
  let x := show' ((fromString? ExampleReader.Server s { repeatedNames := r }).map server)
  (x, x = show' ((fromString? ExampleReader.FastServer s { repeatedNames := r }).map (server ·.toServer)))

#guard twoWays "{\"host\":\"a\",\"x\":null}" = ("a 80 none", true)
#guard twoWays "{\"port\":81}" = ("missing field \"host\"", true)
#guard twoWays "{\"host\":\"a\",\n \"port\":\"b\"}" = ("port: expected number, found string", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" = ("a 82 none", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .keepFirst = ("a 81 none", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .keepAll = ("repeated name \"port\"", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .reject = ("line 1, column 23: repeated name \"port\"", true)
#guard twoWays "{\"port\":\"b\",\"host\":1}" = ("host: expected string, found number", true)
#guard twoWays "[]" = ("expected object, found array", true)

/-! ## Writing -/

def rewrite (s : String) (o : WriteOptions := {}) : String :=
  match Json.parse s with
  | .ok j => j.write o
  | .error e => toString e

#guard rewrite " { \"a\" : [ 1 , 2.50 , { } ] , \"b\" : \"\\u00e9\\/\\u0001\\n\\\"\" } " =
  "{\"a\":[1,2.5,{}],\"b\":\"é/\\u0001\\n\\\"\"}"
#guard rewrite "{\"a\":[1,[]],\"b\":{\"é😀\":null}}" { layout := .indent, asciiOnly := true } =
  "{\n  \"a\": [\n    1,\n    []\n  ],\n  \"b\": {\n    \"\\u00e9\\ud83d\\ude00\": null\n  }\n}"
#guard rewrite "[1e20,1e21,1.5e30,0.000001,0.0000001,0.000000123,-0,-1.50,65.613616999999977,1e-1000000000]" =
  "[100000000000000000000,1e+21,1.5e+30,0.000001,1e-7,1.23e-7,0,-1.5,65.613616999999977,1e-1000000000]"
-- Numbers of more than 18 digits are converted by halves.
#guard [17, 18, 19, 36, 37, 300, 1000].all fun k => [10 ^ k - 1, 10 ^ k, 10 ^ k + 1, 7 ^ k].all fun n =>
  (Json.num (.ofInt n)).write == (if n % 10 ^ 21 = 0 then s!"1e+{k}" else n.repr)
-- More names than values, and more values than names.
#guard (Json.obj ⟨#["a", "b"], by decide⟩ #[.null]).write = "{\"a\":null}"
#guard (Json.obj ⟨#["a"], by decide⟩ #[.null, .null]).write { layout := .indent 1 } = "{\n \"a\": null\n}"

/-! ## Equality -/

def same (s s' : String) : Bool :=
  match Json.parse s, Json.parse s' with
  | .ok a, .ok b => a == b && hash a == hash b
  | _, _ => false

def object (ks : List Nat) : String := "{" ++ ",".intercalate (ks.map fun k => s!"\"{k}\":[{k}]") ++ "}"

#guard same "{\"a\":1,\"b\":[1.0,{\"c\":2,\"d\":3}]}" "{\"b\":[1,{\"d\":3,\"c\":2}],\"a\":1}"
#guard !same "[1,2]" "[2,1]" && !same "[1]" "[1,1]" && !same "{\"a\":1}" "{\"b\":1}" && !same "{\"a\":1}" "{}"
#guard same (object (List.range 40)) (object (List.range 40).reverse)
#guard !same (object (List.range 40)) (object ((List.range 39).reverse ++ [40]))

end JsonLib.Examples
