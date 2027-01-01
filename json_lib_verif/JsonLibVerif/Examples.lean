/-
# Examples

Small inputs, for the functions that have no theorem yet, for the readers of `ExampleReader.lean` and
`ExampleTypes.lean`, and the examples of RFC 6901 (JSON Pointer).
-/
module

public import JsonLib
public meta import JsonLib
public import JsonLibVerif.ExampleReader
public meta import JsonLibVerif.ExampleReader
public import JsonLibVerif.ExampleTypes
public meta import JsonLibVerif.ExampleTypes

public meta section

namespace JsonLib.Examples

open Json

partial def render : Json → String
  | .null => "null"
  | .bool b => toString b
  | .number neg c x _ => s!"{if neg then "-" else ""}{c}e{x}"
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
  | .number _ c _ _ => c == 7 * ((10 ^ 1000 - 1) / 9)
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
-- the limit is tested before the byte order mark is skipped and the rest copied; the place is that of the first byte too many
#guard tree "\uFEFF[1,2]" { limits := { maxBytes := some 3 }, skipBom := true } = "line 1, column 4: more than 3 bytes"
#guard match Doc.parseBytes ("\uFEFF[1,2]".toUTF8) { limits := { maxBytes := some 3 }, skipBom := true } with
  | .error e => e.pos.offset == 6 | .ok _ => false
-- `Reader` tests the limit before it appends a piece; the error is the same as for the whole text
#guard (match Reader.read ["[1,".toUTF8, "22,3]".toUTF8] { limits := { maxBytes := some 5 } } with
  | .error e => toString e | .ok _ => "") = "line 1, column 6: more than 5 bytes"
#guard (match Reader.read ["\uFEFF[1,".toUTF8, "2]".toUTF8] { limits := { maxBytes := some 3 }, skipBom := true } with
  | .error e => toString e | .ok _ => "") = "line 1, column 4: more than 3 bytes"
#guard (match Reader.read ["[1,2]".toUTF8, "  ".toUTF8] { limits := { maxBytes := some 5 } } with
  | .error e => toString e | .ok _ => "") = "line 1, column 6: more than 5 bytes"
#guard (Reader.read ["[1,".toUTF8, "2]".toUTF8] { limits := { maxBytes := some 5 } }).isOk
-- also before it is known whether there is a byte order mark: the limit is tested before the first piece is copied
#guard (match Reader.read [⟨#[0xEF, 0xBB]⟩, ⟨#[0xBF]⟩ ++ "[1,2]".toUTF8]
    { limits := { maxBytes := some 3 }, skipBom := true } with
  | .error e => toString e | .ok _ => "") = "line 1, column 4: more than 3 bytes"
#guard (match Reader.read ["\uFEFF[1,2]".toUTF8] { limits := { maxBytes := some 3 }, skipBom := true } with
  | .error e => (toString e, e.pos.offset) | .ok _ => ("", 0)) = ("line 1, column 4: more than 3 bytes", 6)
#guard (match Reader.read ["[1,2]".toUTF8] { limits := { maxBytes := some 3 }, skipBom := true } with
  | .error e => (toString e, e.pos.offset) | .ok _ => ("", 0)) = ("line 1, column 4: more than 3 bytes", 3)
#guard (Reader.read [⟨#[0xEF]⟩, ⟨#[0xBB, 0xBF]⟩ ++ "[1]".toUTF8]
  { limits := { maxBytes := some 3 }, skipBom := true }).isOk
-- a text that is not JSON is reported as such; of several violations of limits the first is reported
#guard tree "[[[1" { limits := { maxDepth := some 2 } } = "line 1, column 5: expected ',' or ']', found the end of the text"
#guard tree "[123,[[1]]]" { limits := { maxDepth := some 2, maxDigits := some 2 } } =
  "line 1, column 4: more than 2 digits in a number"

/-! ## Repeated names and lone surrogates -/

-- by default a repeated name is refused; with `.keepLast` the last one counts
#guard tree "{\"a\":1,\"b\":2,\"a\":3}" = "line 1, column 14: repeated name \"a\""
#guard tree "{\"a\":1,\"b\":2,\"a\":3}" { repeatedNames := .keepLast } = "{\"a\":3e0,\"b\":2e0}"
#guard tree "{\"a\":1,\"b\":2,\"a\":3}" { repeatedNames := .keepFirst } = "{\"a\":1e0,\"b\":2e0}"
#guard tree "{\"a\":1,\"\\u0061\":3}" { repeatedNames := .reject } = "line 1, column 8: repeated name \"a\""
#guard tree "{\"a\":1,\"a\":3}" { repeatedNames := .keepAll } = "line 1, column 8: repeated name \"a\""
#guard tree "[1,\"x\\ud800\"]" = "line 1, column 6: lone surrogate (code unit 55296)"
#guard tree "\"x\\ud800\\ud83d\\ude00\"" { loneSurrogates := .replace } = "\"x\uFFFD😀\""
#guard (Doc.parse "{\"\\ud800\":1,\"\\udc00\":2}" { repeatedNames := .reject }).isOk
-- the check of names in the text: objects of many names, names of one length, long names, and names with escapes
#guard let names (n : Nat) := (List.range n).map fun i => s!"\"k{i}\":{i}"
  (List.range 80).all fun m => let n := m + 1
    (Doc.parse ("{" ++ ",".intercalate (names n) ++ "}")).isOk &&
      !(Doc.parse ("{" ++ ",".intercalate (names n ++ [s!"\"k{n / 2}\":0"]) ++ "}")).isOk
#guard !(Doc.parse "{\"ab\":1,\"ba\":2,\"ab\":3}").isOk && (Doc.parse "{\"ab\":1,\"ba\":2,\"aa\":3}").isOk
#guard let long (c : Char) := "".pushn 'x' 200 |>.push c
  (Doc.parse s!"\{\"{long 'a'}\":1,\"{long 'b'}\":2}").isOk && !(Doc.parse s!"\{\"{long 'a'}\":1,\"{long 'a'}\":2}").isOk
#guard !(Doc.parse "{\"a\":1,\"b\":{\"c\":1},\"\\u0061\":2}").isOk && (Doc.parse "{\"\":1,\"a\":{\"\":2}}").isOk
#guard !(Doc.parse "{\"\\ud800\":1,\"\\uD800\":2}" { repeatedNames := .reject }).isOk
#guard !(Doc.parse "{\"\\ud800\":1,\"\\udc00\":2}"
  { repeatedNames := .reject, loneSurrogates := .replace }).isOk

/-! ## Members, and `for` -/

/-- The names and the texts of the values, as `members?` gives them. -/
def members (s : String) (o : ReadOptions := {}) : String :=
  match Doc.parse s o with
  | .ok d => match d.root.members? with
    | .ok ms => " ".intercalate (ms.toList.map fun (k, v) => k ++ "=" ++ String.fromUTF8! v.source)
    | .error e => toString e
  | .error e => toString e

#guard members "{\"b\":1,\"a\":[2],\"\\u0062\":3,\"c\":4}" { repeatedNames := .keepLast } = "b=3 a=[2] c=4"
#guard members "{\"b\":1,\"a\":[2],\"\\u0062\":3}" { repeatedNames := .keepFirst } = "b=1 a=[2]"
#guard members "{\"b\":1,\"a\":2,\"b\":3}" { repeatedNames := .keepAll } = "line 1, column 14: repeated name \"b\""
#guard members "{\"b\":1,\"\\ud800\":2}" = "line 1, column 8: lone surrogate"
#guard members "{\"\\ud800\":1,\"\\udc00\":2}" { repeatedNames := .keepLast, loneSurrogates := .replace } = "\uFFFD=2"
#guard members "{}" = "" && members "[]" = "line 1, column 1: expected object, found array"

/-- The numbers before the first 0. -/
def untilZero (s : String) : Option (List Int) := do
  let d ← (Doc.parse s).toOption
  let before : d.Decode (List Int) := do
    let mut xs := []
    for n in d.root do
      let x ← n.int?
      if x = 5 then continue
      if x = 0 then break
      xs := x :: xs
    return xs.reverse
  before.toOption

#guard untilZero "[3,5,1,0,[]]" = some [3, 1] && untilZero "[3,[],0]" = none && untilZero "[]" = some [] && untilZero "{}" = none

#guard (JsonNumber.ofInt 255).toUInt8? = some 255 && (JsonNumber.ofInt 256).toUInt8? = none && (JsonNumber.ofInt (-1)).toUInt8? = none
#guard (JsonNumber.ofInt (-128)).toInt8? = some (-128) && (JsonNumber.ofInt 128).toInt8? = none
#guard (JsonNumber.make false 1 1000000000000).toUSize? = none && (JsonNumber.make false 5 (-1)).toInt16? = none

/-! ## Proofs by computation

They go through the plain powers and not through the tables of the compiled program: `rfl` would fail with these, and
the kernel needs most of a second to compute one. The limit is enough for the powers and not for the tables. -/

example : (JsonNumber.make false 12 5).toUInt64? = some 1200000 := by rfl
example : (JsonNumber.make false 12 5).toNatUpTo? (some 9) = .ok 1200000 := by rfl
example : (JsonNumber.make false 12 5).toIntUpTo? none = .ok 1200000 := by rfl
example : (JsonNumber.make true 12 5).toInt64? = some (-1200000) := by rfl
example : toJson (5000000000 : Nat) = .num (.ofInt 5000000000) := by rfl
example : toJson (5000000000 : Int64) = .num (.ofInt 5000000000) := by rfl

set_option maxHeartbeats 200 in
example : (JsonNumber.make false 120 5).toUInt64? = some 12000000 := by decide +kernel
set_option maxHeartbeats 200 in
example : (JsonNumber.make false 12 5).toFloat.toBits = (1200000 : Float).toBits := by decide +kernel

set_option maxHeartbeats 200 in
example : compare (JsonNumber.make false 12 5) (.make false 13 4) = .gt := by decide +kernel
-- one product of words (`wordFloat`), for which the compiled program has tables with 501 entries; and an integer half-way between two floats
set_option maxHeartbeats 200 in
example : (JsonNumber.make false 12345678901234567 (-3)).toFloat.toBits = (12345678901234.567 : Float).toBits := by decide +kernel
set_option maxHeartbeats 200 in
example : (JsonNumber.make false 123 30).toFloat.toBits = (123e30 : Float).toBits := by decide +kernel
set_option maxHeartbeats 200 in
example : (JsonNumber.make false 9007199254740993 0).toFloat.toBits = (9007199254740992 : Float).toBits := by decide +kernel
set_option maxHeartbeats 1000 in
example : JsonNumber.ofFloat? 0.30000000000000004 = some (.make false 30000000000000004 (-17)) := by decide +kernel

-- an integer of more than 18 digits, where the compiled program looks at the last 18 alone. This is about `joined` and `make`: the kernel
-- cannot compute with positions in a text (`number`), since the size of `USize` depends on the machine
set_option maxHeartbeats 200 in
example : Internal.joined true 12 345678901234567801 0 = .make true 12345678901234567801 0 := by decide +kernel
set_option maxHeartbeats 200 in
example : Internal.joined true 12 345678901234567800 0 = .make true 12345678901234567800 0 := by decide +kernel
set_option maxHeartbeats 200 in
example : JsonNumber.make false 12345678901234567800 0 = .make false 123456789012345678 2 := by decide +kernel

-- bytes as a string, for which the compiled program first looks whether all are ASCII. This is about `ofBytes` alone: the kernel
-- cannot compute the parts of a text (`slice`) or `Json.parse`
set_option maxHeartbeats 200 in
example : Internal.ofBytes ⟨#[0x61, 0x62, 0x63]⟩ = "abc" := by decide +kernel
set_option maxHeartbeats 200 in
example : Internal.ofBytes ⟨#[0x61, 0xC3, 0xA9]⟩ = "aé" := by decide +kernel
set_option maxHeartbeats 200 in
example : Internal.ofBytes ⟨#[0x61, 0xC3]⟩ = "" := by decide +kernel
-- whether a string needs an escape, for which the compiled program joins flags of all bytes (`allCopiedFast`)
set_option maxHeartbeats 200 in
example : Internal.allCopied false "abé" 0 = true ∧ Internal.allCopied true "abé" 0 = false := by decide +kernel
set_option maxHeartbeats 200 in
example : Internal.pushString false "" "abé" = "\"abé\"" := by decide +kernel
-- the text between escapes is copied as a whole in strings of more than 96 bytes with less than one escape in 64
#guard [(97, 1), (129, 2), (300, 4), (40000, 600)].all fun (n, k) => Internal.isSparse false ("".pushn '"' k ++ "".pushn 'a' (n - k))
#guard [(0, 0), (96, 1), (128, 2), (300, 5), (40000, 625), (40000, 40000)].all fun (n, k) =>
  !Internal.isSparse false ("".pushn 'a' (n - k) ++ "".pushn '"' k)
#guard Internal.isSparse false ("é" ++ "".pushn 'a' 100 ++ "\n") && !Internal.isSparse true ("é" ++ "".pushn 'a' 100 ++ "\n")
-- one character with an escape; a whole string with one is too much for the kernel (`String.foldl`)
set_option maxHeartbeats 200 in
example : Internal.pushEscaped true (Internal.pushEscaped false "é" '"') '\n' = "é\\\"\\n" := by decide +kernel

/-! The float of `c · 10^x`, where the ways to compute it change, and half-way between two floats, against core's
`Float.ofScientific`. -/
#guard [1, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 54 + 2, 2 ^ 54 + 6, (2 ^ 53 + 1) * 5 ^ 4, (2 ^ 54 + 3) * 2 ^ 9, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1,
    2 ^ 64, 10 ^ 19, 17976931348623157, 22250738585072014].all fun c =>
  [-400, -340, -324, -308, -251, -250, -249, -100, -23, -22, -4, -1, 0, 1, 22, 23, 100, 249, 250, 251, 292, 293, 400].all fun x : Int =>
    (Internal.JsonNumber.floatOf false c x).toBits == (Float.ofScientific c (decide (x < 0)) x.natAbs).toBits

/-! Integers with more than 18 digits are put together from the last 18 and those before. `digits n` has `n` digits; from `n` digits
on, texts with zeros from each place to the end, and with zeros everywhere but at the first and one other place. -/

def digits (n : Nat) : String := String.ofList ((List.range n).map fun i => Char.ofNat (0x31 + i * 7 % 9))

def wholes (n : Nat) : List String :=
  (List.range n).flatMap fun k =>
    [digits (n - k) ++ "".pushn '0' k, "1" ++ ("".pushn '0' (n - 2 - k) ++ "7" ++ "".pushn '0' k)]

/-- The number is the one that `make` gives for the digits, with and without a sign, with zeros after the point, and with an exponent. -/
def readsWhole (s : String) : Bool :=
  let c := s.toList.foldl (fun c d => 10 * c + (d.toNat - 0x30)) 0
  let reads (text : String) (n : JsonNumber) : Bool := (Json.parse text).toOption == some (.num n)
  reads s (.make false c 0) && reads ("-" ++ s) (.make true c 0) && reads (s ++ ".000") (.make false c 0) &&
    reads ("-" ++ s ++ ".00e-20") (.make true c (-20)) && reads (s ++ ".5") (.make false (10 * c + 5) (-1))

#guard [4, 17, 18, 19, 20, 35, 36, 37, 38, 53, 54, 55, 56, 72, 73, 145].all fun n => (wholes n).all readsWhole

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
  deriving FromJson

def servers (s : String) (o : ReadOptions := {}) : String :=
  match fromString? (Array Server) s o with
  | .ok xs => ", ".intercalate (xs.toList.map fun x => s!"{x.host}:{x.port}{x.tags}{x.note}")
  | .error e => toString e

#guard servers "[{\"host\":\"a\"},{\"port\":1000,\"host\":\"b\",\"tags\":[\"c\"],\"note\":\"d\"}]" =
  "a:80#[]none, b:1000#[c](some d)"
-- a member of no field is an error, unless the type has `@[json_allow_unknown]`
#guard servers "[{\"host\":\"a\",\"x\":[{}]}]" = "line 1, column 14, at [0]: unknown field \"x\""
-- `null` is not absence for an `Option` field either: `note` is a string when it is there
#guard servers "[{\"host\":\"a\",\"note\":null}]" = "line 1, column 21, at [0].note: expected string, found null"
#guard servers "[{\"host\":\"a\",\"port\":\"x\",\"port\":1}]" { repeatedNames := .keepLast } = "a:1#[]none"
#guard servers "[{\"host\":\"a\"},{\"port\":\"x\",\"host\":\"b\"}]" =
  "line 1, column 23, at [1].port: expected number, found string"
#guard servers "[{\"port\":1}]" = "line 1, column 2, at [0]: missing field \"host\""
-- `null` is not absence: the default is not taken
#guard servers "[{\"host\":\"a\",\"port\":null}]" = "line 1, column 21, at [0].port: expected number, found null"
-- By default an integer is read only in plain digits (option `integers`): `1.5`, `1e3`, `1.0` and `-0` are refused.
#guard servers "[{\"host\":\"a\",\"port\":1.5}]" = "line 1, column 21, at [0].port: expected an integer of type Nat in plain digits (option integers)"
#guard servers "[{\"host\":\"a\",\"port\":1e3}]" = "line 1, column 21, at [0].port: expected an integer of type Nat in plain digits (option integers)"
#guard servers "[{\"host\":\"a\",\"port\":1.0}]" = "line 1, column 21, at [0].port: expected an integer of type Nat in plain digits (option integers)"
#guard servers "[{\"host\":\"a\",\"port\":-0}]" = "line 1, column 21, at [0].port: expected an integer of type Nat in plain digits (option integers)"
#guard servers "[{\"host\":\"a\",\"port\":-1}]" = "line 1, column 21, at [0].port: not a value of type Nat"
#guard servers "[{\"host\":\"a\",\"port\":1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000}]" = s!"a:{10 ^ 6000}#[]none"
-- With `integers := .whole` every number whose value is an integer, within `maxZeros`.
#guard servers "[{\"host\":\"a\",\"port\":1.5}]" { integers := .whole } = "line 1, column 21, at [0].port: not a value of type Nat"
#guard servers "[{\"host\":\"a\",\"port\":1.0}]" { integers := .whole } = "a:1#[]none"
#guard servers "[{\"host\":\"a\",\"port\":-0}]" { integers := .whole } = "a:0#[]none"
#guard servers "[{\"host\":\"a\",\"port\":1e5000}]" { integers := .whole } = s!"a:{10 ^ 5000}#[]none"
#guard servers "[{\"host\":\"a\",\"port\":1e5}]" { integers := .whole, maxZeros := some 4 } =
  "line 1, column 21, at [0].port: the integer would need more than 4 zeros after its digits (maxZeros)"

/-- What the functions without an argument for the limit return for the number in `s`. -/
def zeros (s : String) (o : ReadOptions) : String × String × String × String × String :=
  let text {ε α : Type} [ToString ε] [ToString α] : Except ε α → String
    | .ok x => toString x
    | .error e => toString e
  match Doc.parse s o with
  | .ok d => (text (d.root.int?.mapError Doc.Error.locate), text (d.root.nat?.mapError Doc.Error.locate),
      text (d.decode? Nat), text (fromString? Nat s o), text ((Json.parse s o).map (·.write)))
  | .error e => (toString e, "", "", "", "")

-- By default (`integers := .plain`) a number not in plain digits is no integer for any conversion; parsing does not change.
#guard zeros "1e9" {} =
  let e := "line 1, column 1: expected an integer of type Int in plain digits (option integers)"
  let e' := "line 1, column 1: expected an integer of type Nat in plain digits (option integers)"
  (e, e', e', e', "1000000000")
#guard zeros "1000000000" {} = ("1000000000", "1000000000", "1000000000", "1000000000", "1000000000")
-- With `integers := .whole` the option `maxZeros` limits every conversion from a text or a document, and nothing else: parsing,
-- and numbers without conversion.
#guard zeros "1e9" { integers := .whole, maxZeros := some 8 } =
  let e := "line 1, column 1: the integer would need more than 8 zeros after its digits (maxZeros)"
  (e, e, e, e, "1000000000")
#guard zeros "1e9" { integers := .whole, maxZeros := some 9 } =
  ("1000000000", "1000000000", "1000000000", "1000000000", "1000000000")
#guard zeros "1e9" { integers := .whole } = ("1000000000", "1000000000", "1000000000", "1000000000", "1000000000")
#guard (fromString? (Array JsonNumber) "[1e1000000000]" { maxZeros := some 0 }).isOk
-- With a limit, an exponent of any size is refused before a power is computed. Without one, no more than 2^32 - 1 zeros are
-- written out: `Nat.pow` would end the program. So `1e4294967296` is an ordinary error.
#guard zeros "1e4294967296" { integers := .whole, maxZeros := none } =
  let e := "line 1, column 1: the integer would need more than 4294967295 zeros after its digits (maxZeros)"
  (e, e, e, e, "1e+4294967296")
#guard zeros "1e99999999999999999999" { integers := .whole, maxZeros := some 1000 } =
  let e := "line 1, column 1: the integer would need more than 1000 zeros after its digits (maxZeros)"
  (e, e, e, e, "1e+99999999999999999999")
#guard (fromString? Int "-1e99999999999999999999" { integers := .whole, maxZeros := some 1000 }).toOption = none
#guard match (JsonNumber.make false 1 99999999999999999999).toIntUpTo? (some 1000),
    (JsonNumber.make false 1 99999999999999999999).toRatUpTo? (some 1000),
    (JsonNumber.make false 1 (-99999999999999999999)).toRatUpTo? (some 1000) with
  | .error (.tooManyZeros 1000), .error (.tooManyZeros 1000), .error (.tooManyZeros 1000) => true
  | _, _, _ => false
-- For a tree, which has no options, it is an argument.
-- `fromJson?` reads the integers of a tree by value (`integers := .whole`), so `maxZeros` applies.
#guard !(fromJson? Nat (json% 1e9) (maxZeros := some 8)).isOk && (fromJson? Nat (json% 1e9)).isOk
-- Zeros that stand in the text count too: `80` is 8 with one zero.
#guard (zeros "80" { integers := .whole, maxZeros := some 0 }).1 =
  "line 1, column 1: the integer would need more than 0 zeros after its digits (maxZeros)"
#guard (zeros "80" { integers := .whole, maxZeros := some 1 }).1 = "80" && (zeros "808" { integers := .whole, maxZeros := some 0 }).1 = "808"

/-! A budget for the zeros of all numbers together: `decodeWithin?`, `fromStringWithin?` (`node_decode_within`, `typed_within`).
`maxZeros` admits each `1e5000`, but not 1000 of them within a budget of 10000 zeros. -/

/-- The kind and path of a decoding error, or `none`. -/
def budgetError {α : Type} : Except ReadError α → Option (DecodeError.Kind × Array PathSegment)
  | .error (.decode e) => some (e.kind, e.path)
  | _ => none

def manyLarge (k : Nat) : String := "[" ++ ",".intercalate (List.replicate k "1e5000") ++ "]"

-- the third number is the first beyond the budget; nothing is decoded
#guard budgetError (fromStringWithin? (Array Int) (manyLarge 1000) 10000) = some (.expansionBudget 10000, #[.index 2])
#guard (match fromStringWithin? (Array Int) (manyLarge 1000) 10000 with
  | .error e => toString e
  | .ok _ => "") =
    "line 1, column 16, at [2]: the numbers up to here would need more than 10000 zeros after their digits in all (budget)"
-- exactly at the budget: the same as `fromString?`
#guard (fromStringWithin? (Array Int) (manyLarge 2) 10000).toOption == (fromString? (Array Int) (manyLarge 2)).toOption
#guard (fromStringWithin? (Array Int) (manyLarge 2) 10000 { integers := .whole }).toOption == some #[10 ^ 5000, 10 ^ 5000]
#guard budgetError (fromStringWithin? (Array Int) (manyLarge 2) 9999) = some (.expansionBudget 9999, #[.index 1])
-- ordinary numbers need no zeros, except those at their end: `80` needs one
#guard (fromStringWithin? (Array Nat) "[1, 2, 80, 1e1]" 1).toOption == none
#guard (fromStringWithin? (Array Int) "[1, -2, 80, 12]" 1).toOption == some #[1, -2, 80, 12]
#guard budgetError (fromStringWithin? (Array Int) "[1, -2, 80, 12]" 0) = some (.expansionBudget 0, #[.index 2])
-- every number counts, also one that is skipped or read as a `Float`
#guard budgetError (fromStringWithin? ExampleTypes.Single "{\"a\": 1, \"skip\": 1e5000}" 4999) =
  some (.expansionBudget 4999, #[.name "skip"])
#guard budgetError (fromStringWithin? ExampleTypes.Single "{\"a\": 1, \"skip\": 1e5000}" 5000) =
  some (.unknownField "skip", #[])
#guard budgetError (fromStringWithin? (Array Float) "[1e5000]" 4999) = some (.expansionBudget 4999, #[.index 0])
-- the budget is held against before anything is decoded, so it comes before an error of the type
#guard budgetError (fromStringWithin? (Array Int) "[\"x\", 1e5000]" 0) = some (.expansionBudget 0, #[.index 1])
#guard budgetError (fromStringWithin? (Array Int) "[\"x\", 1e5000]" 5000) = some (.wrongType "number" .string, #[.index 0])
-- an error of the text is that of `fromString?`
#guard (match fromStringWithin? Nat "[1e5000" 0 with | .error (.parse _) => true | _ => false)
-- `zeros` adds up the zeros of the numbers in a value, and `decodeWithin?` holds only those of its node against the budget
#guard (Doc.parse "[1e3, 80, 1.5, 12, {\"a\": 1e2}]").toOption.map (·.root.zeros) = some 6
-- a member under a name that is repeated counts too, though the tree keeps only the last (`Content.zeros`)
#guard (Doc.parse "{\"a\": 1e3, \"a\": 1e2}" { repeatedNames := .keepLast }).toOption.map (·.root.zeros) = some 5
#guard (match Doc.parse "{\"a\": [1e5000], \"b\": 7}" with
  | .ok d => match d.root.lookup? #["b"] with
    | some n => (n.decodeWithin? Nat 0).toOption == some 7 && (d.root.decodeWithin? Json 4999).toOption.isNone
    | none => false
  | .error _ => false)
-- By default the limit is 5000: `1e5000` is converted, `1e5001` refused; `none` is no limit.
#guard (zeros "1e5000" { integers := .whole }).1 = toString (10 ^ 5000) && (zeros "-1e5000" { integers := .whole }).1 = toString (-(10 ^ 5000) : Int)
#guard zeros "1e5001" { integers := .whole } =
  let e := "line 1, column 1: the integer would need more than 5000 zeros after its digits (maxZeros)"
  (e, e, e, e, "1e+5001")
#guard (zeros "1e5001" { integers := .whole, maxZeros := none }).1 = toString (10 ^ 5001)
#guard (json% 1e5000).nat? = some (10 ^ 5000) && (json% 1e5001).nat? = none && (json% 1e5001).nat? none = some (10 ^ 5001)
#guard (fromJson? Nat (json% 1e5001)).toOption = none && (fromJson? Nat (json% 1e21)).toOption = some (10 ^ 21)
-- Numbers that fit in a word have at most 18 zeros, so any limit from 18 on gives the same as no limit.
#guard (zeros "100000000000000000" { integers := .whole, maxZeros := some 17 }).1 = "100000000000000000" &&
  (zeros "-100000000000000000" { integers := .whole, maxZeros := some 18 }).2.2.1 = "line 1, column 1: not a value of type Nat" &&
  (zeros "100000000000000000" { integers := .whole, maxZeros := some 16 }).1 =
    "line 1, column 1: the integer would need more than 16 zeros after its digits (maxZeros)"
-- Without a conversion: whether a number is an integer, and how many digits it has before the point.
#guard (JsonNumber.make false 15 (-1)).isInteger = false && (JsonNumber.make false 150 (-1)).isInteger = true
#guard [(1, 3), (125, 0), (5, -2), (5, -1), (15, -1), (0, 7), (12, 99999999999999999999)].map
    (fun (c, x) => (JsonNumber.make false c x).integerDigits) = [4, 3, -1, 0, 1, 0, 100000000000000000001]
#guard (JsonNumber.make false (10 ^ 4000 - 1) 0).integerDigits = 4000 &&
  (JsonNumber.make false (10 ^ 4000) 0).integerDigits = 4001

#guard servers "[{\"host\":\"a\"" = "line 1, column 13: expected ',' or '}', found the end of the text"

def floats (s : String) : String :=
  match fromString? (List Float) s with
  | .ok xs => toString (xs.map Float.toBits)
  | .error e => toString e

#guard floats "[\"Infinity\",\"-\\u0049nfinity\",\"NaN\",0,-0.0,-1e-400,1e400]" =
  toString ([Float.inf, -Float.inf, Float.nan, 0.0, 0.0, -0.0, Float.inf].map Float.toBits)
#guard floats "[1,\"infinity\"]" = "line 1, column 4, at [1]: expected number, found string"

-- `UInt64` and `USize` are read from a number in plain digits; with `integers := .whole` from any number of their range, and with
-- `digitStrings := true` also from the string of its digits. The other integers are read only from a number. (The helper below
-- reads with both settings.)
def uint64 (s : String) (o : ReadOptions := { integers := .whole, digitStrings := true }) : String :=
  match fromString? (List UInt64) s o with
  | .ok xs => toString xs
  | .error e => toString e

#guard uint64 "[18446744073709551615,\"18446744073709551615\",\"0\",\"\\u0031\\u0030\",1e1]" =
  "[18446744073709551615, 18446744073709551615, 0, 10, 10]"
#guard ["", " 1", "1 ", "+1", "-1", "-0", "00", "01", "1.0", "1e1", "1_0", "0x1", "١", "a", "\\ud800", "01" ++ "".pushn '0' 100].all fun s =>
  uint64 s!"[1,\"{s}\"]" = "line 1, column 4, at [1]: expected number, found string"
#guard ["18446744073709551616", "99999999999999999999", "1".pushn '0' 63, "1".pushn '0' 64, "1".pushn '0' 100000].all fun s =>
  uint64 s!"[1,\"{s}\"]" = "line 1, column 4, at [1]: not a value of type UInt64" && uint64 s!"[1,{s}]" = uint64 s!"[1,\"{s}\"]"
#guard uint64 "[18446744073709551615,0]" {} = "[18446744073709551615, 0]"
#guard uint64 "[\"1\"]" {} = "line 1, column 2, at [0]: expected number, found string"
#guard uint64 "[1e1]" {} = "line 1, column 2, at [0]: expected an integer of type UInt64 in plain digits (option integers)"
#guard uint64 "[18446744073709551616]" {} = "line 1, column 2, at [0]: not a value of type UInt64"
#guard uint64 "[null]" = "line 1, column 2, at [0]: expected number, found null"
#guard (fromString? UInt64 "\"\\ud800\"" { loneSurrogates := .onAccess }) matches
  .error (.decode { kind := .wrongType "number" .string, .. })
#guard (fromString? USize "\"4294967295\"" { digitStrings := true }).toOption = some 4294967295 &&
  (fromString? USize "4294967295").toOption = some 4294967295 && !(fromString? USize "\"4294967295\"").isOk &&
  !(fromString? USize "\"4294967295\"" { integers := .whole }).isOk
#guard (fromString? USize s!"\"{USize.size}\"" { digitStrings := true }) matches .error (.decode { kind := .outOfRange "USize", .. })
-- digit strings and the number forms are separate settings: strings in plain digits, numbers by value
#guard uint64 "[\"1\",1e1]" { digitStrings := true } = "line 1, column 6, at [1]: expected an integer of type UInt64 in plain digits (option integers)"
#guard (fromJson? UInt64 (json% "123")).toOption = none && (fromJson? UInt64 (json% 123)).toOption = some 123 &&
  (fromJson? UInt64 (json% 1.5e3)).toOption = some 1500
#guard !(fromString? Nat "\"1\"").isOk && !(fromString? UInt32 "\"1\"").isOk && !(fromString? Int64 "\"1\"").isOk
#guard (do (← Doc.parse "\"1\"" |>.toOption).root.num?.toOption).isNone

-- what the comment on `JsonOk Int` says
#guard toJsonString (1000 : Nat) = "1000" && (fromString? Nat "1000" { integers := .whole, maxZeros := some 2 }).toOption = none &&
  (fromString? Nat "1000" { integers := .whole, maxZeros := some 3 }).isOk
-- An integer is written in plain digits up to `plainZeros` zeros at its end, by default 5000, with an exponent beyond.
#guard toJsonString (10 ^ 21) = "1000000000000000000000" && toJsonString (10 ^ 5000) = "1".pushn '0' 5000 &&
  toJsonString (10 ^ 5001) = "1e+5001" && toJsonString (-7 * 10 ^ 5001 : Int) = "-7e+5001"
#guard toJsonString (10 ^ 20) { plainZeros := some 20 } = "100000000000000000000" &&
  toJsonString (10 ^ 21) { plainZeros := some 20 } = "1e+21" && toJsonString (1000 : Nat) { plainZeros := some 0 } = "1e+3" &&
  toJsonString (1234 : Nat) { plainZeros := some 0 } = "1234" && toJsonString (10 ^ 5001) { plainZeros := none } = "1".pushn '0' 5001
#guard (json% [1e3, 1.5e30, 1e-7, 12e5001]).write { plainZeros := some 2 } = "[1e+3,1.5e+30,1e-7,1.2e+5002]"
-- Each setting gives one form for each number: the text is read back as the same number, with the setting of the writer as
-- the limit of the reader with `integers := .whole`.
#guard [some 0, some 20, some 5000, none].all fun z => [0, 7, 1000, 10 ^ 21, 123 * 10 ^ 4000].all fun n : Nat =>
  (fromString? Nat (toJsonString n { plainZeros := z }) { integers := .whole, maxZeros := none }).toOption == some n

/-! ## A reader that leaves its node

`impossible` is the error if a reader written by hand, inside a recursive type, asks for a value outside. -/

structure OfRoot (α : Type) where
  x : α

instance {α : Type} [FromJson α] : FromJson (OfRoot α) where
  read {d} _ := (FromJson.read d.root).map .mk

inductive Loop where
  | stop
  | more : OfRoot Loop → Loop
  deriving FromJson

#guard (fromString? Loop "\"stop\"").isOk
#guard (fromString? Loop "{\"more\":1}") matches .error (.decode { kind := .impossible, .. })

/-! ## Nodes -/

def at? (s : String) (path : Array PathSegment) : Option String := do
  let d ← (Doc.parse s).toOption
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
#guard twoWays "{\"port\":81}" = ("line 1, column 1: missing field \"host\"", true)
#guard twoWays "{\"host\":\"a\",\n \"port\":\"b\"}" = ("line 2, column 9, at port: expected number, found string", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" = ("a 82 none", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .keepFirst = ("a 81 none", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .keepAll = ("line 1, column 23: repeated name \"port\"", true)
#guard twoWays "{\"port\":81,\"host\":\"a\",\"port\":82}" .reject = ("line 1, column 23: repeated name \"port\"", true)
#guard twoWays "{\"port\":\"b\",\"host\":1}" = ("line 1, column 20, at host: expected string, found number", true)
#guard twoWays "[]" = ("line 1, column 1: expected object, found array", true)

/-! ## Derived readers: the types of `ExampleTypes.lean` -/

open ExampleTypes

deriving instance Repr for NoField, NoFieldLenient, Single, SingleLenient, Optional, OptionalNull, Inner, Defaults, Named, Known, KnownMore, KnownMost,
  Pair, Labelled, Color, Outcome, OnlyArguments, Person, Expr, Around, Rose, Wide20, Wide50

/-- The data read from `s`, in short form, or the error. -/
def read (α : Type) [FromJson α] [Repr α] (s : String) (o : ReadOptions := {}) : String :=
  match fromString? α s o with
  | .ok x => ((((reprPrec x 0).pretty 100000).replace "JsonLib.ExampleTypes." "").replace "\n" " ").replace "  " " "
  | .error e => toString e

#guard read NoField "{}" = "{ }"
#guard read NoField "[]" = "line 1, column 1: expected object, found array"
#guard read NoField "{\"a\":1}" = "line 1, column 2: unknown field \"a\""
#guard read NoFieldLenient "{\"a\":1}" = "{ }"
#guard read Single "{\"a\":1}" = "{ a := 1 }"
#guard read Single "{}" = "line 1, column 1: missing field \"a\""
#guard read Single "{\"b\":[],\"a\":1}" = "line 1, column 2: unknown field \"b\""
#guard read SingleLenient "{\"b\":[],\"a\":1}" = "{ a := 1 }"
#guard read Inner "{\"one\":{\"a\":1},\"ones\":[[\"x\",{\"a\":2}]],\"no\":{}}" =
  "{ one := { a := 1 }, ones := #[(\"x\", { a := 2 })], no := some { } }"
#guard read Inner "{\"one\":{\"a\":1},\"ones\":[[\"x\",{\"a\":2}],[\"y\",{\"a\":\"z\"}]]}" =
  "line 1, column 48, at ones[1][1].a: expected number, found string"

-- defaults that depend on other fields, and inherited fields
#guard read Defaults "{}" = "{ c := 3, a := 1, b := 2 }"
#guard read Defaults "{\"a\":5}" = "{ c := 7, a := 5, b := 6 }"
#guard read Defaults "{\"b\":5}" = "{ c := 6, a := 1, b := 5 }"
#guard (fromString? Both "{\"z\":1}").toOption.map (fun b => (b.x, b.y, b.z, b.w)) = some (2, 3, 1, 3)
#guard (fromString? Both "{\"z\":1,\"X\":7,\"w\":4}").toOption.map (fun b => (b.x, b.y, b.z, b.w)) = some (7, 4, 1, 4)

-- other names in JSON, escaped or not in the text
#guard read Named "{\"type\":\"t\",\"a\\\"b\\\\\\u00e9\\n\":1,\"\":2,\"large\":true}" =
  "{ kind := \"t\", quoted := 1, empty := 2, large? := true }"
#guard read Named "{\"type\":\"t\",\"large?\":true}" = "line 1, column 13: unknown field \"large?\""
#guard read Named "{\"t\\u0079pe\":\"t\"}" = "{ kind := \"t\", quoted := 0, empty := 0, large? := false }"
#guard read Named "{}" = "line 1, column 1: missing field \"type\""
#guard read Named "{\"kind\":\"t\"}" = "line 1, column 2: unknown field \"kind\""

-- unknown names; a lone surrogate is equal to no string, unless it is replaced
#guard read Known "{\"a\":1,\"\uFFFD\":2}" = "{ a := 1, b := 2 }"
#guard read Known "{\"a\":1,\"c\":{}}" = "line 1, column 8: unknown field \"c\""
#guard read Known "{\"a\":1,\"\\ud800\":2}" = "line 1, column 8: unknown field \"�\""
#guard read Known "{\"a\":1,\"\\ud800\":2}" { loneSurrogates := .replace } = "{ a := 1, b := 2 }"
#guard read KnownMore "{\"a\":1,\"d\":2}" = "line 1, column 8: unknown field \"d\""
#guard read KnownMost "{\"a\":1,\"d\":2}" = "line 1, column 8: unknown field \"d\""
#guard (fromString? KnownMost "{\"a\":1,\"c\":2}").toOption.map (fun x => (x.a, x.b, x.c)) = some (1, 0, 2)
#guard read SingleLenient "{\"a\":1,\"\\ud800\":2}" = "{ a := 1 }"

-- parameters
#guard read (Pair Nat (Pair Bool String)) "{\"fst\":1,\"snd\":{\"fst\":true}}" =
  "{ fst := 1, snd := some { fst := true, snd := none, size := 2 }, size := 2 }"
#guard read (Labelled 7 String) "{\"value\":\"a\"}" = "{ label := 7, value := \"a\" }"

-- repeated names
def twice := "{\"a\":1,\"a\":2}"
#guard read Single twice = "line 1, column 8: repeated name \"a\""
#guard read Single twice { repeatedNames := .keepLast } = "{ a := 2 }"
#guard read Single twice { repeatedNames := .keepFirst } = "{ a := 1 }"
#guard read Single twice { repeatedNames := .keepAll } = "line 1, column 8: repeated name \"a\""
#guard read Single twice { repeatedNames := .reject } = "line 1, column 8: repeated name \"a\""
#guard read Single "{\"a\":\"x\",\"a\":2}" { repeatedNames := .keepLast } = "{ a := 2 }"
-- a repeated name of no field is skipped with the rest of its members, in a type with `@[json_allow_unknown]`
#guard read SingleLenient "{\"b\":1,\"b\":2,\"a\":3}" { repeatedNames := .keepAll } = "{ a := 3 }"
-- A name in a path stands in quotation marks if it is empty or could be taken for something else.
#guard read (Std.TreeMap String (Std.TreeMap String Nat)) "{\"\":{\"a\":1.5}}" = "line 1, column 10, at \"\".a: expected an integer of type Nat in plain digits (option integers)"
#guard read (Std.TreeMap String (Std.TreeMap String Nat)) "{\"a.b\":{\"c\":1.5}}" =
  "line 1, column 13, at \"a.b\".c: expected an integer of type Nat in plain digits (option integers)"
#guard describePath #[.index 0, .name "", .index 1, .name "a b", .name "x\"", .name "é-1", .name "[0]", .name "\n"] =
  "[0].\"\"[1].\"a b\".\"x\\\"\".é-1.\"[0]\".\"\\n\""
#guard read (Outcome Nat) "{\"later\":1,\"later\":2}" { repeatedNames := .keepLast } = "Outcome.later (some 2)"
#guard read (Outcome Nat) "{\"later\":1,\"later\":2}" { repeatedNames := .keepAll } =
  "line 1, column 12: repeated name \"later\""

-- constructors
#guard read Color "\"gr\\u0065en\"" = "Color.green"
#guard read Color "\"grey\"" = "line 1, column 1: unknown constructor \"grey\", expected one of \"red\", \"green\", \"blue\""
#guard read Color "{\"red\":[]}" = "line 1, column 2: constructor \"red\" has no arguments"
#guard read (Outcome Nat) "\"\\n\"" = "Outcome.none"
#guard read (Outcome Nat) "{\"Ok\":{\"the value\":3}}" = "Outcome.ok 3 1"
#guard read (Outcome Nat) "{\"error\":[\"a\",2]}" = "Outcome.error \"a\" 2"
#guard read (Outcome Nat) "{\"error\":[\"a\"]}" = "line 1, column 10, at error: expected 2 elements, found 1"
#guard read (Outcome Nat) "{\"error\":[\"a\",\"b\"]}" = "line 1, column 15, at error[1]: expected number, found string"
#guard read (Outcome Nat) "{\"later\":null}" = "Outcome.later none"
#guard read (Outcome Nat) "{\"Ok\":{\"the value\":3},\"later\":null}" = "line 1, column 1: expected an object with one name"
#guard read (Outcome Nat) "{}" = "line 1, column 1: expected an object with one name"
#guard read (Outcome Nat) "{\"ok\":1}" = "line 1, column 2: unknown constructor \"ok\", expected one of \"\\n\", \"Ok\", \"error\", \"later\""
#guard read (Outcome Nat) "1" = "line 1, column 1: expected string or object, found number"
#guard read OnlyArguments "{\"a\":{\"n\":1,\"m\":2}}" = "line 1, column 13, at a: unknown field \"m\""
#guard read (Outcome Nat) "\"Ok\"" = "line 1, column 1: constructor \"Ok\" needs arguments"
#guard read (Outcome Nat) "{\"\\n\":{}}" = "line 1, column 2: constructor \"\\n\" has no arguments"
#guard read Color "{}" = "line 1, column 1: expected string, found object"
#guard read Color "[{}]" = "line 1, column 1: expected string, found array"
#guard read OnlyArguments "{\"b\":1}" = "OnlyArguments.b 1"
#guard read OnlyArguments "\"a\"" = "line 1, column 1: constructor \"a\" needs arguments"

-- recursive types
#guard read Person "{\"name\":\"a\",\"boss\":{\"name\":\"b\"},\"team\":[[\"x\",{\"name\":\"c\"}]]}" =
  "{ name := \"a\", boss := some { name := \"b\", boss := none, team := [] }, \
  team := [(\"x\", { name := \"c\", boss := none, team := [] })] }"
-- a field of an `Option` type is `none` if its member is not there; `null` is not a person
#guard read Person "{\"name\":\"a\",\"boss\":{\"name\":\"b\",\"boss\":null}}" =
  "line 1, column 39, at boss.boss: expected object, found null"
#guard read Person "{\"name\":\"a\",\"team\":[[\"x\",{\"name\":\"c\",\"boss\":{}}]]}" =
  "line 1, column 45, at team[0][1].boss: missing field \"name\""
#guard read Expr "{\"add\":[{\"neg\":{\"lit\":1}},{\"call\":{\"f\":\"g\",\"args\":[\"zero\"]}}]}" =
  "Expr.add (Expr.neg (Expr.lit 1)) (Expr.call \"g\" #[Expr.zero])"
#guard read Expr "{\"add\":[\"zero\",{\"neg\":{\"lit\":-1}}]}" =
  "line 1, column 30, at add[1].neg.lit: not a value of type Nat"
#guard read Around "{\"result\":{\"Ok\":{\"the value\":{\"pair\":{\"p\":{\"fst\":\"stop\"}}}}}}" =
  "Around.result (Outcome.ok (Around.pair { fst := Around.stop, snd := none, size := 2 }) 1)"
#guard read (Rose Nat) "{\"rose\":{\"value\":1,\"children\":[{\"rose\":{\"value\":2,\"children\":[]}}]}}" =
  "Rose.rose 1 [Rose.rose 2 []]"
#guard (fromString? Expr (String.join (List.replicate 1000 "{\"neg\":") ++ "\"zero\"" ++ "".pushn '}' 1000)).isOk

-- private parts
#guard (hidden "{\"a\":1}").toOption = some (1, none)
#guard (fromString? HiddenMaker "{\"a\":4}").toOption.map (·.value) = some 4
#guard (fromString? HiddenField "{\"b\":4}").toOption.map (·.sum) = some 7
#guard (fromString? HiddenConstructor "{\"node\":{\"c\":[\"leaf\"],\"v\":{\"a\":1}}}").isOk

-- many fields
/-- An object for `Wide20` or `Wide50`, the fields in reverse order. -/
def wide (n : Nat) : String :=
  "{" ++ ",".intercalate ((List.range n).reverse.map fun i => s!"\"f{i}\":{#[toString i, "0", "\"s\"", "true", "[1]"][i % 5]!}") ++ "}"
#guard (fromString? Wide20 (wide 20)).toOption.map (fun w => (w.f0, w.f15, w.f16, w.f19)) = some (0, 15, 0, #[1])
-- an error in a later part of the reader
#guard (match fromString? Wide20 ((wide 20).replace "\"f15\":15" "\n \"f15\":true") with | .ok _ => "" | .error e => toString e) =
  "line 2, column 8, at f15: expected number, found Boolean"
#guard (fromString? Wide50 (wide 50)).toOption.map (fun w => (w.f0, w.f45, w.f47, w.f49)) = some (0, 45, some "s", #[1])
#guard read Wide50 (wide 49) = read Wide50 ((wide 49).replace "\"f1\":0," "\"f1\":0,\"f49\":[],")
#guard read Wide50 (wide 45) = "line 1, column 1: missing field \"f45\""

-- the reader from the text, which reads without the index: it has to read these, not give up. The members come in the order in
-- which the fields are read: a field whose default depends on later fields after them.
/-- Whether the reader from the text of `α` reads `s`, rather than giving up. -/
def fromText? (α : Type) [FromJson α] (s : String) : Bool :=
  match (FromJson.fromText (α := α)).text {} s.toUTF8 0 with
  | .ok _ _ => true
  | .fail => false
#guard fromText? Defaults "{}"
#guard fromText? Defaults "{ \n }"
#guard fromText? Defaults "{\"a\":2, \"c\":3}"
#guard fromText? Both "{\"z\":1,\"X\":7,\"w\":4,\"y\":4}"
-- under the default `repeatedNames := .reject` the reader from the text gives up on an unknown member, which might repeat a
-- name, and the reader from the index reads it
#guard !fromText? SingleLenient "{\"a\":1,\"other\":{\"X\":[true]}}"
#guard (fromString? (α := SingleLenient) "{\"a\":1,\"other\":{\"X\":[true]}}").isOk
#guard fromText? KnownMore "{\"a\":1,\"c\":2}"
#guard fromText? (Pair Nat (Pair Bool String)) "{\"fst\":1,\"snd\":{\"fst\":true,\"snd\":\"s\"}}"
#guard fromText? Wide20 "{\"f0\":0,\"f3\":true,\"f5\":5,\"f8\":false,\"f10\":10,\"f13\":true,\"f15\":15,\"f18\":false}"
#guard fromText? Named "{\"type\":\"t\"}"
-- it gives up on members out of order, unknown members of a type without `@[json_allow_unknown]` and names with escapes
#guard !fromText? Defaults "{\"b\":2,\"a\":1}"
#guard !fromText? KnownMore "{\"a\":1,\"d\":2}"
#guard !fromText? Single "{\"a\":1,\"other\":{\"X\":[true]}}"
#guard !fromText? Single "{\"\\u0061\":1}"
#guard !fromText? Named "{\"type\":\"t\",\"a\\\"b\\\\é\\n\":1}"

-- types with alternatives: a constructor without arguments is a string, one with arguments an object with one member
inductive Act where
  | stop
  | view (page : String) (referrer : Option String) (seconds : Float)
  | code : Nat → Act
  | pair : Nat → String → Act
  | pause
  deriving FromJson
inductive Hue where
  | red | green | blue
  deriving FromJson
#guard fromText? Act "\"stop\"" && fromText? Act " \"pause\" " && fromText? Hue "\"blue\""
#guard fromText? Act "{\"view\":{\"page\":\"p\",\"seconds\":1.5}}" && fromText? Act "{ \"code\" : 5 }"
#guard (match fromString? Act "{\"view\":{\"page\":\"p\",\"seconds\":1.5}}" with
  | .ok (.view p r s) => p == "p" && r == none && s == 1.5 | _ => false)
-- it gives up on other names, a second member, several arguments without names, and members out of order
#guard !fromText? Act "\"other\"" && !fromText? Act "{\"code\":5,\"stop\":1}" && !fromText? Act "{\"pair\":[5,\"s\"]}"
#guard !fromText? Act "{\"view\":{\"seconds\":1.5,\"page\":\"p\"}}" && !fromText? Hue "\"r\\u0065d\""
#guard (match fromString? Act "{\"pair\":[5,\"s\"]}" with | .ok (.pair 5 "s") => true | _ => false)

/-! ## Writing -/

def rewrite (s : String) (o : WriteOptions := {}) : String :=
  match Json.parse s with
  | .ok j => j.write o
  | .error e => toString e

#guard rewrite " { \"a\" : [ 1 , 2.50 , { } ] , \"b\" : \"\\u00e9\\/\\u0001\\n\\\"\" } " =
  "{\"a\":[1,2.5,{}],\"b\":\"é/\\u0001\\n\\\"\"}"
#guard rewrite "{\"a\":[1,[]],\"b\":{\"é😀\":null}}" { layout := .indent, asciiOnly := true } =
  "{\n  \"a\": [\n    1,\n    []\n  ],\n  \"b\": {\n    \"\\u00e9\\ud83d\\ude00\": null\n  }\n}"
#guard rewrite "[1e20,1e21,1.5e30,0.000001,0.0000001,0.000000123,-0,-1.50,65.613616999999977,1e-1000000000,2e5001]" =
  "[100000000000000000000,1000000000000000000000,1500000000000000000000000000000,0.000001,1e-7,1.23e-7,0,-1.5,65.613616999999977,\
  1e-1000000000,2e+5001]"
-- Numbers of more than 18 digits are converted by halves.
#guard [17, 18, 19, 36, 37, 300, 1000].all fun k => [10 ^ k - 1, 10 ^ k, 10 ^ k + 1, 7 ^ k].all fun n =>
  (Json.num (.ofInt n)).write == n.repr
-- More names than values, and more values than names.
#guard (Json.obj ⟨#["a", "b"], by decide⟩ #[.null]).write = "{\"a\":null}"
#guard (Json.obj ⟨#["a"], by decide⟩ #[.null, .null]).write { layout := .indent 1 } = "{\n \"a\": null\n}"

/-! ## Typed writing -/

-- The text is that of Python's `repr`, up to the form of the exponent.
#guard toJsonString [0.1, -2.5, 100.0, 1e21, 1e22, 5e-324, 2.0 ^ (-44), 0.1 + 0.2, 1.0 / 3.0] =
  "[0.1,-2.5,100,1000000000000000000000,10000000000000000000000,5e-324,5.684341886080802e-14,0.30000000000000004,\
  0.3333333333333333]"
#guard toJsonString 1.7976931348623157e308 = "17976931348623157".pushn '0' 292 &&
  toJsonString 1.7976931348623157e308 { plainZeros := some 20 } = "1.7976931348623157e+308"
#guard toJsonString [9007199254740993.0, 5e-324, -0.0, 0.0, Float.inf, -Float.inf, Float.nan] =
  "[9007199254740992,5e-324,0,0,\"Infinity\",\"-Infinity\",\"NaN\"]"
#guard toJsonString #[(some "a\n", [(1 : Nat), 20]), (none, [])] = "[[\"a\\n\",[1,20]],[null,[]]]"
#guard toJsonString ((), (255 : UInt8), (-128 : Int8), true) = "[{},[255,[-128,true]]]"
-- Every power of two, up and down from 1.
#guard (List.range 2098).all fun k =>
  let x := Float.scaleB 1.0 (k - 1074)
  match fromString? Float (toJsonString x) with
  | .ok y => y.toBits == x.toBits
  | .error _ => false
#guard match fromString? UInt8 "256", fromString? Int8 "-128", fromString? Unit "{}", fromString? Unit "{\"a\":1}" with
  | .error e, .ok i, .ok (), .error e' => toString e = "line 1, column 1: not a value of type UInt8" && i = -128 &&
    toString e' = "line 1, column 2: unknown field \"a\""
  | _, _, _, _ => false

/-! ## Derived writers -/

section
open ExampleTypes

#guard toJsonString ({} : NoField) = "{}"
-- a field of an `Option` type that is `none` is left out
#guard toJsonString (⟨⟨1⟩, #[("a", ⟨2⟩)], none⟩ : Inner) = "{\"one\":{\"a\":1},\"ones\":[[\"a\",{\"a\":2}]]}"
-- in the order of the declaration, whatever the defaults depend on
#guard toJsonString ({} : Defaults) = "{\"c\":3,\"a\":1,\"b\":2}"
#guard toJsonString ({ kind := "x" } : Named) = "{\"type\":\"x\",\"a\\\"b\\\\é\\n\":0,\"\":0,\"large\":false}"
-- `some x` is written as `x`; for `Option (Option α)`, `some none` is `null`
#guard toJsonString ({ a? := none, d := none, e := none } : Optional) = "{}"
#guard toJsonString ({ a? := none, d := none, e := some none } : Optional) = "{\"e\":null}"
#guard toJsonString ({ a? := some 1, b? := some #[], d := some 1, e := some (some 2) } : Optional) =
  "{\"a\":1,\"b\":[],\"d\":1,\"e\":2}"
#guard read Optional "{}" = "{ a? := none, b? := none, d := none, e := none }"
#guard read Optional "{\"e\":null}" = "{ a? := none, b? := none, d := none, e := some none }"
#guard read Optional "{\"d\":null}" = "line 1, column 6, at d: expected number, found null"
-- with `@[json_null_as_none]`, the form of Lean core: `null` is `none` too, an absent member takes the default, and `none` is
-- written as `null`, except in a field with a question mark and no default other than `none`, which is left out
#guard toJsonString ({ a? := none, d := none } : OptionalNull) = "{\"c\":7,\"d\":null}"
#guard toJsonString ({ a? := none, c? := none, d := none } : OptionalNull) = "{\"c\":null,\"d\":null}"
#guard read OptionalNull "{\"d\":null}" = "{ a? := none, c? := some 7, d := none }"
#guard read OptionalNull "{\"c\":null}" = "{ a? := none, c? := none, d := none }"
#guard toJsonString #[OptionalArgs.one none, .one (some 1), .more 1 none none none 2, .more 1 (some #[]) (some 3) (some (some 4)) 6,
    .more 1 none none (some none) 2, .given none, .given (some 1), .plain none 1, .plain (some 2) 3] =
  "[{\"one\":{}},{\"one\":{\"o?\":1}},{\"more\":{\"a\":1,\"f?\":2}},{\"more\":{\"a\":1,\"b?\":[],\"d\":3,\"e\":4,\"f?\":6}}," ++
    "{\"more\":{\"a\":1,\"e\":null,\"f?\":2}},{\"given\":{}},{\"given\":{\"y?\":1}},{\"plain\":[null,1]},{\"plain\":[2,3]}]"
#guard (fromString? OptionalArgs "{\"one\":{\"o?\":1}}").toOption = some (.one (some 1))
#guard (fromString? OptionalArgs "{\"one\":{}}").toOption = some (.one none)
#guard (fromString? OptionalArgs "{\"more\":{\"a\":1,\"e\":null,\"f?\":2}}").toOption = some (.more 1 none none (some none) 2)
#guard read OptionalArgs "{\"more\":{\"a\":1,\"d\":null,\"f?\":2}}" = "line 1, column 20, at more.d: expected number, found null"
-- arguments without names are elements of an array, where `null` is `none`
#guard (fromString? OptionalArgs "{\"plain\":[null,1]}").toOption = some (.plain none 1)
#guard toJsonString #[OptionalArgsNull.more 1 none none none, .more 1 (some 7) (some 2) (some 1)] =
  "[{\"more\":{\"a\":1,\"c?\":null,\"d\":null,\"e?\":null}},{\"more\":{\"a\":1,\"c?\":7,\"d\":2,\"e?\":1}}]"
#guard (fromString? OptionalArgsNull "{\"more\":{\"a\":1,\"d\":null}}").toOption = some (.more 1 (some 7) none (some 1))
#guard (fromString? OptionalArgsNull "{\"more\":{\"a\":1,\"c?\":null,\"d\":2}}").toOption = some (.more 1 none (some 2) (some 1))
-- for an argument of a constructor the name without the question mark is an unknown one
#guard read OptionalArgs "{\"one\":{\"o\":1}}" = "line 1, column 9, at one: unknown field \"o\""
#guard toJsonString ({ z := 1 } : Both) = "{\"X\":2,\"y\":3,\"z\":1,\"w\":3}"
#guard toJsonString #[Color.red, .blue] = "[\"red\",\"blue\"]"
#guard toJsonString #[Outcome.none, .ok true, .error "e" 3, .later none] =
  "[\"\\n\",{\"Ok\":{\"the value\":true,\"weight\":1}},{\"error\":[\"e\",3]},{\"later\":null}]"
#guard toJsonString ({ name := "a", boss := some { name := "b", boss := none } } : Person) =
  "{\"name\":\"a\",\"boss\":{\"name\":\"b\",\"team\":[]},\"team\":[]}"
#guard toJsonString (Expr.add (.lit 1) (.call "f" #[.zero, .neg .zero])) =
  "{\"add\":[{\"lit\":1},{\"call\":{\"f\":\"f\",\"args\":[\"zero\",{\"neg\":\"zero\"}]}}]}"
#guard toJsonString (Around.result (.ok (.pair { fst := .stop, snd := some 1 }))) =
  "{\"result\":{\"Ok\":{\"the value\":{\"pair\":{\"p\":{\"fst\":\"stop\",\"snd\":1,\"size\":2}}},\"weight\":1}}}"
#guard hiddenText 1 none = "{\"a\":1}" && hiddenText 1 (some 2) = "{\"a\":1,\"b\":2}"
-- the text without a tree is that of the tree
#guard (toJson (Rose.rose 1 [.rose 2 [], .rose 3 []])).write = toJsonString (Rose.rose 1 [.rose 2 [], .rose 3 []])
#guard (fromString? Optional (toJsonString ({ a? := none, d := none, e := some none } : Optional))).toOption =
  some { a? := none, d := none, e := some none }
end

/-! ## Equality -/

def same (s s' : String) : Bool :=
  match Json.parse s, Json.parse s' with
  | .ok a, .ok b => a == b && hash a == hash b
  | _, _ => false

def object (ks : List Nat) : String := "{" ++ ",".intercalate (ks.map fun k => s!"\"{k}\":[{k}]") ++ "}"

#guard same "{\"a\":1,\"b\":[1.0,{\"c\":2,\"d\":3}]}" "{\"b\":[1,{\"d\":3,\"c\":2}],\"a\":1}"
#guard !same "[1,2]" "[2,1]" && !same "[1]" "[1,1]" && !same "{\"a\":1}" "{\"b\":1}" && !same "{\"a\":1}" "{}"
-- different hashes, not only different values
#guard (([Json.null, .bool true, .bool false, .arr #[], Json.mkObj [], .arr #[.null], .num 0, .str ""].map hash).eraseDups).length = 8
#guard same (object (List.range 40)) (object (List.range 40).reverse)
#guard !same (object (List.range 40)) (object ((List.range 39).reverse ++ [40]))

-- The order of members is that of the first occurrences of their names, whichever is kept.
#guard (tree "{\"b\":1,\"a\":{\"y\":1,\"x\":2,\"y\":3},\"b\":2}" { repeatedNames := .keepLast }) = tree "{\"b\":2,\"a\":{\"y\":3,\"x\":2}}"
#guard (tree "{\"b\":1,\"a\":0,\"b\":2}" { repeatedNames := .keepFirst }) = tree "{\"b\":1,\"a\":0}"

/-! ## Canonical text -/

def canonical (s : String) : String :=
  match Json.parse s with
  | .ok j => match j.writeCanonical with
    | .ok s => s
    | .error e => toString e
  | .error e => toString e

-- RFC 8785, §3.2.2 (the number 333333333.33333329 there is not a shortest form) and §3.2.3.
#guard canonical ("{ \"numbers\": [333333333.3333333, 1E30, 4.50, 2e-3, 0.000000000000000000000000001],\n" ++
    "\"string\": \"\\u20ac$\\u000F\\u000aA'\\u0042\\u0022\\u005c\\\\\\\"\\/\", \"literals\": [null, true, false] }") =
  "{\"literals\":[null,true,false],\"numbers\":[333333333.3333333,1e+30,4.5,0.002,1e-27]," ++
    "\"string\":\"€$\\u000f\\nA'B\\\"\\\\\\\\\\\"/\"}"
#guard canonical "{\"\\u20ac\":1,\"\\r\":2,\"\\ufb33\":3,\"1\":4,\"\\ud83d\\ude00\":5,\"\\u0080\":6,\"\\u00f6\":7}" =
  "{\"\\r\":2,\"1\":4,\"\u0080\":6,\"ö\":7,\"€\":1,\"😀\":5,\"\ufb33\":3}"
#guard canonical "[1e20,1e21,123456789012345680000,1234567890123456800000,0.000001,0.0000001,-0]" =
  "[100000000000000000000,1e+21,123456789012345680000,1.2345678901234568e+21,0.000001,1e-7,0]"
#guard canonical "{\"a\":[1,{\"b\":[65.613616999999977]}]}" =
  "a[1].b[0]: the number is not the shortest form of a floating-point number"

-- RFC 8785, §3.2.3, at the boundary of the Basic Multilingual Plane. U+10000 is the code units 0xD800 0xDC00 in UTF-16, so
-- it comes before U+E000 and U+FFFD, although its scalar value and its UTF-8 bytes are larger. The same for U+10FFFF
-- (0xDBFF 0xDFFF) and U+FFFF.
#guard canonical "{\"\\ue000\":1,\"\\ufffd\":2,\"\\ud800\\udc00\":3}" = "{\"𐀀\":3,\"\uE000\":1,\"\uFFFD\":2}"
#guard canonical "{\"\\uffff\":1,\"\\udbff\\udfff\":2}" = "{\"􏿿\":2,\"\uFFFF\":1}"

-- The canonical writer takes exactly the numbers that are the shortest form of a float, and does not round. The ordinary
-- writer writes 2^53 + 1 unchanged; the canonical writer refuses it, since its float, 2^53, is written 9007199254740992. A
-- program that turns every number into a float first would write 9007199254740992 for both.
#guard (Json.parse "9007199254740993").toOption.map (·.write) = some "9007199254740993"
#guard (canonical "9007199254740993").endsWith "the number is not the shortest form of a floating-point number"
#guard canonical "9007199254740992" = "9007199254740992"

/-! ## From bytes to the canonical text

With the default options two members with the same name are refused, and names are compared after their escapes are
decoded, so `{"a":true,"\u0061":false}` is refused. The strict options refuse it too, a lone surrogate, and a byte order mark,
before a tree is built. When reading and writing both succeed, the text is the canonical
form of the bytes (`Json.canonicalizes`, in `Rfc8785.lean`). -/

def strictCanonical (bs : ByteArray) : Except String String :=
  match Json.parseBytes bs { repeatedNames := .reject, loneSurrogates := .reject } with
  | .error e => .error s!"read: {e}"
  | .ok j => j.writeCanonical.mapError fun e => s!"write: {e}"

def isReadError : Except String String → Bool
  | .error e => e.startsWith "read: "
  | .ok _ => false

#guard canonical "{\"a\":true,\"\\u0061\":false}" = "line 1, column 11: repeated name \"a\""
#guard isReadError (strictCanonical "{\"a\":true,\"\\u0061\":false}".toUTF8)
#guard isReadError (strictCanonical "{\"\\ud800\":1}".toUTF8)
#guard isReadError (strictCanonical "[\"\\udc00\"]".toUTF8)
#guard isReadError (strictCanonical (ByteArray.mk #[0xEF, 0xBB, 0xBF] ++ "1".toUTF8))
#guard (strictCanonical "{\"b\":[1,2.50],\"\\u0061\":\"\\u20ac\"}".toUTF8).toOption = some "{\"a\":\"€\",\"b\":[1,2.5]}"
#guard (strictCanonical "{ \"b\" : 2.0, \"a\" : 1 }".toUTF8).toOption = some "{\"a\":1,\"b\":2}"
-- A number outside the domain is an error of the writer, not of the reader.
#guard match strictCanonical "[9007199254740993]".toUTF8 with
  | .error e => e.startsWith "write: " | .ok _ => false

/-! ## Nodes cannot be made by hand -/

/-- error: Invalid `⟨...⟩` notation: Constructor for `JsonLib.Doc.Node` is marked as private -/
#guard_msgs in example (d : Doc) : d.Node := ⟨3⟩

#guard (Doc.parse "[\"a\", 12]").toOption.map (fun d => (List.range 8).map fun p => (d.node? p).map (·.kind)) =
  some [some .array, none, some .string, none, some .number, none, none, none]

/-! ## The examples of RFC 6901

Section 5 of the RFC evaluates twelve pointers in one document; they are checked here, with some that find nothing. -/

private def rfcDoc : Json := json% {"foo": ["bar", "baz"], "": 0, "a/b": 1, "c%d": 2, "e^f": 3, "g|h": 4, "i\\j": 5, "k\"l": 6, " ": 7, "m~n": 8}

private def pointTo (s : String) : Option Json := (Pointer.parse? s).bind rfcDoc.atPointer?

#guard pointTo "" == some rfcDoc
#guard pointTo "/foo" == some (json% ["bar", "baz"])
#guard pointTo "/foo/0" == some (json% "bar")
#guard pointTo "/" == some (json% 0)
#guard pointTo "/a~1b" == some (json% 1)
#guard pointTo "/c%d" == some (json% 2)
#guard pointTo "/e^f" == some (json% 3)
#guard pointTo "/g|h" == some (json% 4)
#guard pointTo "/i\\j" == some (json% 5)
#guard pointTo "/k\"l" == some (json% 6)
#guard pointTo "/ " == some (json% 7)
#guard pointTo "/m~0n" == some (json% 8)
#guard pointTo "/foo/01" == none
#guard pointTo "/foo/-" == none
#guard pointTo "/foo/2" == none
#guard pointTo "foo" == none
#guard pointTo "/a~2b" == none
#guard (Pointer.parse? "/m~0n/a~1b").map toString == some "/m~0n/a~1b"

private def rfcText : String := rfcDoc.write
#guard match Doc.parse rfcText with
  | .ok d => match Pointer.parse? "/foo/1" with
    | some p => match d.root.atPointer? p with
      | .ok (some n) => n.str?.toOption == some "baz"
      | _ => false
    | none => false
  | .error _ => false

/-- What `/a` finds in `{"a": 1, "a": 2}` under the option for repeated names. -/
private def repeatedAt (r : RepeatedNames) : String :=
  match Doc.parse "{\"a\": 1, \"a\": 2}" { repeatedNames := r } with
  | .ok d => match d.root.atPointer? ⟨#["a"]⟩ with
    | .ok (some n) => match n.nat? with | .ok k => toString k | .error _ => "not a number"
    | .ok none => "none"
    | .error _ => "error"
  | .error _ => "no document"

#guard repeatedAt .keepAll = "error"
#guard repeatedAt .keepFirst = "1"
#guard repeatedAt .keepLast = "2"
#guard (Json.null).atPointer? Pointer.root == some .null && toString Pointer.root == ""

/-! ## The examples of RFC 7396 (JSON Merge Patch): appendix A, section 3, and the order of the members -/

private def merged (target patch : Json) : String := (target.mergePatch patch).write

#guard merged (json% {"a":"b"}) (json% {"a":"c"}) == "{\"a\":\"c\"}"
#guard merged (json% {"a":"b"}) (json% {"b":"c"}) == "{\"a\":\"b\",\"b\":\"c\"}"
#guard merged (json% {"a":"b"}) (json% {"a":null}) == "{}"
#guard merged (json% {"a":"b","b":"c"}) (json% {"a":null}) == "{\"b\":\"c\"}"
#guard merged (json% {"a":["b"]}) (json% {"a":"c"}) == "{\"a\":\"c\"}"
#guard merged (json% {"a":"c"}) (json% {"a":["b"]}) == "{\"a\":[\"b\"]}"
#guard merged (json% {"a":{"b":"c"}}) (json% {"a":{"b":"d","c":null}}) == "{\"a\":{\"b\":\"d\"}}"
#guard merged (json% {"a":[{"b":"c"}]}) (json% {"a":[1]}) == "{\"a\":[1]}"
#guard merged (json% ["a","b"]) (json% ["c","d"]) == "[\"c\",\"d\"]"
#guard merged (json% {"a":"b"}) (json% ["c"]) == "[\"c\"]"
#guard merged (json% {"a":"foo"}) (json% null) == "null"
#guard merged (json% {"a":"foo"}) (json% "bar") == "\"bar\""
#guard merged (json% {"e":null}) (json% {"a":1}) == "{\"e\":null,\"a\":1}"
#guard merged (json% [1,2]) (json% {"a":"b","c":null}) == "{\"a\":\"b\"}"
#guard merged (json% {}) (json% {"a":{"bb":{"ccc":null}}}) == "{\"a\":{\"bb\":{}}}"

-- The example of RFC 7396, section 3.
#guard merged
  (json% {"title": "Goodbye!", "author": {"givenName": "John", "familyName": "Doe"}, "tags": ["example", "sample"],
    "content": "This will be unchanged"})
  (json% {"title": "Hello!", "phoneNumber": "+01-123-456-7890", "author": {"familyName": null}, "tags": ["example"]}) ==
  "{\"title\":\"Hello!\",\"author\":{\"givenName\":\"John\"},\"tags\":[\"example\"],\"content\":\"This will be unchanged\",\"phoneNumber\":\"+01-123-456-7890\"}"

-- The order: the members of the target, each merged one in its place, then the new names in the order of the patch. A patch
-- of more than twelve members takes another way through the code (tables of names), with the same results.
#guard merged (json% {x: 1, y: 2, z: 3}) (json% {q: 1, y: 9, p: 2, x: null}) == "{\"y\":9,\"z\":3,\"q\":1,\"p\":2}"
#guard merged (json% {x: 1, y: 2, z: 3})
    (json% {q: 1, y: 9, p: 2, x: null, a: null, b: 1, c: {d: null}, e: [], f: 2, z: {g: 1}, g: null, h: 5, i: {j: null}}) ==
  "{\"y\":9,\"z\":{\"g\":1},\"q\":1,\"p\":2,\"b\":1,\"c\":{},\"e\":[],\"f\":2,\"h\":5,\"i\":{}}"
#guard merged (json% {a: 0, b: 0, c: 0, d: 0, e: 0, f: 0, g: 0, h: 0, i: 0, j: 0, k: {l: 1, m: 2}})
    (json% {k: {m: null, n: 3}, a: null, j: 9, z: 1}) ==
  "{\"b\":0,\"c\":0,\"d\":0,\"e\":0,\"f\":0,\"g\":0,\"h\":0,\"i\":0,\"j\":9,\"k\":{\"l\":1,\"n\":3},\"z\":1}"
#guard merged (json% 1)
    (json% {a: null, b: null, c: null, d: null, e: null, f: null, g: null, h: null, j: null, k: null, l: null, m: null, i: 1}) ==
  "{\"i\":1}"

/-! ## Accessors of a tree, and `toJsonString` with options -/

#guard (json% 120).nat? == some 120 && (json% 120).nat? (some 0) == none && (json% (-3)).nat? == none
#guard (json% (-3)).int? == some (-3) && (json% 1.5).int? == none && (json% "1").int? == none
#guard (json% "x").str? == some "x" && (json% [1]).elems?.map (·.size) == some 1 && (json% true).bool? == some true
#guard (json% {}).kind == .object && (json% null).kind == .null && (json% 1).kind == .number
#guard toJsonString [1, 2] { layout := .indent } == "[\n  1,\n  2\n]" && toJsonString "é" { asciiOnly := true } == "\"\\u00e9\""

-- `json_allow_unknown` and `json_null_as_none` may stand on a type of another module, before its instances are derived
attribute [json_allow_unknown, json_null_as_none] ExampleTypes.Elsewhere
deriving instance FromJson, ToJson for ExampleTypes.Elsewhere
#guard read ExampleTypes.Elsewhere "{\"size\":null,\"other\":1}" = "{ size := none }"
#guard toJsonString ({ size := none } : ExampleTypes.Elsewhere) = "{\"size\":null}"

end JsonLib.Examples
