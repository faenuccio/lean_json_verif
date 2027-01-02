/-
# Examples: the cursor against parse-then-decode

A reader built with the cursor (`JsonLib.Internal.Cursor`) for objects `{"a":…,"b":…,"c":[…],"d":…,"e":…}` (with `d`
optional), against a reference that parses the whole text with `Doc.parseBytes` and decodes the document: where the cursor
reads a value, the reference gives the same; where the cursor gives up, the reference is the answer. The texts cover
escapes in names and values, large and negative numbers, white space, repeated names, invalid UTF-8 and truncated texts,
and the same texts as one line among others.
-/
module

public import JsonLib
public meta import JsonLib

public meta section

namespace JsonLib.ExampleCursor

open JsonLib.Internal JsonLib.Internal.Cursor

/-- The record read. -/
structure R where
  a : Nat
  b : String
  c : List Nat
  d : Option Bool
  e : Int
  deriving DecidableEq, Repr

/-- The reader built with the cursor. -/
def readR : TextReader R := fun o t i =>
  obj t i fun p =>
  field natAt o t p true "a" fun a p =>
  field stringFromText o t p false "b" fun b p =>
  field natsAt o t p false "c" fun c p =>
  optField boolFromText o t p false "d" fun d p _ =>
  field intAt o t p false "e" fun e p =>
  close t p ⟨a, b, c, d, e⟩

/-- The options of these examples: the cursor does not check for repeated names, so it gives up where they are refused, which
they are by default. -/
def lenient : ReadOptions := { repeatedNames := .keepLast }

/-- The cursor on the whole text. -/
def cursor (t : ByteArray) (o : ReadOptions := lenient) : Option R :=
  line readR o t 0 t.size.toUSize

/-- The cursor on the text as the second of three lines. -/
def cursorInside (t : ByteArray) (o : ReadOptions := lenient) : Option R :=
  let pre := "{\"x\":1}\n".toUTF8
  let all := pre ++ t ++ "\n{\"a\":9,\"b\":\"\",\"c\":[],\"e\":0}\n".toUTF8
  line readR o all pre.size.toUSize (pre.size + t.size).toUSize

/-- Digits, with no fraction or exponent, after an optional `-` if `neg`. -/
def plain (s : ByteArray) (neg : Bool) : Bool :=
  let l := s.data.toList
  let l := if neg && l.head? == some 0x2D then l.drop 1 else l
  !l.isEmpty && l.all fun b => 0x30 ≤ b && b ≤ 0x39

/-- The reference: the whole text parsed, then the document decoded, with the names in this order. -/
def reference (t : ByteArray) (o : ReadOptions := lenient) : Option R := do
  let d ← (Doc.parseBytes t o).toOption
  let ms ← d.root.allMembers?.toOption
  let names ← ms.toList.mapM fun (k, _) => k.str?.toOption
  let vals := ms.toList.map (·.2)
  let natOf (n : d.Node) : Option Nat :=
    if n.kind == .number && plain n.source false then n.nat?.toOption else none
  let intOf (n : d.Node) : Option Int :=
    if n.kind == .number && plain n.source true then n.int?.toOption else none
  let boolOf (n : d.Node) : Option Bool := if n.kind == .bool then n.bool?.toOption else none
  let strOf (n : d.Node) : Option String := if n.kind == .string then n.str?.toOption else none
  let natsOf (n : d.Node) : Option (List Nat) :=
    if n.kind == .array then (n.elems?.toOption).bind fun xs => xs.toList.mapM natOf else none
  match names, vals with
  | ["a", "b", "c", "e"], [a, b, c, e] => return ⟨← natOf a, ← strOf b, ← natsOf c, none, ← intOf e⟩
  | ["a", "b", "c", "d", "e"], [a, b, c, dd, e] =>
    return ⟨← natOf a, ← strOf b, ← natsOf c, some (← boolOf dd), ← intOf e⟩
  | _, _ => none

/-- Where the cursor reads a value it is the reference's, and the cursor answers exactly when `answers`, the same alone and
inside other lines, and the same by `lineUnchecked` where the options fit. -/
def agrees (t : ByteArray) (answers : Bool) (o : ReadOptions := lenient) : Bool :=
  let c := cursor t o
  c.isSome == answers && (c.isNone || c == reference t o) && cursorInside t o == c &&
    (!fits o t || lineUnchecked readR o t 0 t.size.toUSize == c)

def s (x : String) : ByteArray := x.toUTF8

-- read
#guard agrees (s "{\"a\":1,\"b\":\"x\",\"c\":[1,2,3],\"e\":-4}") true
#guard cursor (s "{\"a\":1,\"b\":\"x\",\"c\":[1,2,3],\"e\":-4}") == some ⟨1, "x", [1, 2, 3], none, -4⟩
#guard agrees (s "{\"a\":0,\"b\":\"\",\"c\":[],\"d\":true,\"e\":0}") true
-- `-0` is no integer in plain digits: refused by default, read as 0 with `integers := .whole`
#guard agrees (s "{\"a\":0,\"b\":\"\",\"c\":[],\"d\":false,\"e\":-0}") false
#guard agrees (s "{\"a\":0,\"b\":\"\",\"c\":[],\"d\":false,\"e\":-0}") true { lenient with integers := .whole }
#guard agrees (s " {\n \"a\" : 7 ,\t\"b\" : \"y\" , \"c\" : [ 1 , 2 ] , \"e\" : 5 } \r\n ") true
-- escapes in values are read, with their checks
#guard agrees (s "{\"a\":1,\"b\":\"x\\ty\\u00e9\\ud83d\\ude00\\\"\\\\\\/\",\"c\":[],\"e\":1}") true
#guard agrees (s "{\"a\":1,\"b\":\"caf\u00e9 \u2200\",\"c\":[],\"e\":1}") true
#guard agrees (s "{\"a\":1,\"b\":\"\\ud800\",\"c\":[],\"e\":1}") false
#guard agrees (s "{\"a\":1,\"b\":\"\\ud800\",\"c\":[],\"e\":1}") true { lenient with loneSurrogates := .replace }
#guard agrees (s "{\"a\":1,\"b\":\"\\x\",\"c\":[],\"e\":1}") false
#guard agrees (s "{\"a\":1,\"b\":\"\\u12\",\"c\":[],\"e\":1}") false
#guard agrees (s "{\"a\":1,\"b\":\"a\tb\",\"c\":[],\"e\":1}") false
-- escapes in names: the cursor gives up, the reference reads them
#guard agrees (s "{\"\\u0061\":1,\"b\":\"x\",\"c\":[],\"e\":1}") false
#guard reference (s "{\"\\u0061\":1,\"b\":\"x\",\"c\":[],\"e\":1}") == some ⟨1, "x", [], none, 1⟩
-- numbers: large ones are read; a sign where none may stand, a fraction, an exponent or a leading zero is not
#guard agrees (s "{\"a\":123456789012345678,\"b\":\"\",\"c\":[18446744073709551616],\"e\":-9223372036854775809}") true
#guard cursor (s "{\"a\":1234567890123456789012345,\"b\":\"\",\"c\":[],\"e\":0}") ==
  some ⟨1234567890123456789012345, "", [], none, 0⟩
#guard agrees (s "{\"a\":-1,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":-0,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":01,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1.0,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1e0,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[1E2],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":-}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":--1}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":-1.5}") false
-- repeated names, other orders, unknown members, values of another kind
#guard agrees (s "{\"a\":1,\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"d\":true,\"d\":true,\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0,\"e\":0}") false { repeatedNames := .keepAll }
#guard agrees (s "{\"b\":\"\",\"a\":1,\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"x\":0,\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0,\"x\":0}") false
#guard agrees (s "{\"a\":1,\"b\":2,\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":{},\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"d\":null,\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"d\":tru,\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[1,],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[,1],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[1 2],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0,}") false
-- truncated texts, and text after the value
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[") false
#guard agrees (s "{\"a\":1,\"b\":\"") false
#guard agrees (s "{\"a\":1,\"b\":\"x\\") false
#guard agrees (s "{\"a\"") false
#guard agrees (s "{") false
#guard agrees (s "") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}}") false
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0} 1") false
-- invalid UTF-8 in a string, in a name and outside
#guard agrees (s "{\"a\":1,\"b\":\"a" ++ ⟨#[0xFF]⟩ ++ s "\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"a" ++ ⟨#[0xC3]⟩ ++ s "\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"a" ++ ⟨#[0xED, 0xA0, 0x80]⟩ ++ s "\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"a" ++ ⟨#[0xC0, 0xAF]⟩ ++ s "\",\"c\":[],\"e\":0}") false
#guard agrees (s "{\"a\":1,\"b\":\"a" ++ ⟨#[0xF0, 0x9F, 0x98, 0x80]⟩ ++ s "\",\"c\":[],\"e\":0}") true
#guard agrees (s "{\"" ++ ⟨#[0xFF]⟩ ++ s "\":1,\"b\":\"\",\"c\":[],\"e\":0}") false
#guard agrees (⟨#[0xEF, 0xBB, 0xBF]⟩ ++ s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false
-- options that ask for more than the cursor checks: it gives up
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { limits := { maxDepth := some 4 } }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { repeatedNames := .reject }
-- which is the default
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false {}
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { loneSurrogates := .reject }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { limits := { maxBytes := some 100 } }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { limits := { maxDigits := some 100 } }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { limits := { maxStringLength := some 100 } }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") false { skipBom := true }
#guard agrees (s "{\"a\":1,\"b\":\"\",\"c\":[],\"e\":0}") true { repeatedNames := .keepFirst, loneSurrogates := .replace }

-- the steps alone
#guard (keyAt (s "{ \"name\" : 1}") 1 true).value == 10
#guard (keyAt (s "{\"n\\u0061me\":1}") 1 true).value == 0
#guard (keyAt (s "{}") 1 true).value == 0
#guard skipAt (s "[{\"x\":[1,\"]\",{}]},2.5e3,null] ,") 0 == 29
#guard skipAt (s "[1,]") 0 == 0
#guard stringIs (s " \"default\"") 0 "default" == 10
#guard stringIs (s "\"defaul\"") 0 "default" == 0
#guard stringIs (s "\"d\\u0065fault\"") 0 "default" == 0
#guard key (s "{\"a\":1}") 1 true "a" == 5
#guard key (s "{\"ab\":1}") 1 true "a" == 0
#guard key (s "{\"a\" :1}") 1 true "a" == 6
#guard key (s "{\"a\"") 1 true "a" == 0
#guard key (s "{\"q\\\"\":1}") 1 true "q\"" == 0
#guard key (s "{\"é\":1}") 1 true "é" == 6 && key (s "{\"é\":1}") 1 true "e" == 0
#guard key (s "{\"a\":1, \"é\":2}") 6 false "é" == 13 && key (s "{\"a\":1, \"é\":2}") 6 false "e" == 0
-- with `first` true in a later place `key` does not look for the comma: the caller has to keep the rule
#guard key (s "{\"a\":1 \"b\":2}") 6 true "b" == 11 && key (s "{\"a\":1 \"b\":2}") 6 false "b" == 0
-- names that `keyAt` gives, compared by `Name.is` (also names that are not plain), and names with escapes, which it refuses
#guard (keyAt (s "{\"é\":1}") 1 true).is (s "{\"é\":1}") "é"
#guard !(keyAt (s "{\"é\":1}") 1 true).is (s "{\"é\":1}") "e"
#guard !(keyAt (s "{\"é\":1}") 1 true).is (s "{\"é\":1}") "éé"
#guard (keyAt (s "{\"q\\\"\":1}") 1 true).value == 0
#guard (keyAt (s "{\"ab\":1, \"x\":2}") 7 false).is (s "{\"ab\":1, \"x\":2}") "x"
#guard (keyAt (s "{\"ab\":1, \"x\":2}") 7 false).value == 13
#guard (keyAt (s "{\"ab\":1 \"x\":2}") 7 false).value == 0
-- the readers alone
/-- The reader gave `x` and ended at `e`. -/
def okAt {α : Type} [BEq α] (r : TextResult α) (x : α) (e : USize) : Bool :=
  match r with | .ok y f => y == x && f == e | .fail => false
/-- The reader gave up. -/
def fails {α : Type} (r : TextResult α) : Bool := match r with | .ok _ _ => false | .fail => true
#guard okAt (intAt {} (s " -12,") 0) (-12) 4
#guard fails (intAt {} (s "-0]") 0) && fails (intAt {} (s "-01") 0)
#guard okAt (intAt { integers := .whole } (s "-0]") 0) 0 2
#guard okAt (intAt { integers := .whole } (s "-01") 0) 0 2
#guard okAt (intAt {} (s "-9223372036854775809") 0) (-9223372036854775809) 20
#guard fails (intAt {} (s "-") 0) && fails (intAt {} (s "-1.5") 0) && fails (intAt {} (s "1e3") 0) && fails (intAt {} (s "+1") 0)
#guard okAt (natAt {} (s "0,") 0) 0 1 && fails (natAt {} (s "-1") 0) && fails (natAt {} (s "2E1") 0)
#guard okAt (skip {} (s " {\"a\":[1]} x") 0) () 10 && fails (skip {} (s "{\"a\":}") 0)
#guard okAt (exact "ab" {} (s " \"ab\"") 0) () 5 && fails (exact "ab" {} (s "\"a\\u0062\"") 0)
#guard okAt (exact "é" {} (s "\"é\"") 0) () 4 && fails (exact "é" {} (s "\"e\"") 0)
#guard ends (s "{} \n{}") 2 4 && !ends (s "{} x\n") 2 4 && !ends (s "{}\n") 3 2

end JsonLib.ExampleCursor
