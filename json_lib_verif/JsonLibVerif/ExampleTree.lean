/-
# Examples: trees and literals
-/
module

public import JsonLib
public meta import JsonLib

public meta section

namespace JsonLib.ExampleTree

def sample : Json := json% {"a": {"b": [1, 2.50, -3]}, "c": null}

def text (j : Option Json) : String := j.elim "none" (·.write)

#guard sample.write = "{\"a\":{\"b\":[1,2.5,-3]},\"c\":null}"
#guard (json% {("x" ++ "y"): ("z"), "n": [(3 : Nat), ([true, false]), {}], "n": [], "e": -1e-9}).write =
  "{\"xy\":\"z\",\"n\":[],\"e\":-1e-9}"
#guard (json% {"true": true, "n": ((fun (null : Nat) => null + 1) 2)}).write = "{\"true\":true,\"n\":3}"
-- what `json%` of Lean core accepts is a `JsonLib.Json` here too
#guard (json% {a : $(1 + 1), b? : [$sample, - 1, - 2.5], null : null, a.b : "x", "c" : {}} : Json).write =
  "{\"a\":2,\"b?\":[{\"a\":{\"b\":[1,2.5,-3]},\"c\":null},-1,-2.5],\"null\":null,\"a.b\":\"x\",\"c\":{}}"
/-- info: Json.mkObj [("a", Json.num 3)] : Json -/
#guard_msgs in #check json% {a : 3}
/-- error: expected a JSON value; a Lean term is put in parentheses -/
#guard_msgs in example : Json := json% [nul]
-- the words and the names mean the same in a macro, whatever is in scope
local macro "words" : term => `(json% {a : null, null : [true, false]})
#guard (let null := 1; let true := 2; (words, null + true).1).write = "{\"a\":null,\"null\":[true,false]}"
#guard (let null := 1; let false := 2; (json% [null, false, (null + false)] : Json)).write = "[null,false,3]"
/-- error: syntax of the `json%` of Lean core cannot stand in that of JsonLib -/
#guard_msgs in example : Json := json% $sample:json
/-- error: syntax of the `json%` of Lean core cannot stand in that of JsonLib -/
#guard_msgs in example : Json := json% [$sample:json]
/-- error: this name has to be put in quotation marks -/
#guard_msgs in example : Json := json% {«a-b» : 1}
/-- error: expected a name; a Lean term is put in parentheses -/
#guard_msgs in example : Json := json% {$(text none) : 1}

#guard Json.null.isNull && !(json% [null]).isNull
#guard (((3 : Nat) : JsonNumber), ((-3 : Int) : JsonNumber)) == (3, -3)

#guard ([1, "a", true, 2.5, (-3 : Int)] : List Json).map Json.write = ["1", "\"a\"", "true", "2.5", "-3"]
#guard [(0 : JsonNumber), -0, 1200, 1.50, -0.001].map toString = ["0", "0", "1200", "1.5", "-0.001"]

/-! ## The order of numbers -/

#guard [(1 : JsonNumber), -2, 1.5, 0, 1e1000000000000, -1e-1000000000000, 1e-1000000000000, -1e1000000000000].mergeSort (· ≤ ·) =
  [-1e1000000000000, -2, -1e-1000000000000, 0, 1e-1000000000000, 1, 1.5, 1e1000000000000]
-- The same as the order of the fractions, for numbers that are close to each other.
#guard
  let ns : List JsonNumber := [0, 1, 9, 10, 99, 100, 101, 1024, 12345].flatMap fun c => [-3, -1, 0, 2, 3].flatMap fun x =>
    [.make false c x, .make true c x]
  ns.all fun m => ns.all fun n => compare m n == if m.toRat < n.toRat then .lt else if m.toRat = n.toRat then .eq else .gt

/-! ## Changing a tree -/

#guard (Json.mkObj [("a", 1), ("b", 2), ("a", 3), ("c", 4), ("b", 5)]).write = "{\"a\":3,\"b\":5,\"c\":4}"
#guard text (sample.find? #[.name "a", .name "b", .index 1]) = "2.5"
#guard text (sample.find? #[]) = sample.write
#guard text (sample.find? #[.name "a", .index 0]) = "none" && text (sample.find? #[.name "a", .name "b", .index 3]) = "none"
#guard text (sample.set "c" "new") = "{\"a\":{\"b\":[1,2.5,-3]},\"c\":\"new\"}"
#guard text (sample.set "d" 4) = "{\"a\":{\"b\":[1,2.5,-3]},\"c\":null,\"d\":4}"
#guard text (Json.null.set "d" 4) = "none"
#guard (sample.erase "a").write = "{\"c\":null}" && sample.erase "b" == sample
#guard text (sample.modify #[.name "a", .name "b", .index 2] fun j => .arr #[j]) = "{\"a\":{\"b\":[1,2.5,[-3]]},\"c\":null}"
#guard text (sample.modify #[.name "a"] (·.erase "b")) = "{\"a\":{},\"c\":null}"
#guard text (sample.modify #[.name "b"] id) = "none"
-- More names than values, and more values than names.
#guard text ((Json.obj ⟨#["a", "b"], by decide⟩ #[.null]).set "b" 1) = "{\"a\":null,\"b\":1}"
#guard text ((Json.obj ⟨#["a"], by decide⟩ #[.null, .null]).set "b" 1) = "{\"a\":null,\"b\":1}"

/-! ## Typed data from a tree -/

def read (α : Type) [FromJson α] [ToString α] (j : Json) (z : Option Nat := none) : String :=
  match fromJson? α j z with
  | .ok x => toString x
  | .error e => if e.pos.isSome then "position" else toString e

#guard read (Array (String × Nat)) (json% [["a", 1], ["é", 2]]) = "#[(a, 1), (é, 2)]"
#guard read (Array (String × Nat)) (json% [["a", 1], ["b", "x"]]) = "[1][1]: expected number, found string"
-- a tree's integers are read by value, so `maxZeros` applies: `1e5` has five zeros
#guard read Nat (json% 1e5) (some 5) = "100000"
#guard read Nat (json% 1e5) (some 4) = "the integer would need more than 4 zeros after its digits (maxZeros)"

/-! ## Maps -/

def map (s : String) (o : ReadOptions := {}) : String :=
  match fromString? (Std.TreeMap String (Array Nat)) s o with
  | .ok m => toJsonString m
  | .error (.decode e) => toString { e with pos := none }
  | .error e => toString e

#guard map "{\"b\":[1],\"\\u0061\":[],\"b\":[2,3]}" = "line 1, column 22: repeated name \"b\""
#guard map "{\"b\":[1],\"\\u0061\":[],\"b\":[2,3]}" { repeatedNames := .keepLast } = "{\"a\":[],\"b\":[2,3]}"
#guard map "{\"b\":[1],\"a\":[],\"b\":null}" { repeatedNames := .keepFirst } = "{\"a\":[],\"b\":[1]}"
#guard map "{\"b\":[1],\"a\":[],\"b\":[2]}" { repeatedNames := .keepAll } = "repeated name \"b\""
#guard map "{\"b\":[1,\"x\"],\"a\":[2,null]}" = "a[1]: expected number, found null"
#guard map "{\"\\ud800\":[]}" = "lone surrogate" && map "{\"\\ud800\":[]}" { loneSurrogates := .replace } = "{\"�\":[]}"
#guard map "[]" = "expected object, found array" && map "{}" = "{}"
#guard read (Array Nat) (toJson [(1 : Nat), 2]) = "#[1, 2]"
#guard (fromJson? (Std.TreeMap String Nat) (json% {"b": 1, "a": 2})).toOption.map (·.toList) = some [("a", 2), ("b", 1)]

end JsonLib.ExampleTree
