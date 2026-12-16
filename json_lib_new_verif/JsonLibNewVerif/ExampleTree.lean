/-
# Examples: trees and literals
-/
module

public import JsonLibNew
public meta import JsonLibNew

public meta section

namespace JsonLib.ExampleTree

def sample : Json := json% {"a": {"b": [1, 2.50, -3]}, "c": null}

def text (j : Option Json) : String := j.elim "none" (·.write)

#guard sample.write = "{\"a\":{\"b\":[1,2.5,-3]},\"c\":null}"
#guard (json% {("x" ++ "y"): ("z"), "n": [(3 : Nat), ([true, false]), {}], "n": [], "e": -1e-9}).write =
  "{\"xy\":\"z\",\"n\":[],\"e\":-1e-9}"
#guard (json% {"true": true, "n": ((fun (null : Nat) => null + 1) 2)}).write = "{\"true\":true,\"n\":3}"
/-- error: expected a JSON value; a Lean term is put in parentheses -/
#guard_msgs in example : Json := json% [nul]

#guard ([1, "a", true, 2.5, (-3 : Int)] : List Json).map Json.write = ["1", "\"a\"", "true", "2.5", "-3"]
#guard [(0 : JsonNumber), -0, 1200, 1.50, -0.001].map toString = ["0", "0", "1200", "1.5", "-0.001"]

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
  match fromJson? (α := α) j z with
  | .ok x => toString x
  | .error e => if e.pos.isSome then "position" else toString e

#guard read (Array (String × Nat)) (json% [["a", 1], ["é", 2]]) = "#[(a, 1), (é, 2)]"
#guard read (Array (String × Nat)) (json% [["a", 1], ["b", "x"]]) = "[1][1]: expected number, found string"
#guard read Nat (json% 1e5) (some 4) = "more than 4 zeros to write out"

end JsonLib.ExampleTree
