/-
# First facts about the definitions

The number that `JsonLib.JsonNumber.toDecimal` denotes, and one equation for each case of `Json.toValue`
and `Json.WF` (`JsonLibVerif.Definitions`). The other proofs of this library import this file, and through
it the whole of `JsonSpec`.
-/
module

public import Batteries
public import JsonSpec
public import JsonLibVerif.Definitions

@[expose] public section

namespace JsonLib.JsonNumber

open JsonSpec

/-- The decimal `n.toDecimal` is the number `mantissa · 10^(−exponent)`. -/
theorem toRat_toDecimal (n : JsonNumber) :
    n.toDecimal.toRat = n.mantissa * (10 : Rat) ^ (-(n.exponent : Int)) :=
  Decimal.toRat_normalize ..

end JsonLib.JsonNumber

namespace JsonLib.Json

open JsonSpec

@[simp] theorem toValue_null : toValue .null = .null := by simp [toValue]
@[simp] theorem toValue_bool (b : Bool) : toValue (.bool b) = .bool b := by simp [toValue]
@[simp] theorem toValue_num (n : JsonNumber) :
    toValue (.num n) = .number n.toDecimal := by simp [toValue]
@[simp] theorem toValue_str (s : String) : toValue (.str s) = .string s.toList := by
  simp [toValue]
theorem toValue_arr (elems : Array JsonLib.Json) :
    toValue (.arr elems) = .array (elems.map toValue).toList := by
  rw [toValue]
theorem toValue_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    toValue (.obj kvs) = .object (kvs.toList.map fun p => (p.1.toList, toValue p.2)) := by
  rw [toValue]

@[simp] theorem WF_null : WF .null := by simp [WF]
@[simp] theorem WF_bool (b : Bool) : WF (.bool b) := by simp [WF]
@[simp] theorem WF_num (n : JsonNumber) : WF (.num n) := by simp [WF]
@[simp] theorem WF_str (s : String) : WF (.str s) := by simp [WF]
theorem WF_arr (elems : Array JsonLib.Json) : WF (.arr elems) ↔ ∀ e ∈ elems, WF e := by
  rw [WF]
theorem WF_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    WF (.obj kvs) ↔ kvs.WF ∧ ∀ p ∈ kvs.toList, WF p.2 := by
  rw [WF]

end JsonLib.Json
