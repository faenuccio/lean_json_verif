/-
# The bridge between `JsonLib.Json` and the specification

The theorems of this library compare the data of the implementation, `JsonLib.Json`, with the
values of the specification, `JsonSpec.Value`. This file provides the translation `toValue`, the
well-formedness predicate `WF` on the tree maps that represent objects, the numeric limits
`implLimits` that the implementation imposes, and the policy `implPolicy` by which it treats lone
surrogates and repeated names.
-/
module

public import Batteries
public import JsonSpec
public import JsonLib
public import JsonLib.TreeMapWf
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec

/-- The limits (RFC 8259 §6) that the implementation places on numbers: the parser rejects a
fraction part of more than `USize.size` digits (`numWithDecimals`, "too many decimals") and a
non-negative exponent above `JsonLib.JsonNumber.maxExponent` (`exponent`, "exp too large"). -/
def implLimits : Limits := ⟨some JsonLib.JsonNumber.maxExponent, some USize.size⟩

/-- What the parser does where RFC 8259 observes that software differs: each lone surrogate is
replaced by U+FFFD (§8.2), and of the members of an object with the same name the last is kept (§4).
The names are compared after the replacement. See `JsonSpec.Policy` for the consequences; in
particular `{"\uD800": 1, "\uDC00": 2}` is read as an object with one member. -/
def implPolicy : Policy := ⟨.replace, .keepLast⟩

end Verif

namespace JsonLib.JsonNumber

open JsonSpec

/-- The number that a `JsonLib.JsonNumber` denotes. The number `⟨m, e⟩` stands for `m · 10^(−e)`
(`toRat_toDecimal`); several pairs stand for one number, `⟨10, 1⟩` and `⟨1, 0⟩` for instance, and are
taken to the same decimal. -/
def toDecimal (n : JsonNumber) : Decimal := .normalize n.mantissa (-n.exponent)

/-- The decimal `n.toDecimal` is the number `mantissa · 10^(−exponent)`. -/
theorem toRat_toDecimal (n : JsonNumber) :
    n.toDecimal.toRat = n.mantissa * (10 : Rat) ^ (-(n.exponent : Int)) :=
  Decimal.toRat_normalize ..

end JsonLib.JsonNumber

namespace JsonLib.Json

open JsonSpec

/-- The value of a datum of the implementation. A number `⟨m, e⟩` of `JsonLib.JsonNumber`
denotes `m · 10^(−e)` (`JsonLib.JsonNumber.toDecimal`); a string is taken to its list of scalar
values; the members of an object are those of its tree map, in the order of `toList`, that is,
in increasing order of the keys. -/
def toValue : JsonLib.Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => .number n.toDecimal
  | .str s => .string s.toList
  | .arr elems => .array (elems.map toValue).toList
  | .obj kvs => .object (kvs.toList.map fun p => (p.1.toList, toValue p.2))
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›; omega)

/-- Every tree map inside the datum is well-formed (`Std.TreeMap.Raw.WF`). The type `JsonLib.Json`
stores objects as raw tree maps, which need not be well-formed; an ill-formed map could list a
key twice or out of order. The parser only ever produces well-formed maps, and the printer
theorems assume them. -/
def WF : JsonLib.Json → Prop
  | .null => True
  | .bool _ => True
  | .num _ => True
  | .str _ => True
  | .arr elems => ∀ e ∈ elems, WF e
  | .obj kvs => kvs.WF ∧ ∀ p ∈ kvs.toList, WF p.2
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf
       simp only [List.unattach_attach] at *
       have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›
       omega)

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
