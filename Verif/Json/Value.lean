/-
# The bridge between `JsonLib.Json` and the specification

The theorems of this library compare the data of the implementation, `JsonLib.Json`, with the
values of the specification, `JsonGrammar.Value`. This file provides the translation `toValue`, the
well-formedness predicate `WF` on the tree maps that represent objects, and the numeric limits
`implLimits` that the implementation imposes.
-/
module

public import Batteries
public import JsonGrammar
public import JsonLib
public import JsonLib.TreeMapWf
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace JsonVerif

open JsonGrammar

/-- The limits (RFC 8259 §6) that the implementation places on numbers: the parser rejects a
fraction part of more than `USize.size` digits (`numWithDecimals`, "too many decimals") and a
non-negative exponent of value above `USize.size` (`exponent`, "exp too large"). `USize.size`
is `2^32` or `2^64` depending on the platform; nothing below depends on its value. -/
def implLimits : Limits := ⟨some USize.size, some USize.size⟩

end JsonVerif

namespace JsonLib.Json

open JsonGrammar

/-- The value denoted by a datum of the implementation. A number `⟨m, e⟩` of `JsonLib.JsonNumber`
denotes `m · 10^(−e)`, exactly the decimal `⟨m, e⟩`; a string is taken to its list of scalar
values; the members of an object are those of its tree map, in the order of `toList`, that is,
in increasing order of the keys. -/
def toValue : JsonLib.Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => .number ⟨n.mantissa, n.exponent⟩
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

/-- No number in the datum has a zero mantissa together with a scale above ten. The number
number printer (inherited from Lean core) writes such a number as `0.e-N`, whose fraction part is empty, which is
not a `number` production of RFC 8259; see `FINDINGS.md` and
`JsonVerif.JsonNumber.toString_zero_not_numberText`. Every printer theorem assumes this, and
the hypothesis is necessary, not merely convenient. Note that such a datum is never produced by
the parser from a text of at most ten fraction digits. -/
def PrintableNumbers : JsonLib.Json → Prop
  | .null => True
  | .bool _ => True
  | .num n => n.mantissa ≠ 0 ∨ n.exponent ≤ 10
  | .str _ => True
  | .arr elems => ∀ e ∈ elems, PrintableNumbers e
  | .obj kvs => ∀ p ∈ kvs.toList, PrintableNumbers p.2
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
    toValue (.num n) = .number ⟨n.mantissa, n.exponent⟩ := by simp [toValue]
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

@[simp] theorem printableNumbers_null : PrintableNumbers .null := by simp [PrintableNumbers]
@[simp] theorem printableNumbers_bool (b : Bool) : PrintableNumbers (.bool b) := by
  simp [PrintableNumbers]
@[simp] theorem printableNumbers_str (s : String) : PrintableNumbers (.str s) := by
  simp [PrintableNumbers]
theorem printableNumbers_num (n : JsonNumber) :
    PrintableNumbers (.num n) ↔ (n.mantissa ≠ 0 ∨ n.exponent ≤ 10) := by rw [PrintableNumbers]
theorem printableNumbers_arr (elems : Array JsonLib.Json) :
    PrintableNumbers (.arr elems) ↔ ∀ e ∈ elems, PrintableNumbers e := by rw [PrintableNumbers]
theorem printableNumbers_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    PrintableNumbers (.obj kvs) ↔ ∀ p ∈ kvs.toList, PrintableNumbers p.2 := by
  rw [PrintableNumbers]

end JsonLib.Json
