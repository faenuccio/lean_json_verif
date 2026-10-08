/-
# Interoperability with Lean core's `Lean.Json`

Conversions between `JsonLib.Json` and core's `Lean.Json`, for passing values to and from code
that speaks core's type (Lake, the language server, other packages). This module imports
`Lean.Data.Json` and is therefore not part of the aggregator `JsonLib`; import it explicitly.

The two types have the same shape, so the conversions are exact: numbers keep mantissa and
exponent, and objects keep their members.

The instances at the end let every type with a core `Lean.ToJson`/`Lean.FromJson` instance be
used with `JsonLib.toJson`/`JsonLib.fromJson?`, through the conversions. They have low priority,
so that an instance of `JsonLib`'s own classes always takes precedence.
-/
module

public import JsonLib.FromToJson
public import JsonLib.TreeMapWf
public import Lean.Data.Json.FromToJson

@[expose] public section

universe u

namespace JsonLib

namespace JsonNumber

/-- The same number as a `Lean.JsonNumber`. -/
def toLean (n : JsonNumber) : Lean.JsonNumber := ⟨n.mantissa, n.exponent⟩

/-- The same number as a `JsonLib.JsonNumber`. -/
def ofLean (n : Lean.JsonNumber) : JsonNumber := ⟨n.mantissa, n.exponent⟩

end JsonNumber

namespace Json

/-- The same datum as a `Lean.Json`. -/
def toLean : Json → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n.toLean
  | .str s => .str s
  | .arr elems => .arr (elems.map toLean)
  | .obj kvs => .obj (Std.TreeMap.Raw.ofList (kvs.toList.map fun p => (p.1, toLean p.2)))
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›; omega)

/-- The same datum as a `JsonLib.Json`. -/
def ofLean : Lean.Json → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (JsonNumber.ofLean n)
  | .str s => .str s
  | .arr elems => .arr (elems.map ofLean)
  | .obj kvs => .obj (Std.TreeMap.Raw.ofList (kvs.toList.map fun p => (p.1, ofLean p.2)))
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›; omega)

end Json

/-- Every type with a core `Lean.ToJson` instance converts to `JsonLib.Json`. -/
instance (priority := low) instToJsonOfLean {α : Type u} [Lean.ToJson α] : ToJson α :=
  ⟨fun a => Json.ofLean (Lean.toJson a)⟩

/-- Every type with a core `Lean.FromJson` instance decodes from `JsonLib.Json`. -/
instance (priority := low) instFromJsonOfLean {α : Type u} [Lean.FromJson α] : FromJson α :=
  ⟨fun j => Lean.fromJson? j.toLean⟩

end JsonLib
