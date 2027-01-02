/-
# Conversion to and from `Lean.Json`

For programs that use the JSON of Lean's core library, or packages that do. `JsonLib` does not import this module, since
it needs `Lean.Data.Json`: write `import JsonLib.Interop`.

The value stays the same; what is lost is how it is written:

* *The order of the members.* An object of `Lean.Json` is a map, so its members come back in the order of their names.
* *The form of the numbers.* `Lean.JsonNumber` has no positive exponents, so the zeros of `1e1000000000` are written out (see
  `Json.toLean`), and it distinguishes 1.0 from 1, which here are the same number.

Repeated names are lost before: neither tree can hold them. A `Doc` can.
-/
module

public import Lean.Data.Json.FromToJson
public import Std.Data.TreeMap.Raw.Lemmas
public import JsonLib.Edit
public import JsonLib.FromJson
public import JsonLib.ToJson

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-! ## Trees of any kind

Both conversions go through one kind of tree and build the other. They do it with a stack of their own, so that deep
trees do not overflow that of the program. -/

/-- The sum of the sizes. -/
noncomputable def weight {T : Type} [SizeOf T] : List (String × T) → Nat
  | [] => 1
  | m :: ms => sizeOf m.2 + weight ms + 1

/-- What a tree is: a scalar, with its result or an error, or an array or object with its parts. In arrays the names
are empty. -/
inductive Part (T S ε : Type) [SizeOf T] (t : T) where
  | scalar (result : Except ε S)
  | node (isObject : Bool) (parts : List (String × T)) (smaller : weight parts < sizeOf t)

/-- The arrays and objects around the innermost one: the name of the part that is open, the parts that follow, and the
results of those before, the last first. -/
inductive Unfinished (T S : Type) where
  | nil
  | cons (isObject : Bool) (name : String) (parts : List (String × T)) (done : List (String × S)) (rest : Unfinished T S)

noncomputable def Unfinished.weight {T S : Type} [SizeOf T] : Unfinished T S → Nat
  | .nil => 0
  | .cons _ _ parts _ rest => Internal.weight parts + rest.weight + 1

/-- Convert the parts that are left, then what is around. -/
@[specialize] def convertFrom {T S ε : Type} [SizeOf T] (view : (t : T) → Part T S ε t) (close : Bool → List (String × S) → S)
    (isObject : Bool) (parts : List (String × T)) (done : List (String × S)) (rest : Unfinished T S) : Except ε S :=
  match parts with
  | (k, t) :: parts =>
    match view t with
    | .scalar (.ok s) => convertFrom view close isObject parts ((k, s) :: done) rest
    | .scalar (.error e) => .error e
    | .node o parts' _ => convertFrom view close o parts' [] (.cons isObject k parts done rest)
  | [] =>
    let s := close isObject done.reverse
    match rest with
    | .nil => .ok s
    | .cons o k parts done rest => convertFrom view close o parts ((k, s) :: done) rest
termination_by weight parts + rest.weight
decreasing_by all_goals simp only [weight, Unfinished.weight]; omega

/-- Convert a tree. -/
@[inline] def convert {T S ε : Type} [SizeOf T] (view : (t : T) → Part T S ε t) (close : Bool → List (String × S) → S) (t : T) :
    Except ε S :=
  match view t with
  | .scalar r => r
  | .node o parts _ => convertFrom view close o parts [] .nil

theorem weight_map {T : Type} [SizeOf T] (es : List T) : weight (es.map fun t => ("", t)) = sizeOf es := by
  induction es with
  | nil => rfl
  | cons t es ih => simp only [List.map_cons, weight, ih, List.cons.sizeOf_spec]; omega

theorem weight_zip {T : Type} [SizeOf T] : ∀ (ks : List String) (ts : List T), weight (ks.zip ts) ≤ sizeOf ts
  | [], ts => by cases ts <;> simp [weight] <;> omega
  | _ :: _, [] => by simp [weight]
  | _ :: ks, t :: ts => by
    have := weight_zip ks ts
    simp only [List.zip_cons_cons, weight, List.cons.sizeOf_spec]; omega

theorem weight_append {T : Type} [SizeOf T] (l l' : List (String × T)) : weight (l ++ l') + 1 = weight l + weight l' := by
  induction l with
  | nil => simp only [List.nil_append, weight]; omega
  | cons m l ih => simp only [List.cons_append, weight]; omega

open Std.DTreeMap.Internal in
theorem weight_impl {T : Type} [SizeOf T] (t : Impl String fun _ => T) :
    weight (t.toListModel.map fun m => (m.1, m.2)) ≤ sizeOf t := by
  induction t with
  | leaf => simp [Impl.toListModel, weight]
  | inner n k v l r h1 h2 =>
    have := weight_append (l.toListModel.map fun m => (m.1, m.2)) ((k, v) :: r.toListModel.map fun m => (m.1, m.2))
    simp only [Impl.toListModel, List.map_append, List.map_cons, Impl.inner.sizeOf_spec, weight] at this ⊢
    omega

theorem weight_map_toList {T : Type} [SizeOf T] (m : Std.TreeMap.Raw String T) : weight m.toList < sizeOf m := by
  obtain ⟨⟨t⟩⟩ := m
  have := weight_impl t
  simp only [Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList, Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map,
    Std.TreeMap.Raw.mk.sizeOf_spec, Std.DTreeMap.Raw.mk.sizeOf_spec]
  omega

end Internal

open Internal

/-! ## Numbers -/

namespace JsonNumber

/-- The same number, if it needs at most `maxZeros` zeros after its coefficient; `none` is no limit. -/
@[inline] def toLeanUpTo? (maxZeros : Option Nat) (n : JsonNumber) : Except ConvertError Lean.JsonNumber :=
  if n.exp ≤ 0 then .ok ⟨(Internal.JsonNumber.signed n), n.exp.natAbs⟩
  else Internal.JsonNumber.limited maxZeros n.exp.toNat fun _ => ⟨(Internal.JsonNumber.signed n) * pow10 n.exp.toNat, 0⟩

/-- Convert to `Lean.JsonNumber` exactly, expanding positive exponents into the integer mantissa. For example,
`1e1000000000` creates a mantissa of about 400 MB, and an exponent of 2^32 or more on a nonzero coefficient makes `Nat.pow`
panic, which cannot be caught and ends the program. Use `toLeanUpTo?`, which refuses more than `2^32 - 1` zeros even without a
limit, if you don't control the input. -/
@[inline] def toLean (n : JsonNumber) : Lean.JsonNumber :=
  if n.exp ≤ 0 then ⟨(Internal.JsonNumber.signed n), n.exp.natAbs⟩ else ⟨(Internal.JsonNumber.signed n) * pow10 n.exp.toNat, 0⟩

/-- The same number. -/
def ofLean (n : Lean.JsonNumber) : JsonNumber := make (n.mantissa < 0) n.mantissa.natAbs (-n.exponent)

end JsonNumber

/-! ## Trees -/

namespace Json

/-- The parts of a tree, where `num` converts the numbers. -/
@[inline] def _root_.JsonLib.Internal.Json.parts {ε : Type} (num : JsonNumber → Except ε Lean.JsonNumber) : (j : Json) → Part Json Lean.Json ε j
  | .null => .scalar (.ok .null)
  | .bool b => .scalar (.ok (.bool b))
  | .number n c x h => .scalar (match num ⟨n, c, x, h⟩ with | .ok n => .ok (.num n) | .error e => .error e)
  | .str s => .scalar (.ok (.str s))
  | .arr es => .node false (es.toList.map fun j => ("", j)) (by
      obtain ⟨es⟩ := es
      rw [weight_map]; simp; omega)
  | .obj ns vs => .node true (ns.keys.toList.zip vs.toList) (by
      obtain ⟨vs⟩ := vs
      have := weight_zip ns.keys.toList vs
      simp; omega)

/-- The array or object of `Lean.Json` with these parts. -/
def _root_.JsonLib.Internal.Json.leanOf (isObject : Bool) (ms : List (String × Lean.Json)) : Lean.Json :=
  if isObject then .obj (.ofList ms) else .arr (ms.map (·.2)).toArray

/-- The same value as a `Lean.Json`, if no number needs more than `maxZeros` zeros after its coefficient; `none` is no limit. The
members are no longer in the order of the text. -/
def toLeanUpTo? (maxZeros : Option Nat) (j : Json) : Except ConvertError Lean.Json :=
  convert (Internal.Json.parts (·.toLeanUpTo? maxZeros)) Internal.Json.leanOf j

/-- Convert to `Lean.Json` without limiting numeric expansion. The result uses Lean's key order for object members.
Each positive exponent can expand its mantissa, as in `JsonNumber.toLean`; an exponent of 2^32 or more on a nonzero coefficient
makes `Nat.pow` panic and ends the program. Use `toLeanUpTo?`, which refuses more than `2^32 - 1` zeros even without a limit, if
you don't control the input. -/
def toLean (j : Json) : Lean.Json :=
  match convert (ε := Empty) (Internal.Json.parts fun n => .ok n.toLean) Internal.Json.leanOf j with
  | .ok l => l

/-- The parts of a `Lean.Json`. -/
@[inline] def _root_.JsonLib.Internal.Json.leanParts : (l : Lean.Json) → Part Lean.Json Json Empty l
  | .null => .scalar (.ok .null)
  | .bool b => .scalar (.ok (.bool b))
  | .num n => .scalar (.ok (.num (.ofLean n)))
  | .str s => .scalar (.ok (.str s))
  | .arr es => .node false (es.toList.map fun j => ("", j)) (by
      obtain ⟨es⟩ := es
      rw [weight_map]; simp; omega)
  | .obj m => .node true m.toList (by
      have := weight_map_toList m
      simp; omega)

/-- The array or object with these parts. -/
def _root_.JsonLib.Internal.Json.ofParts (isObject : Bool) (ms : List (String × Json)) : Json :=
  if isObject then mkObj ms else .arr (ms.map (·.2)).toArray

/-- Convert a `Lean.Json` value to a tree, with object members in key order. -/
def ofLean (l : Lean.Json) : Json :=
  match convert Internal.Json.leanParts Internal.Json.ofParts l with
  | .ok j => j

end Json

/-! ## Typed data

A type with the instances of Lean's core library can be used with this library before its instances are
changed: `instance : ToJson T := .ofLean` and `instance : FromJson T := .ofLean`. -/

/-- The instance that writes what the one of Lean's core library gives. -/
@[reducible] def ToJson.ofLean {α : Type} [Lean.ToJson α] : ToJson α := { toJson := fun a => .ofLean (Lean.toJson a) }

/-- Read with the core `Lean.FromJson` instance after converting the node to `Lean.Json`. Core decoder errors become
`custom` errors at the input node. Conversion errors are returned separately, including `tooManyZeros` when the
document's `maxZeros` limit is exceeded. -/
@[reducible] def FromJson.ofLean {α : Type} [Lean.FromJson α] : FromJson α where
  read {d} n := match n.toJson with
    | .error e => .error e
    | .ok j => match j.toLeanUpTo? d.options.maxZeros with
      | .error e => n.convertError "Lean.Json" e
      | .ok l => match Lean.fromJson? l with
        | .ok a => .ok a
        | .error e => n.fail (.custom e)

end JsonLib
