/-
# Typed writing

A type says what its tree is (`toJson`) and how to write it without one (`append`); the last field of the class is the
proof that both give the same text, so nothing else can be written. The instances here have both. For a type of one's own
`toJson` is enough, or `appendRest_step` gives the proof for an object that is written member by member.
-/
module

public import JsonLib.Internal.Append
public import JsonLib.OfFloat

@[expose] public section

namespace JsonLib

universe u

/-- Types that are written as JSON. An instance needs only `toJson`; `append` writes the text without making the tree, and
`append_eq` says that it is the same text. `deriving ToJson` gives all three. -/
class ToJson (α : Type u) where
  /-- The tree. -/
  toJson : α → Json
  /-- Append the compact text. -/
  append : α → String → String := fun a out => (toJson a).appendTo out
  /-- The text is that of the tree. -/
  append_eq : ∀ a out, append a out = (toJson a).appendTo out := by intros; rfl

export ToJson (toJson)

/-- The text of a datum, as `Json.write` writes its tree with the options `o`. With the default options, the compact text,
no tree is built, except for types whose instance has only `toJson`. -/
def toJsonString {α : Type} [ToJson α] (a : α) (o : WriteOptions := {}) : String :=
  match o with
  | { layout := .compact, asciiOnly := false, plainZeros := some 5000 } => ToJson.append a ""
  | o => (toJson a).write o

/-! ## Scalars -/

instance : ToJson Json := { toJson := id }
instance : ToJson Bool := { toJson := .bool }
instance : ToJson String where
  toJson := .str
  append s out := Internal.pushString false out s
instance : ToJson JsonNumber where
  toJson := .num
  append n out := Internal.pushNumber out n
instance : ToJson Int where
  toJson i := .num (.ofInt i)
  append i out := Internal.pushInt out i
instance : ToJson Nat where
  toJson n := .num (.ofNat n)
  append n out := Internal.pushNat out n
instance : ToJson UInt64 where
  toJson n := .num (.ofNat n.toNat)
  append n out := Internal.pushUInt64 out n
instance : ToJson Int64 where
  toJson n := .num (Internal.JsonNumber.ofInt64 n)
  append n out := Internal.pushInt64 out n

/-- The shortest number that is read as this float; -0.0 becomes 0. JSON has no numbers for the infinities and NaN ("not
a number"): they become the strings `"Infinity"`, `"-Infinity"` and `"NaN"`, which the reader of `Float` takes. -/
instance : ToJson Float where
  toJson x := match JsonNumber.ofFloat? x with
    | some n => .num n
    | none => .str (if x.isNaN then "NaN" else if x < 0 then "-Infinity" else "Infinity")
  append x out :=
    let q := Internal.shortestWord x.toBits
    if q ≠ 0 then Internal.pushDecimal out (x.toBits >>> 63 ≠ 0) (q >>> 5) (q &&& 31)
    else match JsonNumber.ofFloat? x with
      | some n => Internal.pushNumber out n
      | none => Internal.pushString false out (if x.isNaN then "NaN" else if x < 0 then "-Infinity" else "Infinity")
  append_eq x out := by
    simp only
    split
    · next h => rw [JsonNumber.ofFloat?, ite_eq_right h]; rfl
    · split <;> rfl

/-! ## Arrays, pairs, options -/

/-- Append the elements from `i` on and the closing bracket. -/
@[specialize] def Internal.appendElems {α : Type} [ToJson α] (xs : @& Array α) (i : Nat) (out : String) : String :=
  if h : i < xs.size then appendElems xs (i + 1) (ToJson.append xs[i] (if i = 0 then out else out.push ','))
  else out.push ']'
termination_by xs.size - i

theorem Internal.appendElems_eq {α : Type} [ToJson α] {xs : Array α} {i : Nat} {out : String} :
    appendElems xs i out = appendRest false #[] (xs.map toJson) i out := by
  fun_induction appendElems xs i out with
  | case1 i out h ih =>
    refine Eq.trans ih ?_
    rw [appendRest_step (i := i) (by simpa using h) (.inl rfl), ToJson.append_eq, Array.getElem_map]; rfl
  | case2 i out h => rw [appendRest_end (by simpa using h)]; rfl

@[always_inline] instance {α : Type} [ToJson α] : ToJson (Array α) where
  toJson xs := .arr (xs.map toJson)
  append xs out := Internal.appendElems xs 0 (out.push '[')
  append_eq _ _ := Internal.appendElems_eq

@[always_inline] instance {α : Type} [ToJson α] : ToJson (List α) where
  toJson xs := toJson xs.toArray
  append xs := ToJson.append xs.toArray
  append_eq _ := ToJson.append_eq _

/-- An array of two. -/
@[always_inline] instance {α β : Type} [ToJson α] [ToJson β] : ToJson (α × β) where
  toJson x := .arr #[toJson x.1, toJson x.2]
  append x out := (ToJson.append x.2 ((ToJson.append x.1 (out.push '[')).push ',')).push ']'
  append_eq x out := by
    rw [Internal.appendTo_arr, Internal.appendRest_step (by simp) (.inl rfl),
      Internal.appendRest_step (by simp) (.inl rfl), Internal.appendRest_end (by simp), ToJson.append_eq,
      ToJson.append_eq]
    rfl

/-- `none` is `null`. -/
@[always_inline] instance {α : Type} [ToJson α] : ToJson (Option α) where
  toJson | none => .null | some a => toJson a
  append | none, out => out ++ "null" | some a, out => ToJson.append a out
  append_eq
    | none, _ => rfl
    | some _, _ => ToJson.append_eq _ _

end JsonLib
