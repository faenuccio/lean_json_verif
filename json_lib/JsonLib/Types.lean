/-
# The tree

`Json` is for building and changing data. An object keeps its members in the order of the text, and its
names are distinct by construction.
-/
module

public import JsonLib.Number

@[expose] public section

namespace JsonLib

/-- The names of an object: distinct by construction, in the order of the text. -/
structure Names where
  /-- the names -/
  keys : Array String
  /-- No name occurs twice. `Names.ofKeys?` checks this. -/
  distinct : keys.toList.Nodup
  deriving DecidableEq

/-- A JSON value as a tree, for building and changing data. Every tree can be written. `==` compares values and ignores the order
of members. -/
inductive Json where
  -- The routine for runs in C (fast mode) reads this layout: reordering the constructors or the fields of `number` means
  -- updating `JSON_NULL` to `JSON_OBJ` and `JSON_NEG_OFFSET` in `c/routines.c` (see "What has to be trusted" in `README.md`).
  /-- `null` -/
  | null
  /-- `true` or `false` -/
  | bool (b : Bool)
  /-- The number `±coeff · 10^exp`, exactly, with the fields of a `JsonNumber` in place of one, so that a number is one object in
  memory. `Json.num` makes it from a `JsonNumber`, and `Json.num?` gives one back. -/
  | number (neg : Bool) (coeff : Nat) (exp : Int) (reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0)
  /-- a string; it has no lone surrogates, since a `String` cannot have any -/
  | str (s : String)
  /-- an array -/
  | arr (elems : Array Json)
  /-- The members are the pairs at equal positions. If the lengths differ, the surplus is ignored
  without a warning. -/
  | obj (names : Names) (values : Array Json)
  deriving Inhabited

namespace Json

/-- The number `n` as a value. -/
@[inline] def num (n : JsonNumber) : Json := match n with | ⟨neg, coeff, exp, h⟩ => .number neg coeff exp h

/-- The number of a value, or `none` if it is not a number. -/
@[inline] def num? : Json → Option JsonNumber
  | .number neg coeff exp h => some ⟨neg, coeff, exp, h⟩
  | _ => none

@[simp] theorem number_eq_num {neg : Bool} {coeff : Nat} {exp : Int} {h : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0} :
    Json.number neg coeff exp h = .num ⟨neg, coeff, exp, h⟩ := rfl

@[simp] theorem num_inj {a b : JsonNumber} : Json.num a = Json.num b ↔ a = b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b; simp only [num, Json.number.injEq, JsonNumber.mk.injEq]

@[simp] theorem num?_num (n : JsonNumber) : (Json.num n).num? = some n := rfl

/-- What a `match` on a value says about the case "not a number". -/
@[simp] theorem forall_ne_num {j : Json} :
    (∀ (neg : Bool) (coeff : Nat) (exp : Int) (h : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0),
      ¬ j = Json.num ⟨neg, coeff, exp, h⟩) ↔ j.num? = none := by
  constructor
  · intro k
    cases j with
    | number neg coeff exp h => exact absurd rfl (k neg coeff exp h)
    | _ => rfl
  · intro hj neg coeff exp h e
    subst e
    cases hj

/-- `forall_ne_num` for the constructor, as a `match` leaves it; to be used before `simp` rewrites inside. -/
theorem forall_ne_number {j : Json} :
    (∀ (neg : Bool) (coeff : Nat) (exp : Int) (h : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0),
      ¬ j = Json.number neg coeff exp h) ↔ j.num? = none :=
  forall_ne_num

@[simp] theorem _root_.JsonLib.JsonNumber.forall_ne {n : JsonNumber} :
    (∀ (neg : Bool) (coeff : Nat) (exp : Int) (h : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0),
      ¬ n = ⟨neg, coeff, exp, h⟩) ↔ False :=
  ⟨fun k => k n.neg n.coeff n.exp n.reduced rfl, False.elim⟩

/-! `num` is told apart from the constructors as they are from each other. -/

@[simp] theorem num_ne_null (n : JsonNumber) : Json.num n ≠ .null := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem null_ne_num (n : JsonNumber) : Json.null ≠ .num n := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem num_ne_bool (n : JsonNumber) (b : Bool) : Json.num n ≠ .bool b := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem bool_ne_num (n : JsonNumber) (b : Bool) : Json.bool b ≠ .num n := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem num_ne_str (n : JsonNumber) (s : String) : Json.num n ≠ .str s := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem str_ne_num (n : JsonNumber) (s : String) : Json.str s ≠ .num n := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem num_ne_arr (n : JsonNumber) (es : Array Json) : Json.num n ≠ .arr es := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem arr_ne_num (n : JsonNumber) (es : Array Json) : Json.arr es ≠ .num n := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem num_ne_obj (n : JsonNumber) (ns : Names) (vs : Array Json) : Json.num n ≠ .obj ns vs := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]
@[simp] theorem obj_ne_num (n : JsonNumber) (ns : Names) (vs : Array Json) : Json.obj ns vs ≠ .num n := by
  cases n; simp only [num, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Every number is `num n` for one `n`; for proofs by cases. -/
theorem num_or_not (j : Json) : (∃ n, j = .num n) ∨ j.num? = none := by
  cases j with
  | number neg coeff exp h => exact .inl ⟨⟨neg, coeff, exp, h⟩, rfl⟩
  | _ => exact .inr rfl

universe u in
/-- `cases` on a value gives a `JsonNumber` for a number. -/
@[elab_as_elim, cases_eliminator] def casesNum {motive : Json → Sort u} (null : motive .null) (bool : ∀ b, motive (.bool b))
    (num : ∀ n, motive (.num n)) (str : ∀ s, motive (.str s)) (arr : ∀ es, motive (.arr es))
    (obj : ∀ ns vs, motive (.obj ns vs)) : (j : Json) → motive j
  | .null => null
  | .bool b => bool b
  | .number neg coeff exp h => num ⟨neg, coeff, exp, h⟩
  | .str s => str s
  | .arr es => arr es
  | .obj ns vs => obj ns vs

end Json

/-- The kinds of JSON values. -/
inductive JsonKind where
  /-- `null` -/
  | null
  /-- `true` or `false` -/
  | bool
  /-- a number -/
  | number
  /-- a string -/
  | string
  /-- an array -/
  | array
  /-- an object -/
  | object
  deriving DecidableEq, Repr

end JsonLib
