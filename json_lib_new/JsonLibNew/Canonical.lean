/-
# The canonical text

`Json.writeCanonical` writes a tree by the rules of RFC 8785 (JCS, JSON Canonicalization Scheme), so that equal data have
equal texts, for signatures and hashes: no whitespace, members in the order of the UTF-16 code units of their names,
numbers as ECMAScript writes them. A number that is not the shortest form of a float is an error.

`canonicalFrom` first rebuilds the tree with sorted members, with a stack of the open arrays and objects, so nesting is
limited by memory only; then the ordinary writer writes it.
-/
module

public import JsonLibNew.Write
public import JsonLibNew.OfFloat
public import JsonLibNew.Errors

@[expose] public section

namespace JsonLib

/-- The number is the shortest form of a float. -/
def JsonNumber.isShortest (n : JsonNumber) : Bool := ofFloat? n.toFloat = some n

/-- No names. -/
def Names.empty : Names := ⟨#[], by simp⟩

namespace Internal

/-- The UTF-16 code units of a string. -/
def utf16Units (s : String) : List UInt16 :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 0x10000 then [.ofNat n] else [.ofNat (0xD800 + (n - 0x10000) / 0x400), .ofNat (0xDC00 + (n - 0x10000) % 0x400)]

/-- The members in the order of their names. -/
def sortMembers (ks : List String) (vs : List Json) : List (String × Json) :=
  (((ks.map fun k => (utf16Units k, k)).zip vs).mergeSort fun a b => a.1.1 ≤ b.1.1).map fun m => (m.1.2, m.2)

theorem zip_map_fst {α β γ : Type} (f : α → γ) : ∀ (ks : List α) (vs : List β),
    (ks.map fun k => (f k, k)).zip vs = (ks.zip vs).map fun m => ((f m.1, m.1), m.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: ks, _ :: vs => by simp [zip_map_fst f ks vs]

theorem sortMembers_perm (ks : List String) (vs : List Json) : (sortMembers ks vs).Perm (ks.zip vs) := by
  unfold sortMembers
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  rw [zip_map_fst, List.map_map]
  exact .of_eq (List.map_id' _)

theorem sortMembers_nodup {ks : List String} {vs : List Json} (h : ks.Nodup) :
    ((sortMembers ks vs).map (·.1)).Nodup := by
  refine (((sortMembers_perm ks vs).map (·.1)).nodup_iff).2 (h.sublist ?_)
  clear h
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih => cases vs with
    | nil => simp
    | cons v vs => exact (ih (vs := vs)).cons_cons k

/-- The object with sorted members. -/
def sortedObject (names : Names) (vs : Array Json) : Json :=
  let ms := sortMembers names.keys.toList vs.toList
  .obj ⟨(ms.map (·.1)).toArray, by simpa using sortMembers_nodup names.distinct⟩ (ms.map (·.2)).toArray

/-- The arrays and objects around the innermost one: how many of their elements are read, and the results for those
before the one that is open. -/
inductive Rebuilt where
  | nil
  | cons (isObject : Bool) (names : Names) (values : Array Json) (i : Nat) (done : Array Json) (rest : Rebuilt)

noncomputable def Rebuilt.remaining : Rebuilt → Nat
  | .nil => 0
  | .cons _ _ vs i _ rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

/-- The path that leads to element `i` of the innermost array or object, followed by `path`. -/
def Rebuilt.path (isObject : Bool) (names : Names) (i : Nat) (rest : Rebuilt) (path : List PathSegment) :
    List PathSegment :=
  let path := (if isObject then .name (names.keys.getD i "") else .index i) :: path
  match rest with
  | .nil => path
  | .cons o ns _ i _ rest => Rebuilt.path o ns (i - 1) rest path

/-- A number that is not the shortest form of a float. -/
def notCanonical (path : List PathSegment) : DecodeError :=
  { path := path.toArray, kind := .custom "the number is not the shortest form of a floating-point number" }

/-- Rebuild the elements from `i` on, then what is around. -/
def canonicalFrom (isObject : Bool) (names : Names) (values : Array Json) (i : Nat) (done : Array Json)
    (rest : Rebuilt) : Except DecodeError Json :=
  if h : i < values.size ∧ (isObject = false ∨ i < names.keys.size) then
    match _ : values[i] with
    | .arr es => canonicalFrom false .empty es 0 #[] (.cons isObject names values (i + 1) done rest)
    | .obj ns vs => canonicalFrom true ns vs 0 #[] (.cons isObject names values (i + 1) done rest)
    | .num n =>
      if n.isShortest then canonicalFrom isObject names values (i + 1) (done.push (.num n)) rest
      else .error (notCanonical (Rebuilt.path isObject names i rest []))
    | v => canonicalFrom isObject names values (i + 1) (done.push v) rest
  else
    let v := if isObject then sortedObject names done else .arr done
    match rest with
    | .nil => .ok v
    | .cons o ns vs i done rest => canonicalFrom o ns vs i (done.push v) rest
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Rebuilt.remaining, List.drop_zero]
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    omega
  · have e := sizeOf_drop h.1
    omega
  · omega

/-- No whitespace, and numbers as ECMAScript writes them. -/
def canonicalSpace : Space := { Layout.compact.space with js := true }

end Internal

/-- The tree with the members of all objects in the order of their names; an error if a number is not the shortest form
of a float. -/
def Json.canonical? (j : Json) : Except DecodeError Json :=
  match j with
  | .arr es => Internal.canonicalFrom false .empty es 0 #[] .nil
  | .obj ns vs => Internal.canonicalFrom true ns vs 0 #[] .nil
  | .num n => if n.isShortest then .ok (.num n) else .error (Internal.notCanonical [])
  | j => .ok j

/-- The text by the rules of RFC 8785. These cover only numbers that are floats: a number that the shortest form of its
nearest float would change is an error, whose path leads to it. -/
def Json.writeCanonical (j : Json) : Except DecodeError String :=
  match j.canonical? with
  | .ok j => .ok (Id.run (Internal.writeValue pure Internal.canonicalSpace false j ""))
  | .error e => .error e

end JsonLib
