/-
# The canonical text

`Json.writeCanonical` writes a tree by the rules of RFC 8785 (JCS, JSON Canonicalization Scheme), so that equal data have
equal texts, for signatures and hashes: no whitespace, members in the order of the UTF-16 code units of their names,
numbers as ECMAScript writes them. A number that is not the shortest form of a float is an error.

`canonicalFrom` first rebuilds the tree with sorted members, with a stack of the open arrays and objects, so nesting is
limited by memory only; then the ordinary writer writes it.
-/
module

public import JsonLib.Write
public import JsonLib.OfFloat
public import JsonLib.Errors

@[expose] public section

namespace JsonLib

/-- The number is the shortest form of a float. -/
def JsonNumber.isShortest (n : JsonNumber) : Bool := ofFloat? n.toFloat = some n

/-- No names. -/
def Names.empty : Names := ⟨#[], by simp⟩

namespace Internal

/-- Bytes of UTF-8 in the order of the UTF-16 code units: U+E000 to U+FFFF, which begin with 0xEE or 0xEF, come after the
characters with two code units, which begin with 0xF0 to 0xF4. -/
@[inline] def rank (b : UInt8) : UInt8 := if b = 0xEE ∨ b = 0xEF then b + 0x10 else b

/-- Whether `s` from byte `i` on is not after `t` from byte `i` on, in the order of the UTF-16 code units. They need not be
computed: the first byte that differs decides. -/
def notAfter (s t : @& String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    if h' : i < t.utf8ByteSize then
      let b := s.getUTF8Byte ⟨i⟩ h
      let c := t.getUTF8Byte ⟨i⟩ h'
      if b = c then notAfter s t (i + 1) else rank b ≤ rank c
    else false
  else true
termination_by s.utf8ByteSize - i

/-- The members in the order of their names. -/
def sortMembers (ks : List String) (vs : List Json) : List (String × Json) :=
  (ks.zip vs).mergeSort fun a b => notAfter a.1 b.1 0

theorem sortMembers_perm (ks : List String) (vs : List Json) : (sortMembers ks vs).Perm (ks.zip vs) :=
  List.mergeSort_perm _ _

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
  { path := path.toArray, kind := .notCanonical }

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

/-- What the compiled program runs. -/
def Json.writeCanonicalFast (j : Json) : Except DecodeError String :=
  match j.canonical? with
  | .ok j => .ok (Id.run (Internal.writeValueFast pure Internal.canonicalSpace true false j ""))
  | .error e => .error e

@[csimp] theorem Json.writeCanonical_fast : @Json.writeCanonical = @Json.writeCanonicalFast := by
  funext j
  unfold Json.writeCanonical Json.writeCanonicalFast
  have h : Internal.canonicalSpace.IsPlain := ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
  split
  · rw [Internal.writeValueFast_eq fun _ => h]
  · rfl

end JsonLib
