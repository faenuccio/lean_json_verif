/-
# Building and changing a tree

`mkObj`, `find?`, `set`, `erase`, `modify`. Where a path or a name does not exist, the result is `none`, or the tree
itself for `erase`; nothing panics. An array or object to which there is no other reference is changed in place.
-/
module

public import JsonLib.Json
public import Std.Data.HashMap

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- Names and values of an object without the surplus, if their numbers differ. -/
@[inline] def trim (ns : Names) (vs : Array Json) : Names × Array Json :=
  if ns.keys.size = vs.size then (ns, vs)
  else (⟨ns.keys.extract 0 vs.size, by
    have : (ns.keys.extract 0 vs.size).toList = ns.keys.toList.take vs.size := by simp
    rw [this]; exact ns.distinct.sublist (List.take_sublist _ _)⟩, vs.extract 0 ns.keys.size)

/-- The arrays and objects on the way down. In each, `null` stands at position `i` in place of the part that is being
changed, so that this part is referred to only once. -/
inductive Trail where
  | nil
  | elem (elems : Array Json) (i : Nat) (rest : Trail)
  | member (names : Names) (values : Array Json) (i : Nat) (rest : Trail)

/-- Put `j` back, and all that is around it. -/
def Trail.close : Trail → Json → Json
  | .nil, j => j
  | .elem es i rest, j => rest.close (.arr (es.setIfInBounds i j))
  | .member ns vs i rest, j => rest.close (.obj ns (vs.setIfInBounds i j))

/-- Go down the path, change what is there, and go back. -/
@[specialize] def modifyFrom (f : Json → Json) : List PathSegment → Json → Trail → Option Json
  | [], j, t => some (t.close (f j))
  | .index i :: path, .arr es, t =>
    if h : i < es.size then
      let j := es[i]
      modifyFrom f path j (.elem (es.set i .null) i t)
    else none
  | .name k :: path, .obj ns vs, t =>
    match ns.keys.idxOf? k with
    | some i =>
      if h : i < vs.size then
        let j := vs[i]
        modifyFrom f path j (.member ns (vs.set i .null) i t)
      else none
    | none => none
  | _, _, _ => none

/-- Each name with the place of its first occurrence. -/
def nameIndex (ks : Array String) : Std.HashMap String Nat :=
  (ks.foldl (init := ((Std.HashMap.emptyWithCapacity ks.size : Std.HashMap String Nat), 0)) fun p k =>
    (p.1.insertIfNew k p.2, p.2 + 1)).1

/-- Where each name is: in the array itself, searched one by one, if there are few names; in a hash table otherwise. -/
inductive NameTable where
  | few (ks : Array String)
  | many (m : Std.HashMap String Nat)

/-- The places of the names `ks`. -/
def NameTable.of (ks : Array String) : NameTable := if ks.size ≤ 8 then .few ks else .many (nameIndex ks)

/-- The place of the first `k`, as `idxOf?` gives it. -/
@[inline] def NameTable.find? (p : NameTable) (k : String) : Option Nat :=
  match p with
  | .few ks => ks.idxOf? k
  | .many m => m[k]?

theorem sizeOf_of_mem_zip {ks : Array String} {vs : Array Json} {k : String} {v : Json} (h : (k, v) ∈ ks.zip vs) :
    sizeOf v < sizeOf vs := by
  have h1 : (k, v) ∈ (ks.zip vs).toList := Array.mem_toList_iff.2 h
  rw [Array.toList_zip] at h1
  exact Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 (List.of_mem_zip h1).2)

/-- For JSON Merge Patch: the members of the target, in their order, each removed, merged or kept as the patch, with the
names `place` and the values `vs`, says. -/
@[inline] def keptMembers (old : Array (String × Json)) (place : NameTable) (vs : Array Json)
    (merge : Json → (pv : Json) → sizeOf pv < sizeOf vs → Json) : Array (String × Json) :=
  old.filterMap fun (k, v) =>
    match place.find? k with
    | some i =>
      if hi : i < vs.size then
        if vs[i].isNull then none else some (k, merge v vs[i] (Array.sizeOf_getElem vs i hi))
      else some (k, v)
    | none => some (k, v)

/-- For JSON Merge Patch: the members of the patch that are not `null` and whose names the target does not have, in their
order, each merged into nothing. -/
@[inline] def addedMembers (ks : Array String) (vs : Array Json) (old : NameTable)
    (merge : (pv : Json) → sizeOf pv < sizeOf vs → Json) : Array (String × Json) :=
  (ks.zip vs).attach.filterMap fun ⟨(k, v), hm⟩ =>
    if v.isNull || (old.find? k).isSome then none else some (k, merge v (sizeOf_of_mem_zip hm))

end Internal

open Internal

namespace Json

/-- An object. Of members with the same name the last counts, at the place of the first. -/
def mkObj (members : List (String × Json)) : Json :=
  let ks := (members.map (·.1)).toArray
  let vs := (members.map (·.2)).toArray
  match Names.ofKeys? ks with
  | some names => .obj names vs
  | none =>
    let (ks, vs) := selectMembers true ks vs
    match Names.ofKeys? ks with
    | some names => .obj names vs
    | none => .null                                               -- does not occur

/-- The member with this name, or the element with this index. -/
@[inline] def _root_.JsonLib.Internal.Json.child? (j : Json) : PathSegment → Option Json
  | .name k => j.get? k
  | .index i => j.at? i

/-- What is at the end of the path; `none` if there is no such path. -/
def find? (j : Json) (path : Array PathSegment) : Option Json :=
  path.foldl (fun j? s => j?.bind (Internal.Json.child? · s)) (some j)

/-- The object with `v` as the value of `name`: in the place of the old value, or as the last member if there was none.
`none` if `j` is no object. This searches the names one by one; to build a large object use `mkObj`. -/
def set (j : Json) (name : String) (v : Json) : Option Json :=
  match j with
  | .obj ns vs =>
    let (⟨ks, hd⟩, vs) := trim ns vs
    match h : ks.idxOf? name with
    | some i => some (.obj ⟨ks, hd⟩ (vs.setIfInBounds i v))
    | none => some (.obj ⟨ks.push name, by
        have := Array.idxOf?_eq_none_iff.1 h
        rw [Array.toList_push, List.nodup_append]
        refine ⟨hd, by simp, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton] at hb
        subst hb; subst e
        exact this (Array.mem_toList_iff.1 ha)⟩ (vs.push v))
  | _ => none

/-- The object without the member `name`; the order of the others stays. What has no such member is not changed. -/
def erase (j : Json) (name : String) : Json :=
  match j with
  | .obj ⟨ks, hd⟩ vs =>
    match ks.idxOf? name with
    | some i => .obj ⟨ks.eraseIdxIfInBounds i, by
        rw [Array.toList_eraseIdxIfInBounds]; exact hd.sublist (List.eraseIdx_sublist _ _)⟩ (vs.eraseIdxIfInBounds i)
    | none => .obj ⟨ks, hd⟩ vs
  | j => j

/-- The tree in which `f` is applied to what is at the end of the path; `none` if there is no such path. -/
@[inline] def modify (j : Json) (path : Array PathSegment) (f : Json → Json) : Option Json :=
  modifyFrom f path.toList j .nil

/-- **JSON Merge Patch** (RFC 7396): `target` changed as `patch` says. A patch that is no object replaces the target. A patch
that is an object changes the target member by member, and makes an object of it first if it is none: a member of the patch
with the value `null` removes the member of that name, and any other member is merged into the member of the target of that
name (or into nothing, if there is none). Members that the patch does not name stay as they are. So a patch cannot set a
member to `null`, and cannot change an array except by replacing it.

The members of the result come in this order: those of the target, in their order, each merged member in its place; then
the new names, in the order of the patch. The time is linear in the sizes of target and patch, and so for each object inside:
a patch of more than twelve members looks names up in tables (`NameTable`); a smaller one is applied one member after the
other, each found by a search through the names of the target. -/
def mergePatch (target patch : Json) : Json :=
  match patch with
  | .obj ns vs =>
    if ns.keys.size ≤ 12 then
      -- Few members: one after the other, each found by a search through the names of the target.
      let start := match target with
        | .obj .. => target
        | _ => .obj ⟨#[], by simp⟩ #[]
      (ns.keys.zip vs).attach.foldl (init := start) fun t ⟨(k, v), hm⟩ =>
        if v.isNull then t.erase k
        else (t.set k (mergePatch ((t.get? k).getD .null) v)).getD t
    else
      let old := target.members
      let ms := (keptMembers old (.of ns.keys) vs (fun v pv _ => mergePatch v pv) ++
        addedMembers ns.keys vs (.of (old.map (·.1))) (fun pv _ => mergePatch .null pv)).unzip
      match Names.ofKeys? ms.1 with
      | some names => .obj names ms.2
      | none => .null                                             -- does not occur
  | _ => patch
termination_by sizeOf patch
decreasing_by
  all_goals simp only [obj.sizeOf_spec]
  · have := sizeOf_of_mem_zip hm
    omega
  all_goals omega

end Json

end JsonLib
