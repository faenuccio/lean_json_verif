/-
# The members of an object, and `for`

`Doc.Node.members?` gives each name once, with the value that the option for repeated names chooses, as `get?` does.
`for x in n do` goes through the elements of an array without making an array of them.
-/
module

public import Std.Data.TreeMap
public import JsonLib.Doc
-- For the `csimp` theorem `str?_checked`: the names that `Distinct.put` takes with `str?` are then not checked for UTF-8 again.
public import JsonLib.Internal.Checked

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- The members so far, and the place of each name among them. -/
structure Distinct (d : Doc) where
  /-- the place of each name -/
  places : Std.TreeMap String Nat := {}
  /-- the members -/
  list : Array (String × d.Node) := #[]

/-- Take the member with the nodes `k` and `v`. A repeated name stays at its first place; the option decides which value it
has. -/
@[inline] def Distinct.put {d : Doc} : Distinct d → (k v : d.Node) → Except d.Error (Distinct d)
  | ⟨places, list⟩, k, v =>
    match k.str? with
    | .error e => .error e
    | .ok s =>
      match places[s]? with
      | none => let i := list.size; .ok ⟨places.insert s i, list.push (s, v)⟩
      | some i =>
        match k.choose (if h : i < list.size then list[i].2.slot else 0) v with
        | .ok p => .ok ⟨places, list.setIfInBounds i (s, Internal.node d p)⟩
        | .error e => .error e

/-- The result of one round of a loop, where the errors are also the early ends. -/
@[inline] def stepOf {ε β : Type} : Except ε (ForInStep β) → Except (Except ε β) β
  | .ok (.yield x) => .ok x
  | .ok (.done x) => .error (.ok x)
  | .error e => .error (.error e)

/-- The result of the loop. -/
@[inline] def resultOf {ε β : Type} : Except (Except ε β) β → Except ε β
  | .ok x => .ok x
  | .error r => r

end Internal

namespace Doc.Node

variable {d : Doc}

/-- The members of an object, each name once, in the order in which the names occur first. The option for repeated names
chooses the value, as for `get?`. A name with a lone surrogate is an error, unless the option is to replace it.
(`allMembers?` gives all members as they stand in the text.) -/
def members? (n : d.Node) : Except d.Error (Array (String × d.Node)) :=
  match n.foldMembers Internal.Distinct.put ({} : Internal.Distinct d) with
  | .ok ms => .ok ms.list
  | .error e => .error e

/-- `for x in n do` goes through the elements of an array, in `Except d.Error`; an error if `n` is no array. For the members
of an object write `for (name, x) in ← n.members? do`. -/
@[always_inline] instance : ForIn (Except d.Error) d.Node d.Node where
  forIn n x f :=
    if n.code = Internal.kArray then
      Internal.resultOf (foldFrom d.packed (fun x p => Internal.stepOf (f (Internal.node d p) x)) (n.slot + 1) n.entriesInside x)
    else n.wrongType "array"

end Doc.Node

end JsonLib
