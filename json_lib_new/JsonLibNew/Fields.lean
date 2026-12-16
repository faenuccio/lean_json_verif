/-
# The parts of derived readers

What `deriving FromJson` composes. A structure is read in one pass over the members: `Doc.Node.entries` keeps for each
name the entry of the value that the option for repeated names chooses. A constructor with arguments is an object with
one name, one without arguments is a string: `Doc.Node.variant`.
-/
module

public import JsonLibNew.FromJson

@[expose] public section

namespace JsonLib.Doc

open Internal

variable {d : Doc}

namespace Node

/-- The first place from `i` on where `names` has the string or name `k`; `names.size` if there is none. -/
def place (k : d.Node) (names : @& Array String) (i : Nat := 0) : Nat :=
  if h : i < names.size then
    if k.is names[i] then i else k.place names (i + 1)
  else names.size

/-- A string or name as errors show it: lone surrogates as U+FFFD. -/
def display (k : d.Node) : String := (string? d.bytes true (k.start + 1).toUSize k.second).getD ""

/-- For each of the `names` the entry of the value of the member with this name, 0 if there is none. Of repeated names
the option decides. A member with another name is the error `unknown`, or is ignored. -/
@[inline] def entries (n : d.Node) (names : Array String) (unknown : Option (String → DecodeError.Kind)) :
    Except d.Error (Array Nat) :=
  n.foldMembers (fun s k v =>
    let i := k.place names
    if h : i < s.size then
      match k.choose s[i] v with
      | .ok p => .ok (s.set i p h)
      | .error e => .error e
    else match unknown with
      | some f => k.fail (f k.display)
      | none => .ok s) (Array.replicate names.size 0)

/-- The error for a name that is not one of `tagged`. -/
def nameError (plain tagged : Array String) (s : String) : DecodeError.Kind :=
  if s ∈ plain then .constructorForm s false else .unknownConstructor s (plain ++ tagged)

/-- The constructor that `n` names, by its place in `plain ++ tagged`, and the node of its arguments. Those of `plain` have
none and are strings; the others are objects with one name. -/
def variant (n : d.Node) (plain tagged : Array String) : Except d.Error (Nat × d.Node) :=
  if n.code = kString then
    let i := n.place plain
    if i < plain.size then .ok (i, n)
    else match n.str? with
      | .ok s => n.fail (if s ∈ tagged then .constructorForm s true else .unknownConstructor s (plain ++ tagged))
      | .error e => .error e
  else if n.code = kObject then
    match n.entries tagged (some (nameError plain tagged)) with
    | .ok s =>
      if s.countP (· != 0) = 1 then
        let i := s.findIdx (· != 0)
        .ok (plain.size + i, ⟨s.getD i 0⟩)
      else if tagged.size = 0 then n.wrongType "string"
      else n.fail .notOneName
    | .error e => .error e
  else n.wrongType (if tagged.size = 0 then "string" else if plain.size = 0 then "object" else "string or object")

/-- The elements of an array of the length `k`. -/
def items (n : d.Node) (k : Nat) : Except d.Error (Array d.Node) :=
  match n.elems? with
  | .ok ms => if ms.size = k then .ok ms else n.fail (.wrongLength k ms.size)
  | .error e => .error e

/-- The number of entries from that of `n` on. It is smaller for every node inside `n`. -/
@[inline] def rest (n : d.Node) : Nat := d.index.size - n.entry

end Node

namespace Decode

variable {α β : Type}

/-- The result `x`. -/
@[inline] def done (x : α) : d.Decode α := fun _ => .ok x

/-- Go on with the result of a reader. -/
@[inline] def andThen (r : d.Decode α) (f : α → d.Decode β) : d.Decode β := fun z =>
  match r z with
  | .ok x => f x z
  | .error e => .error e

/-- Go on with the result of an accessor, which needs no limit. -/
@[inline] def after (r : Except d.Error α) (f : α → d.Decode β) : d.Decode β := fun z =>
  match r with
  | .ok x => f x z
  | .error e => .error e

/-- The reader for the parts of `n` of the type that is being read: `go` for the nodes inside `n`. No reader of the library
asks it for others. -/
@[inline, instance_reducible] def inside (n : d.Node) (go : {d' : Doc} → (m : d'.Node) → m.rest < n.rest → d'.Decode α) :
    FromJson α where
  read m z := if h : m.rest < n.rest then go m h z else m.fail .impossible

end Decode

end JsonLib.Doc
