import Harness
import Measured

/-! # The library with strict defaults (repeated names refused, unknown members refused, `null` no `none`), in two modes

Measured as the earlier steps were: the texts are read with `repeatedNames := .keepLast` (`measured`), and the types of the
benchmark skip unknown members and read `null` as `none` (`@[json_allow_unknown, json_null_as_none]`), as the library did by default
before. The option `names=reject` measures the default of the library, which refuses repeated names.

* `tree`: `Json.parseBytes`, and writing of trees;
* `document`: `Doc.parseBytes`, whose values are decoded when they are asked for, and typed reading and writing, which use
  no tree.
-/

namespace Bench

open JsonLib

@[inline] def Use.number (u : Use) (n : JsonNumber) : Use :=
  { u with values := u.values + 1, numbers := u.numbers + n.coeff.toUInt64 + n.exp.natAbs.toUInt64 }

attribute [json_allow_unknown, json_null_as_none] Record Geometry Properties Feature Canada
attribute [json_allow_unknown, json_null_as_none] Address Customer Item Order Product Action Event

/-- The options of the measurements: those of the earlier steps, where the last of repeated names counted. -/
def measured : ReadOptions := { repeatedNames := .keepLast }

deriving instance FromJson, ToJson for Record, Geometry, Properties, Feature, Canada
deriving instance FromJson, ToJson for Address, Customer, Item, Order, Product, Action, Event

def typed (α : Type) [ToJson α] [FromJson α] : Typed α where
  read bytes := (fromBytes? α bytes measured).mapError toString
  write := some toJsonString

/-! ## Options -/

/-- Options as the suite writes them, such as `names=reject` and `depth=10`. -/
def readOptions (options : List String) : Except String ReadOptions :=
  options.foldlM (init := measured) fun o option =>
    match option.splitOn "=" with
    | ["names", "reject"] => .ok { o with repeatedNames := .reject }
    | ["names", "keepFirst"] => .ok { o with repeatedNames := .keepFirst }
    | ["names", "keepLast"] => .ok { o with repeatedNames := .keepLast }
    | ["surrogates", "reject"] => .ok { o with loneSurrogates := .reject }
    | ["surrogates", "replace"] => .ok { o with loneSurrogates := .replace }
    | ["bytes", n] => .ok { o with limits.maxBytes := n.toNat? }
    | ["depth", n] => .ok { o with limits.maxDepth := n.toNat? }
    | ["digits", n] => .ok { o with limits.maxDigits := n.toNat? }
    | ["length", n] => .ok { o with limits.maxStringLength := n.toNat? }
    | _ => .error s!"unknown option {option}"

/-! ## Operations of which only the memory is measured -/

/-- The text in pieces of 64 KB. -/
def pieces (bytes : ByteArray) : List ByteArray :=
  (List.range ((bytes.size + 65535) / 65536)).map fun i => bytes.extract (i * 65536) (min bytes.size ((i + 1) * 65536))

/-- A stream that keeps nothing. -/
def nowhere : IO.FS.Stream where
  flush := pure ()
  read _ := pure .empty
  write _ := pure ()
  getLine := pure ""
  putStr _ := pure ()
  isTty := pure false

def perform {α : Type} (action : IO α) : Except String α :=
  match unsafe unsafeBaseIO action.toBaseIO with
  | .ok x => .ok x
  | .error e => .error (toString e)

/-- `fromJson?` and `toJson` for the type that the schema names. -/
def fromTree (schema : String) (tree : Json) : Except String Held :=
  let read (α : Type) [FromJson α] : Except String Held := (fromJson? (α := α) tree).map (keep · fun _ => 1) |>.mapError toString
  match schema with
  | "records" => read (Array Record)
  | "naturals" => read (Array Nat)
  | "floats" => read (Array Float)
  | "strings" => read (Array String)
  | "map" => read (Std.TreeMap String Nat)
  | _ => .error "no such type"

def toTree (bytes : ByteArray) (schema : String) : Except String (Unit → Except String Held) :=
  let make (α : Type) [FromJson α] [ToJson α] : Except String (Unit → Except String Held) := do
    return keeping (← (fromBytes? α bytes measured).mapError toString) (fun x => .ok (toJson x)) fun _ => 1
  match schema with
  | "records" => make (Array Record)
  | "naturals" => make (Array Nat)
  | "floats" => make (Array Float)
  | "strings" => make (Array String)
  | "map" => make (Std.TreeMap String Nat)
  | _ => .error "no such type"

/-! ## The tree -/

namespace Tree

partial def digest (tree : Json) (d : Digest) : Digest :=
  match tree with
  | .null => d.null
  | .bool value => d.bool value
  | .number neg c x h => d.number (JsonNumber.mk neg c x h).toFloat
  | .str text => d.string text
  | .arr elements => elements.foldl (fun d element => digest element d) d.array
  | .obj names values => values.foldl (fun d value => digest value d) (names.keys.foldl Digest.name d.object)

partial def use (tree : Json) (u : Use) : Use :=
  match tree with
  | .null => u.value
  | .bool value => u.bool value
  | .number neg c x h => u.number ⟨neg, c, x, h⟩
  | .str text => u.string text
  | .arr elements => elements.foldl (fun u element => use element u) u.value
  | .obj names values => values.foldl (fun u value => use value u) (names.keys.foldl Use.name u.value)

def member (tree : Json) (key : String) : Except String Json :=
  (match tree with
    | .arr _ => tree.at? key.toNat!
    | _ => tree.get? key).elim (.error s!"no member {key}") .ok

/-- Replace the value at a place, in the arrays of the tree. -/
def set (tree : Json) (path : List String) (value : Json) : Json :=
  match path, tree with
  | [], _ => value
  | key :: path, .arr elements =>
    let i := key.toNat!
    let element := elements[i]!
    .arr ((elements.set! i .null).set! i (set element path value))
  | key :: path, .obj names values =>
    let i := (names.keys.idxOf? key).getD 0
    let element := values[i]!
    .obj names ((values.set! i .null).set! i (set element path value))
  | _, _ => tree

def read (bytes : ByteArray) : Except String Json := (Json.parseBytes bytes measured).mapError toString

/-- Change the first element, and put one more at the end. -/
def edit (tree : Json) : Except String Json :=
  match tree with
  | .arr elements => .ok (.arr ((elements.modify 0 fun _ => .str "changed").push .null))
  | .obj .. => (tree.set "a new name" .null).elim (.error "no object") .ok
  | _ => .error "nothing to edit"

/-- An operation on the tree of the text, which stays in memory. -/
def onTree {β : Type} (f : Json → Except String β) (size : β → Nat) (documents : Array ByteArray) :
    Except String (Unit → Except String Held) := do
  return keeping (← read documents[0]!) f size

def library : Library Json where
  kept := [
    ("write-bytes", fun documents _ => onTree (fun tree => .ok tree.writeBytes) ByteArray.size documents),
    ("write-stream", fun documents _ => onTree (fun tree => perform (tree.writeTo nowhere)) (fun _ => 0) documents),
    ("write-canonical", fun documents _ => onTree (fun tree => tree.writeCanonical.mapError toString) String.utf8ByteSize documents),
    ("edit-shared", fun documents _ => onTree edit (fun _ => 1) documents),
    -- Here nothing else refers to the tree.
    ("edit-own", fun documents _ => do
      let tree ← read documents[0]!
      return fun _ => return keep (← edit tree) fun _ => 1),
    ("compare", fun documents _ => do
      let other ← read documents[0]!
      onTree (fun tree => .ok (tree == other)) (·.toNat) documents),
    ("from-tree", fun documents schema => onTree (fromTree schema) (· ()) documents),
    ("to-tree", fun documents schema => toTree documents[0]! schema)]
  read
  readWith := some fun options => do
    let o ← readOptions options
    return fun bytes => (Json.parseBytes bytes o).mapError toString
  write := some fun tree => tree.write
  writeIndented := some fun tree => tree.write { layout := .indent 2 }
  lookup bytes path := do
    match ← path.foldlM member (← read bytes) with
    | .str text => return text
    | _ => throw "not a string"
  update := some fun bytes path value => return (set (← read bytes) path (.str value)).write
  digest
  use

end Tree

/-! ## The document -/

namespace Document

variable {d : Doc}

/-- The sums of a node; errors do not occur in the inputs, and would give wrong sums. -/
partial def digest (n : d.Node) (s : Digest) : Except d.Error Digest := do
  match n.kind with
  | .null => return s.null
  | .bool => return s.bool (← n.bool?)
  | .number => return s.number (← n.num?).toFloat
  | .string => return s.string (← n.str?)
  | .array => n.foldElems (fun s element => digest element s) s.array
  | .object => n.foldMembers (fun s name value => do digest value (s.name (← name.str?))) s.object

/-- Every string and name is decoded and every number converted to `JsonNumber`, as in the tree. -/
partial def use (n : d.Node) (u : Use) : Except d.Error Use := do
  match n.kind with
  | .null => return u.value
  | .bool => return u.bool (← n.bool?)
  | .number => return u.number (← n.num?)
  | .string => return u.string (← n.str?)
  | .array => n.foldElems (fun u element => use element u) u.value
  | .object => n.foldMembers (fun u name value => do use value (u.name (← name.str?))) u.value

def read (bytes : ByteArray) : Except String Doc := (Doc.parseBytes bytes measured).mapError toString

def lookup (bytes : ByteArray) (path : List String) : Except String String := do
  let d ← read bytes
  let path := path.toArray.map fun key => if key.all Char.isDigit then .index key.toNat! else .name key
  match d.root.find? path with
  | .ok (some n) => n.str?.mapError toString
  | .ok none => throw "no such member"
  | .error e => throw (toString e)

/-- The number of documents in a stream, for a program that gives blocks of it to a `LineReader`. -/
partial def countLines (h : IO.FS.Stream) (r : LineReader := .start measured) (n : Nat := 0) : IO Nat := do
  let correct (rs : Array (Nat × Except ParseError Doc)) : Nat := rs.foldl (fun n r => if r.2 matches .ok _ then n + 1 else n) 0
  let piece ← h.read 65536
  if piece.isEmpty then return n + correct r.finish.toArray
  let (rs, r) := r.feed piece
  countLines h r (n + correct rs)

def count (n _ : Nat) (line : Except ParseError Doc) : IO Nat := return if line matches .ok _ then n + 1 else n

def library : Library Doc where
  streamed := [
    ("line-reader", fun h => countLines h),
    ("fold-lines", fun h => Doc.foldLines h count 0 measured),
    ("fold-lines-blocks", fun h => Doc.foldLines h count 0 measured (blocks := true))]
  kept := [
    ("read-pieces", fun documents _ => .ok fun _ => return keep (← (Reader.read (pieces documents[0]!) measured).mapError toString) fun _ => 1),
    -- `ofBuffer` holds one more copy of the text, which is part of the memory before.
    ("read-stream", fun documents _ => do
      let buffer ← perform (IO.mkRef { data := documents[0]! ++ ByteArray.empty : IO.FS.Stream.Buffer })
      return fun _ => return keep (← (← perform (Doc.parseStream (.ofBuffer buffer) measured)).mapError toString) fun _ => 1),
    ("read-lines", fun documents _ => .ok fun _ =>
      .ok (keep (LineReader.read (pieces documents[0]!) measured) Array.size)),
    ("fold-lines", fun documents _ => do
      let buffer ← perform (IO.mkRef { data := documents[0]! ++ ByteArray.empty : IO.FS.Stream.Buffer })
      return fun _ => return keep (← perform (Doc.foldLines (.ofBuffer buffer) (fun n _ _ => pure (n + 1)) 0 measured)) id),
    ("elements", fun documents _ => do
      let d ← read documents[0]!
      return keeping d (fun d => d.root.elems?.mapError toString |>.map fun nodes => nodes.map (·.entry)) Array.size),
    ("members", fun documents _ => do
      let d ← read documents[0]!
      return keeping d (fun d => d.root.members?.mapError toString |>.map fun ms => ms.map fun m => (m.1, m.2.entry)) Array.size)]
  read
  readWith := some fun options => do
    let o ← readOptions options
    return fun bytes => (Doc.parseBytes bytes o).mapError toString
  lookup
  digest document s := (digest document.root s).toOption.getD {}
  use document u := (use document.root u).toOption.getD {}
  records := some (typed (Array Record))
  record := some (typed Record)
  canada := some (typed Canada)
  naturals := some (typed (Array Nat))
  floats := some (typed (Array Float))
  strings := some (typed (Array String))
  map := some (typed (Std.TreeMap String Nat))
  orders := some (typed (Array Order))
  products := some (typed (Array Product))
  events := some (typed (Array Event))

end Document

/-- The mode stands at the end of the library's name. -/
def main (arguments : List String) : IO UInt32 :=
  match arguments.head?.map (·.splitOn "-" |>.getLast!) with
  | some "tree" => run Tree.library arguments
  | some "document" => run Document.library arguments
  | _ => do IO.eprintln "the library's name must end in -tree or -document"; return 64

end Bench
