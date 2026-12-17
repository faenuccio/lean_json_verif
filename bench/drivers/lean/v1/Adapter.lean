import Harness
import Measured

/-! # Our library, with the interface of the first version: `Json.parse` and `Json.compress` -/

namespace Bench

open JsonLib

deriving instance ToJson, FromJson for Record, Geometry, Properties, Feature, Canada
deriving instance ToJson, FromJson for Address, Customer, Item, Order, Product, Action, Event

def parse (bytes : ByteArray) : Except String Json :=
  match String.fromUTF8? bytes with
  | some text => Json.parse text
  | none => .error "not UTF-8"

def member (tree : Json) (key : String) : Except String Json :=
  match tree with
  | .arr _ => tree.getArrVal? key.toNat!
  | _ => tree.getObjVal? key

/-- Replace the value at a place. Each container is taken out of the one above it before it is changed,
so that it is changed in place and not copied. -/
def set (tree : Json) (path : List String) (value : Json) : Json :=
  match path, tree with
  | [], _ => value
  | key :: path, .arr elements =>
    let i := key.toNat!
    let element := elements[i]!
    .arr ((elements.set! i .null).set! i (set element path value))
  | key :: path, .obj members =>
    let element := members.getD key .null
    .obj ((members.insert key .null).insert key (set element path value))
  | _, _ => tree

partial def digest (tree : Json) (d : Digest) : Digest :=
  match tree with
  | .null => d.null
  | .bool value => d.bool value
  | .num value => d.number value.toFloat
  | .str text => d.string text
  | .arr elements => elements.foldl (fun d element => digest element d) d.array
  | .obj members => members.foldl (fun d name member => digest member (d.name name)) d.object

partial def use (tree : Json) (u : Use) : Use :=
  match tree with
  | .null => u.value
  | .bool value => u.bool value
  | .num value => u.decimal value.mantissa value.exponent
  | .str text => u.string text
  | .arr elements => elements.foldl (fun u element => use element u) u.value
  | .obj members => members.foldl (fun u name member => use member (u.name name)) u.value

def typed (α : Type) [ToJson α] [FromJson α] : Typed α where
  read bytes := do fromJson? (← parse bytes)
  write := some fun value => (toJson value).compress

/-- Change the first element, and put one more at the end. -/
def edit (tree : Json) : Except String Json :=
  match tree with
  | .arr elements => .ok (.arr ((elements.modify 0 fun _ => .str "changed").push .null))
  | .obj members => .ok (.obj (members.insert "a new name" .null))
  | _ => .error "nothing to edit"

def fromTree (schema : String) (tree : Json) : Except String Held :=
  let read (α : Type) [FromJson α] : Except String Held := return keep (← (fromJson? tree : Except String α)) fun _ => 1
  match schema with
  | "records" => read (Array Record)
  | "naturals" => read (Array Nat)
  | "floats" => read (Array Float)
  | "strings" => read (Array String)
  | "map" => read (Std.TreeMap String Nat)
  | _ => .error "no such type"

def library : Library Json where
  kept := [
    ("edit-shared", fun documents _ => return keeping (← parse documents[0]!) edit fun _ => 1),
    ("edit-own", fun documents _ => do
      let tree ← parse documents[0]!
      return fun _ => return keep (← edit tree) fun _ => 1),
    ("from-tree", fun documents schema => return keeping (← parse documents[0]!) (fromTree schema) (· ()))]
  read := parse
  write := some Json.compress
  writeIndented := some fun tree => tree.pretty
  lookup bytes path := do (← path.foldlM member (← parse bytes)).getStr?
  update := some fun bytes path value => return (set (← parse bytes) path (.str value)).compress
  digest
  use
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

def main := run library

end Bench
