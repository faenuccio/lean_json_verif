import Harness
import JsonLib

/-! # Our library, with the interface of the first version: `Json.parse` and `Json.compress` -/

namespace Bench

open JsonLib

deriving instance ToJson, FromJson for Record, Geometry, Properties, Feature, Canada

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

def library : Library Json where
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

def main := run library

end Bench
