import JsonLib
open JsonLib

structure Record where
  id : Nat
  name : String
  email : Option String
  active : Bool
  score : Float
  tags : Array String
  deriving Inhabited

structure Geometry where
  type : String
  coordinates : Array (Array (Float × Float))
  deriving Inhabited

structure Properties where
  name : String
  deriving Inhabited

structure Feature where
  type : String
  properties : Properties
  geometry : Geometry
  deriving Inhabited

structure Canada where
  type : String
  features : Array Feature
  deriving Inhabited

/-! The types with optional fields and alternatives. With a question mark at its end a field is left out when it is `none`, with
`deriving` of Lean core and of our library; the others are written as `null`. -/

structure Address where
  street : String
  city : String
  postcode : String
  region? : Option String
  country : String
  deriving Inhabited

structure Customer where
  id : Nat
  name : String
  email : Option String
  phone? : Option String
  address : Address
  deriving Inhabited

structure Item where
  sku : String
  title : String
  quantity : Nat
  unitPrice : Float
  discount? : Option Float
  note : Option String
  deriving Inhabited

structure Order where
  id : Nat
  createdAt : String
  status : String
  customer : Customer
  shippingAddress? : Option Address
  items : Array Item
  total : Float
  coupon : Option String
  gift : Bool
  deriving Inhabited

structure Product where
  id : Nat
  sku : String
  title : String
  subtitle : String
  description : String
  brand : String
  category : String
  barcode : String
  color : String
  price : Float
  cost : Float
  taxRate : Float
  weight : Float
  width : Float
  height : Float
  rating : Float
  reviewCount : Nat
  stock : Int
  reserved : Nat
  supplierId : Nat
  active : Bool
  featured : Bool
  tags : Array String
  createdAt : String
  updatedAt : String
  deriving Inhabited

/-- In JSON `"logout"`, `{"comment":"…"}`, and for the others an object with the name and an object of the arguments. -/
inductive Action where
  | view (page : String) (referrer : Option String) (seconds : Float) (offset : Int)
  | login (method : String) (remember : Bool)
  | logout
  | purchase (orderId : Nat) (amount : Float) (skus : Array String)
  | comment : String → Action
  deriving Inhabited

structure Event where
  id : Nat
  time : String
  user : String
  session : String
  action : Action
  deriving Inhabited


structure Wide where
  f0 : Nat
  f1 : String
  f2 : Float
  f3 : Bool
  f4 : Option String
  f5 : Nat
  f6 : String
  f7 : Float
  f8 : Bool
  f9 : Option String
  f10 : Nat
  f11 : String
  f12 : Float
  f13 : Bool
  f14 : Option String
  f15 : Nat
  f16 : String
  f17 : Float
  f18 : Bool
  f19 : Option String
  f20 : Nat
  f21 : String
  f22 : Float
  f23 : Bool
  f24 : Option String
  f25 : Nat
  f26 : String
  f27 : Float
  f28 : Bool
  f29 : Option String
  f30 : Nat
  f31 : String
  f32 : Float
  f33 : Bool
  f34 : Option String
  f35 : Nat
  f36 : String
  f37 : Float
  f38 : Bool
  f39 : Option String
  f40 : Nat
  f41 : String
  f42 : Float
  f43 : Bool
  f44 : Option String
  f45 : Nat
  f46 : String
  f47 : Float
  f48 : Bool
  f49 : Option String
  f50 : Nat
  f51 : String
  f52 : Float
  f53 : Bool
  f54 : Option String
  f55 : Nat
  f56 : String
  f57 : Float
  f58 : Bool
  f59 : Option String
  f60 : Nat
  f61 : String
  f62 : Float
  f63 : Bool
  f64 : Option String
  f65 : Nat
  f66 : String
  f67 : Float
  f68 : Bool
  f69 : Option String
  f70 : Nat
  f71 : String
  f72 : Float
  f73 : Bool
  f74 : Option String
  f75 : Nat
  f76 : String
  f77 : Float
  f78 : Bool
  f79 : Option String
  f80 : Nat
  f81 : String
  f82 : Float
  f83 : Bool
  f84 : Option String
  f85 : Nat
  f86 : String
  f87 : Float
  f88 : Bool
  f89 : Option String
  f90 : Nat
  f91 : String
  f92 : Float
  f93 : Bool
  f94 : Option String
  f95 : Nat
  f96 : String
  f97 : Float
  f98 : Bool
  f99 : Option String
  deriving Inhabited

deriving instance FromJson for Wide
deriving instance FromJson for Record, Geometry, Properties, Feature, Canada
deriving instance FromJson for Address, Customer, Item, Order, Product, Action, Event

/-- A record with a reader written by hand. -/
structure HRecord where
  id : Nat
  name : String
  email : Option String
  active : Bool
  score : Float
  tags : Array String

instance : FromJson HRecord where
  read n := do
    let id ← n.field Nat "id"
    let name ← n.field String "name"
    let email ← n.field (Option String) "email"
    let active ← n.field Bool "active"
    let score ← n.field Float "score"
    let tags ← n.field (Array String) "tags"
    return { id, name, email, active, score, tags }

/-- The same with `str?` and `get?` directly. -/
structure NameList where
  names : Array String

instance : FromJson NameList where
  read n := do
    let ns ← n.elems?
    let mut out := #[]
    for m in ns do
      match ← m.get? "name" with
      | some k => out := out.push (← k.str?)
      | none => pure ()
    return ⟨out⟩

def dir := "/home/oliver/.cache/lean-json-verif-scratch/typed-direct/data/"

@[noinline] def typedOf (schema : String) (b : ByteArray) : Nat :=
  match schema with
  | "records" => match fromBytes? (Array Record) b with | .ok a => a.size | .error _ => 0
  | "orders" => match fromBytes? (Array Order) b with | .ok a => a.size | .error _ => 0
  | "products" => match fromBytes? (Array Product) b with | .ok a => a.size | .error _ => 0
  | "events" => match fromBytes? (Array Event) b with | .ok a => a.size | .error _ => 0
  | "canada" => match fromBytes? Canada b with | .ok a => a.features.size | .error _ => 0
  | "strings" => match fromBytes? (Array String) b with | .ok a => a.size | .error _ => 0
  | "wide" => match fromBytes? (Array Wide) b with | .ok a => a.size | .error _ => 0
  | "matrix" => match fromBytes? (Array (Array Float)) b with | .ok a => a.size | .error _ => 0
  | "record" => match fromBytes? Record b with | .ok a => a.id | .error _ => 0
  | "order" => match fromBytes? Order b with | .ok a => a.id | .error _ => 0
  | "nats" => match fromBytes? (Array Nat) b with | .ok a => a.size | .error _ => 0
  | "hrecords" => match fromBytes? (Array HRecord) b with | .ok a => a.size | .error _ => 0
  | "names" => match fromBytes? NameList b with | .ok a => a.names.size | .error _ => 0
  | "tree" => match Json.parseBytes b with
    | .ok j => match fromJson? (α := Array Record) j with | .ok a => a.size | .error _ => 0
    | .error _ => 0
  | _ => 0

@[noinline] def indexOnly (b : ByteArray) : Nat :=
  match Doc.parse b with | .ok d => d.packed.size | .error _ => 0


namespace Q
open JsonLib.Internal

/-- A result and the position after it; position 0 means failure. One object. -/
structure R (α : Type) where
  val : α
  stop : USize

@[inline] def fail {α : Type} [Inhabited α] : R α := ⟨default, 0⟩

instance {α : Type} [Inhabited α] : Inhabited (R α) := ⟨fail⟩

@[inline] def tok (a : @& ByteArray) (i : USize) (c : UInt8) : USize :=
  let j := skipWs a i
  if byteAt a j = c then j + 1 else 0

@[inline] def str (a : @& ByteArray) (i : USize) : R String :=
  let j := skipWs a i
  if byteAt a j = 0x22 then
    let v := stringEnd a (j + 1) false
    if v = 0 then fail else
    match string? a false (j + 1) v with
    | some s => ⟨s, (v / 2).toUSize⟩
    | none => fail
  else fail

@[noinline] def natSlow (a : @& ByteArray) (j e : USize) : R Nat :=
  match (number a j e).toNatUpTo? none with | .ok n => ⟨n, e⟩ | .error _ => fail

@[inline] def nat (a : @& ByteArray) (i : USize) : R Nat :=
  let j := skipWs a i
  let b := byteAt a j
  if 0x30 ≤ b ∧ b ≤ 0x39 then
    let e := integerEnd a j
    if e = 0 then fail else
    if e - j ≤ 18 then
      let w := wordAt a j e
      if w < 0x8000000000000000 then ⟨w.toNat, e⟩ else natSlow a j e
    else natSlow a j e
  else fail

@[inline] def int (a : @& ByteArray) (i : USize) : R Int :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then
    let e := integerEnd a (if b = 0x2D then j + 1 else j)
    if e = 0 then fail else
    let w := if e - j ≤ 18 then wordAt a j e else noWord
    if w = noWord then
      match (number a j e).toIntUpTo? none with | .ok n => ⟨n, e⟩ | .error _ => fail
    else ⟨w.toInt64.toInt, e⟩
  else fail

@[inline] def float (a : @& ByteArray) (i : USize) : R Float :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then
    let e := integerEnd a (if b = 0x2D then j + 1 else j)
    if e = 0 then fail else ⟨floatAt a j e, e⟩
  else fail

@[inline] def bool (a : @& ByteArray) (i : USize) : R Bool :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x74 then ⟨true, literalEnd a (j + 1) [0x72, 0x75, 0x65]⟩
  else if b = 0x66 then ⟨false, literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]⟩
  else fail

@[inline] def opt {α : Type} (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) : R (Option α) :=
  let j := skipWs a i
  if byteAt a j = 0x6E then ⟨none, literalEnd a (j + 1) [0x75, 0x6C, 0x6C]⟩
  else let r := f a j; if r.stop = 0 then fail else ⟨some r.val, r.stop⟩

@[specialize] partial def elems {α : Type} [Inhabited α] (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) (acc : Array α) : R (Array α) :=
  let r := f a i
  if r.stop = 0 then fail else
  let acc := acc.push r.val
  let j := skipWs a r.stop
  let b := byteAt a j
  if b = 0x2C then elems f a (j + 1) acc else if b = 0x5D then ⟨acc, j + 1⟩ else fail

@[inline] def arr {α : Type} [Inhabited α] (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) : R (Array α) :=
  let j := tok a i 0x5B
  if j = 0 then fail else
  let k := tok a j 0x5D
  if k ≠ 0 then ⟨#[], k⟩ else elems f a j (Array.emptyWithCapacity 8)

@[inline] def pair {α β : Type} [Inhabited α] [Inhabited β] (f : ByteArray → USize → R α) (g : ByteArray → USize → R β) (a : ByteArray) (i : USize) : R (α × β) :=
  let j := tok a i 0x5B
  if j = 0 then fail else
  let x := f a j
  if x.stop = 0 then fail else
  let k := tok a x.stop 0x2C
  if k = 0 then fail else
  let y := g a k
  if y.stop = 0 then fail else
  let e := tok a y.stop 0x5D
  if e = 0 then fail else ⟨(x.val, y.val), e⟩

/-- Skip any value, checking it; 0 if it is wrong. -/
partial def skip (a : ByteArray) (i : USize) : USize :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x22 then let v := stringEnd a (j + 1) false; if v = 0 then 0 else (v / 2).toUSize
  else if b = 0x5B then
    let k := tok a (j + 1) 0x5D
    if k ≠ 0 then k else
      let rec go (i : USize) : USize :=
        let e := skip a i
        if e = 0 then 0 else
        let k := skipWs a e; let c := byteAt a k
        if c = 0x2C then go (k + 1) else if c = 0x5D then k + 1 else 0
      go (j + 1)
  else if b = 0x7B then
    let k := tok a (j + 1) 0x7D
    if k ≠ 0 then k else
      let rec go2 (i : USize) : USize :=
        let s := skipWs a i
        if byteAt a s ≠ 0x22 then 0 else
        let v := stringEnd a (s + 1) false
        if v = 0 then 0 else
        let k := tok a (v / 2).toUSize 0x3A
        if k = 0 then 0 else
        let e := skip a k
        if e = 0 then 0 else
        let k := skipWs a e; let c := byteAt a k
        if c = 0x2C then go2 (k + 1) else if c = 0x7D then k + 1 else 0
      go2 (j + 1)
  else if b = 0x6E then literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
  else if b = 0x74 then literalEnd a (j + 1) [0x72, 0x75, 0x65]
  else if b = 0x66 then literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
  else if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then integerEnd a (if b = 0x2D then j + 1 else j)
  else 0

/-- The place of the name at `j + 1` (ending at `v`) among `names`, the one at `hint` first. -/
@[inline] def placeOf (a : @& ByteArray) (j : USize) (v : Nat) (names : @& Array String) (hint : Nat) : Nat :=
  let l := v / 2 - 1 - (j + 1).toNat
  if v % 2 = 1 then
    match string? a false (j + 1) v with
    | some s => names.idxOf s
    | none => names.size
  else
    if h : hint < names.size then
      if l == names[hint].utf8ByteSize && equalFrom a (j + 1) names[hint] 0 then hint
      else Id.run do
        for h : k in [0:names.size] do
          if l == names[k].utf8ByteSize && equalFrom a (j + 1) names[k] 0 then return k
        return names.size
    else Id.run do
      for h : k in [0:names.size] do
        if l == names[k].utf8ByteSize && equalFrom a (j + 1) names[k] 0 then return k
      return names.size

@[inline] def top {α : Type} (f : ByteArray → USize → R α) (b : ByteArray) : Option α :=
  let r := f b 0
  if r.stop ≠ 0 ∧ skipWs b r.stop = b.usize then some r.val else none

structure Record_Acc where
  seen0 : UInt64 := 0
  id : Nat := default
  name : String := default
  email : Option String := default
  active : Bool := default
  score : Float := default
  tags : Array String := default
  deriving Inhabited

def Record_names : Array String := #["id", "name", "email", "active", "score", "tags"]

@[noinline] def Record_set0 (r : Record_Acc) (x : Nat) : Record_Acc := { r with id := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Record_set1 (r : Record_Acc) (x : String) : Record_Acc := { r with name := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Record_set2 (r : Record_Acc) (x : Option String) : Record_Acc := { r with email := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Record_set3 (r : Record_Acc) (x : Bool) : Record_Acc := { r with active := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Record_set4 (r : Record_Acc) (x : Float) : Record_Acc := { r with score := x, seen0 := r.seen0 ||| 16 }
@[noinline] def Record_set5 (r : Record_Acc) (x : Array String) : Record_Acc := { r with tags := x, seen0 := r.seen0 ||| 32 }
mutual
@[noinline] partial def Record_next (a : ByteArray) (r : Record_Acc) (e : USize) (p : Nat) : R Record_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Record_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Record_mem (a : ByteArray) (i : USize) (r : Record_Acc) (hint : Nat) : R Record_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Record_names hint
    let next (r : Record_Acc) (e : USize) : R Record_Acc := Record_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Record_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Record_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Record_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Record_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Record_set4 r x) y.stop
    else if p = 5 then if r.seen0 &&& 32 ≠ 0 then fail else let y := (arr str) a k; if y.stop = 0 then fail else let x := y.val; next (Record_set5 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Record_scan (a : ByteArray) (i : USize) : R Record :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Record_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Record_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 59 = 59 then ⟨{ id := r.id, name := r.name, email := r.email, active := r.active, score := r.score, tags := r.tags }, res.stop⟩ else fail

structure Properties_Acc where
  seen0 : UInt64 := 0
  name : String := default
  deriving Inhabited

def Properties_names : Array String := #["name"]

@[noinline] def Properties_set0 (r : Properties_Acc) (x : String) : Properties_Acc := { r with name := x, seen0 := r.seen0 ||| 1 }
mutual
@[noinline] partial def Properties_next (a : ByteArray) (r : Properties_Acc) (e : USize) (p : Nat) : R Properties_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Properties_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Properties_mem (a : ByteArray) (i : USize) (r : Properties_Acc) (hint : Nat) : R Properties_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Properties_names hint
    let next (r : Properties_Acc) (e : USize) : R Properties_Acc := Properties_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Properties_set0 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Properties_scan (a : ByteArray) (i : USize) : R Properties :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Properties_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Properties_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 1 = 1 then ⟨{ name := r.name }, res.stop⟩ else fail

structure Geometry_Acc where
  seen0 : UInt64 := 0
  type : String := default
  coordinates : Array (Array (Float × Float)) := default
  deriving Inhabited

def Geometry_names : Array String := #["type", "coordinates"]

@[noinline] def Geometry_set0 (r : Geometry_Acc) (x : String) : Geometry_Acc := { r with type := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Geometry_set1 (r : Geometry_Acc) (x : Array (Array (Float × Float))) : Geometry_Acc := { r with coordinates := x, seen0 := r.seen0 ||| 2 }
mutual
@[noinline] partial def Geometry_next (a : ByteArray) (r : Geometry_Acc) (e : USize) (p : Nat) : R Geometry_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Geometry_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Geometry_mem (a : ByteArray) (i : USize) (r : Geometry_Acc) (hint : Nat) : R Geometry_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Geometry_names hint
    let next (r : Geometry_Acc) (e : USize) : R Geometry_Acc := Geometry_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Geometry_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := (arr (arr (pair float float))) a k; if y.stop = 0 then fail else let x := y.val; next (Geometry_set1 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Geometry_scan (a : ByteArray) (i : USize) : R Geometry :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Geometry_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Geometry_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 3 = 3 then ⟨{ type := r.type, coordinates := r.coordinates }, res.stop⟩ else fail

structure Feature_Acc where
  seen0 : UInt64 := 0
  type : String := default
  properties : Properties := default
  geometry : Geometry := default
  deriving Inhabited

def Feature_names : Array String := #["type", "properties", "geometry"]

@[noinline] def Feature_set0 (r : Feature_Acc) (x : String) : Feature_Acc := { r with type := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Feature_set1 (r : Feature_Acc) (x : Properties) : Feature_Acc := { r with properties := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Feature_set2 (r : Feature_Acc) (x : Geometry) : Feature_Acc := { r with geometry := x, seen0 := r.seen0 ||| 4 }
mutual
@[noinline] partial def Feature_next (a : ByteArray) (r : Feature_Acc) (e : USize) (p : Nat) : R Feature_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Feature_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Feature_mem (a : ByteArray) (i : USize) (r : Feature_Acc) (hint : Nat) : R Feature_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Feature_names hint
    let next (r : Feature_Acc) (e : USize) : R Feature_Acc := Feature_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Feature_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := Properties_scan a k; if y.stop = 0 then fail else let x := y.val; next (Feature_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := Geometry_scan a k; if y.stop = 0 then fail else let x := y.val; next (Feature_set2 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Feature_scan (a : ByteArray) (i : USize) : R Feature :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Feature_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Feature_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 7 = 7 then ⟨{ type := r.type, properties := r.properties, geometry := r.geometry }, res.stop⟩ else fail

structure Canada_Acc where
  seen0 : UInt64 := 0
  type : String := default
  features : Array Feature := default
  deriving Inhabited

def Canada_names : Array String := #["type", "features"]

@[noinline] def Canada_set0 (r : Canada_Acc) (x : String) : Canada_Acc := { r with type := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Canada_set1 (r : Canada_Acc) (x : Array Feature) : Canada_Acc := { r with features := x, seen0 := r.seen0 ||| 2 }
mutual
@[noinline] partial def Canada_next (a : ByteArray) (r : Canada_Acc) (e : USize) (p : Nat) : R Canada_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Canada_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Canada_mem (a : ByteArray) (i : USize) (r : Canada_Acc) (hint : Nat) : R Canada_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Canada_names hint
    let next (r : Canada_Acc) (e : USize) : R Canada_Acc := Canada_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Canada_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := (arr Feature_scan) a k; if y.stop = 0 then fail else let x := y.val; next (Canada_set1 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Canada_scan (a : ByteArray) (i : USize) : R Canada :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Canada_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Canada_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 3 = 3 then ⟨{ type := r.type, features := r.features }, res.stop⟩ else fail

structure Address_Acc where
  seen0 : UInt64 := 0
  street : String := default
  city : String := default
  postcode : String := default
  regionQ : Option String := default
  country : String := default
  deriving Inhabited

def Address_names : Array String := #["street", "city", "postcode", "region", "country"]

@[noinline] def Address_set0 (r : Address_Acc) (x : String) : Address_Acc := { r with street := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Address_set1 (r : Address_Acc) (x : String) : Address_Acc := { r with city := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Address_set2 (r : Address_Acc) (x : String) : Address_Acc := { r with postcode := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Address_set3 (r : Address_Acc) (x : Option String) : Address_Acc := { r with regionQ := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Address_set4 (r : Address_Acc) (x : String) : Address_Acc := { r with country := x, seen0 := r.seen0 ||| 16 }
mutual
@[noinline] partial def Address_next (a : ByteArray) (r : Address_Acc) (e : USize) (p : Nat) : R Address_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Address_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Address_mem (a : ByteArray) (i : USize) (r : Address_Acc) (hint : Nat) : R Address_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Address_names hint
    let next (r : Address_Acc) (e : USize) : R Address_Acc := Address_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Address_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Address_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Address_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Address_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Address_set4 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Address_scan (a : ByteArray) (i : USize) : R Address :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Address_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Address_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 23 = 23 then ⟨{ street := r.street, city := r.city, postcode := r.postcode, region? := r.regionQ, country := r.country }, res.stop⟩ else fail

structure Customer_Acc where
  seen0 : UInt64 := 0
  id : Nat := default
  name : String := default
  email : Option String := default
  phoneQ : Option String := default
  address : Address := default
  deriving Inhabited

def Customer_names : Array String := #["id", "name", "email", "phone", "address"]

@[noinline] def Customer_set0 (r : Customer_Acc) (x : Nat) : Customer_Acc := { r with id := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Customer_set1 (r : Customer_Acc) (x : String) : Customer_Acc := { r with name := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Customer_set2 (r : Customer_Acc) (x : Option String) : Customer_Acc := { r with email := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Customer_set3 (r : Customer_Acc) (x : Option String) : Customer_Acc := { r with phoneQ := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Customer_set4 (r : Customer_Acc) (x : Address) : Customer_Acc := { r with address := x, seen0 := r.seen0 ||| 16 }
mutual
@[noinline] partial def Customer_next (a : ByteArray) (r : Customer_Acc) (e : USize) (p : Nat) : R Customer_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Customer_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Customer_mem (a : ByteArray) (i : USize) (r : Customer_Acc) (hint : Nat) : R Customer_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Customer_names hint
    let next (r : Customer_Acc) (e : USize) : R Customer_Acc := Customer_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Customer_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Customer_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Customer_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Customer_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := Address_scan a k; if y.stop = 0 then fail else let x := y.val; next (Customer_set4 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Customer_scan (a : ByteArray) (i : USize) : R Customer :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Customer_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Customer_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 19 = 19 then ⟨{ id := r.id, name := r.name, email := r.email, phone? := r.phoneQ, address := r.address }, res.stop⟩ else fail

structure Item_Acc where
  seen0 : UInt64 := 0
  sku : String := default
  title : String := default
  quantity : Nat := default
  unitPrice : Float := default
  discountQ : Option Float := default
  note : Option String := default
  deriving Inhabited

def Item_names : Array String := #["sku", "title", "quantity", "unitPrice", "discount", "note"]

@[noinline] def Item_set0 (r : Item_Acc) (x : String) : Item_Acc := { r with sku := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Item_set1 (r : Item_Acc) (x : String) : Item_Acc := { r with title := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Item_set2 (r : Item_Acc) (x : Nat) : Item_Acc := { r with quantity := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Item_set3 (r : Item_Acc) (x : Float) : Item_Acc := { r with unitPrice := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Item_set4 (r : Item_Acc) (x : Option Float) : Item_Acc := { r with discountQ := x, seen0 := r.seen0 ||| 16 }
@[noinline] def Item_set5 (r : Item_Acc) (x : Option String) : Item_Acc := { r with note := x, seen0 := r.seen0 ||| 32 }
mutual
@[noinline] partial def Item_next (a : ByteArray) (r : Item_Acc) (e : USize) (p : Nat) : R Item_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Item_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Item_mem (a : ByteArray) (i : USize) (r : Item_Acc) (hint : Nat) : R Item_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Item_names hint
    let next (r : Item_Acc) (e : USize) : R Item_Acc := Item_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Item_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Item_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Item_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Item_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := (opt float) a k; if y.stop = 0 then fail else let x := y.val; next (Item_set4 r x) y.stop
    else if p = 5 then if r.seen0 &&& 32 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Item_set5 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Item_scan (a : ByteArray) (i : USize) : R Item :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Item_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Item_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 15 = 15 then ⟨{ sku := r.sku, title := r.title, quantity := r.quantity, unitPrice := r.unitPrice, discount? := r.discountQ, note := r.note }, res.stop⟩ else fail

structure Order_Acc where
  seen0 : UInt64 := 0
  id : Nat := default
  createdAt : String := default
  status : String := default
  customer : Customer := default
  shippingAddressQ : Option Address := default
  items : Array Item := default
  total : Float := default
  coupon : Option String := default
  gift : Bool := default
  deriving Inhabited

def Order_names : Array String := #["id", "createdAt", "status", "customer", "shippingAddress", "items", "total", "coupon", "gift"]

@[noinline] def Order_set0 (r : Order_Acc) (x : Nat) : Order_Acc := { r with id := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Order_set1 (r : Order_Acc) (x : String) : Order_Acc := { r with createdAt := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Order_set2 (r : Order_Acc) (x : String) : Order_Acc := { r with status := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Order_set3 (r : Order_Acc) (x : Customer) : Order_Acc := { r with customer := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Order_set4 (r : Order_Acc) (x : Option Address) : Order_Acc := { r with shippingAddressQ := x, seen0 := r.seen0 ||| 16 }
@[noinline] def Order_set5 (r : Order_Acc) (x : Array Item) : Order_Acc := { r with items := x, seen0 := r.seen0 ||| 32 }
@[noinline] def Order_set6 (r : Order_Acc) (x : Float) : Order_Acc := { r with total := x, seen0 := r.seen0 ||| 64 }
@[noinline] def Order_set7 (r : Order_Acc) (x : Option String) : Order_Acc := { r with coupon := x, seen0 := r.seen0 ||| 128 }
@[noinline] def Order_set8 (r : Order_Acc) (x : Bool) : Order_Acc := { r with gift := x, seen0 := r.seen0 ||| 256 }
mutual
@[noinline] partial def Order_next (a : ByteArray) (r : Order_Acc) (e : USize) (p : Nat) : R Order_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Order_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Order_mem (a : ByteArray) (i : USize) (r : Order_Acc) (hint : Nat) : R Order_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Order_names hint
    let next (r : Order_Acc) (e : USize) : R Order_Acc := Order_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Order_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Order_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Order_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := Customer_scan a k; if y.stop = 0 then fail else let x := y.val; next (Order_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := (opt Address_scan) a k; if y.stop = 0 then fail else let x := y.val; next (Order_set4 r x) y.stop
    else if p = 5 then if r.seen0 &&& 32 ≠ 0 then fail else let y := (arr Item_scan) a k; if y.stop = 0 then fail else let x := y.val; next (Order_set5 r x) y.stop
    else if p = 6 then if r.seen0 &&& 64 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Order_set6 r x) y.stop
    else if p = 7 then if r.seen0 &&& 128 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Order_set7 r x) y.stop
    else if p = 8 then if r.seen0 &&& 256 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Order_set8 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Order_scan (a : ByteArray) (i : USize) : R Order :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Order_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Order_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 367 = 367 then ⟨{ id := r.id, createdAt := r.createdAt, status := r.status, customer := r.customer, shippingAddress? := r.shippingAddressQ, items := r.items, total := r.total, coupon := r.coupon, gift := r.gift }, res.stop⟩ else fail

structure Product_Acc where
  seen0 : UInt64 := 0
  id : Nat := default
  sku : String := default
  title : String := default
  subtitle : String := default
  description : String := default
  brand : String := default
  category : String := default
  barcode : String := default
  color : String := default
  price : Float := default
  cost : Float := default
  taxRate : Float := default
  weight : Float := default
  width : Float := default
  height : Float := default
  rating : Float := default
  reviewCount : Nat := default
  stock : Int := default
  reserved : Nat := default
  supplierId : Nat := default
  active : Bool := default
  featured : Bool := default
  tags : Array String := default
  createdAt : String := default
  updatedAt : String := default
  deriving Inhabited

def Product_names : Array String := #["id", "sku", "title", "subtitle", "description", "brand", "category", "barcode", "color", "price", "cost", "taxRate", "weight", "width", "height", "rating", "reviewCount", "stock", "reserved", "supplierId", "active", "featured", "tags", "createdAt", "updatedAt"]

@[noinline] def Product_set0 (r : Product_Acc) (x : Nat) : Product_Acc := { r with id := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Product_set1 (r : Product_Acc) (x : String) : Product_Acc := { r with sku := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Product_set2 (r : Product_Acc) (x : String) : Product_Acc := { r with title := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Product_set3 (r : Product_Acc) (x : String) : Product_Acc := { r with subtitle := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Product_set4 (r : Product_Acc) (x : String) : Product_Acc := { r with description := x, seen0 := r.seen0 ||| 16 }
@[noinline] def Product_set5 (r : Product_Acc) (x : String) : Product_Acc := { r with brand := x, seen0 := r.seen0 ||| 32 }
@[noinline] def Product_set6 (r : Product_Acc) (x : String) : Product_Acc := { r with category := x, seen0 := r.seen0 ||| 64 }
@[noinline] def Product_set7 (r : Product_Acc) (x : String) : Product_Acc := { r with barcode := x, seen0 := r.seen0 ||| 128 }
@[noinline] def Product_set8 (r : Product_Acc) (x : String) : Product_Acc := { r with color := x, seen0 := r.seen0 ||| 256 }
@[noinline] def Product_set9 (r : Product_Acc) (x : Float) : Product_Acc := { r with price := x, seen0 := r.seen0 ||| 512 }
@[noinline] def Product_set10 (r : Product_Acc) (x : Float) : Product_Acc := { r with cost := x, seen0 := r.seen0 ||| 1024 }
@[noinline] def Product_set11 (r : Product_Acc) (x : Float) : Product_Acc := { r with taxRate := x, seen0 := r.seen0 ||| 2048 }
@[noinline] def Product_set12 (r : Product_Acc) (x : Float) : Product_Acc := { r with weight := x, seen0 := r.seen0 ||| 4096 }
@[noinline] def Product_set13 (r : Product_Acc) (x : Float) : Product_Acc := { r with width := x, seen0 := r.seen0 ||| 8192 }
@[noinline] def Product_set14 (r : Product_Acc) (x : Float) : Product_Acc := { r with height := x, seen0 := r.seen0 ||| 16384 }
@[noinline] def Product_set15 (r : Product_Acc) (x : Float) : Product_Acc := { r with rating := x, seen0 := r.seen0 ||| 32768 }
@[noinline] def Product_set16 (r : Product_Acc) (x : Nat) : Product_Acc := { r with reviewCount := x, seen0 := r.seen0 ||| 65536 }
@[noinline] def Product_set17 (r : Product_Acc) (x : Int) : Product_Acc := { r with stock := x, seen0 := r.seen0 ||| 131072 }
@[noinline] def Product_set18 (r : Product_Acc) (x : Nat) : Product_Acc := { r with reserved := x, seen0 := r.seen0 ||| 262144 }
@[noinline] def Product_set19 (r : Product_Acc) (x : Nat) : Product_Acc := { r with supplierId := x, seen0 := r.seen0 ||| 524288 }
@[noinline] def Product_set20 (r : Product_Acc) (x : Bool) : Product_Acc := { r with active := x, seen0 := r.seen0 ||| 1048576 }
@[noinline] def Product_set21 (r : Product_Acc) (x : Bool) : Product_Acc := { r with featured := x, seen0 := r.seen0 ||| 2097152 }
@[noinline] def Product_set22 (r : Product_Acc) (x : Array String) : Product_Acc := { r with tags := x, seen0 := r.seen0 ||| 4194304 }
@[noinline] def Product_set23 (r : Product_Acc) (x : String) : Product_Acc := { r with createdAt := x, seen0 := r.seen0 ||| 8388608 }
@[noinline] def Product_set24 (r : Product_Acc) (x : String) : Product_Acc := { r with updatedAt := x, seen0 := r.seen0 ||| 16777216 }
mutual
@[noinline] partial def Product_next (a : ByteArray) (r : Product_Acc) (e : USize) (p : Nat) : R Product_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Product_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Product_mem (a : ByteArray) (i : USize) (r : Product_Acc) (hint : Nat) : R Product_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Product_names hint
    let next (r : Product_Acc) (e : USize) : R Product_Acc := Product_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Product_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set4 r x) y.stop
    else if p = 5 then if r.seen0 &&& 32 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set5 r x) y.stop
    else if p = 6 then if r.seen0 &&& 64 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set6 r x) y.stop
    else if p = 7 then if r.seen0 &&& 128 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set7 r x) y.stop
    else if p = 8 then if r.seen0 &&& 256 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set8 r x) y.stop
    else if p = 9 then if r.seen0 &&& 512 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set9 r x) y.stop
    else if p = 10 then if r.seen0 &&& 1024 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set10 r x) y.stop
    else if p = 11 then if r.seen0 &&& 2048 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set11 r x) y.stop
    else if p = 12 then if r.seen0 &&& 4096 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set12 r x) y.stop
    else if p = 13 then if r.seen0 &&& 8192 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set13 r x) y.stop
    else if p = 14 then if r.seen0 &&& 16384 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set14 r x) y.stop
    else if p = 15 then if r.seen0 &&& 32768 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Product_set15 r x) y.stop
    else if p = 16 then if r.seen0 &&& 65536 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Product_set16 r x) y.stop
    else if p = 17 then if r.seen0 &&& 131072 ≠ 0 then fail else let y := int a k; if y.stop = 0 then fail else let x := y.val; next (Product_set17 r x) y.stop
    else if p = 18 then if r.seen0 &&& 262144 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Product_set18 r x) y.stop
    else if p = 19 then if r.seen0 &&& 524288 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Product_set19 r x) y.stop
    else if p = 20 then if r.seen0 &&& 1048576 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Product_set20 r x) y.stop
    else if p = 21 then if r.seen0 &&& 2097152 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Product_set21 r x) y.stop
    else if p = 22 then if r.seen0 &&& 4194304 ≠ 0 then fail else let y := (arr str) a k; if y.stop = 0 then fail else let x := y.val; next (Product_set22 r x) y.stop
    else if p = 23 then if r.seen0 &&& 8388608 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set23 r x) y.stop
    else if p = 24 then if r.seen0 &&& 16777216 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Product_set24 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Product_scan (a : ByteArray) (i : USize) : R Product :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Product_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Product_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 33554431 = 33554431 then ⟨{ id := r.id, sku := r.sku, title := r.title, subtitle := r.subtitle, description := r.description, brand := r.brand, category := r.category, barcode := r.barcode, color := r.color, price := r.price, cost := r.cost, taxRate := r.taxRate, weight := r.weight, width := r.width, height := r.height, rating := r.rating, reviewCount := r.reviewCount, stock := r.stock, reserved := r.reserved, supplierId := r.supplierId, active := r.active, featured := r.featured, tags := r.tags, createdAt := r.createdAt, updatedAt := r.updatedAt }, res.stop⟩ else fail

structure View_Acc where
  seen0 : UInt64 := 0
  page : String := default
  referrer : Option String := default
  seconds : Float := default
  offset : Int := default
  deriving Inhabited

def View_names : Array String := #["page", "referrer", "seconds", "offset"]

@[noinline] def View_set0 (r : View_Acc) (x : String) : View_Acc := { r with page := x, seen0 := r.seen0 ||| 1 }
@[noinline] def View_set1 (r : View_Acc) (x : Option String) : View_Acc := { r with referrer := x, seen0 := r.seen0 ||| 2 }
@[noinline] def View_set2 (r : View_Acc) (x : Float) : View_Acc := { r with seconds := x, seen0 := r.seen0 ||| 4 }
@[noinline] def View_set3 (r : View_Acc) (x : Int) : View_Acc := { r with offset := x, seen0 := r.seen0 ||| 8 }
mutual
@[noinline] partial def View_next (a : ByteArray) (r : View_Acc) (e : USize) (p : Nat) : R View_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then View_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def View_mem (a : ByteArray) (i : USize) (r : View_Acc) (hint : Nat) : R View_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v View_names hint
    let next (r : View_Acc) (e : USize) : R View_Acc := View_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (View_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (View_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (View_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := int a k; if y.stop = 0 then fail else let x := y.val; next (View_set3 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def View_scan (a : ByteArray) (i : USize) : R Action :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R View_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else View_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 13 = 13 then ⟨Action.view r.page r.referrer r.seconds r.offset, res.stop⟩ else fail

structure Login_Acc where
  seen0 : UInt64 := 0
  method : String := default
  remember : Bool := default
  deriving Inhabited

def Login_names : Array String := #["method", "remember"]

@[noinline] def Login_set0 (r : Login_Acc) (x : String) : Login_Acc := { r with method := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Login_set1 (r : Login_Acc) (x : Bool) : Login_Acc := { r with remember := x, seen0 := r.seen0 ||| 2 }
mutual
@[noinline] partial def Login_next (a : ByteArray) (r : Login_Acc) (e : USize) (p : Nat) : R Login_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Login_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Login_mem (a : ByteArray) (i : USize) (r : Login_Acc) (hint : Nat) : R Login_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Login_names hint
    let next (r : Login_Acc) (e : USize) : R Login_Acc := Login_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Login_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Login_set1 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Login_scan (a : ByteArray) (i : USize) : R Action :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Login_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Login_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 3 = 3 then ⟨Action.login r.method r.remember, res.stop⟩ else fail

structure Purchase_Acc where
  seen0 : UInt64 := 0
  orderId : Nat := default
  amount : Float := default
  skus : Array String := default
  deriving Inhabited

def Purchase_names : Array String := #["orderId", "amount", "skus"]

@[noinline] def Purchase_set0 (r : Purchase_Acc) (x : Nat) : Purchase_Acc := { r with orderId := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Purchase_set1 (r : Purchase_Acc) (x : Float) : Purchase_Acc := { r with amount := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Purchase_set2 (r : Purchase_Acc) (x : Array String) : Purchase_Acc := { r with skus := x, seen0 := r.seen0 ||| 4 }
mutual
@[noinline] partial def Purchase_next (a : ByteArray) (r : Purchase_Acc) (e : USize) (p : Nat) : R Purchase_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Purchase_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Purchase_mem (a : ByteArray) (i : USize) (r : Purchase_Acc) (hint : Nat) : R Purchase_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Purchase_names hint
    let next (r : Purchase_Acc) (e : USize) : R Purchase_Acc := Purchase_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Purchase_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Purchase_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := (arr str) a k; if y.stop = 0 then fail else let x := y.val; next (Purchase_set2 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Purchase_scan (a : ByteArray) (i : USize) : R Action :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Purchase_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Purchase_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 7 = 7 then ⟨Action.purchase r.orderId r.amount r.skus, res.stop⟩ else fail

partial def action_scan (a : ByteArray) (i : USize) : R Action :=
  let j := skipWs a i
  if byteAt a j = 0x22 then
    let r := str a j
    if r.stop ≠ 0 ∧ r.val == "logout" then ⟨.logout, r.stop⟩ else fail
  else
  let j := tok a j 0x7B
  if j = 0 then fail else
  let r := str a j
  if r.stop = 0 then fail else
  let k := tok a r.stop 0x3A
  if k = 0 then fail else
  let s := r.val
  let x : R Action :=
    if s == "view" then View_scan a k else if s == "login" then Login_scan a k
    else if s == "purchase" then Purchase_scan a k
    else if s == "comment" then let c := str a k; if c.stop = 0 then fail else ⟨.comment c.val, c.stop⟩
    else fail
  if x.stop = 0 then fail else
  let e := tok a x.stop 0x7D
  if e = 0 then fail else ⟨x.val, e⟩

structure Event_Acc where
  seen0 : UInt64 := 0
  id : Nat := default
  time : String := default
  user : String := default
  session : String := default
  action : Action := default
  deriving Inhabited

def Event_names : Array String := #["id", "time", "user", "session", "action"]

@[noinline] def Event_set0 (r : Event_Acc) (x : Nat) : Event_Acc := { r with id := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Event_set1 (r : Event_Acc) (x : String) : Event_Acc := { r with time := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Event_set2 (r : Event_Acc) (x : String) : Event_Acc := { r with user := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Event_set3 (r : Event_Acc) (x : String) : Event_Acc := { r with session := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Event_set4 (r : Event_Acc) (x : Action) : Event_Acc := { r with action := x, seen0 := r.seen0 ||| 16 }
mutual
@[noinline] partial def Event_next (a : ByteArray) (r : Event_Acc) (e : USize) (p : Nat) : R Event_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Event_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Event_mem (a : ByteArray) (i : USize) (r : Event_Acc) (hint : Nat) : R Event_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Event_names hint
    let next (r : Event_Acc) (e : USize) : R Event_Acc := Event_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Event_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Event_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Event_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Event_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := action_scan a k; if y.stop = 0 then fail else let x := y.val; next (Event_set4 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Event_scan (a : ByteArray) (i : USize) : R Event :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Event_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Event_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 31 = 31 then ⟨{ id := r.id, time := r.time, user := r.user, session := r.session, action := r.action }, res.stop⟩ else fail

structure Wide_Acc where
  seen0 : UInt64 := 0
  seen1 : UInt64 := 0
  f0 : Nat := default
  f1 : String := default
  f2 : Float := default
  f3 : Bool := default
  f4 : Option String := default
  f5 : Nat := default
  f6 : String := default
  f7 : Float := default
  f8 : Bool := default
  f9 : Option String := default
  f10 : Nat := default
  f11 : String := default
  f12 : Float := default
  f13 : Bool := default
  f14 : Option String := default
  f15 : Nat := default
  f16 : String := default
  f17 : Float := default
  f18 : Bool := default
  f19 : Option String := default
  f20 : Nat := default
  f21 : String := default
  f22 : Float := default
  f23 : Bool := default
  f24 : Option String := default
  f25 : Nat := default
  f26 : String := default
  f27 : Float := default
  f28 : Bool := default
  f29 : Option String := default
  f30 : Nat := default
  f31 : String := default
  f32 : Float := default
  f33 : Bool := default
  f34 : Option String := default
  f35 : Nat := default
  f36 : String := default
  f37 : Float := default
  f38 : Bool := default
  f39 : Option String := default
  f40 : Nat := default
  f41 : String := default
  f42 : Float := default
  f43 : Bool := default
  f44 : Option String := default
  f45 : Nat := default
  f46 : String := default
  f47 : Float := default
  f48 : Bool := default
  f49 : Option String := default
  f50 : Nat := default
  f51 : String := default
  f52 : Float := default
  f53 : Bool := default
  f54 : Option String := default
  f55 : Nat := default
  f56 : String := default
  f57 : Float := default
  f58 : Bool := default
  f59 : Option String := default
  f60 : Nat := default
  f61 : String := default
  f62 : Float := default
  f63 : Bool := default
  f64 : Option String := default
  f65 : Nat := default
  f66 : String := default
  f67 : Float := default
  f68 : Bool := default
  f69 : Option String := default
  f70 : Nat := default
  f71 : String := default
  f72 : Float := default
  f73 : Bool := default
  f74 : Option String := default
  f75 : Nat := default
  f76 : String := default
  f77 : Float := default
  f78 : Bool := default
  f79 : Option String := default
  f80 : Nat := default
  f81 : String := default
  f82 : Float := default
  f83 : Bool := default
  f84 : Option String := default
  f85 : Nat := default
  f86 : String := default
  f87 : Float := default
  f88 : Bool := default
  f89 : Option String := default
  f90 : Nat := default
  f91 : String := default
  f92 : Float := default
  f93 : Bool := default
  f94 : Option String := default
  f95 : Nat := default
  f96 : String := default
  f97 : Float := default
  f98 : Bool := default
  f99 : Option String := default
  deriving Inhabited

def Wide_names : Array String := #["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12", "f13", "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21", "f22", "f23", "f24", "f25", "f26", "f27", "f28", "f29", "f30", "f31", "f32", "f33", "f34", "f35", "f36", "f37", "f38", "f39", "f40", "f41", "f42", "f43", "f44", "f45", "f46", "f47", "f48", "f49", "f50", "f51", "f52", "f53", "f54", "f55", "f56", "f57", "f58", "f59", "f60", "f61", "f62", "f63", "f64", "f65", "f66", "f67", "f68", "f69", "f70", "f71", "f72", "f73", "f74", "f75", "f76", "f77", "f78", "f79", "f80", "f81", "f82", "f83", "f84", "f85", "f86", "f87", "f88", "f89", "f90", "f91", "f92", "f93", "f94", "f95", "f96", "f97", "f98", "f99"]

@[noinline] def Wide_set0 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f0 := x, seen0 := r.seen0 ||| 1 }
@[noinline] def Wide_set1 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f1 := x, seen0 := r.seen0 ||| 2 }
@[noinline] def Wide_set2 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f2 := x, seen0 := r.seen0 ||| 4 }
@[noinline] def Wide_set3 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f3 := x, seen0 := r.seen0 ||| 8 }
@[noinline] def Wide_set4 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f4 := x, seen0 := r.seen0 ||| 16 }
@[noinline] def Wide_set5 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f5 := x, seen0 := r.seen0 ||| 32 }
@[noinline] def Wide_set6 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f6 := x, seen0 := r.seen0 ||| 64 }
@[noinline] def Wide_set7 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f7 := x, seen0 := r.seen0 ||| 128 }
@[noinline] def Wide_set8 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f8 := x, seen0 := r.seen0 ||| 256 }
@[noinline] def Wide_set9 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f9 := x, seen0 := r.seen0 ||| 512 }
@[noinline] def Wide_set10 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f10 := x, seen0 := r.seen0 ||| 1024 }
@[noinline] def Wide_set11 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f11 := x, seen0 := r.seen0 ||| 2048 }
@[noinline] def Wide_set12 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f12 := x, seen0 := r.seen0 ||| 4096 }
@[noinline] def Wide_set13 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f13 := x, seen0 := r.seen0 ||| 8192 }
@[noinline] def Wide_set14 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f14 := x, seen0 := r.seen0 ||| 16384 }
@[noinline] def Wide_set15 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f15 := x, seen0 := r.seen0 ||| 32768 }
@[noinline] def Wide_set16 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f16 := x, seen0 := r.seen0 ||| 65536 }
@[noinline] def Wide_set17 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f17 := x, seen0 := r.seen0 ||| 131072 }
@[noinline] def Wide_set18 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f18 := x, seen0 := r.seen0 ||| 262144 }
@[noinline] def Wide_set19 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f19 := x, seen0 := r.seen0 ||| 524288 }
@[noinline] def Wide_set20 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f20 := x, seen0 := r.seen0 ||| 1048576 }
@[noinline] def Wide_set21 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f21 := x, seen0 := r.seen0 ||| 2097152 }
@[noinline] def Wide_set22 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f22 := x, seen0 := r.seen0 ||| 4194304 }
@[noinline] def Wide_set23 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f23 := x, seen0 := r.seen0 ||| 8388608 }
@[noinline] def Wide_set24 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f24 := x, seen0 := r.seen0 ||| 16777216 }
@[noinline] def Wide_set25 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f25 := x, seen0 := r.seen0 ||| 33554432 }
@[noinline] def Wide_set26 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f26 := x, seen0 := r.seen0 ||| 67108864 }
@[noinline] def Wide_set27 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f27 := x, seen0 := r.seen0 ||| 134217728 }
@[noinline] def Wide_set28 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f28 := x, seen0 := r.seen0 ||| 268435456 }
@[noinline] def Wide_set29 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f29 := x, seen0 := r.seen0 ||| 536870912 }
@[noinline] def Wide_set30 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f30 := x, seen0 := r.seen0 ||| 1073741824 }
@[noinline] def Wide_set31 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f31 := x, seen0 := r.seen0 ||| 2147483648 }
@[noinline] def Wide_set32 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f32 := x, seen0 := r.seen0 ||| 4294967296 }
@[noinline] def Wide_set33 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f33 := x, seen0 := r.seen0 ||| 8589934592 }
@[noinline] def Wide_set34 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f34 := x, seen0 := r.seen0 ||| 17179869184 }
@[noinline] def Wide_set35 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f35 := x, seen0 := r.seen0 ||| 34359738368 }
@[noinline] def Wide_set36 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f36 := x, seen0 := r.seen0 ||| 68719476736 }
@[noinline] def Wide_set37 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f37 := x, seen0 := r.seen0 ||| 137438953472 }
@[noinline] def Wide_set38 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f38 := x, seen0 := r.seen0 ||| 274877906944 }
@[noinline] def Wide_set39 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f39 := x, seen0 := r.seen0 ||| 549755813888 }
@[noinline] def Wide_set40 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f40 := x, seen0 := r.seen0 ||| 1099511627776 }
@[noinline] def Wide_set41 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f41 := x, seen0 := r.seen0 ||| 2199023255552 }
@[noinline] def Wide_set42 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f42 := x, seen0 := r.seen0 ||| 4398046511104 }
@[noinline] def Wide_set43 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f43 := x, seen0 := r.seen0 ||| 8796093022208 }
@[noinline] def Wide_set44 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f44 := x, seen0 := r.seen0 ||| 17592186044416 }
@[noinline] def Wide_set45 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f45 := x, seen0 := r.seen0 ||| 35184372088832 }
@[noinline] def Wide_set46 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f46 := x, seen0 := r.seen0 ||| 70368744177664 }
@[noinline] def Wide_set47 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f47 := x, seen0 := r.seen0 ||| 140737488355328 }
@[noinline] def Wide_set48 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f48 := x, seen0 := r.seen0 ||| 281474976710656 }
@[noinline] def Wide_set49 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f49 := x, seen0 := r.seen0 ||| 562949953421312 }
@[noinline] def Wide_set50 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f50 := x, seen0 := r.seen0 ||| 1125899906842624 }
@[noinline] def Wide_set51 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f51 := x, seen0 := r.seen0 ||| 2251799813685248 }
@[noinline] def Wide_set52 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f52 := x, seen0 := r.seen0 ||| 4503599627370496 }
@[noinline] def Wide_set53 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f53 := x, seen0 := r.seen0 ||| 9007199254740992 }
@[noinline] def Wide_set54 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f54 := x, seen0 := r.seen0 ||| 18014398509481984 }
@[noinline] def Wide_set55 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f55 := x, seen0 := r.seen0 ||| 36028797018963968 }
@[noinline] def Wide_set56 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f56 := x, seen0 := r.seen0 ||| 72057594037927936 }
@[noinline] def Wide_set57 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f57 := x, seen0 := r.seen0 ||| 144115188075855872 }
@[noinline] def Wide_set58 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f58 := x, seen0 := r.seen0 ||| 288230376151711744 }
@[noinline] def Wide_set59 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f59 := x, seen0 := r.seen0 ||| 576460752303423488 }
@[noinline] def Wide_set60 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f60 := x, seen0 := r.seen0 ||| 1152921504606846976 }
@[noinline] def Wide_set61 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f61 := x, seen0 := r.seen0 ||| 2305843009213693952 }
@[noinline] def Wide_set62 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f62 := x, seen0 := r.seen0 ||| 4611686018427387904 }
@[noinline] def Wide_set63 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f63 := x, seen0 := r.seen0 ||| 9223372036854775808 }
@[noinline] def Wide_set64 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f64 := x, seen1 := r.seen1 ||| 1 }
@[noinline] def Wide_set65 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f65 := x, seen1 := r.seen1 ||| 2 }
@[noinline] def Wide_set66 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f66 := x, seen1 := r.seen1 ||| 4 }
@[noinline] def Wide_set67 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f67 := x, seen1 := r.seen1 ||| 8 }
@[noinline] def Wide_set68 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f68 := x, seen1 := r.seen1 ||| 16 }
@[noinline] def Wide_set69 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f69 := x, seen1 := r.seen1 ||| 32 }
@[noinline] def Wide_set70 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f70 := x, seen1 := r.seen1 ||| 64 }
@[noinline] def Wide_set71 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f71 := x, seen1 := r.seen1 ||| 128 }
@[noinline] def Wide_set72 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f72 := x, seen1 := r.seen1 ||| 256 }
@[noinline] def Wide_set73 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f73 := x, seen1 := r.seen1 ||| 512 }
@[noinline] def Wide_set74 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f74 := x, seen1 := r.seen1 ||| 1024 }
@[noinline] def Wide_set75 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f75 := x, seen1 := r.seen1 ||| 2048 }
@[noinline] def Wide_set76 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f76 := x, seen1 := r.seen1 ||| 4096 }
@[noinline] def Wide_set77 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f77 := x, seen1 := r.seen1 ||| 8192 }
@[noinline] def Wide_set78 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f78 := x, seen1 := r.seen1 ||| 16384 }
@[noinline] def Wide_set79 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f79 := x, seen1 := r.seen1 ||| 32768 }
@[noinline] def Wide_set80 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f80 := x, seen1 := r.seen1 ||| 65536 }
@[noinline] def Wide_set81 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f81 := x, seen1 := r.seen1 ||| 131072 }
@[noinline] def Wide_set82 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f82 := x, seen1 := r.seen1 ||| 262144 }
@[noinline] def Wide_set83 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f83 := x, seen1 := r.seen1 ||| 524288 }
@[noinline] def Wide_set84 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f84 := x, seen1 := r.seen1 ||| 1048576 }
@[noinline] def Wide_set85 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f85 := x, seen1 := r.seen1 ||| 2097152 }
@[noinline] def Wide_set86 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f86 := x, seen1 := r.seen1 ||| 4194304 }
@[noinline] def Wide_set87 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f87 := x, seen1 := r.seen1 ||| 8388608 }
@[noinline] def Wide_set88 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f88 := x, seen1 := r.seen1 ||| 16777216 }
@[noinline] def Wide_set89 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f89 := x, seen1 := r.seen1 ||| 33554432 }
@[noinline] def Wide_set90 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f90 := x, seen1 := r.seen1 ||| 67108864 }
@[noinline] def Wide_set91 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f91 := x, seen1 := r.seen1 ||| 134217728 }
@[noinline] def Wide_set92 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f92 := x, seen1 := r.seen1 ||| 268435456 }
@[noinline] def Wide_set93 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f93 := x, seen1 := r.seen1 ||| 536870912 }
@[noinline] def Wide_set94 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f94 := x, seen1 := r.seen1 ||| 1073741824 }
@[noinline] def Wide_set95 (r : Wide_Acc) (x : Nat) : Wide_Acc := { r with f95 := x, seen1 := r.seen1 ||| 2147483648 }
@[noinline] def Wide_set96 (r : Wide_Acc) (x : String) : Wide_Acc := { r with f96 := x, seen1 := r.seen1 ||| 4294967296 }
@[noinline] def Wide_set97 (r : Wide_Acc) (x : Float) : Wide_Acc := { r with f97 := x, seen1 := r.seen1 ||| 8589934592 }
@[noinline] def Wide_set98 (r : Wide_Acc) (x : Bool) : Wide_Acc := { r with f98 := x, seen1 := r.seen1 ||| 17179869184 }
@[noinline] def Wide_set99 (r : Wide_Acc) (x : Option String) : Wide_Acc := { r with f99 := x, seen1 := r.seen1 ||| 34359738368 }
mutual
@[noinline] partial def Wide_next (a : ByteArray) (r : Wide_Acc) (e : USize) (p : Nat) : R Wide_Acc :=
  let m := skipWs a e
  let c := byteAt a m
  if c = 0x2C then Wide_mem a (m + 1) r (p + 1) else if c = 0x7D then ⟨r, m + 1⟩ else fail

partial def Wide_mem (a : ByteArray) (i : USize) (r : Wide_Acc) (hint : Nat) : R Wide_Acc :=
  let j := skipWs a i
  if byteAt a j ≠ 0x22 then fail else
  let v := stringEnd a (j + 1) false
  if v = 0 then fail else
  let k := tok a (v / 2).toUSize 0x3A
  if k = 0 then fail else
    let p := placeOf a j v Wide_names hint
    let next (r : Wide_Acc) (e : USize) : R Wide_Acc := Wide_next a r e p
    if p = 0 then if r.seen0 &&& 1 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set0 r x) y.stop
    else if p = 1 then if r.seen0 &&& 2 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set1 r x) y.stop
    else if p = 2 then if r.seen0 &&& 4 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set2 r x) y.stop
    else if p = 3 then if r.seen0 &&& 8 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set3 r x) y.stop
    else if p = 4 then if r.seen0 &&& 16 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set4 r x) y.stop
    else if p = 5 then if r.seen0 &&& 32 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set5 r x) y.stop
    else if p = 6 then if r.seen0 &&& 64 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set6 r x) y.stop
    else if p = 7 then if r.seen0 &&& 128 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set7 r x) y.stop
    else if p = 8 then if r.seen0 &&& 256 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set8 r x) y.stop
    else if p = 9 then if r.seen0 &&& 512 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set9 r x) y.stop
    else if p = 10 then if r.seen0 &&& 1024 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set10 r x) y.stop
    else if p = 11 then if r.seen0 &&& 2048 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set11 r x) y.stop
    else if p = 12 then if r.seen0 &&& 4096 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set12 r x) y.stop
    else if p = 13 then if r.seen0 &&& 8192 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set13 r x) y.stop
    else if p = 14 then if r.seen0 &&& 16384 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set14 r x) y.stop
    else if p = 15 then if r.seen0 &&& 32768 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set15 r x) y.stop
    else if p = 16 then if r.seen0 &&& 65536 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set16 r x) y.stop
    else if p = 17 then if r.seen0 &&& 131072 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set17 r x) y.stop
    else if p = 18 then if r.seen0 &&& 262144 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set18 r x) y.stop
    else if p = 19 then if r.seen0 &&& 524288 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set19 r x) y.stop
    else if p = 20 then if r.seen0 &&& 1048576 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set20 r x) y.stop
    else if p = 21 then if r.seen0 &&& 2097152 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set21 r x) y.stop
    else if p = 22 then if r.seen0 &&& 4194304 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set22 r x) y.stop
    else if p = 23 then if r.seen0 &&& 8388608 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set23 r x) y.stop
    else if p = 24 then if r.seen0 &&& 16777216 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set24 r x) y.stop
    else if p = 25 then if r.seen0 &&& 33554432 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set25 r x) y.stop
    else if p = 26 then if r.seen0 &&& 67108864 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set26 r x) y.stop
    else if p = 27 then if r.seen0 &&& 134217728 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set27 r x) y.stop
    else if p = 28 then if r.seen0 &&& 268435456 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set28 r x) y.stop
    else if p = 29 then if r.seen0 &&& 536870912 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set29 r x) y.stop
    else if p = 30 then if r.seen0 &&& 1073741824 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set30 r x) y.stop
    else if p = 31 then if r.seen0 &&& 2147483648 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set31 r x) y.stop
    else if p = 32 then if r.seen0 &&& 4294967296 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set32 r x) y.stop
    else if p = 33 then if r.seen0 &&& 8589934592 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set33 r x) y.stop
    else if p = 34 then if r.seen0 &&& 17179869184 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set34 r x) y.stop
    else if p = 35 then if r.seen0 &&& 34359738368 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set35 r x) y.stop
    else if p = 36 then if r.seen0 &&& 68719476736 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set36 r x) y.stop
    else if p = 37 then if r.seen0 &&& 137438953472 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set37 r x) y.stop
    else if p = 38 then if r.seen0 &&& 274877906944 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set38 r x) y.stop
    else if p = 39 then if r.seen0 &&& 549755813888 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set39 r x) y.stop
    else if p = 40 then if r.seen0 &&& 1099511627776 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set40 r x) y.stop
    else if p = 41 then if r.seen0 &&& 2199023255552 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set41 r x) y.stop
    else if p = 42 then if r.seen0 &&& 4398046511104 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set42 r x) y.stop
    else if p = 43 then if r.seen0 &&& 8796093022208 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set43 r x) y.stop
    else if p = 44 then if r.seen0 &&& 17592186044416 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set44 r x) y.stop
    else if p = 45 then if r.seen0 &&& 35184372088832 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set45 r x) y.stop
    else if p = 46 then if r.seen0 &&& 70368744177664 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set46 r x) y.stop
    else if p = 47 then if r.seen0 &&& 140737488355328 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set47 r x) y.stop
    else if p = 48 then if r.seen0 &&& 281474976710656 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set48 r x) y.stop
    else if p = 49 then if r.seen0 &&& 562949953421312 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set49 r x) y.stop
    else if p = 50 then if r.seen0 &&& 1125899906842624 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set50 r x) y.stop
    else if p = 51 then if r.seen0 &&& 2251799813685248 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set51 r x) y.stop
    else if p = 52 then if r.seen0 &&& 4503599627370496 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set52 r x) y.stop
    else if p = 53 then if r.seen0 &&& 9007199254740992 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set53 r x) y.stop
    else if p = 54 then if r.seen0 &&& 18014398509481984 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set54 r x) y.stop
    else if p = 55 then if r.seen0 &&& 36028797018963968 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set55 r x) y.stop
    else if p = 56 then if r.seen0 &&& 72057594037927936 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set56 r x) y.stop
    else if p = 57 then if r.seen0 &&& 144115188075855872 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set57 r x) y.stop
    else if p = 58 then if r.seen0 &&& 288230376151711744 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set58 r x) y.stop
    else if p = 59 then if r.seen0 &&& 576460752303423488 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set59 r x) y.stop
    else if p = 60 then if r.seen0 &&& 1152921504606846976 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set60 r x) y.stop
    else if p = 61 then if r.seen0 &&& 2305843009213693952 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set61 r x) y.stop
    else if p = 62 then if r.seen0 &&& 4611686018427387904 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set62 r x) y.stop
    else if p = 63 then if r.seen0 &&& 9223372036854775808 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set63 r x) y.stop
    else if p = 64 then if r.seen1 &&& 1 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set64 r x) y.stop
    else if p = 65 then if r.seen1 &&& 2 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set65 r x) y.stop
    else if p = 66 then if r.seen1 &&& 4 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set66 r x) y.stop
    else if p = 67 then if r.seen1 &&& 8 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set67 r x) y.stop
    else if p = 68 then if r.seen1 &&& 16 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set68 r x) y.stop
    else if p = 69 then if r.seen1 &&& 32 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set69 r x) y.stop
    else if p = 70 then if r.seen1 &&& 64 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set70 r x) y.stop
    else if p = 71 then if r.seen1 &&& 128 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set71 r x) y.stop
    else if p = 72 then if r.seen1 &&& 256 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set72 r x) y.stop
    else if p = 73 then if r.seen1 &&& 512 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set73 r x) y.stop
    else if p = 74 then if r.seen1 &&& 1024 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set74 r x) y.stop
    else if p = 75 then if r.seen1 &&& 2048 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set75 r x) y.stop
    else if p = 76 then if r.seen1 &&& 4096 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set76 r x) y.stop
    else if p = 77 then if r.seen1 &&& 8192 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set77 r x) y.stop
    else if p = 78 then if r.seen1 &&& 16384 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set78 r x) y.stop
    else if p = 79 then if r.seen1 &&& 32768 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set79 r x) y.stop
    else if p = 80 then if r.seen1 &&& 65536 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set80 r x) y.stop
    else if p = 81 then if r.seen1 &&& 131072 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set81 r x) y.stop
    else if p = 82 then if r.seen1 &&& 262144 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set82 r x) y.stop
    else if p = 83 then if r.seen1 &&& 524288 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set83 r x) y.stop
    else if p = 84 then if r.seen1 &&& 1048576 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set84 r x) y.stop
    else if p = 85 then if r.seen1 &&& 2097152 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set85 r x) y.stop
    else if p = 86 then if r.seen1 &&& 4194304 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set86 r x) y.stop
    else if p = 87 then if r.seen1 &&& 8388608 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set87 r x) y.stop
    else if p = 88 then if r.seen1 &&& 16777216 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set88 r x) y.stop
    else if p = 89 then if r.seen1 &&& 33554432 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set89 r x) y.stop
    else if p = 90 then if r.seen1 &&& 67108864 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set90 r x) y.stop
    else if p = 91 then if r.seen1 &&& 134217728 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set91 r x) y.stop
    else if p = 92 then if r.seen1 &&& 268435456 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set92 r x) y.stop
    else if p = 93 then if r.seen1 &&& 536870912 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set93 r x) y.stop
    else if p = 94 then if r.seen1 &&& 1073741824 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set94 r x) y.stop
    else if p = 95 then if r.seen1 &&& 2147483648 ≠ 0 then fail else let y := nat a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set95 r x) y.stop
    else if p = 96 then if r.seen1 &&& 4294967296 ≠ 0 then fail else let y := str a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set96 r x) y.stop
    else if p = 97 then if r.seen1 &&& 8589934592 ≠ 0 then fail else let y := float a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set97 r x) y.stop
    else if p = 98 then if r.seen1 &&& 17179869184 ≠ 0 then fail else let y := bool a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set98 r x) y.stop
    else if p = 99 then if r.seen1 &&& 34359738368 ≠ 0 then fail else let y := (opt str) a k; if y.stop = 0 then fail else let x := y.val; next (Wide_set99 r x) y.stop
    else let e := skip a k; if e = 0 then fail else next r e
end

partial def Wide_scan (a : ByteArray) (i : USize) : R Wide :=
  let j := tok a i 0x7B
  if j = 0 then fail else
  let res : R Wide_Acc := let e := tok a j 0x7D; if e ≠ 0 then ⟨{}, e⟩ else Wide_mem a j {} 0
  if res.stop = 0 then fail else
  let r := res.val
  if r.seen0 &&& 17851687813267308015 = 17851687813267308015 && r.seen1 &&& 33251359710 = 33251359710 then ⟨{ f0 := r.f0, f1 := r.f1, f2 := r.f2, f3 := r.f3, f4 := r.f4, f5 := r.f5, f6 := r.f6, f7 := r.f7, f8 := r.f8, f9 := r.f9, f10 := r.f10, f11 := r.f11, f12 := r.f12, f13 := r.f13, f14 := r.f14, f15 := r.f15, f16 := r.f16, f17 := r.f17, f18 := r.f18, f19 := r.f19, f20 := r.f20, f21 := r.f21, f22 := r.f22, f23 := r.f23, f24 := r.f24, f25 := r.f25, f26 := r.f26, f27 := r.f27, f28 := r.f28, f29 := r.f29, f30 := r.f30, f31 := r.f31, f32 := r.f32, f33 := r.f33, f34 := r.f34, f35 := r.f35, f36 := r.f36, f37 := r.f37, f38 := r.f38, f39 := r.f39, f40 := r.f40, f41 := r.f41, f42 := r.f42, f43 := r.f43, f44 := r.f44, f45 := r.f45, f46 := r.f46, f47 := r.f47, f48 := r.f48, f49 := r.f49, f50 := r.f50, f51 := r.f51, f52 := r.f52, f53 := r.f53, f54 := r.f54, f55 := r.f55, f56 := r.f56, f57 := r.f57, f58 := r.f58, f59 := r.f59, f60 := r.f60, f61 := r.f61, f62 := r.f62, f63 := r.f63, f64 := r.f64, f65 := r.f65, f66 := r.f66, f67 := r.f67, f68 := r.f68, f69 := r.f69, f70 := r.f70, f71 := r.f71, f72 := r.f72, f73 := r.f73, f74 := r.f74, f75 := r.f75, f76 := r.f76, f77 := r.f77, f78 := r.f78, f79 := r.f79, f80 := r.f80, f81 := r.f81, f82 := r.f82, f83 := r.f83, f84 := r.f84, f85 := r.f85, f86 := r.f86, f87 := r.f87, f88 := r.f88, f89 := r.f89, f90 := r.f90, f91 := r.f91, f92 := r.f92, f93 := r.f93, f94 := r.f94, f95 := r.f95, f96 := r.f96, f97 := r.f97, f98 := r.f98, f99 := r.f99 }, res.stop⟩ else fail


end Q

@[noinline] def quickOf (schema : String) (b : ByteArray) : Nat :=
  match schema with
  | "records" => match Q.top (Q.arr Q.Record_scan) b with | some a => a.size | none => match fromBytes? (Array Record) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "orders" => match Q.top (Q.arr Q.Order_scan) b with | some a => a.size | none => match fromBytes? (Array Order) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "products" => match Q.top (Q.arr Q.Product_scan) b with | some a => a.size | none => match fromBytes? (Array Product) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "events" => match Q.top (Q.arr Q.Event_scan) b with | some a => a.size | none => match fromBytes? (Array Event) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "canada" => match Q.top Q.Canada_scan b with | some a => a.features.size | none => match fromBytes? Canada b with | .ok a => a.features.size + 1000000 | .error _ => 0
  | "strings" => match Q.top (Q.arr Q.str) b with | some a => a.size | none => match fromBytes? (Array String) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "wide" => match Q.top (Q.arr Q.Wide_scan) b with | some a => a.size | none => match fromBytes? (Array Wide) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "matrix" => match Q.top (Q.arr (Q.arr Q.float)) b with | some a => a.size | none => match fromBytes? (Array (Array Float)) b with | .ok a => a.size + 1000000 | .error _ => 0
  | "record" => match Q.top Q.Record_scan b with | some a => a.id | none => match fromBytes? Record b with | .ok a => a.id + 1000000 | .error _ => 0
  | "order" => match Q.top Q.Order_scan b with | some a => a.id | none => match fromBytes? Order b with | .ok a => a.id + 1000000 | .error _ => 0
  | "hrecords" | "names" | "tree" => typedOf schema b
  | "nats" => match Q.top (Q.arr Q.nat) b with | some a => a.size | none => match fromBytes? (Array Nat) b with | .ok a => a.size + 1000000 | .error _ => 0
  | _ => 0

def median (a : Array Nat) : Nat := (a.qsort (· < ·))[a.size / 2]!

def timeIt (reps inner : Nat) (f : ByteArray → Nat) (b : ByteArray) : IO (Nat × Nat) := do
  let mut ts := #[]
  let mut acc := 0
  for k in [0:reps] do
    let b' := if k = 1000000007 then ByteArray.empty else b
    let t0 ← IO.monoNanosNow
    for _ in [0:inner] do
      acc := acc + f b'
    let t1 ← IO.monoNanosNow
    ts := ts.push ((t1 - t0) / inner)
  return (median ts, acc)

def schemaOf (f : String) : String :=
  match f.splitOn "@" with
  | [_, sch] => sch
  | _ =>
  if f.startsWith "records" || f.startsWith "size" || f.startsWith "documents" then "records"
  else if f.startsWith "orders" then "orders" else if f.startsWith "products" then "products"
  else if f.startsWith "events" then "events" else if f.startsWith "canada" then "canada" else "strings"

def main (args : List String) : IO Unit := do
  match args with
  | "time" :: reps :: fs =>
    for f in fs do
      let path := if f.startsWith "/" then f else dir ++ f ++ ".json"
      let name := (path.splitOn "/").getLast!.replace ".json" ""
      let schema := schemaOf name
      let b ← IO.FS.readBinFile path
      let inner := max 1 (4000000 / b.size)
      let (r, x) ← timeIt reps.toNat! inner (typedOf schema) b
      let (q, z) ← timeIt reps.toNat! inner (quickOf schema) b
      let (r2, _) ← timeIt reps.toNat! inner (typedOf schema) b
      let (q2, _) ← timeIt reps.toNat! inner (quickOf schema) b
      let t := min r r2
      let u := min q q2
      IO.println s!"{name} bytes {b.size} typed {t} quick {u} ratio {(u * 1000 / t).toFloat / 1000} same {x == z} fallback {decide (z / reps.toNat! / inner ≥ 1000000)}"
  | ["quick", n, f] =>
    let b ← IO.FS.readBinFile (dir ++ f ++ ".json")
    let mut acc := 0
    for _ in [0:n.toNat!] do
      acc := acc + quickOf (schemaOf f) b
    IO.println s!"{acc}"
  | ["typed", n, f] =>
    let b ← IO.FS.readBinFile (dir ++ f ++ ".json")
    let mut acc := 0
    for _ in [0:n.toNat!] do
      acc := acc + typedOf (schemaOf f) b
    IO.println s!"{acc}"
  | "skip" :: reps :: fs =>
    for f in fs do
      let b ← IO.FS.readBinFile (dir ++ f ++ ".json")
      let inner := max 1 (4000000 / b.size)
      let (t, x) ← timeIt reps.toNat! inner (fun b => (Q.skip b 0).toNat) b
      let (i, y) ← timeIt reps.toNat! inner indexOnly b
      IO.println s!"{f} skip {t} index {i} {x % 3 + y % 3}"
  | _ => IO.println "time reps files"
