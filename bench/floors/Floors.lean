import Harness
import JsonLib

/-!
# How far from the floor

For each main operation of the library, a program that does only the work that every program with the same result has to do,
with everything else prepared before the clock starts. The time of the library divided by the time of this floor is the room
that is left. The floors are not part of the library and have no proofs.

* *tree*: `Json.parseBytes` against building the same tree from a flat list of tokens in the order of the text. Each string is
  copied from a buffer of bytes and checked as UTF-8 (`Internal.slice`), as every reader has to; each number and each node is
  allocated again; arrays have their final size from the start. The names of objects are shared from a table, as the reader
  shares them for objects with the same names, so the floor makes no strings for names.
* *doc*: `Doc.parseBytes` against one pass over the bytes, 16 at a time with the comparisons of `Internal.mark16` (the method of
  simdjson's first stage, https://github.com/simdjson/simdjson: a bit for each quote, backslash, bracket, comma and colon), and
  an array with as many entries as the index of the library, of its final size from the start.
* *typed*: `fromBytes?` against building the result again from a decoded copy: every object, string and float of the result is
  allocated again, the strings copied and checked as UTF-8. `fromBytes?` makes the index first, so the table also gives the
  ratio to the sum of both floors.
* *write*: the writer against appending the finished text in the same pieces as the writer (one for each token: a bracket, a
  comma, a colon, a whole string, a number), and against one copy of the whole text.

`run.sh` runs it on one fast core.
-/

open JsonLib Bench

/-! ## Timing -/

/-- the lower quartile of `k` samples of at least 1.5 ms each, in ns -/
@[specialize] def best (k : Nat) (f : Unit → IO Nat) : IO Nat := do
  let t ← IO.monoNanosNow; let mut s ← f (); let d := (← IO.monoNanosNow) - t
  let reps := 1500000 / (d + 1) + 1
  let mut xs := #[]
  for _ in [0:k] do
    let t ← IO.monoNanosNow
    for _ in [0:reps] do s := s + (← f ())
    xs := xs.push (((← IO.monoNanosNow) - t) / reps)
  if s = 0 then IO.print "?"
  return (xs.qsort (· < ·))[k / 4]!

/-! ## Trees -/

/-- A value of the text, in the order of the text. `next` is the place after the last token of an array or object. -/
inductive Tok where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (i j : Nat)
  | arr (n next : Nat)
  | obj (names : Names) (next : Nat)
  deriving Inhabited

structure Prep where
  ts : Array Tok := #[]
  buf : ByteArray := .empty
  names : Std.HashMap (List String) Names := {}

/-- The tokens of a tree, the bytes of its strings, and a table of the names of its objects. -/
partial def prep (p : Prep) : Json → Prep
  | .null => { p with ts := p.ts.push .null }
  | .bool b => { p with ts := p.ts.push (.bool b) }
  | .number neg c x h => { p with ts := p.ts.push (.num ⟨neg, c, x, h⟩) }
  | .str s =>
    let i := p.buf.size
    let buf := p.buf ++ s.toUTF8
    { p with ts := p.ts.push (.str i buf.size), buf }
  | .arr es =>
    let t := p.ts.size
    let p := es.foldl prep { p with ts := p.ts.push (.arr es.size 0) }
    { p with ts := p.ts.set! t (.arr es.size p.ts.size) }
  | .obj ns vs =>
    let key := ns.keys.toList
    let shared := (p.names.get? key).getD ns
    let t := p.ts.size
    let p := vs.foldl prep { p with ts := p.ts.push (.obj shared 0), names := p.names.insert key shared }
    { p with ts := p.ts.set! t (.obj shared p.ts.size) }

@[inline] def nextOf (ts : @& Array Tok) (c : Nat) : Nat :=
  match ts[c]! with
  | .arr _ n | .obj _ n => n
  | _ => c + 1

mutual
partial def build (ts : @& Array Tok) (buf : @& ByteArray) (t : Nat) : Json :=
  match ts[t]! with
  | .null => .null
  | .bool b => if b then .bool true else .bool false
  | .num n => .number n.neg n.coeff n.exp n.reduced
  | .str i j => .str (Internal.slice buf i.toUSize j.toUSize)
  | .arr n _ => .arr (elems ts buf (t + 1) n (.emptyWithCapacity n))
  | .obj ns _ => .obj ns (elems ts buf (t + 1) ns.keys.size (.emptyWithCapacity ns.keys.size))

partial def elems (ts : @& Array Tok) (buf : @& ByteArray) (c k : Nat) (acc : Array Json) : Array Json :=
  if k = 0 then acc else elems ts buf (nextOf ts c) (k - 1) (acc.push (build ts buf c))
end

/-! ## The index -/

/-- 1 for a quote, a backslash, a bracket, a comma or a colon. -/
@[inline] def structural (b : UInt8) : UInt8 :=
  Internal.flag (b = 0x22) ||| Internal.flag (b = 0x5C) ||| Internal.flag (b ||| 0x20 = 0x7B) ||| Internal.flag (b ||| 0x20 = 0x7D) |||
    Internal.flag (b = 0x2C) ||| Internal.flag (b = 0x3A)

@[inline] def ones (m : UInt64) : UInt64 :=
  (Internal.bitEights (Internal.bitFours (Internal.bitPairs m)) * (0x0101010101010101 : UInt64)) >>> 56

partial def tailFrom (a : @& ByteArray) (i : USize) (acc : UInt64) : UInt64 :=
  if h : i < a.usize then tailFrom a (i + 1) (acc + (structural (a.uget i (Internal.lt_size h))).toUInt64) else acc

partial def scanFrom (a : @& ByteArray) (i : USize) (acc : UInt64) : UInt64 :=
  if h : i < a.usize ∧ 16 ≤ a.usize - i then scanFrom a (i + 16) (acc + ones (Internal.mark16 structural a i h).toUInt64)
  else tailFrom a i acc

partial def entries (n : Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  if i < n then entries n (i + 1) (acc.push i) else acc

/-! ## Typed results -/

/-- A copy in new objects. Strings are copied from bytes and checked, as a reader makes them. -/
class Copy (α : Type) where
  copy : α → α

open Copy

instance : Copy Nat := ⟨id⟩
instance : Copy Int := ⟨id⟩
instance : Copy Bool := ⟨id⟩
instance : Copy Float := ⟨fun f => Float.ofBits f.toBits⟩
instance : Copy String := ⟨fun s => Internal.ofBytes s.toUTF8⟩
instance {α : Type} [Copy α] : Copy (Option α) := ⟨fun | none => none | some a => some (copy a)⟩
instance {α β : Type} [Copy α] [Copy β] : Copy (α × β) := ⟨fun (a, b) => (copy a, copy b)⟩
instance {α : Type} [Copy α] : Copy (Array α) := ⟨fun a => a.foldl (fun acc x => acc.push (copy x)) (.emptyWithCapacity a.size)⟩

instance : Copy Record := ⟨fun r => ⟨r.id, copy r.name, copy r.email, r.active, copy r.score, copy r.tags⟩⟩
instance : Copy Geometry := ⟨fun g => ⟨copy g.type, copy g.coordinates⟩⟩
instance : Copy Properties := ⟨fun p => ⟨copy p.name⟩⟩
instance : Copy Feature := ⟨fun f => ⟨copy f.type, copy f.properties, copy f.geometry⟩⟩
instance : Copy Canada := ⟨fun c => ⟨copy c.type, copy c.features⟩⟩
instance : Copy Address := ⟨fun a => ⟨copy a.street, copy a.city, copy a.postcode, copy a.region?, copy a.country⟩⟩
instance : Copy Customer := ⟨fun c => ⟨c.id, copy c.name, copy c.email, copy c.phone?, copy c.address⟩⟩
instance : Copy Item := ⟨fun i => ⟨copy i.sku, copy i.title, i.quantity, copy i.unitPrice, copy i.discount?, copy i.note⟩⟩
instance : Copy Order := ⟨fun o => ⟨o.id, copy o.createdAt, copy o.status, copy o.customer, copy o.shippingAddress?,
  copy o.items, copy o.total, copy o.coupon, o.gift⟩⟩
instance : Copy Product := ⟨fun p => ⟨p.id, copy p.sku, copy p.title, copy p.subtitle, copy p.description, copy p.brand,
  copy p.category, copy p.barcode, copy p.color, copy p.price, copy p.cost, copy p.taxRate, copy p.weight, copy p.width,
  copy p.height, copy p.rating, p.reviewCount, p.stock, p.reserved, p.supplierId, p.active, p.featured, copy p.tags,
  copy p.createdAt, copy p.updatedAt⟩⟩
instance : Copy Action := ⟨fun
  | .view p r s o => .view (copy p) (copy r) (copy s) o
  | .login m r => .login (copy m) r
  | .logout => .logout
  | .purchase i a s => .purchase i (copy a) (copy s)
  | .comment c => .comment (copy c)⟩
instance : Copy Event := ⟨fun e => ⟨e.id, copy e.time, copy e.user, copy e.session, copy e.action⟩⟩

deriving instance FromJson, ToJson for Record, Geometry, Properties, Feature, Canada
deriving instance FromJson, ToJson for Address, Customer, Item, Order, Product, Action, Event

/-! ## Writing -/

partial def stringEnd (a : ByteArray) (k : Nat) : Nat :=
  if k ≥ a.size then k else if a[k]! = 0x5C then stringEnd a (k + 2) else if a[k]! = 0x22 then k + 1 else stringEnd a (k + 1)

partial def scalarEnd (a : ByteArray) (k : Nat) : Nat :=
  if k ≥ a.size then k else let b := a[k]!; if b = 0x2C || b = 0x3A || b = 0x5D || b = 0x7D then k else scalarEnd a (k + 1)

/-- The pieces of a compact text, one for each token. -/
partial def piecesFrom (a : ByteArray) (i : Nat) (acc : Array String) : Array String :=
  if i ≥ a.size then acc else
    let b := a[i]!
    let j := if b = 0x22 then stringEnd a (i + 1) else if b = 0x5B || b = 0x5D || b = 0x7B || b = 0x7D || b = 0x2C || b = 0x3A then i + 1
      else scalarEnd a i
    piecesFrom a j (acc.push (String.fromUTF8! (a.extract i j)))

def pieces (s : String) : Array String := piecesFrom s.toUTF8 0 #[]

/-! ## The measured calls -/

@[noinline] def libTree (a : ByteArray) : IO Nat := pure (match Json.parseBytes a with | .ok _ => 1 | .error _ => 2)
@[noinline] def floorTree (ts : Array Tok) (buf : ByteArray) : IO Nat := pure (match build ts buf 0 with | .arr _ => 1 | _ => 2)
@[noinline] def libDoc (a : ByteArray) : IO Nat := pure (match Doc.parseBytes a with | .ok d => d.packed.size | .error _ => 2)
@[noinline] def floorDoc (a : ByteArray) (n : Nat) : IO Nat :=
  pure ((scanFrom a 0 0).toNat + (entries n 0 (.emptyWithCapacity n)).size)
@[noinline] def libWrite (j : Json) : IO Nat := pure j.write.utf8ByteSize
@[noinline] def floorPieces (ps : Array String) : IO Nat := pure (ps.foldl (· ++ ·) "").utf8ByteSize
@[noinline] def floorWhole (s : String) : IO Nat := pure s.toUTF8.size
@[noinline] def libTyped (α : Type) [FromJson α] (a : ByteArray) : IO Nat :=
  pure (match fromBytes? α a with | .ok _ => 1 | .error _ => 2)
@[noinline] def floorTyped {α : Type} [Copy α] (x : α) : IO Nat := pure (if (unsafe ptrAddrUnsafe (copy x)) = 0 then 2 else 1)
@[noinline] def libTypedWrite {α : Type} [ToJson α] (x : α) : IO Nat := pure (toJsonString x).utf8ByteSize

def us (ns : Nat) : String :=
  let t := ns / 100
  s!"{t / 10}.{t % 10}"

def ratio (a b : Nat) : String :=
  let r := a * 100 / (b + 1)
  s!"{r / 100}.{if r % 100 < 10 then "0" else ""}{r % 100}"

def row (file op : String) (lib floor : Nat) : IO Unit :=
  IO.println s!"{file}\t{op}\t{us lib}\t{us floor}\t{ratio lib floor}"

def typedRows (α : Type) [FromJson α] [ToJson α] [Copy α] (k : Nat) (n : String) (a : ByteArray) (docFloor : Nat) : IO Unit := do
  match fromBytes? α a with
  | .error e => IO.eprintln s!"{n}: {e}"
  | .ok x =>
    let l ← best k fun _ => libTyped α a
    let f ← best k fun _ => floorTyped x
    row n "typed: result objects" l f
    row n "typed: index + result objects" l (f + docFloor)
    let s := toJsonString x
    let ps := pieces s
    let l ← best k fun _ => libTypedWrite x
    row n "typed write: pieces" l (← best k fun _ => floorPieces ps)
    row n "typed write: one copy" l (← best k fun _ => floorWhole s)

def nameOf (f : String) : String := ((f.splitOn "/").getLast!.splitOn ".json").head!

def file (k : Nat) (f : String) : IO Unit := do
  let a ← IO.FS.readBinFile f
  let n := nameOf f
  match Json.parseBytes a, Doc.parseBytes a with
  | .ok j, .ok d =>
    let p := prep {} j
    if !(build p.ts p.buf 0 == j) then IO.eprintln s!"{n}: the floor makes another tree"
    row n "tree" (← best k fun _ => libTree a) (← best k fun _ => floorTree p.ts p.buf)
    let docFloor ← best k fun _ => floorDoc a d.packed.size
    row n "doc" (← best k fun _ => libDoc a) docFloor
    let s := j.write
    let ps := pieces s
    if ps.foldl (· ++ ·) "" != s then IO.eprintln s!"{n}: the pieces make another text"
    let l ← best k fun _ => libWrite j
    row n "write: pieces" l (← best k fun _ => floorPieces ps)
    row n "write: one copy" l (← best k fun _ => floorWhole s)
    match n with
    | "records" => typedRows (Array Record) k n a docFloor
    | "canada" => typedRows Canada k n a docFloor
    | "orders" => typedRows (Array Order) k n a docFloor
    | "products" => typedRows (Array Product) k n a docFloor
    | "events" => typedRows (Array Event) k n a docFloor
    | _ => pure ()
  | _, _ => IO.eprintln s!"{n}: not a JSON text"

/-- `floors K FILE...`: `K` samples of each operation and its floor. Times in µs (microseconds). -/
def main : List String → IO Unit
  | k :: fs => do
    IO.println "file\toperation\tlibrary µs\tfloor µs\tratio"
    for f in fs do file k.toNat! f
  | _ => IO.eprintln "floors K FILE..."
