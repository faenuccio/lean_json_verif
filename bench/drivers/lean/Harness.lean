import Std.Data.TreeMap

/-!
# What the Lean drivers share

The types of the typed tasks, the digest, the timing, and the protocol of `../README.md`. An adapter
(`Adapter.lean`, one for each interface of a library) gives a `Library`, and `Main.lean` runs it.

This file is compiled with the toolchain of every measured step, so it uses little of the standard
library.
-/

namespace Bench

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

/-! ## The digest -/

/-- The four sums; `UInt64` wraps around as the protocol asks. -/
structure Digest where
  shape : UInt64 := 0
  names : UInt64 := 0
  strings : UInt64 := 0
  numbers : UInt64 := 0

namespace Digest

def prime : UInt64 := 4294967291

def hash (text : String) : UInt64 :=
  text.toUTF8.foldl (fun h byte => (h * 256 + byte.toUInt64) % prime) 0 + text.utf8ByteSize.toUInt64

def null (d : Digest) : Digest := { d with shape := d.shape + 1 }
def bool (d : Digest) (value : Bool) : Digest := { d with shape := d.shape + if value then 3 else 2 }
def array (d : Digest) : Digest := { d with shape := d.shape + 11 }
def object (d : Digest) : Digest := { d with shape := d.shape + 13 }
def name (d : Digest) (text : String) : Digest := { d with names := d.names + hash text }

def string (d : Digest) (text : String) : Digest :=
  { d with shape := d.shape + 7, strings := d.strings + hash text }

def number (d : Digest) (value : Float) : Digest :=
  let bits := value.toBits % prime
  { d with shape := d.shape + 5, numbers := d.numbers + bits * bits }

def render (d : Digest) : String :=
  let hex (n : UInt64) : String := String.ofList (Nat.toDigits 16 n.toNat)
  s!"{hex d.shape}:{hex d.names}:{hex d.strings}:{hex d.numbers}"

end Digest

/-- What the task `read-use` does with every value: as little as possible, but enough that it must be
there. A number must be in the type that a user of the library computes with. -/
structure Use where
  values : UInt64 := 0
  names : UInt64 := 0
  strings : UInt64 := 0
  numbers : UInt64 := 0

namespace Use

@[inline] def touch (text : String) : UInt64 :=
  if h : 0 < text.utf8ByteSize then
    text.utf8ByteSize.toUInt64 + (text.getUTF8Byte ⟨text.utf8ByteSize - 1⟩ (Nat.sub_one_lt_of_lt h)).toUInt64
  else 0

/-- A value without content: null, an array or an object. -/
@[inline] def value (u : Use) : Use := { u with values := u.values + 1 }
@[inline] def bool (u : Use) (value : Bool) : Use :=
  { u with values := u.values + 1, numbers := u.numbers + value.toUInt64 }
@[inline] def name (u : Use) (text : String) : Use := { u with names := u.names + touch text }
@[inline] def string (u : Use) (text : String) : Use :=
  { u with values := u.values + 1, strings := u.strings + touch text }
/-- An exact number `m * 10 ^ e`. -/
@[inline] def decimal (u : Use) (m e : Int) : Use :=
  { u with values := u.values + 1, numbers := u.numbers + m.natAbs.toUInt64 + e.natAbs.toUInt64 }

/-- Without the sum of the numbers, whose meaning depends on the type of number of the library. -/
def render (u : Use) : String := ({ shape := u.values, names := u.names, strings := u.strings } : Digest).render

end Use

/-! ## What an adapter provides -/

/-- A result that is kept, whatever its type. -/
abbrev Held := Unit → Nat

/-- Keep `a` as long as the result is there. -/
@[noinline, nospecialize] def keep {α : Type} (a : α) (size : α → Nat) : Held := fun _ => size a

/-- An operation on one value, such as a tree, which stays in memory. -/
def keeping {α β : Type} (a : α) (f : α → Except String β) (size : β → Nat) : Unit → Except String Held :=
  fun _ => do return keep (a, ← f a) (size ·.2)

/-- Reading and writing of a type. -/
structure Typed (α : Type) where
  read : ByteArray → Except String α
  write : Option (α → String) := none

/-- A library, whose generic tree is `J`. Every reader starts from bytes, as in the other languages, so
the conversion to `String` (with its check of UTF-8) counts where a library needs it. What is `none` the library
does not have. -/
structure Library (J : Type) where
  /-- Operations of which only the memory is measured, by name: prepare, then do it once and keep the result. They get the
  documents and the schema. -/
  kept : List (String × (Array ByteArray → (schema : String) → Except String (Unit → Except String Held))) := []
  /-- Operations that read JSON Lines from a stream, by name; they count the documents that are correct. -/
  streamed : List (String × (IO.FS.Stream → IO Nat)) := []
  validate : Option (ByteArray → Bool) := none
  read : ByteArray → Except String J
  /-- `read` with options, each of the form `name=value`; an error if one is not known. -/
  readWith : Option (List String → Except String (ByteArray → Except String J)) := none
  write : Option (J → String) := none
  writeIndented : Option (J → String) := none
  /-- The string at a place given by names and positions. -/
  lookup : ByteArray → List String → Except String String
  /-- Read, replace the string at a place, write. -/
  update : Option (ByteArray → List String → (value : String) → Except String String) := none
  digest : J → Digest → Digest
  /-- Visit every value, with every string decoded and every number converted. -/
  use : J → Use → Use
  records : Option (Typed (Array Record)) := none
  record : Option (Typed Record) := none
  canada : Option (Typed Canada) := none
  naturals : Option (Typed (Array Nat)) := none
  floats : Option (Typed (Array Float)) := none
  strings : Option (Typed (Array String)) := none
  map : Option (Typed (Std.TreeMap String Nat)) := none
  orders : Option (Typed (Array Order)) := none
  products : Option (Typed (Array Product)) := none
  events : Option (Typed (Array Event)) := none

/-! ## The tasks -/

structure Task where
  /-- One call on every document gives the size of the output. The argument is not used: it only keeps
  the compiler from seeing that all the calls are the same. -/
  call : Nat → Except String Nat
  digest : Option (Unit → Except String String) := none
  /-- The text written for document `i`. -/
  output : Option (Nat → Except String String) := none
  /-- One call whose result is kept. -/
  hold : Unit → Except String Held

/-- A task that makes a value from each document. The value is freed within the call. -/
@[specialize] def reading {α} (documents : Array ByteArray) (read : ByteArray → Except String α)
    (digest : α → Digest → Digest) : Task where
  call _ := Id.run do
    for document in documents do
      if let .error message := read document then return .error message
    return .ok 0
  digest := some fun _ => return (← documents.foldlM (fun d document => return digest (← read document) d) {}).render
  hold _ := do return keep (← documents.mapM read) Array.size

/-- A task that writes a text for each item. -/
@[specialize] def writing {α} (items : Array α) (write : α → Except String String) :
    Task where
  call _ := items.foldlM (fun size item => return size + (← write item).utf8ByteSize) 0
  output := some fun i => (items[i]?.map write).getD (.error "no such document")
  hold _ := do return keep (items, ← items.mapM write) (·.2.size)

/-- Read every document and use every value. -/
@[specialize] def useAll {J} (library : Library J) (documents : Array ByteArray) : Except String Use := Id.run do
  let mut u : Use := {}
  for document in documents do
    match library.read document with
    | .ok tree => u := library.use tree u
    | .error message => return .error message
  return .ok u

def Digest.record (r : Record) (d : Digest) : Digest :=
  let d := (d.object.number r.id.toFloat).string r.name
  let d := match r.email with
    | some email => d.string email
    | none => d.null
  r.tags.foldl Digest.string ((d.bool r.active).number r.score).array

def Digest.canada (c : Canada) (d : Digest) : Digest := Id.run do
  let mut d := d
  for feature in c.features do
    for ring in feature.geometry.coordinates do
      for (x, y) in ring do
        d := (d.number x).number y
  return d

/-! For the types with optional fields and alternatives the digest is that of the text, names included, without `null`: a value does not
say whether a field was absent or `null`. -/

class Digested (α : Type) where
  add : α → Digest → Digest

def Digest.field {α : Type} [Digested α] (name : String) (value : α) (d : Digest) : Digest := Digested.add value (d.name name)

def Digest.field? {α : Type} [Digested α] (name : String) (value : Option α) (d : Digest) : Digest :=
  match value with
  | some value => d.field name value
  | none => d

instance : Digested String := ⟨fun s d => d.string s⟩
instance : Digested Bool := ⟨fun b d => d.bool b⟩
instance : Digested Float := ⟨fun x d => d.number x⟩
instance : Digested Nat := ⟨fun n d => d.number n.toFloat⟩
instance : Digested Int := ⟨fun n d => d.number (Float.ofInt n)⟩
instance {α : Type} [Digested α] : Digested (Array α) := ⟨fun xs d => xs.foldl (fun d x => Digested.add x d) d.array⟩

instance : Digested Address where
  add a d := d.object |>.field "street" a.street |>.field "city" a.city |>.field "postcode" a.postcode
    |>.field? "region" a.region? |>.field "country" a.country

instance : Digested Customer where
  add c d := d.object |>.field "id" c.id |>.field "name" c.name |>.field? "email" c.email |>.field? "phone" c.phone?
    |>.field "address" c.address

instance : Digested Item where
  add i d := d.object |>.field "sku" i.sku |>.field "title" i.title |>.field "quantity" i.quantity
    |>.field "unitPrice" i.unitPrice |>.field? "discount" i.discount? |>.field? "note" i.note

instance : Digested Order where
  add o d := d.object |>.field "id" o.id |>.field "createdAt" o.createdAt |>.field "status" o.status
    |>.field "customer" o.customer |>.field? "shippingAddress" o.shippingAddress? |>.field "items" o.items
    |>.field "total" o.total |>.field? "coupon" o.coupon |>.field "gift" o.gift

instance : Digested Product where
  add p d := d.object |>.field "id" p.id |>.field "sku" p.sku |>.field "title" p.title |>.field "subtitle" p.subtitle
    |>.field "description" p.description |>.field "brand" p.brand |>.field "category" p.category |>.field "barcode" p.barcode
    |>.field "color" p.color |>.field "price" p.price |>.field "cost" p.cost |>.field "taxRate" p.taxRate
    |>.field "weight" p.weight |>.field "width" p.width |>.field "height" p.height |>.field "rating" p.rating
    |>.field "reviewCount" p.reviewCount |>.field "stock" p.stock |>.field "reserved" p.reserved
    |>.field "supplierId" p.supplierId |>.field "active" p.active |>.field "featured" p.featured |>.field "tags" p.tags
    |>.field "createdAt" p.createdAt |>.field "updatedAt" p.updatedAt

instance : Digested Action where
  add
    | .view page referrer seconds offset, d => (d.object.name "view").object |>.field "page" page |>.field? "referrer" referrer
      |>.field "seconds" seconds |>.field "offset" offset
    | .login method remember, d => (d.object.name "login").object |>.field "method" method |>.field "remember" remember
    | .logout, d => d.string "logout"
    | .purchase orderId amount skus, d => (d.object.name "purchase").object |>.field "orderId" orderId |>.field "amount" amount
      |>.field "skus" skus
    | .comment text, d => d.object.field "comment" text

instance : Digested Event where
  add e d := d.object |>.field "id" e.id |>.field "time" e.time |>.field "user" e.user |>.field "session" e.session
    |>.field "action" e.action

def typedTask {α} (typed : Option (Typed α)) (digest : α → Digest → Digest) (task : String)
    (documents : Array ByteArray) : Except String (Option Task) := do
  let some typed := typed | return none
  if task == "read-typed" then
    return some (reading documents typed.read digest)
  let some write := typed.write | return none
  return some (writing (← documents.mapM typed.read) fun value => .ok (write value))

/-- The task, `none` if the library does not have it; an error if a writing task cannot read its
input. -/
def makeTask {J} (library : Library J) (task : String) (documents : Array ByteArray)
    (schema : String) (pointer : List String) : Except String (Option Task) := do
  match task with
  | "validate" =>
    return library.validate.map fun validate =>
      { call := fun _ => if documents.all validate then .ok 0 else .error "not valid"
        hold := fun _ => if documents.all validate then .ok (keep 0 id) else .error "not valid" }
  | "read" => return some (reading documents library.read library.digest)
  | "read-with" =>
    let some readWith := library.readWith | return none
    return some (reading documents (← readWith pointer) library.digest)
  | "read-use" =>
    return some {
      call := fun _ => (useAll library documents).map (·.numbers.toNat)
      digest := some fun _ => (useAll library documents).map Use.render
      hold := fun _ => do
        let trees ← documents.mapM library.read
        let sum := trees.foldl (fun u tree => library.use tree u) {}
        return keep (trees, sum) (·.2.numbers.toNat) }
  | "write" | "write-indented" =>
    let some write := if task == "write" then library.write else library.writeIndented | return none
    return some (writing (← documents.mapM library.read) fun tree => .ok (write tree))
  | "lookup" => return some (reading documents (library.lookup · pointer) fun text d => d.string text)
  | "update" => return library.update.map fun update => writing documents (update · pointer "changed")
  | "read-typed" | "write-typed" =>
    match schema with
    | "records" => typedTask library.records (fun rs d => rs.foldl (fun d r => Digest.record r d) d.array) task documents
    | "record" => typedTask library.record Digest.record task documents
    | "canada" => typedTask library.canada Digest.canada task documents
    | "naturals" => typedTask library.naturals (fun xs d => xs.foldl (fun d x => d.number x.toFloat) d.array) task documents
    | "floats" => typedTask library.floats (fun xs d => xs.foldl Digest.number d.array) task documents
    | "strings" => typedTask library.strings (fun xs d => xs.foldl Digest.string d.array) task documents
    | "map" => typedTask library.map (fun m d => m.foldl (fun d k x => (d.name k).number x.toFloat) d.object) task documents
    | "orders" => typedTask library.orders Digested.add task documents
    | "products" => typedTask library.products Digested.add task documents
    | "events" => typedTask library.events Digested.add task documents
    | _ => return none
  | _ => return none

/-! ## Measurement -/

/-- A field of `/proc/self/status`, in kB. -/
def memory (field : String) : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith field then
      let digits := line.toList.filter Char.isDigit
      return (String.ofList digits).toNat?.getD 0
  return 0

/-- The duration of `calls` calls in nanoseconds, with the last result. The function is neither inlined
nor specialised, so to the compiler `call` is unknown and its calls cannot be merged or dropped. -/
@[noinline, nospecialize]
def time (call : Nat → Except String Nat) (calls : Nat) : IO (Nat × Except String Nat) := do
  let result ← IO.mkRef (.ok 0)
  let start ← IO.monoNanosNow
  for i in [0:calls] do
    result.set (call (start + i))
  let stop ← IO.monoNanosNow
  return (stop - start, ← result.get)

/-- Fixed-point notation with one decimal. -/
def perCall (total calls : Nat) : String :=
  let tenths := total * 10 / calls
  s!"{tenths / 10}.{tenths % 10}"

def quote (text : String) : String :=
  let plain := text.toList.map fun c => if c == '"' || c == '\\' || c.toNat < 32 || c.toNat > 126 then ' ' else c
  "\"" ++ String.ofList (plain.take 150) ++ "\""

@[extern "bench_live"] opaque live (unused : UInt64) : UInt64
@[extern "bench_processor_time"] opaque processorTime (unused : UInt64) : UInt64

@[extern "bench_page_faults"] opaque pageFaults (unused : UInt64) : UInt64
@[extern "bench_pin"] opaque pin (i unused : UInt64) : UInt64

/-- Give free memory back; the bytes in use, and the memory that the process has (in kB). -/
def settle : IO (Nat × Nat) := do
  let bytes := (live (← IO.monoNanosNow).toUInt64).toNat
  if bytes == 0 then throw (IO.userError "the allocator says nothing")
  return (bytes, ← memory "VmRSS:")

/-- The memory that one operation needs, and that its result keeps. `prepare` runs twice: first on a small text, so that the
program itself is in memory. What it makes is part of the memory before. -/
def measureMemory (prepare : Array ByteArray → Except String (Unit → Except String Held)) (small documents : Array ByteArray) :
    IO String := do
  let once (documents : Array ByteArray) : IO String := do
    match prepare documents with
    | .error message => return s!"\"status\":\"rejected\",\"note\":{quote ("input: " ++ message)}}"
    | .ok operation =>
      let (liveBefore, before) ← settle
      IO.FS.writeFile "/proc/self/clear_refs" "5"
      let result ← IO.mkRef none
      result.set (some (operation ()))
      let peak ← memory "VmHWM:"
      let (liveAfter, after) ← settle
      let (status, note, size) := match ← result.get with
        | some (.ok held) => ("ok", "", held ())
        | some (.error message) => ("rejected", message, 0)
        | none => ("rejected", "nothing", 0)
      return s!"\"status\":{quote status},\"note\":{quote note},\"size\":{size},\
        \"before_kb\":{before},\"peak_kb\":{peak},\"after_kb\":{after},\
        \"live_before\":{liveBefore},\"live_after\":{liveAfter},\"documents\":{documents.size}}"
  discard <| once small
  once documents

/-! ## Several threads -/

/-- What a thread does again and again. -/
abbrev Job := Nat → Except String Nat

/-- Run `work i` in `count` threads, `calls` times each. Wall time and processor time from the moment when all are ready. -/
def together (count calls : Nat) (work : Nat → IO Job) : IO (Nat × Nat) := do
  let ready ← IO.mkRef 0
  let go ← IO.mkRef false
  let failed ← IO.mkRef none
  let working ← IO.mkRef count
  let stopped ← IO.mkRef none
  let threads ← (List.range count).mapM fun i => IO.asTask (prio := .dedicated) do
    if pin i.toUInt64 (← IO.monoNanosNow).toUInt64 != 1 then throw (IO.userError "cannot pin a thread")
    let job ← work i
    discard <| time job calls  -- the first calls are slow, and are not timed
    ready.modify (· + 1)
    repeat
      if ← go.get then break
      IO.sleep 1
    let kept ← IO.mkRef job
    let (_, result) ← time job calls
    -- The last one stops the clock. Only then may a thread free its texts and trees: that is not part of the task.
    if (← working.modifyGet fun n => (n - 1, n - 1)) == 0 then
      let stop ← IO.monoNanosNow
      stopped.set (some (stop, (processorTime stop.toUInt64).toNat))
    repeat
      if (← stopped.get).isSome then break
      IO.sleep 1
    kept.set fun _ => .ok 0
    if let .error message := result then failed.set (some message)
  repeat
    if (← ready.get) == count then break
    if ← threads.anyM fun thread => IO.hasFinished thread then break
    IO.sleep 1
  let cpu := (processorTime (← IO.monoNanosNow).toUInt64).toNat
  let start ← IO.monoNanosNow
  go.set true
  for thread in threads do
    IO.ofExcept (← IO.wait thread)
  if let some message ← failed.get then throw (IO.userError message)
  let some (stop, cpu') ← stopped.get | throw (IO.userError "no thread finished")
  return (stop - start, cpu' - cpu)

/-- The work of thread `i` of `count`. With `lines`, the documents are shared out; otherwise each thread has all of
them. `shared`: the trees are made once, for all; otherwise each thread has its own, and its own bytes. -/
def makeWork {J} (library : Library J) (task : String) (documents : Array ByteArray) (lines shared : Bool) (count : Nat) :
    IO (Nat → IO Job) := do
  let part (i : Nat) : Array ByteArray :=
    if lines then documents.extract (documents.size * i / count) (documents.size * (i + 1) / count) else documents
  let copy (i : Nat) : IO (Array ByteArray) := IO.lazyPure fun _ => (part i).map fun d => ByteArray.empty ++ d
  let job? : Option (Array ByteArray → Array J → Job) := match task with
    | "read" => some fun documents _ _ => Id.run do
      for document in documents do
        if let .error message := library.read document then return .error message
      return .ok 0
    | "read-use" => some fun documents _ _ => (useAll library documents).map (·.numbers.toNat)
    | "use" => some fun _ trees _ => .ok (trees.foldl (fun u tree => library.use tree u) ({} : Use)).numbers.toNat
    | "write" => library.write.map fun write => fun _ trees _ => .ok (trees.foldl (fun n tree => n + (write tree).utf8ByteSize) 0)
    | _ => none
  let some job := job? | throw (IO.userError "unsupported")
  let trees (documents : Array ByteArray) : IO (Array J) :=
    if task == "use" || task == "write" then IO.ofExcept (documents.mapM library.read) else return #[]
  if shared then
    let all ← trees documents
    return fun _ => return job documents all
  return fun i => do
    let mine ← copy i
    let own ← trees mine
    return job mine own

/-- Every thread makes at least so many calls, whatever the number of threads. -/
def leastCalls : Nat := 5

/-- `count` threads, each for about `least` nanoseconds. -/
def measureThreads {J} (library : Library J) (task : String) (documents : Array ByteArray) (lines shared : Bool)
    (count least : Nat) : IO String := do
  try
    let work ← makeWork library task documents lines shared count
    let mut calls := 1
    for _ in [0:8] do
      let (wall, _) ← together 1 calls work
      if wall * 10 ≥ least * 8 then break
      calls := min (calls * 100) (calls * least / max wall 1 + 1)
    let (wall, cpu) ← together count (max calls leastCalls) work
    return s!"\"status\":\"ok\",\"note\":\"\",\"calls\":{max calls leastCalls},\"wall_ns\":{wall},\"cpu_ns\":{cpu}}"
  catch error =>
    let message := toString error
    if message == "unsupported" then return "\"status\":\"unsupported\"}"
    return s!"\"status\":\"rejected\",\"note\":{quote message}}"

def measure (task : Task) (samples least fixed : Nat) (wantDigest : Bool) (target : String) (count : Nat) :
    IO String := do
  -- Start the peak afresh.
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← memory "VmRSS:"
  let (first, result) ← time task.call 1
  let peak ← memory "VmHWM:"
  let (status, note, written) := match result with
    | .ok size => ("ok", "", size)
    | .error message => ("rejected", message, 0)
  let samples := if fixed > 0 then samples else if first > 10_000_000_000 then 0 else if first > 2_000_000_000 then min samples 3 else samples
  let mut batch := max fixed 1
  if samples > 0 && least > 0 && first < least then
    -- The first call is slow, so the size of a batch is set from later ones.
    let mut each := first
    for _ in [0:6] do
      batch := least / max each 1 + 1
      let (total, _) ← time task.call batch
      each := total / batch
      if total * 5 ≥ least * 4 then break
  let mut times : Array String := #[]
  let faultsBefore := (pageFaults (← IO.monoNanosNow).toUInt64).toNat
  for _ in [0:samples] do
    let (total, _) ← time task.call batch
    times := times.push (perCall total batch)
  let faults := (pageFaults (← IO.monoNanosNow).toUInt64).toNat - faultsBefore
  let mut digest := ""
  if status == "ok" then
    if wantDigest then
      if let some compute := task.digest then
        digest ← IO.ofExcept (compute ())
    if target != "-" then
      if let some output := task.output then
        IO.FS.withFile target .write fun file => do
          for i in [0:count] do
            file.putStr (← IO.ofExcept (output i))
            file.putStr "\n"
  return s!"\"status\":{quote status},\"note\":{quote note},\"batch\":{batch},\"first_ns\":{first},\
    \"samples_ns\":[{",".intercalate times.toList}],\"faults\":{perCall faults (max 1 (samples * batch))},\"out_bytes\":{written},\
    \"rss_before_kb\":{before},\"rss_peak_kb\":{peak},\"digest\":{quote digest}}"

/-- A task that opens the file and reads it from the beginning in each call. -/
def streaming (read : IO.FS.Stream → IO Nat) (file : String) : Task :=
  let call (_ : Nat) : Except String Nat :=
    let action : IO Nat := do read (.ofHandle (← IO.FS.Handle.mk file .read))
    let result : Except IO.Error Nat := unsafe unsafeBaseIO action.toBaseIO
    result.mapError toString
  { call, hold := fun _ => return keep (← call 0) id }

/-- The non-empty lines of a file. -/
def splitLines (content : ByteArray) : Array ByteArray := Id.run do
  let mut lines := #[]
  let mut start := 0
  for i in [0:content.size] do
    if content.get! i == 10 then
      if start < i then lines := lines.push (content.extract start i)
      start := i + 1
  return if start < content.size then lines.push (content.extract start content.size) else lines

/-- Whether the drivers know what they are asked for. A driver that does not must not answer. -/
def known (task documents schema : String) : Bool :=
  let typed := task ∈ ["read-typed", "write-typed"]
  (typed || task ∈ ["validate", "read", "read-with", "read-use", "lookup", "write", "write-indented", "update",
      "line-reader", "fold-lines", "fold-lines-blocks"])
    && documents ∈ ["one", "lines"]
    && (schema ∈ ["records", "record", "canada", "naturals", "floats", "strings", "map", "orders", "products", "events"] || (schema == "-" && !typed))

def run {J} (library : Library J) (arguments : List String) : IO UInt32 := do
  let [_, name, file, lines, schema, pointer, samples, microseconds, digest, target] := arguments
    | IO.eprintln "expected 10 arguments, see drivers/README.md"; return 2
  let content ← IO.FS.readBinFile file
  let documents := if lines == "lines" then splitLines content else #[content]
  if samples == "memory" then
    -- The last argument names a small text of the same kind.
    let small ← IO.FS.readBinFile target
    let small := if lines == "lines" then splitLines small else #[small]
    let places := (pointer.splitOn "/").tail
    let prepare? : Option (Array ByteArray → Except String (Unit → Except String Held)) ← match library.kept.lookup name with
      | some prepare => pure (some (prepare · schema))
      | none =>
        unless known name lines schema do
          IO.println s!"\{\"task\":{quote name},\"status\":\"unsupported\"}"
          return 0
        match makeTask library name small schema places with
        | .ok none => pure none
        | _ => pure (some fun documents => return match ← makeTask library name documents schema places with
            | some task => task.hold
            | none => fun _ => .error "unsupported")
    match prepare? with
    | none => IO.println s!"\{\"task\":{quote name},\"status\":\"unsupported\"}"
    | some prepare => IO.println s!"\{\"task\":{quote name},{← measureMemory prepare small documents}"
    return 0
  if samples.startsWith "threads:" then
    let [_, count, whose] := samples.splitOn ":" | IO.eprintln "expected threads:N:own or threads:N:shared"; return 2
    let result ← measureThreads library name documents (lines == "lines") (whose == "shared") count.toNat! (microseconds.toNat! * 1000)
    IO.println s!"\{\"task\":{quote name},{result}"
    return 0
  unless known name lines schema do
    IO.eprintln s!"unknown: task {name}, documents {lines}, schema {schema}"
    return 64
  let answer (rest : String) : IO Unit := IO.println s!"\{\"task\":{quote name},{rest}"
  let task : Except String (Option Task) := match library.streamed.lookup name with
    | some read => .ok (some (streaming read file))
    | none => makeTask library name documents schema (pointer.splitOn "/").tail
  match task with
  | .error message => answer s!"\"status\":\"rejected\",\"note\":{quote ("input: " ++ message)}}"
  | .ok none => answer "\"status\":\"unsupported\"}"
  | .ok (some task) =>
    -- `xN`: every sample is a batch of N calls.
    let (least, fixed) := match microseconds.dropPrefix? "x" with
      | some calls => (0, calls.toNat!)
      | none => (microseconds.toNat! * 1000, 0)
    answer (← measure task samples.toNat! least fixed (digest == "1") target documents.size)
  return 0

end Bench
