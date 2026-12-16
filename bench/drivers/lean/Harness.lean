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

/-! ## What an adapter provides -/

/-- Reading and writing of a type. -/
structure Typed (α : Type) where
  read : ByteArray → Except String α
  write : α → String

/-- A library, whose generic tree is `J`. Every reader starts from bytes, as in the other languages, so
the conversion to `String` (with its check of UTF-8) counts where a library needs it. -/
structure Library (J : Type) where
  validate : Option (ByteArray → Bool) := none
  read : ByteArray → Except String J
  write : J → String
  writeIndented : J → String
  /-- The string at a place given by names and positions. -/
  lookup : ByteArray → List String → Except String String
  /-- Read, replace the string at a place, write. -/
  update : ByteArray → List String → (value : String) → Except String String
  digest : J → Digest → Digest
  records : Typed (Array Record)
  record : Typed Record
  canada : Typed Canada

/-! ## The tasks -/

structure Task where
  /-- One call on every document gives the size of the output. The argument is not used: it only keeps
  the compiler from seeing that all the calls are the same. -/
  call : Nat → Except String Nat
  digest : Option (Unit → Except String Digest) := none
  /-- The text written for document `i`. -/
  output : Option (Nat → Except String String) := none

/-- A task that makes a value from each document. The value is freed within the call. -/
@[specialize] def reading {α} (documents : Array ByteArray) (read : ByteArray → Except String α)
    (digest : α → Digest → Digest) : Task where
  call _ := Id.run do
    for document in documents do
      if let .error message := read document then return .error message
    return .ok 0
  digest := some fun _ => documents.foldlM (fun d document => return digest (← read document) d) {}

/-- A task that writes a text for each item. -/
@[specialize] def writing {α} [Inhabited α] (items : Array α) (write : α → Except String String) :
    Task where
  call _ := items.foldlM (fun size item => return size + (← write item).utf8ByteSize) 0
  output := some fun i => write items[i]!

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

def typedTask {α} [Inhabited α] (typed : Typed α) (digest : α → Digest → Digest) (task : String)
    (documents : Array ByteArray) : Except String (Option Task) := do
  if task == "read-typed" then
    return some (reading documents typed.read digest)
  else
    return some (writing (← documents.mapM typed.read) fun value => .ok (typed.write value))

/-- The task, `none` if the library does not have it; an error if a writing task cannot read its
input. -/
def makeTask {J} [Inhabited J] (library : Library J) (task : String) (documents : Array ByteArray)
    (schema : String) (pointer : List String) : Except String (Option Task) := do
  match task with
  | "validate" =>
    return library.validate.map fun validate =>
      { call := fun _ => if documents.all validate then .ok 0 else .error "not valid" }
  | "read" => return some (reading documents library.read library.digest)
  | "write" => return some (writing (← documents.mapM library.read) fun tree => .ok (library.write tree))
  | "write-indented" =>
    return some (writing (← documents.mapM library.read) fun tree => .ok (library.writeIndented tree))
  | "lookup" => return some (reading documents (library.lookup · pointer) fun text d => d.string text)
  | "update" => return some (writing documents (library.update · pointer "changed"))
  | _ =>
    match schema with
    | "records" => typedTask library.records (fun rs d => rs.foldl (fun d r => Digest.record r d) d.array) task documents
    | "record" => typedTask library.record Digest.record task documents
    | "canada" => typedTask library.canada Digest.canada task documents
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

def measure (task : Task) (samples least : Nat) (wantDigest : Bool) (target : String) (count : Nat) :
    IO String := do
  -- Start the peak afresh.
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← memory "VmRSS:"
  let (first, result) ← time task.call 1
  let peak ← memory "VmHWM:"
  let (status, note, written) := match result with
    | .ok size => ("ok", "", size)
    | .error message => ("rejected", message, 0)
  let samples := if first > 10_000_000_000 then 0 else if first > 2_000_000_000 then min samples 3 else samples
  let mut batch := 1
  if samples > 0 && least > 0 && first < least then
    -- The first call is slow, so the size of a batch is set from later ones.
    let mut each := first
    for _ in [0:6] do
      batch := least / max each 1 + 1
      let (total, _) ← time task.call batch
      each := total / batch
      if total * 5 ≥ least * 4 then break
  let mut times : Array String := #[]
  for _ in [0:samples] do
    let (total, _) ← time task.call batch
    times := times.push (perCall total batch)
  let mut digest := ""
  if status == "ok" then
    if wantDigest then
      if let some compute := task.digest then
        digest := (← IO.ofExcept (compute ())).render
    if target != "-" then
      if let some output := task.output then
        IO.FS.withFile target .write fun file => do
          for i in [0:count] do
            file.putStr (← IO.ofExcept (output i))
            file.putStr "\n"
  return s!"\{\"status\":{quote status},\"note\":{quote note},\"batch\":{batch},\"first_ns\":{first},\
    \"samples_ns\":[{",".intercalate times.toList}],\"out_bytes\":{written},\
    \"rss_before_kb\":{before},\"rss_peak_kb\":{peak},\"digest\":{quote digest}}"

/-- The non-empty lines of a file. -/
def splitLines (content : ByteArray) : Array ByteArray := Id.run do
  let mut lines := #[]
  let mut start := 0
  for i in [0:content.size] do
    if content.get! i == 10 then
      if start < i then lines := lines.push (content.extract start i)
      start := i + 1
  return if start < content.size then lines.push (content.extract start content.size) else lines

def run {J} [Inhabited J] (library : Library J) (arguments : List String) : IO UInt32 := do
  let [_, name, file, lines, schema, pointer, samples, microseconds, digest, target] := arguments
    | IO.eprintln "expected 10 arguments, see drivers/README.md"; return 2
  let content ← IO.FS.readBinFile file
  let documents := if lines == "lines" then splitLines content else #[content]
  match makeTask library name documents schema (pointer.splitOn "/").tail with
  | .error message => IO.println s!"\{\"status\":\"rejected\",\"note\":{quote ("input: " ++ message)}}"
  | .ok none => IO.println "{\"status\":\"unsupported\"}"
  | .ok (some task) =>
    let least := microseconds.toNat! * 1000
    IO.println (← measure task samples.toNat! least (digest == "1") target documents.size)
  return 0

end Bench
