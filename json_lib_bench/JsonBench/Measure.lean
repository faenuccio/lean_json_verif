import JsonBench.Cases

/-!
# Measurement, in a child process

One child process measures one operation of one library on one case, and prints one line
`RESULT\tkey=value\t…` on standard output. Running each measurement in a process of its own keeps
the peak memory of one measurement apart from the others, and lets the parent survive a crash
(a stack overflow on deep nesting, for instance).

The operation is first run as a warm-up, then sampled `runs` times; the reported time is the
median (see `timeRuns`).
-/

namespace JsonBench

/-- The peak resident set size of this process so far, in kB (`VmHWM` in `/proc/self/status`),
or 0 where that file does not exist. -/
def peakRssKb : IO Nat := do
  try
    let status ← IO.FS.readFile "/proc/self/status"
    for line in status.splitOn "\n" do
      if let some rest := line.dropPrefix? "VmHWM:" then
        return (rest.toString.trimAscii.toString.dropSuffix " kB").toString.trimAscii.toString.toNat?.getD 0
    return 0
  catch _ => return 0

/-- The time of `k` calls of `f`, in nanoseconds. The result of each call goes into `sink`, so
that the calls cannot be dropped, and `f` receives the start time and the call's index, so that the
calls cannot be moved before the start or merged. -/
@[noinline, nospecialize]
def timeBatch (f : Nat → Nat) (k : Nat) (sink : IO.Ref Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  for i in 0...k do
    let r := f (t0 + i)
    sink.set r
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- The outcome of a measurement. -/
structure Outcome where
  status : String
  medianNs : Nat := 0
  minNs : Nat := 0
  runs : Nat := 0
  inBytes : Nat := 0
  outBytes : Nat := 0
  rssBeforeKb : Nat := 0
  rssAfterKb : Nat := 0
  note : String := ""

/-- Tabs and newlines would break the `RESULT` line. -/
def sanitize (s : String) : String :=
  (s.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c).take 100 |>.toString

def Outcome.render (o : Outcome) : String :=
  "RESULT" ++ String.join (
    [("status", o.status), ("median_ns", toString o.medianNs), ("min_ns", toString o.minNs),
     ("runs", toString o.runs), ("in_bytes", toString o.inBytes),
     ("out_bytes", toString o.outBytes), ("rss_before_kb", toString o.rssBeforeKb),
     ("rss_after_kb", toString o.rssAfterKb), ("note", sanitize o.note)].map
      fun (k, v) => s!"\t{k}={v}")

def Outcome.parse? (line : String) : Option Outcome := do
  let fields := line.splitOn "\t"
  guard (fields.head? == some "RESULT")
  let kvs := fields.tail.filterMap fun f =>
    match f.splitOn "=" with
    | k :: v => some (k, "=".intercalate v)
    | [] => none
  let get (k : String) : String := (kvs.lookup k).getD ""
  let num (k : String) : Nat := (get k).toNat?.getD 0
  return { status := get "status", medianNs := num "median_ns", minNs := num "min_ns",
           runs := num "runs", inBytes := num "in_bytes", outBytes := num "out_bytes",
           rssBeforeKb := num "rss_before_kb", rssAfterKb := num "rss_after_kb",
           note := get "note" }

/-- Warm up, then take `runs` samples of `f`; the median and the minimum per call, and the
number of samples, and the result of the last call. A sample is a batch of calls lasting about 10 ms or more, so that short
operations are not lost in the resolution of the clock. Long operations get fewer samples: 3 if
the warm-up took more than 2 s, none if it took more than 10 s, in which case the warm-up itself
is reported. -/
def timeRuns (f : Nat → Nat) (runs : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let sink ← IO.mkRef 0
  let warm ← timeBatch f 1 sink
  let runs :=
    if warm > 10_000_000_000 then 0 else if warm > 2_000_000_000 then min runs 3 else runs
  let batch := if warm ≥ 10_000_000 then 1 else min 100000 (10_000_000 / (max warm 100) + 1)
  if batch > 1 then
    let _ ← timeBatch f batch sink
  let mut times : Array Nat := #[]
  for _ in 0...runs do
    times := times.push ((← timeBatch f batch sink) / batch)
  if times.isEmpty then
    return (warm, warm, 1, ← sink.get)
  let sorted := times.qsort (· < ·)
  return (sorted[sorted.size / 2]!, sorted[0]!, times.size, ← sink.get)

/-- The result of a parse as a number, so that the parse cannot be dropped. -/
def okBit {ε α} : Except ε α → Nat
  | .ok _ => 1
  | .error _ => 0

def jsonlibValue (c : Case) (text : String) : Except String JsonLib.Json :=
  match c.jsonlibValue with
  | some v => .ok (v ())
  | none => JsonLib.Json.parse text

def coreValue (c : Case) (text : String) : Except String Lean.Json :=
  match c.coreValue with
  | some v => .ok (v ())
  | none => Lean.Json.parse text

/-- Measure `op` (`parse`, `compress` or `pretty`) of `lib` (`jsonlib` or `core`) on `c`. -/
def measure (c : Case) (lib op : String) (runs : Nat) (dataDir : System.FilePath) :
    IO Outcome := do
  let text ← c.text dataDir
  let inBytes := text.utf8ByteSize
  -- The function to time, and a function that describes the outcome (status, note and output
  -- size) from the result of the last call. A parse returns 1 on success, a printer the size of
  -- its output; a failed parse is repeated after the timing for its error message. For the
  -- printers, the value is built (or parsed) here, before the timing.
  let prepared : Except String ((Nat → Nat) × (Nat → String × String × Nat)) :=
    match lib, op with
    | "jsonlib", "parse" =>
      .ok (fun _ => okBit (JsonLib.Json.parse text),
        fun r => if r == 1 then ("ok", "", 0) else match JsonLib.Json.parse text with
          | .ok _ => ("ok", "", 0)
          | .error e => ("rejected", e, 0))
    | "core", "parse" =>
      .ok (fun _ => okBit (Lean.Json.parse text),
        fun r => if r == 1 then ("ok", "", 0) else match Lean.Json.parse text with
          | .ok _ => ("ok", "", 0)
          | .error e => ("rejected", e, 0))
    | "jsonlib", "compress" => (jsonlibValue c text).map fun j =>
        (fun _ => (JsonLib.Json.compress j).utf8ByteSize,
         fun r => ("ok", "", r))
    | "jsonlib", "pretty" => (jsonlibValue c text).map fun j =>
        (fun _ => (JsonLib.Json.pretty j).utf8ByteSize,
         fun r => ("ok", "", r))
    | "core", "compress" => (coreValue c text).map fun j =>
        (fun _ => (Lean.Json.compress j).utf8ByteSize,
         fun r => ("ok", "", r))
    | "core", "pretty" => (coreValue c text).map fun j =>
        (fun _ => (Lean.Json.pretty j).utf8ByteSize,
         fun r => ("ok", "", r))
    | _, _ => .error s!"unknown library or operation {lib} {op}"
  match prepared with
  | .error e =>
    return { status := "parse-rejected", inBytes, note := e }
  | .ok (f, describe) =>
    let rssBefore ← peakRssKb
    let (median, least, n, last) ← timeRuns f runs
    let rssAfter ← peakRssKb
    let (status, note, outBytes) := describe last
    return { status, medianNs := median, minNs := least, runs := n, inBytes, outBytes,
             rssBeforeKb := rssBefore, rssAfterKb := rssAfter, note }

end JsonBench
