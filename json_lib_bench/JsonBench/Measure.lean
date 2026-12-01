import JsonBench.Cases
import JsonBench.Types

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
        let kb := (rest.toString.trimAscii.toString.dropSuffix " kB").toString.trimAscii
        return kb.toString.toNat?.getD 0
    return 0
  catch _ => return 0

/-- The time of `k` calls of `f`, in nanoseconds. The result of each call goes into `sink`, so
that the calls cannot be dropped as dead code. `f` is an unknown closure to this function, which
is neither inlined nor specialised, so the compiler cannot see that the calls are pure and
identical, and cannot hoist or merge them; the argument (the start time plus the call's index)
is ignored by `f`. -/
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
  /-- How the measurement ended. -/
  status : Status
  /-- The median time per call, in nanoseconds. -/
  medianNs : Nat := 0
  /-- The least time per call over the samples, in nanoseconds. -/
  minNs : Nat := 0
  /-- The number of samples (1 when only the warm-up was timed). -/
  runs : Nat := 0
  /-- The size of the input text, in bytes. -/
  inBytes : Nat := 0
  /-- The size of the printed text, in bytes (0 for `parse`). -/
  outBytes : Nat := 0
  /-- The peak resident set size before the timed calls, in kB. -/
  rssBeforeKb : Nat := 0
  /-- The peak resident set size after the timed calls, in kB. -/
  rssAfterKb : Nat := 0
  /-- The parser's error message, or the cause of a crash, or why it was not run. -/
  note : String := ""

/-- Tabs and newlines would break the `RESULT` line. -/
def sanitize (s : String) : String :=
  (s.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c).take 100 |>.toString

/-- The `RESULT` line that a child prints for its parent. -/
def Outcome.render (o : Outcome) : String :=
  "RESULT" ++ String.join (
    [("status", toString o.status), ("median_ns", toString o.medianNs),
     ("min_ns", toString o.minNs), ("runs", toString o.runs), ("in_bytes", toString o.inBytes),
     ("out_bytes", toString o.outBytes), ("rss_before_kb", toString o.rssBeforeKb),
     ("rss_after_kb", toString o.rssAfterKb), ("note", sanitize o.note)].map
      fun (k, v) => s!"\t{k}={v}")

/-- Read back a line printed by `Outcome.render`; `none` for any other line. -/
def Outcome.parse? (line : String) : Option Outcome := do
  let fields := line.splitOn "\t"
  guard (fields.head? == some "RESULT")
  let kvs := fields.tail.filterMap fun f =>
    match f.splitOn "=" with
    | k :: v => some (k, "=".intercalate v)
    | [] => none
  let get (k : String) : String := (kvs.lookup k).getD ""
  let num (k : String) : Nat := (get k).toNat?.getD 0
  let status ← Status.ofString? (get "status")
  return { status, medianNs := num "median_ns", minNs := num "min_ns",
           runs := num "runs", inBytes := num "in_bytes", outBytes := num "out_bytes",
           rssBeforeKb := num "rss_before_kb", rssAfterKb := num "rss_after_kb",
           note := get "note" }

/-- The length that a sample should at least have, in nanoseconds. -/
def sampleNs : Nat := 10_000_000

/-- The number of calls of `perCallNs` nanoseconds each that fill a sample. -/
def batchFor (perCallNs : Nat) : Nat :=
  min 1_000_000 (sampleNs / max perCallNs 1 + 1)

/-- Warm up, then take `runs` samples of `f`: the median and the minimum per call, the number of
samples, and the result of the last call. A sample is a batch of calls lasting about 10 ms or
more, so that short operations are not lost in the resolution of the clock: the batch size is
estimated from the first call, then recalibrated on untimed batches (which also warm up the
operation further). Long operations get fewer samples: 3 if the first call took more than
2 s, none if it took more than 10 s, in which case the first call itself is reported. With
`runs = 0`, only the first call is made. -/
def timeRuns (f : Nat → Nat) (runs : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let sink ← IO.mkRef 0
  let first ← timeBatch f 1 sink
  let runs :=
    if first > 10_000_000_000 then 0 else if first > 2_000_000_000 then min runs 3 else runs
  if runs == 0 then
    return (first, first, 1, ← sink.get)
  let mut batch := 1
  if first < sampleNs then
    batch := batchFor first
    -- The first call is usually slower than the following ones, so the batch is recalibrated
    -- on untimed batches until one fills at least half a sample.
    for _ in 0...6 do
      let t ← timeBatch f batch sink
      if t ≥ sampleNs / 2 || batch ≥ 1_000_000 then break
      batch := batchFor (t / batch)
  let mut times : Array Nat := #[]
  for _ in 0...runs do
    times := times.push ((← timeBatch f batch sink) / batch)
  let sorted := times.qsort (· < ·)
  return (sorted[sorted.size / 2]!, sorted[0]!, times.size, ← sink.get)

/-- The result of a parse as a number, so that the parse cannot be dropped. The parsed value is
discarded, so the time of a parse includes freeing the value, for both libraries. -/
def okBit {ε α} : Except ε α → Nat
  | .ok _ => 1
  | .error _ => 0

/-- The value that JsonLib's printers are measured on: built directly for the deep cases,
otherwise JsonLib's parse of the text. -/
def jsonlibInput (c : Case) (text : String) : Except String JsonLib.Json :=
  match c.jsonlibValue with
  | some v => .ok (v ())
  | none => JsonLib.Json.parse text

/-- The value that core's printers are measured on: built directly for the deep cases, otherwise
core's parse of the text. -/
def coreInput (c : Case) (text : String) : Except String Lean.Json :=
  match c.coreValue with
  | some v => .ok (v ())
  | none => Lean.Json.parse text

/-- A printer measurement: the size of the output is the result of a call. -/
def printer {α} (print : α → String) (v : α) :
    (Nat → Nat) × (Nat → Status × String × Nat) :=
  (fun _ => (print v).utf8ByteSize, fun r => (.ok, "", r))

/-- A parser measurement: 1 on success; a failed parse is repeated after the timing for its
error message. -/
def parser {α} (parse : String → Except String α) (text : String) :
    (Nat → Nat) × (Nat → Status × String × Nat) :=
  (fun _ => okBit (parse text),
   fun r => if r == 1 then (.ok, "", 0) else match parse text with
     | .ok _ => (.ok, "", 0)
     | .error e => (.rejected, e, 0))

/-- Measure `op` of `lib` on `c`. -/
def measure (c : Case) (lib : Lib) (op : Op) (runs : Nat) (dataDir : System.FilePath) :
    IO Outcome := do
  let text ← c.text dataDir
  let inBytes := text.utf8ByteSize
  -- The function to time, and a function that describes the outcome (status, note and output
  -- size) from the result of the last call. For the printers, the value is built (or parsed)
  -- here, before the timing.
  let prepared : Except String ((Nat → Nat) × (Nat → Status × String × Nat)) :=
    match lib, op with
    | .jsonlib, .parse => .ok (parser JsonLib.Json.parse text)
    | .core, .parse => .ok (parser Lean.Json.parse text)
    | .jsonlib, .compress => (jsonlibInput c text).map (printer JsonLib.Json.compress)
    | .jsonlib, .pretty => (jsonlibInput c text).map (printer (JsonLib.Json.pretty · 80))
    | .core, .compress => (coreInput c text).map (printer Lean.Json.compress)
    | .core, .pretty => (coreInput c text).map (printer (Lean.Json.pretty · 80))
  match prepared with
  | .error e =>
    return { status := .inputRejected, inBytes, note := e }
  | .ok (f, describe) =>
    let rssBefore ← peakRssKb
    let (median, least, n, last) ← timeRuns f runs
    let rssAfter ← peakRssKb
    let (status, note, outBytes) := describe last
    return { status, medianNs := median, minNs := least, runs := n, inBytes, outBytes,
             rssBeforeKb := rssBefore, rssAfterKb := rssAfter, note }

end JsonBench
