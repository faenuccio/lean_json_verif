import JsonBench.Measure

/-!
# The driver and the report

The parent process runs one child process (`json_bench child …`) per case, library and
operation, collects the `RESULT` lines, and prints a Markdown report: one table per group of
cases, the growth exponents estimated from the doubling series, and the nesting limits. It can
also write the raw results as CSV.
-/

namespace JsonBench

def libs : List String := ["jsonlib", "core"]
def ops : List String := ["parse", "compress", "pretty"]

/-- One measurement, as seen by the parent. -/
structure Row where
  case : Case
  lib : String
  op : String
  outcome : Outcome

/-- Whether `needle` occurs in `s`. -/
def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- Run one measurement in a child process; a child that dies is reported as a crash. If
`memLimitGb` is positive and `prlimit` (util-linux) is available, the child's address space is
capped at that many GB, so that a runaway case fails in the child instead of exhausting the
machine's memory. -/
def runChild (exe : System.FilePath) (dataDir : System.FilePath) (c : Case) (lib op : String)
    (runs memLimitGb : Nat) : IO Outcome := do
  let args := #["child", c.name, lib, op, toString runs, "--data", dataDir.toString]
  let usePrlimit := memLimitGb > 0 && (← System.FilePath.pathExists "/usr/bin/prlimit")
  let out ← IO.Process.output <|
    if usePrlimit then
      { cmd := "/usr/bin/prlimit",
        args := #[s!"--as={memLimitGb * 1000000000}", "--", exe.toString] ++ args }
    else
      { cmd := exe.toString, args }
  match (out.stdout.splitOn "\n").findSome? Outcome.parse? with
  | some o => return o
  | none =>
    let lines := (out.stderr.splitOn "\n").filter (· != "")
    let kind :=
      if hasSubstr out.stderr "Stack overflow" then "stack overflow"
      else if hasSubstr out.stderr "out of memory" then "out of memory"
      -- Under the address-space cap, a failed allocation can also surface here.
      else if hasSubstr out.stderr "failed to create thread" then "out of memory (thread creation)"
      else s!"exit code {out.exitCode}"
    return { status := "crash", note := s!"{kind}: {lines.getLast?.getD ""}" }

/-! ## Formatting -/

/-- `x` with `d` decimals (for `x ≥ 0`). -/
def fixed (x : Float) (d : Nat) : String :=
  let scale := (10 ^ d : Nat)
  let m := (x * scale.toFloat).round.toUInt64.toNat
  let frac := toString (m % scale)
  if d == 0 then toString m
  else s!"{m / scale}." ++ "".pushn '0' (d - frac.length) ++ frac

/-- A time in milliseconds, with three significant digits or so. -/
def fmtMs (ns : Nat) : String :=
  let ms := ns.toFloat / 1e6
  if ms >= 100 then fixed ms 0 else if ms >= 10 then fixed ms 1
  else if ms >= 1 then fixed ms 2 else if ms >= 0.1 then fixed ms 3 else fixed ms 4

/-- A size in bytes, in B, kB or MB. -/
def fmtBytes (n : Nat) : String :=
  if n < 10000 then s!"{n} B"
  else if n < 10000000 then s!"{fixed (n.toFloat / 1e3) 0} kB"
  else s!"{fixed (n.toFloat / 1e6) 1} MB"

/-- Whether the outcome carries a time. -/
def Outcome.timed (o : Outcome) : Bool := o.status == "ok" || o.status == "rejected"

/-- The bytes that throughput is measured against: the input for parsing, the output for
printing. -/
def Row.bytes (r : Row) : Nat := if r.op == "parse" then r.outcome.inBytes else r.outcome.outBytes

def Row.timeCell (r : Row) : String :=
  let o := r.outcome
  match o.status with
  | "ok" => fmtMs o.medianNs ++ (if o.runs == 1 then " (1 run)" else "")
  | "rejected" => s!"rejected ({fmtMs o.medianNs})"
  | "crash" => s!"**crash** ({(o.note.splitOn ":").head!})"
  | "parse-rejected" => "n/a (parse rejected)"
  | s => s

def Row.throughputCell (r : Row) : String :=
  if r.outcome.status == "ok" && r.outcome.medianNs > 0 then
    fixed (r.bytes.toFloat * 1000 / r.outcome.medianNs.toFloat) 1
  else ""

def Row.memoryCell (r : Row) : String :=
  if r.outcome.timed && r.outcome.rssAfterKb > 0 then
    let o := r.outcome
    s!"{fixed (o.rssAfterKb.toFloat / 1024) 0} (+{fixed ((o.rssAfterKb - o.rssBeforeKb).toFloat / 1024) 0})"
  else ""

/-- The row for `lib` among `rows`, if any. -/
def find? (rows : Array Row) (name lib op : String) : Option Row :=
  rows.find? fun r => r.case.name == name && r.lib == lib && r.op == op

/-- The Markdown table of one group. -/
def groupTable (rows : Array Row) (group : String) : String := Id.run do
  let names := (rows.filter (·.case.group == group)).foldl
    (fun acc r => if acc.contains r.case.name then acc else acc.push r.case.name) #[]
  let mut s := s!"### {group}\n\n"
  s := s ++ "| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |\n"
  s := s ++ "|---|--:|---|--:|--:|--:|--:|--:|--:|--:|\n"
  for name in names do
    for op in ops do
      let a := find? rows name "jsonlib" op
      let b := find? rows name "core" op
      if a.isNone && b.isNone then continue
      -- A child that crashed or was skipped reports no input size; take it from another row.
      let inBytes := (rows.filter (·.case.name == name)).foldl (fun m r => max m r.outcome.inBytes) 0
      let input := if inBytes == 0 then "" else fmtBytes inBytes
      let cell (r? : Option Row) (f : Row → String) := (r?.map f).getD ""
      let ratio := match a, b with
        | some a, some b =>
          if a.outcome.status == "ok" && b.outcome.status == "ok" && a.outcome.medianNs > 0 then
            fixed (b.outcome.medianNs.toFloat / a.outcome.medianNs.toFloat) 2
          else ""
        | _, _ => ""
      s := s ++ s!"| {name} | {input} | {op} | {cell a Row.timeCell} | {cell b Row.timeCell} | {ratio} | {cell a Row.throughputCell} | {cell b Row.throughputCell} | {cell a Row.memoryCell} | {cell b Row.memoryCell} |\n"
  return s

/-- The slope of the least-squares line through `pts` in log-log scale. -/
def logLogSlope (pts : Array (Nat × Nat)) : Float :=
  let xs := pts.map fun (n, _) => Float.log n.toFloat
  let ys := pts.map fun (_, t) => Float.log t.toFloat
  let k := pts.size.toFloat
  let mx := xs.foldl (· + ·) 0 / k
  let my := ys.foldl (· + ·) 0 / k
  let sxy := (xs.zip ys).foldl (fun acc (x, y) => acc + (x - mx) * (y - my)) 0
  let sxx := xs.foldl (fun acc x => acc + (x - mx) * (x - mx)) 0
  sxy / sxx

/-- The growth exponent of one series, library and operation: the slope of log(time) against
log(size) over the points that succeeded and took at least 1 ms, with the number of points. -/
def growthCell (rows : Array Row) (series lib op : String) : String :=
  let pts := (rows.filter fun r =>
      r.case.series.map (·.1) == some series && r.lib == lib && r.op == op &&
      r.outcome.status == "ok" && r.outcome.medianNs ≥ 1000000).map fun r =>
    ((r.case.series.map (·.2)).getD 0, r.outcome.medianNs)
  if pts.size < 2 then "" else s!"{fixed (logLogSlope pts) 2} ({pts.size} pts)"

def seriesNames (rows : Array Row) : Array String :=
  rows.foldl (fun acc r => match r.case.series with
    | some (s, _) => if acc.contains s then acc else acc.push s
    | none => acc) #[]

def growthTable (rows : Array Row) : String := Id.run do
  let mut s := "### Growth exponents\n\n"
  s := s ++ "The slope of log(time) against log(size) over each doubling series (points of at least 1 ms that succeeded): 1 means linear, 2 quadratic.\n\n"
  s := s ++ "| series | op | JsonLib | core |\n|---|---|--:|--:|\n"
  for series in seriesNames rows do
    for op in ops do
      let a := growthCell rows series "jsonlib" op
      let b := growthCell rows series "core" op
      if a == "" && b == "" then continue
      s := s ++ s!"| {series} | {op} | {a} | {b} |\n"
  return s

/-- For the nesting series: the deepest success and the first failure, per library and op. -/
def nestingTable (rows : Array Row) : String := Id.run do
  let mut s := "### Nesting limits (doubling series)\n\n"
  s := s ++ "| series | lib | op | deepest success | first failure |\n|---|---|---|--:|---|\n"
  for series in (seriesNames rows).filter (·.startsWith "deep") do
    for lib in libs do
      for op in ops do
        let rs := rows.filter fun r =>
          r.case.series.map (·.1) == some series && r.lib == lib && r.op == op
        if rs.isEmpty then continue
        let size (r : Row) := (r.case.series.map (·.2)).getD 0
        let okSizes := (rs.filter (·.outcome.status == "ok")).map size
        let deepest := okSizes.foldl max 0
        let firstFail := (rs.filter fun r => r.outcome.status != "ok" && r.outcome.status != "skipped").foldl
          (fun acc r => match acc with
            | some (d, _) => if size r < d then some (size r, r.outcome) else acc
            | none => some (size r, r.outcome)) none
        let failCell := match firstFail with
          | some (d, o) => s!"{d}: {o.status} ({o.note.take 60})"
          | none => "none"
        s := s ++ s!"| {series} | {lib} | {op} | {if deepest == 0 then "none" else toString deepest} | {failCell} |\n"
  return s

def csvField (s : String) : String :=
  if hasSubstr s "," || hasSubstr s "\"" then "\"" ++ s.replace "\"" "\"\"" ++ "\"" else s

def csv (rows : Array Row) : String := Id.run do
  let mut s := "case,group,series_size,lib,op,status,median_ns,min_ns,runs,in_bytes,out_bytes,rss_before_kb,rss_after_kb,note\n"
  for r in rows do
    let o := r.outcome
    let size := (r.case.series.map fun (_, n) => toString n).getD ""
    s := s ++ ",".intercalate ([r.case.name, r.case.group, size, r.lib, r.op, o.status,
      toString o.medianNs, toString o.minNs, toString o.runs, toString o.inBytes,
      toString o.outBytes, toString o.rssBeforeKb, toString o.rssAfterKb, o.note].map csvField) ++ "\n"
  return s

/-! ## Environment -/

/-- The value of the first line of `file` that starts with `key`, after the key. -/
def procField (file key : String) : IO String := do
  try
    let content ← IO.FS.readFile file
    for line in content.splitOn "\n" do
      if let some rest := line.dropPrefix? key then
        return rest.toString.trimAscii.toString
    return "unknown"
  catch _ => return "unknown"

def environment (runs budget memLimitGb : Nat) : IO String := do
  let cpu ← procField "/proc/cpuinfo" "model name"
  let stack ← procField "/proc/self/limits" "Max stack size"
  return s!"- Lean {Lean.versionString}, compiled executable\n" ++
    s!"- CPU: {(cpu.dropPrefix ":").toString.trimAscii}\n" ++
    s!"- stack limit (soft, hard, unit): {stack}\n" ++
    s!"- each time is the median of {runs} samples after a warm-up; a sample is a batch of calls lasting at least about 10 ms, divided by the number of calls (3 samples if the warm-up took more than 2 s, the warm-up alone if more than 10 s); a doubling series stops for a library and operation once a time exceeds {budget} s\n" ++
    "- MB/s is input bytes per second for `parse` and output bytes per second for the printers; 1 MB = 10^6 bytes\n" ++
    "- peak MB is the peak resident set size of the child process (input and value included); (+op) is its growth during the timed runs\n" ++
    s!"- each child process runs with its address space capped at {memLimitGb} GB (0: no cap), so that a runaway case fails alone\n"

/-! ## The run -/

structure Config where
  runs : Nat := 7
  budgetSec : Nat := 10
  memLimitGb : Nat := 6
  dataDir : System.FilePath := "data"
  filter : List String := []
  libs : List String := libs
  ops : List String := ops
  out : Option System.FilePath := none

/-- Run every selected case, library and operation, each in a child process. -/
def runAll (cfg : Config) : IO (Array Row) := do
  let exe ← IO.appPath
  let cases := Case.all.filter fun c =>
    cfg.filter.isEmpty || cfg.filter.any fun f => hasSubstr c.name f || c.group == f
  let mut rows : Array Row := #[]
  let mut exhausted : List (String × String × String) := []
  let total := cases.length * cfg.libs.length * cfg.ops.length
  let mut i := 0
  for c in cases do
    let missing := c.group == "files" && !(← (cfg.dataDir / c.name).pathExists)
    for op in cfg.ops do
      for lib in cfg.libs do
        i := i + 1
        let key := ((c.series.map (·.1)).getD c.name, lib, op)
        let outcome ←
          if missing then
            pure { status := "missing", note := "run scripts/fetch_data.sh" : Outcome }
          else if exhausted.contains key then
            pure { status := "skipped", note := "time budget of the series exhausted" : Outcome }
          else
            runChild exe cfg.dataDir c lib op cfg.runs cfg.memLimitGb
        if outcome.timed && outcome.medianNs > cfg.budgetSec * 1000000000 then
          exhausted := key :: exhausted
        let row : Row := { case := c, lib, op, outcome }
        IO.eprintln s!"[{i}/{total}] {c.name} {lib} {op}: {row.timeCell} {outcome.note.take 80}"
        rows := rows.push row
  return rows

def report (cfg : Config) (rows : Array Row) : IO String := do
  let groups := rows.foldl (fun acc r => if acc.contains r.case.group then acc else acc.push r.case.group) #[]
  let mut s := "## JsonLib benchmark results\n\n" ++ (← environment cfg.runs cfg.budgetSec cfg.memLimitGb) ++ "\n"
  for g in groups do
    s := s ++ groupTable rows g ++ "\n"
  s := s ++ growthTable rows ++ "\n"
  if (seriesNames rows).any (·.startsWith "deep") then
    s := s ++ nestingTable rows
  return s

/-! ## Bisection of the nesting limits -/

/-- The largest depth in `[lo, hi]` at which `op` of `lib` succeeds on `family`, assuming
success is monotone in the depth, with the outcome at the next depth. -/
partial def bisect (exe dataDir : System.FilePath) (family lib op : String) (lo hi memLimitGb : Nat) :
    IO String := do
  let run (d : Nat) : IO Outcome := do
    match Case.ofName? s!"{family}-{d}" with
    | some c => runChild exe dataDir c lib op 0 memLimitGb
    | none => pure { status := "error", note := "no such case" }
  let oHi ← run hi
  if oHi.status == "ok" then return s!"no failure up to depth {hi}"
  let oLo ← run lo
  if oLo.status != "ok" then return s!"fails already at depth {lo}: {oLo.status} ({oLo.note})"
  let rec go (lo hi : Nat) (oHi : Outcome) : IO (Nat × Outcome) := do
    if hi ≤ lo + 1 then return (lo, oHi)
    let mid := (lo + hi) / 2
    let o ← run mid
    if o.status == "ok" then go mid hi oHi else go lo mid o
  let (d, o) ← go lo hi oHi
  return s!"deepest success {d}; at depth {d + 1}: {o.status} ({o.note.take 60})"

def bisectAll (cfg : Config) (lo hi : Nat) : IO String := do
  let exe ← IO.appPath
  let mut s := s!"### Nesting limits (bisection between {lo} and {hi})\n\n"
  s := s ++ s!"Stack limit (soft, hard, unit): {← procField "/proc/self/limits" "Max stack size"}\n\n"
  s := s ++ "| series | lib | op | result |\n|---|---|---|---|\n"
  for family in ["deep-arr", "deep-obj"] do
    for lib in cfg.libs do
      for op in cfg.ops do
        let r ← bisect exe cfg.dataDir family lib op lo hi cfg.memLimitGb
        IO.eprintln s!"{family} {lib} {op}: {r}"
        s := s ++ s!"| {family} | {lib} | {op} | {r} |\n"
  return s

end JsonBench
