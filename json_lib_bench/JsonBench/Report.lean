import JsonBench.Measure

/-!
# The driver and the report

The parent process runs one child process (`json_bench child …`) per case, library and
operation, collects the `RESULT` lines, and prints a Markdown report: one table per group of
cases, the growth exponents estimated from the doubling series, and the nesting limits. It also
writes the raw results as CSV, from which the report can be rebuilt (`json_bench report`).

Each child runs with an explicit thread stack (`LEAN_STACK_SIZE_KB`: the Lean runtime runs
`main` on a thread of that size, so `ulimit -s` plays no part) and, by default, a capped address
space.
-/

namespace JsonBench

/-! ## Settings -/

/-- The settings of a run. -/
structure Config where
  /-- Samples per measurement after the warm-up. -/
  runs : Nat := 7
  /-- A doubling series stops for a library and operation once a time exceeds this. -/
  budgetSec : Nat := 10
  /-- The cap on each child's address space, in GB (10^9 bytes); 0 for none. -/
  memLimitGb : Nat := 6
  /-- The stack of each child's main thread, in KiB; 0 (the default) leaves the Lean runtime's
  default, a 1 GiB thread on 64-bit platforms, which is what users' programs get. -/
  stackKb : Nat := 0
  /-- Where the downloaded files are; by default `data/` of the package. -/
  dataDir : Option System.FilePath := none
  /-- Only the cases whose name contains one of these, or whose group is one of these. -/
  filter : List String := []
  /-- Only these libraries; all if empty. -/
  libs : List Lib := []
  /-- Only these operations; all if empty. -/
  ops : List Op := []
  /-- Where to write the report and the CSV. -/
  out : Option System.FilePath := none
  /-- `bisect`: the bounds of the search. -/
  lo : Option Nat := none
  hi : Option Nat := none

def Config.libList (cfg : Config) : List Lib := if cfg.libs.isEmpty then Lib.all else cfg.libs
def Config.opList (cfg : Config) : List Op := if cfg.ops.isEmpty then Op.all else cfg.ops

/-- How the address space of the children is capped. -/
inductive Limiter where
  /-- No cap. -/
  | none
  /-- By `prlimit --as` (util-linux), found at this path. -/
  | prlimit (path : System.FilePath)
  /-- By `ulimit -v` in this POSIX shell. -/
  | ulimit (sh : System.FilePath)

/-- The first executable called `name` in the directories of `PATH`. -/
def findOnPath (name : String) : IO (Option System.FilePath) := do
  let path := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  for dir in path.splitOn ":" do
    if dir.isEmpty then continue
    let p := System.FilePath.mk dir / name
    if ← p.pathExists then return some p
  return none

/-- The way to apply the cap of `cfg`, or an error if it cannot be applied. -/
def Config.limiter (cfg : Config) : IO (Except String Limiter) := do
  if cfg.memLimitGb == 0 then return .ok .none
  if let some p ← findOnPath "prlimit" then return .ok (.prlimit p)
  if let some sh ← findOnPath "sh" then return .ok (.ulimit sh)
  return .error s!"--mem-limit {cfg.memLimitGb}: neither prlimit nor sh was found on PATH, \
    so the cap cannot be applied; install util-linux or pass --mem-limit 0 to run uncapped"

/-- The cap as stated in the report. -/
def Config.capDescription (cfg : Config) : Limiter → String
  | .none => "none"
  | .prlimit _ => s!"{cfg.memLimitGb} GB (prlimit --as)"
  | .ulimit _ => s!"{cfg.memLimitGb} GB (ulimit -v)"

/-- The stack setting as stated in the report. -/
def Config.stackDescription (cfg : Config) : String :=
  if cfg.stackKb == 0 then "runtime default (1 GiB)" else s!"{cfg.stackKb} KiB"

/-- The package directory: the executable is `<package>/.lake/build/bin/json_bench`. -/
def packageDir : IO System.FilePath := do
  let exe ← IO.appPath
  let some bin := exe.parent | return "."
  let some dir := bin.parent.bind (·.parent) |>.bind (·.parent) | return "."
  return dir

/-- The directory of the downloaded files. -/
def Config.data (cfg : Config) : IO System.FilePath := do
  match cfg.dataDir with
  | some d => return d
  | none => return (← packageDir) / "data"

/-! ## Rows and child processes -/

/-- One measurement, as seen by the parent. -/
structure Row where
  /-- The case. -/
  case : Case
  /-- The library. -/
  lib : Lib
  /-- The operation. -/
  op : Op
  /-- The outcome, from the child or from the parent (crash, skipped, missing). -/
  outcome : Outcome
  /-- The stack of the child's main thread, as stated in the report. -/
  stack : String
  /-- The cap on the child's address space, as stated in the report. -/
  cap : String

/-- Whether `needle` occurs in `s`. -/
def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- The name of a signal by its number, for the common ones. -/
def signalName (n : Nat) : String :=
  match n with
  | 1 => "SIGHUP" | 2 => "SIGINT" | 4 => "SIGILL" | 6 => "SIGABRT" | 7 => "SIGBUS"
  | 8 => "SIGFPE" | 9 => "SIGKILL" | 11 => "SIGSEGV" | 13 => "SIGPIPE" | 15 => "SIGTERM"
  | n => s!"signal {n}"

/-- Why a child died, from its standard error and exit code. -/
def crashCause (stderr : String) (exitCode : UInt32) : String :=
  let code := exitCode.toNat
  let how := if code > 128 then s!"killed by {signalName (code - 128)}" else s!"exit code {code}"
  if hasSubstr stderr "Stack overflow" then s!"stack overflow, {how}"
  else if hasSubstr stderr "out of memory" then s!"out of memory, {how}"
  -- Under the address-space cap, the thread of `main` may not be created at all.
  else if hasSubstr stderr "failed to create thread" then
    s!"out of memory (creating the main thread), {how}"
  else how

/-- Run one measurement in a child process, with the stack and the cap of `cfg`; a child that
dies is reported as a crash. -/
def runChild (cfg : Config) (limiter : Limiter) (dataDir : System.FilePath) (c : Case)
    (lib : Lib) (op : Op) (runs : Nat) : IO Row := do
  let exe := (← IO.appPath).toString
  let args := #["child", c.name, toString lib, toString op, toString runs,
    "--data", dataDir.toString]
  -- 0 unsets the variable, so that the runtime's default applies even if the parent has it set.
  let stack := if cfg.stackKb == 0 then none else some (toString cfg.stackKb)
  let env := #[("LEAN_STACK_SIZE_KB", stack)]
  let (cmd, args) := match limiter with
    | .none => (exe, args)
    | .prlimit p => (p.toString, #[s!"--as={cfg.memLimitGb * 1000000000}", "--", exe] ++ args)
    | .ulimit sh =>
      let kib := cfg.memLimitGb * 1000000000 / 1024
      (sh.toString, #["-c", s!"ulimit -v {kib} && exec \"$0\" \"$@\"", exe] ++ args)
  let out ← IO.Process.output { cmd, args, env }
  let outcome := match (out.stdout.splitOn "\n").findSome? Outcome.parse? with
    | some o => o
    | none =>
      let lines := (out.stderr.splitOn "\n").filter (· != "")
      { status := .crash,
        note := s!"{crashCause out.stderr out.exitCode}: {lines.getLast?.getD ""}" }
  return { case := c, lib, op, outcome, stack := cfg.stackDescription,
           cap := cfg.capDescription limiter }

/-- Run one trivial measurement, so that a run whose settings make every child fail (a cap too
small for the stack, say) stops at once with an explanation. -/
def preflight (cfg : Config) (limiter : Limiter) (dataDir : System.FilePath) :
    IO (Except String Unit) := do
  let some c := Case.ofName? "exp-1e-4300" | return .error "preflight case missing"
  let r ← runChild cfg limiter dataDir c .jsonlib .parse 0
  if r.outcome.status == .ok then return .ok ()
  return .error s!"preflight: a trivial measurement failed ({r.outcome.status}: \
    {r.outcome.note}) with stack {r.stack} and memory cap {r.cap}; a stack reservation larger \
    than the cap makes every child fail, so raise --mem-limit or lower --stack-kb"

/-! ## Formatting -/

/-- `x` with `d` decimals. -/
partial def fixed (x : Float) (d : Nat) : String :=
  if x < 0 then
    let s := fixed (-x) d
    if s.all (fun c => c == '0' || c == '.') then s else "-" ++ s
  else
    let scale := (10 ^ d : Nat)
    let m := (x * scale.toFloat).round.toUInt64.toNat
    let frac := toString (m % scale)
    if d == 0 then toString m
    else s!"{m / scale}." ++ "".pushn '0' (d - frac.length) ++ frac

/-- A time in milliseconds, with three significant digits or so. -/
def fmtMs (ns : Nat) : String :=
  let ms := ns.toFloat / 1e6
  if ms >= 100 then fixed ms 0 else if ms >= 10 then fixed ms 1
  else if ms >= 1 then fixed ms 2 else if ms >= 0.1 then fixed ms 3
  else if ms >= 0.01 then fixed ms 4 else fixed ms 5

/-- A size in bytes, in B, kB or MB. -/
def fmtBytes (n : Nat) : String :=
  if n < 10000 then s!"{n} B"
  else if n < 10000000 then s!"{fixed (n.toFloat / 1e3) 0} kB"
  else s!"{fixed (n.toFloat / 1e6) 1} MB"

/-- `s` made safe for a cell of a Markdown table. -/
def mdCell (s : String) : String :=
  (s.replace "|" "\\|").replace "\n" " "

/-- The bytes that throughput is measured against: the input for parsing, the output for
printing. -/
def Row.bytes (r : Row) : Nat :=
  if r.op == .parse then r.outcome.inBytes else r.outcome.outBytes

/-- The time of a row for the report, or why there is none. -/
def Row.timeCell (r : Row) : String :=
  let o := r.outcome
  match o.status with
  | .ok => fmtMs o.medianNs ++ (if o.runs == 1 then " (1 run)" else "")
  | .rejected => s!"rejected ({fmtMs o.medianNs})"
  | .crash => s!"**crash** ({(o.note.splitOn ",").head!})"
  | .inputRejected => "n/a (parse rejected)"
  | .skipped => "skipped"
  | .missing => "missing"

/-- The throughput of a row in MB/s, if it succeeded. -/
def Row.throughputCell (r : Row) : String :=
  if r.outcome.status == .ok && r.outcome.medianNs > 0 then
    fixed (r.bytes.toFloat * 1000 / r.outcome.medianNs.toFloat) 1
  else ""

/-- The peak memory of a row in MB, with its growth during the timed calls. -/
def Row.memoryCell (r : Row) : String :=
  let o := r.outcome
  if o.status.timed && o.rssAfterKb > 0 then
    let peak := fixed (o.rssAfterKb.toFloat / 1024) 0
    s!"{peak} (+{fixed ((o.rssAfterKb - o.rssBeforeKb).toFloat / 1024) 0})"
  else ""

/-- The row of case `name`, library `lib` and operation `op` among `rows`, if any. -/
def find? (rows : Array Row) (name : String) (lib : Lib) (op : Op) : Option Row :=
  rows.find? fun r => r.case.name == name && r.lib == lib && r.op == op

/-- The distinct values of `f` over `xs`, in order of appearance. -/
def distinct {α β} [BEq β] (xs : Array α) (f : α → β) : Array β :=
  xs.foldl (fun acc x => if acc.contains (f x) then acc else acc.push (f x)) #[]

/-- The Markdown table of one group. -/
def groupTable (rows : Array Row) (group : String) : String := Id.run do
  let names := distinct (rows.filter (·.case.group == group)) (·.case.name)
  let mut s := s!"### {group}\n\n"
  s := s ++ "| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | " ++
    "core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |\n"
  s := s ++ "|---|--:|---|--:|--:|--:|--:|--:|--:|--:|\n"
  for name in names do
    for op in Op.all do
      let a := find? rows name .jsonlib op
      let b := find? rows name .core op
      if a.isNone && b.isNone then continue
      -- A child that crashed or was skipped reports no input size; take it from another row.
      let inBytes := (rows.filter (·.case.name == name)).foldl
        (fun m r => max m r.outcome.inBytes) 0
      let input := if inBytes == 0 then "" else fmtBytes inBytes
      let cell (r? : Option Row) (f : Row → String) := mdCell ((r?.map f).getD "")
      let ratio := match a, b with
        | some a, some b =>
          if a.outcome.status == .ok && b.outcome.status == .ok && a.outcome.medianNs > 0 then
            fixed (b.outcome.medianNs.toFloat / a.outcome.medianNs.toFloat) 2
          else ""
        | _, _ => ""
      let cells := [mdCell name, input, toString op, cell a Row.timeCell, cell b Row.timeCell,
        ratio, cell a Row.throughputCell, cell b Row.throughputCell, cell a Row.memoryCell,
        cell b Row.memoryCell]
      s := s ++ "| " ++ " | ".intercalate cells ++ " |\n"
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

/-- The rows of one series, library and operation. -/
def seriesRows (rows : Array Row) (series : String) (lib : Lib) (op : Op) : Array Row :=
  rows.filter fun r => r.case.series.map (·.1) == some series && r.lib == lib && r.op == op

/-- The size parameter of a row of a series. -/
def Row.size (r : Row) : Nat := (r.case.series.map (·.2)).getD 0

/-- The growth exponent of one series, library and operation: the slope of log(time) against
log(size) over the points that succeeded and took at least 1 ms, with the number of points. -/
def growthCell (rows : Array Row) (series : String) (lib : Lib) (op : Op) : String :=
  let pts := ((seriesRows rows series lib op).filter fun r =>
      r.outcome.status == .ok && r.outcome.medianNs ≥ 1000000).map fun r =>
    (r.size, r.outcome.medianNs)
  if pts.size < 2 then "" else s!"{fixed (logLogSlope pts) 2} ({pts.size} pts)"

/-- The names of the doubling series among `rows`. -/
def seriesNames (rows : Array Row) : Array String :=
  distinct (rows.filter (·.case.series.isSome)) (fun r => (r.case.series.map (·.1)).getD "")

/-- The table of growth exponents. -/
def growthTable (rows : Array Row) : String := Id.run do
  let mut s := "### Growth exponents\n\n"
  s := s ++ "The slope of log(time) against log(size) over each doubling series (points of at " ++
    "least 1 ms that succeeded): 1 means linear, 2 quadratic.\n\n"
  s := s ++ "| series | op | JsonLib | core |\n|---|---|--:|--:|\n"
  for series in seriesNames rows do
    for op in Op.all do
      let a := growthCell rows series .jsonlib op
      let b := growthCell rows series .core op
      if a == "" && b == "" then continue
      s := s ++ s!"| {series} | {op} | {a} | {b} |\n"
  return s

/-- For the nesting series: the deepest success and the first failure, per library and op. -/
def nestingTable (rows : Array Row) : String := Id.run do
  let mut s := "### Nesting limits (doubling series)\n\n"
  s := s ++ "| series | lib | op | deepest success | first failure |\n|---|---|---|--:|---|\n"
  for series in (seriesNames rows).filter (·.startsWith "deep") do
    for lib in Lib.all do
      for op in Op.all do
        let rs := seriesRows rows series lib op
        if rs.isEmpty then continue
        let deepest := ((rs.filter (·.outcome.status == .ok)).map Row.size).foldl max 0
        let failures := rs.filter fun r =>
          r.outcome.status != .ok && r.outcome.status != .skipped
        let firstFail := failures.foldl (fun (acc : Option Row) r => match acc with
            | some a => if r.size < a.size then some r else acc
            | none => some r) none
        let failCell := match firstFail with
          | some r => mdCell s!"{r.size}: {r.outcome.status} ({(r.outcome.note.take 70)})"
          | none => "none"
        let deepestCell := if deepest == 0 then "none" else toString deepest
        s := s ++ s!"| {series} | {lib} | {op} | {deepestCell} | {failCell} |\n"
  return s

/-! ## CSV -/

/-- A CSV field, quoted if needed. -/
def csvField (s : String) : String :=
  if hasSubstr s "," || hasSubstr s "\"" then "\"" ++ s.replace "\"" "\"\"" ++ "\"" else s

/-- The header of the CSV output. -/
def csvHeader : String :=
  "case,group,series_size,lib,op,status,median_ns,min_ns,runs,in_bytes,out_bytes," ++
  "rss_before_kb,rss_after_kb,stack,mem_cap,note"

/-- The rows as CSV, one line per measurement. -/
def csv (rows : Array Row) : String := Id.run do
  let mut s := csvHeader ++ "\n"
  for r in rows do
    let o := r.outcome
    let size := (r.case.series.map fun (_, n) => toString n).getD ""
    s := s ++ ",".intercalate ([r.case.name, r.case.group, size, toString r.lib,
      toString r.op, toString o.status, toString o.medianNs, toString o.minNs, toString o.runs,
      toString o.inBytes, toString o.outBytes, toString o.rssBeforeKb, toString o.rssAfterKb,
      r.stack, r.cap, o.note].map csvField) ++ "\n"
  return s

/-- The fields of one CSV line (quoted fields may contain commas and doubled quotes). -/
def csvSplit (line : String) : List String := Id.run do
  let mut fields : Array String := #[]
  let mut cur := ""
  let mut quoted := false
  let mut prevQuote := false
  for c in line.toList do
    if quoted then
      if c == '"' then quoted := false; prevQuote := true
      else cur := cur.push c
    else if c == '"' then
      if prevQuote then cur := cur.push '"'
      quoted := true; prevQuote := false
    else if c == ',' then
      fields := fields.push cur; cur := ""; prevQuote := false
    else
      cur := cur.push c; prevQuote := false
  return (fields.push cur).toList

/-- Read rows back from the CSV written by `csv`. -/
def readCsv (content : String) : Except String (Array Row) := do
  let lines := (content.splitOn "\n").filter (· != "")
  let some header := lines.head? | return #[]
  if header != csvHeader then throw "unexpected CSV header"
  let mut rows := #[]
  for line in lines.tail do
    match csvSplit line with
    | [name, _, _, lib, op, status, med, mn, cnt, inB, outB, rb, ra, stack, cap, note] =>
      let some c := Case.ofName? name | throw s!"unknown case {name}"
      let some lib := Lib.ofString? lib | throw s!"unknown library {lib}"
      let some op := Op.ofString? op | throw s!"unknown operation {op}"
      let some status := Status.ofString? status | throw s!"unknown status {status}"
      let nums := [med, mn, cnt, inB, outB, rb, ra].map (·.toNat?.getD 0)
      let outcome : Outcome := { status := status, note := note }
      let outcome := match nums with
        | [a, b, c, d, e, f, g] => { outcome with
            medianNs := a, minNs := b, runs := c, inBytes := d, outBytes := e,
            rssBeforeKb := f, rssAfterKb := g }
        | _ => outcome
      rows := rows.push { case := c, lib := lib, op := op, stack := stack, cap := cap, outcome }
    | _ => throw s!"malformed CSV line: {line}"
  return rows

/-- `base` with each row replaced by the row of `newer` for the same case, library and
operation, if any; the rows of `newer` for other measurements are appended. -/
def mergeRows (base newer : Array Row) : Array Row :=
  let key (r : Row) := (r.case.name, toString r.lib, toString r.op)
  let replaced := base.map fun r => (newer.find? (key · == key r)).getD r
  replaced ++ newer.filter fun r => !base.any (key · == key r)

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

/-- The header of the report: the machine and the method. -/
def environment (cfg : Config) (rows : Array Row) : IO String := do
  let cpu ← procField "/proc/cpuinfo" "model name"
  let stacks := ", ".intercalate (distinct rows (·.stack)).toList
  let caps := ", ".intercalate (distinct rows (·.cap)).toList
  return s!"- Lean {Lean.versionString}, compiled executable\n" ++
    s!"- CPU: {(cpu.dropPrefix ":").toString.trimAscii}\n" ++
    s!"- stack of each child's main thread (LEAN_STACK_SIZE_KB): {stacks}\n" ++
    s!"- cap on each child's address space: {caps}\n" ++
    s!"- each time is the median of {cfg.runs} samples after a warm-up; a sample is a batch " ++
    "of calls lasting at least about 10 ms, divided by the number of calls (3 samples if the " ++
    "first call took more than 2 s, the first call alone if more than 10 s); a doubling " ++
    s!"series stops for a library and operation once a time exceeds {cfg.budgetSec} s or a " ++
    "child crashes\n" ++
    "- a parse time includes freeing the parsed value, for both libraries\n" ++
    "- MB/s is input bytes per second for `parse` and output bytes per second for the " ++
    "printers; 1 MB = 10^6 bytes\n" ++
    "- peak MB is the peak resident set size of the child process (input and value " ++
    "included); (+op) is its growth during the timed calls\n"

/-! ## The run -/

/-- Run every selected case, library and operation, each in a child process. -/
def runAll (cfg : Config) (limiter : Limiter) (dataDir : System.FilePath) : IO (Array Row) := do
  let cases := Case.all.filter fun c =>
    cfg.filter.isEmpty || cfg.filter.any fun f => hasSubstr c.name f || c.group == f
  let mut rows : Array Row := #[]
  let mut exhausted : List (String × Lib × Op) := []
  let total := cases.length * cfg.libList.length * cfg.opList.length
  let mut i := 0
  for c in cases do
    let missing := c.group == "files" && !(← (dataDir / c.name).pathExists)
    for op in cfg.opList do
      for lib in cfg.libList do
        i := i + 1
        let key := ((c.series.map (·.1)).getD c.name, lib, op)
        let notRun (status : Status) (note : String) : Row :=
          { case := c, lib, op, outcome := { status, note }, stack := cfg.stackDescription,
            cap := cfg.capDescription limiter }
        let row ←
          if missing then
            pure (notRun .missing s!"{dataDir / c.name} not found; run scripts/fetch_data.sh")
          else if exhausted.contains key then
            pure (notRun .skipped "the series exceeded the time budget or crashed")
          else
            runChild cfg limiter dataDir c lib op cfg.runs
        let o := row.outcome
        if o.status == .crash || (o.status.timed && o.medianNs > cfg.budgetSec * 1000000000) then
          exhausted := key :: exhausted
        IO.eprintln s!"[{i}/{total}] {c.name} {lib} {op}: {row.timeCell} {o.note.take 80}"
        rows := rows.push row
  return rows

/-- The Markdown report of `rows`. -/
def report (cfg : Config) (rows : Array Row) : IO String := do
  let groups := distinct rows (·.case.group)
  let mut s := "## JsonLib benchmark results\n\n" ++ (← environment cfg rows) ++ "\n"
  for g in groups do
    s := s ++ groupTable rows g ++ "\n"
  s := s ++ growthTable rows ++ "\n"
  if (seriesNames rows).any (·.startsWith "deep") then
    s := s ++ nestingTable rows
  return s

/-! ## Bisection of the nesting limits -/

/-- The largest depth in `[lo, hi]` at which `op` of `lib` succeeds on `family`, assuming
success is monotone in the depth, with the outcome at the next depth. -/
partial def bisect (cfg : Config) (limiter : Limiter) (dataDir : System.FilePath)
    (family : String) (lib : Lib) (op : Op) (lo hi : Nat) : IO String := do
  let run (d : Nat) : IO Outcome := do
    match Case.ofName? s!"{family}-{d}" with
    | some c => return (← runChild cfg limiter dataDir c lib op 0).outcome
    | none => return { status := .crash, note := "no such case" }
  let oHi ← run hi
  if oHi.status == .ok then return s!"no failure up to depth {hi}"
  let oLo ← run lo
  if oLo.status != .ok then
    return s!"fails already at depth {lo}: {oLo.status} ({oLo.note.take 70})"
  let rec go (lo hi : Nat) (oHi : Outcome) : IO (Nat × Outcome) := do
    if hi ≤ lo + 1 then return (lo, oHi)
    let mid := (lo + hi) / 2
    let o ← run mid
    if o.status == .ok then go mid hi oHi else go lo mid o
  let (d, o) ← go lo hi oHi
  return s!"deepest success {d}; at depth {d + 1}: {o.status} ({o.note.take 70})"

/-- The table of nesting limits found by bisection, for the selected libraries and
operations. -/
def bisectAll (cfg : Config) (limiter : Limiter) (dataDir : System.FilePath) (lo hi : Nat) :
    IO String := do
  let mut s := s!"### Nesting limits (bisection between {lo} and {hi})\n\n"
  s := s ++ s!"- stack of each child's main thread (LEAN_STACK_SIZE_KB): {cfg.stackDescription}\n"
  s := s ++ s!"- cap on each child's address space: {cfg.capDescription limiter}\n\n"
  s := s ++ "| series | lib | op | result |\n|---|---|---|---|\n"
  let families := ["deep-arr", "deep-obj"].filter fun f =>
    cfg.filter.isEmpty || cfg.filter.any (hasSubstr f ·)
  for family in families do
    for lib in cfg.libList do
      for op in cfg.opList do
        let r ← bisect cfg limiter dataDir family lib op lo hi
        IO.eprintln s!"{family} {lib} {op}: {r}"
        s := s ++ s!"| {family} | {lib} | {op} | {mdCell r} |\n"
  return s

end JsonBench
