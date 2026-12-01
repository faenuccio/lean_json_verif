import JsonBench.Report

open JsonBench

/-- The command-line usage. -/
def usage : String :=
  "usage:\n" ++
  "  json_bench [run] [options]     run the benchmark and print a Markdown report\n" ++
  "  json_bench bisect [options]    find the deepest nesting that each library and\n" ++
  "                                 operation survives (--lo, --hi; --filter deep-arr…)\n" ++
  "  json_bench report CSV…         rebuild the report from CSV files; a row of a later\n" ++
  "                                 file replaces the same measurement of an earlier one\n" ++
  "  json_bench list                list the cases of the default run\n" ++
  "  json_bench child CASE LIB OP RUNS [--data DIR]\n" ++
  "                                 measure one case (run by the commands above)\n" ++
  "options:\n" ++
  "  --runs N        samples per measurement after the warm-up (default 7)\n" ++
  "  --budget SEC    stop a doubling series once a time exceeds SEC seconds (default 10)\n" ++
  "  --mem-limit GB  cap the address space of each child (default 6; 0: no cap)\n" ++
  "  --stack-kb KB   stack of each child's main thread, LEAN_STACK_SIZE_KB (default 0:\n" ++
  "                  the Lean runtime's default, 1 GiB on 64-bit platforms)\n" ++
  "  --data DIR      the downloaded files (default: data/ of the package)\n" ++
  "  --filter S      only the cases whose name contains S or whose group is S (repeatable)\n" ++
  "  --lib L         only library L: jsonlib or core (repeatable)\n" ++
  "  --op O          only operation O: parse, compress or pretty (repeatable)\n" ++
  "  --out DIR       also write DIR/results.md and DIR/results.csv (DIR/bisect.md)\n" ++
  "  --lo N, --hi N  bisect only: the range of depths (default 1000 and 1024000)\n" ++
  "  --report-runs N report only: the samples per measurement stated in the header\n"

/-- A natural number given to `flag`. -/
def natArg (flag v : String) : Except String Nat :=
  match v.toNat? with
  | some n => .ok n
  | none => .error s!"{flag}: not a natural number: {v}"

/-- Apply one option and its value. -/
def applyOption (cfg : Config) (flag v : String) : Except String Config :=
  match flag with
  | "--runs" => return { cfg with runs := ← natArg flag v }
  | "--budget" => return { cfg with budgetSec := ← natArg flag v }
  | "--mem-limit" => return { cfg with memLimitGb := ← natArg flag v }
  | "--stack-kb" => return { cfg with stackKb := ← natArg flag v }
  | "--data" => return { cfg with dataDir := some v }
  | "--filter" => return { cfg with filter := cfg.filter ++ [v] }
  | "--lib" => match Lib.ofString? v with
    | some l =>
      return { cfg with libs := if cfg.libs.contains l then cfg.libs else cfg.libs ++ [l] }
    | none => .error s!"--lib: unknown library {v} (jsonlib or core)"
  | "--op" => match Op.ofString? v with
    | some o =>
      return { cfg with ops := if cfg.ops.contains o then cfg.ops else cfg.ops ++ [o] }
    | none => .error s!"--op: unknown operation {v} (parse, compress or pretty)"
  | "--out" => return { cfg with out := some v }
  | "--lo" => return { cfg with lo := some (← natArg flag v) }
  | "--hi" => return { cfg with hi := some (← natArg flag v) }
  | _ => .error s!"unknown option {flag}"

/-- Parse the options, which all take a value. -/
def parseOptions (cfg : Config) : List String → Except String Config
  | [] => .ok cfg
  | [flag] =>
    if flag.startsWith "--" then .error s!"{flag}: missing value" else .error s!"unexpected {flag}"
  | flag :: v :: rest => do
    if !flag.startsWith "--" then throw s!"unexpected argument {flag}"
    parseOptions (← applyOption cfg flag v) rest

/-- The `child` command: measure one case and print one `RESULT` line. -/
def child : List String → IO UInt32
  | name :: lib :: op :: runs :: rest => do
    let dataDir : System.FilePath := match rest with
      | ["--data", d] => d
      | _ => "data"
    let some c := Case.ofName? name
      | IO.eprintln s!"unknown case {name}"; return 2
    let some lib := Lib.ofString? lib
      | IO.eprintln s!"unknown library {lib}"; return 2
    let some op := Op.ofString? op
      | IO.eprintln s!"unknown operation {op}"; return 2
    let some runs := runs.toNat?
      | IO.eprintln s!"not a number of runs: {runs}"; return 2
    let o ← measure c lib op runs dataDir
    IO.println o.render
    return 0
  | _ => do IO.eprintln usage; return 2

/-- Print `body` and write it to `DIR/name` if `--out DIR` was given. -/
def emit (cfg : Config) (name body : String) : IO Unit := do
  IO.println body
  if let some dir := cfg.out then
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / name) body

/-- Fail with a usage error. -/
def usageError (msg : String) : IO UInt32 := do
  IO.eprintln msg
  IO.eprintln usage
  return 2

/-- `run` and `bisect`: set up the cap, check that a child runs at all, then measure. -/
def runOrBisect (bisecting : Bool) (cfg : Config) : IO UInt32 := do
  if !bisecting && (cfg.lo.isSome || cfg.hi.isSome) then
    return ← usageError "--lo and --hi apply to bisect only"
  let lo := cfg.lo.getD 1000
  let hi := cfg.hi.getD 1024000
  if bisecting && lo ≥ hi then
    return ← usageError s!"bisect: --lo {lo} must be below --hi {hi}"
  let limiter ← match ← cfg.limiter with
    | .ok l => pure l
    | .error e => IO.eprintln e; return 1
  let dataDir ← cfg.data
  IO.eprintln s!"data: {dataDir}; stack: {cfg.stackDescription}; \
    memory cap: {cfg.capDescription limiter}"
  if let .error e ← preflight cfg limiter dataDir then
    IO.eprintln e
    return 1
  if bisecting then
    emit cfg "bisect.md" (← bisectAll cfg limiter dataDir lo hi)
  else
    let rows ← runAll cfg limiter dataDir
    if let some dir := cfg.out then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / "results.csv") (csv rows)
    emit cfg "results.md" (← report cfg rows)
  return 0

/-- `report`: rebuild the report from CSV files. -/
def reportFromCsv (args : List String) : IO UInt32 := do
  let (files, opts) := args.span (!·.startsWith "--")
  let opts := opts.map fun o => if o == "--report-runs" then "--runs" else o
  let cfg ← match parseOptions {} opts with
    | .ok cfg => pure cfg
    | .error e => return ← usageError e
  if files.isEmpty then return ← usageError "report: no CSV file given"
  let mut rows : Array Row := #[]
  for f in files do
    match readCsv (← IO.FS.readFile f) with
    | .ok rs => rows := mergeRows rows rs
    | .error e => IO.eprintln s!"{f}: {e}"; return 1
  if let some dir := cfg.out then
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "results.csv") (csv rows)
  emit cfg "results.md" (← report cfg rows)
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "child" :: rest => child rest
  | ["list"] =>
    for c in Case.all do IO.println s!"{c.group}\t{c.name}"
    return 0
  | "report" :: rest => reportFromCsv rest
  | _ =>
    let (bisecting, rest) := match args with
      | "run" :: rest => (false, rest)
      | "bisect" :: rest => (true, rest)
      | rest => (false, rest)
    match parseOptions {} rest with
    | .error e => usageError e
    | .ok cfg => runOrBisect bisecting cfg
