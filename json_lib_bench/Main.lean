import JsonBench.Report

open JsonBench

def usage : String :=
  "usage:\n" ++
  "  json_bench [run] [options]      run the benchmark and print a Markdown report\n" ++
  "  json_bench bisect [options] [--lo N] [--hi N]\n" ++
  "                                  find the deepest nesting each library and operation survives\n" ++
  "  json_bench list                 list the cases of the default run\n" ++
  "  json_bench child CASE LIB OP RUNS [--data DIR]\n" ++
  "                                  measure one case (used by the two commands above)\n" ++
  "options:\n" ++
  "  --runs N       timed runs per measurement after the warm-up (default 7)\n" ++
  "  --budget SEC   stop a doubling series once a time exceeds SEC seconds (default 10)\n" ++
  "  --data DIR     the downloaded files (default data)\n" ++
  "  --filter S     only the cases whose name contains S or whose group is S (repeatable)\n" ++
  "  --lib L        only library L: jsonlib or core (repeatable)\n" ++
  "  --op O         only operation O: parse, compress or pretty (repeatable)\n" ++
  "  --out DIR      also write DIR/results.md and DIR/results.csv\n" ++
  "  --mem-limit GB cap the address space of each child process (default 6; 0: no cap)\n"

/-- Parse the options; the remaining arguments are returned in order. -/
partial def parseOptions (cfg : Config) (extra : List (String × String)) :
    List String → Except String (Config × List (String × String))
  | [] => .ok (cfg, extra)
  | "--runs" :: n :: rest => do
    let n ← (n.toNat?).elim (.error s!"--runs: not a number: {n}") .ok
    parseOptions { cfg with runs := n } extra rest
  | "--budget" :: n :: rest => do
    let n ← (n.toNat?).elim (.error s!"--budget: not a number: {n}") .ok
    parseOptions { cfg with budgetSec := n } extra rest
  | "--data" :: d :: rest => parseOptions { cfg with dataDir := d } extra rest
  | "--filter" :: f :: rest => parseOptions { cfg with filter := cfg.filter ++ [f] } extra rest
  | "--lib" :: l :: rest =>
    let libs := if cfg.libs == JsonBench.libs then [l] else cfg.libs ++ [l]
    parseOptions { cfg with libs } extra rest
  | "--op" :: o :: rest =>
    let ops := if cfg.ops == JsonBench.ops then [o] else cfg.ops ++ [o]
    parseOptions { cfg with ops } extra rest
  | "--out" :: d :: rest => parseOptions { cfg with out := some d } extra rest
  | "--mem-limit" :: n :: rest => do
    let n ← (n.toNat?).elim (.error s!"--mem-limit: not a number: {n}") .ok
    parseOptions { cfg with memLimitGb := n } extra rest
  | "--lo" :: n :: rest => parseOptions cfg (extra ++ [("lo", n)]) rest
  | "--hi" :: n :: rest => parseOptions cfg (extra ++ [("hi", n)]) rest
  | a :: _ => .error s!"unknown argument {a}"

def child : List String → IO UInt32
  | name :: lib :: op :: runs :: rest => do
    let dataDir : System.FilePath := match rest with
      | ["--data", d] => d
      | _ => "data"
    let some c := Case.ofName? name
      | IO.eprintln s!"unknown case {name}"; return 2
    let o ← measure c lib op (runs.toNat?.getD 7) dataDir
    IO.println o.render
    return 0
  | _ => do IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | "child" :: rest => child rest
  | "list" :: _ =>
    for c in Case.all do IO.println s!"{c.group}\t{c.name}"
    return 0
  | _ =>
    let (cmd, rest) := match args with
      | "run" :: rest => ("run", rest)
      | "bisect" :: rest => ("bisect", rest)
      | rest => ("run", rest)
    match parseOptions {} [] rest with
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
    | .ok (cfg, extra) =>
      let body ← if cmd == "bisect" then
          let num (k : String) (d : Nat) := ((extra.lookup k).bind (·.toNat?)).getD d
          bisectAll cfg (num "lo" 1000) (num "hi" 1024000)
        else
          let rows ← runAll cfg
          let s ← report cfg rows
          if let some dir := cfg.out then
            IO.FS.createDirAll dir
            IO.FS.writeFile (dir / "results.csv") (csv rows)
          pure s
      IO.println body
      if let some dir := cfg.out then
        IO.FS.createDirAll dir
        IO.FS.writeFile (dir / (if cmd == "bisect" then "bisect.md" else "results.md")) body
      return 0
