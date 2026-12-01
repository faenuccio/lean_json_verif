/-!
# Libraries, operations and statuses

The benchmark compares two libraries on three operations; a measurement ends in one of a few
statuses. Their names are those used on the command line, in the `RESULT` lines of the child
processes and in the CSV output.
-/

namespace JsonBench

/-- A JSON library under test. -/
inductive Lib where
  /-- `JsonLib.Json`. -/
  | jsonlib
  /-- Core's `Lean.Json`, the baseline. -/
  | core
  deriving BEq, DecidableEq, Inhabited

/-- An operation under test. -/
inductive Op where
  /-- `Json.parse`, from text to value. -/
  | parse
  /-- `Json.compress`, from value to compact text. -/
  | compress
  /-- `Json.pretty`, from value to indented text. -/
  | pretty
  deriving BEq, DecidableEq, Inhabited

/-- How a measurement ended. -/
inductive Status where
  /-- The operation succeeded and was timed. -/
  | ok
  /-- The parser rejected the input; the rejection was timed. -/
  | rejected
  /-- A printer could not be measured because the library's parser rejected the input. -/
  | inputRejected
  /-- The child process died (stack overflow, out of memory, signal). -/
  | crash
  /-- Not run, because its doubling series had exceeded the time budget or crashed. -/
  | skipped
  /-- Not run, because the input file is missing. -/
  | missing
  deriving BEq, DecidableEq, Inhabited

def Lib.all : List Lib := [.jsonlib, .core]
def Op.all : List Op := [.parse, .compress, .pretty]
def Status.all : List Status := [.ok, .rejected, .inputRejected, .crash, .skipped, .missing]

instance : ToString Lib where
  toString | .jsonlib => "jsonlib" | .core => "core"

instance : ToString Op where
  toString | .parse => "parse" | .compress => "compress" | .pretty => "pretty"

instance : ToString Status where
  toString
    | .ok => "ok" | .rejected => "rejected" | .inputRejected => "input-rejected"
    | .crash => "crash" | .skipped => "skipped" | .missing => "missing"

/-- The library named `s`, as printed by `toString`. -/
def Lib.ofString? (s : String) : Option Lib := Lib.all.find? (toString · == s)
/-- The operation named `s`, as printed by `toString`. -/
def Op.ofString? (s : String) : Option Op := Op.all.find? (toString · == s)
/-- The status named `s`, as printed by `toString`. -/
def Status.ofString? (s : String) : Option Status := Status.all.find? (toString · == s)

/-- Whether the measurement carries a time. -/
def Status.timed : Status → Bool
  | .ok | .rejected => true
  | _ => false

end JsonBench
