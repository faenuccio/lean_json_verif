/-
A line-oriented server around `JsonLib` and the reference checker `Grammar.check`, for the fuzzer
in this directory.

Protocol, one request per line on stdin, one response per line on stdout. Every payload is hex,
so that arbitrary bytes (invalid UTF-8, newlines) pass through, and so that a reply stays readable
even when a printer emits something that is not JSON.

  parse <hex>   JsonLib's parser, then its compact printer
                ok <compact> <value>            `compress` and the canonical value
                err utf8 <msg>                  couldn't decode the input bytes
                err parse <msg>                 the parser rejected the given input
  pretty <hex>  JsonLib's parser, then its indented printer
                ok <pretty>                     `pretty`
                err utf8 <msg> / err parse <msg>
  check <hex>   the reference checker, `Grammar.check .liberal implLimits`
                ok <value>                      the canonical value the text denotes
                err utf8 <msg>
                err reject <msg>                the text is not JSON

A *canonical value* is a string `canonical v` such that `canonical v = canonical w` exactly when
`Grammar.Value.Equiv v w`, so that the fuzzer compares values without interpreting JSON itself.
Mantissas are written in hex, which takes linear time; decimal (`Nat.repr`) takes quadratic time
and several seconds for a number of 100,000 digits.

Run with a file argument, `json_server FILE`, it reports what the parser and the checker make of
that file, which is convenient for reproducing a finding.
-/
import JsonLibVerif.Json.Value

open JsonLib Grammar

/-! ## Hex -/

def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def decodeHex : List Char → ByteArray → Option ByteArray
  | [], acc => some acc
  | h :: l :: rest, acc => do decodeHex rest (acc.push ((← hexVal h) * 16 + (← hexVal l)))
  | _, _ => none

def encodeHex (s : String) : String :=
  s.toUTF8.foldl (init := "") fun acc b =>
    let d := Nat.toDigits 16 b.toNat
    acc ++ String.ofList (if d.length == 1 then '0' :: d else d)

/-! ## Canonical values -/

/-- `m · 10^(−s)` with trailing zeros moved out of the mantissa: two decimals denote the same
rational exactly when their reductions are equal. Zero reduces to `(0, 0)` at once, since its
scale may be as large as `10^10`. -/
def reduce (m : Int) (s : Nat) : Int × Nat :=
  if m = 0 then (0, 0) else go m s
where
  go : Int → Nat → Int × Nat
    | m, s + 1 => if m % 10 = 0 then go (m / 10) s else (m, s + 1)
    | m, 0 => (m, 0)

/-- Hex digits of `n`, 64 bits at a time, so that the time is linear in the length of `n`. -/
partial def natHex (n : Nat) : String :=
  let digits (k : Nat) := String.ofList (Nat.toDigits 16 k)
  if n < 2 ^ 64 then digits n
  else
    let low := digits (n % 2 ^ 64)
    natHex (n >>> 64) ++ String.ofList (List.replicate (16 - low.length) '0') ++ low

def canonicalNumber (d : Decimal) : String :=
  let (m, s) := reduce d.mantissa d.scale
  s!"{if m < 0 then "-" else ""}0x{natHex m.natAbs}e-{s}"

def canonicalString (cs : List Char) : String :=
  let char (c : Char) : String :=
    if c == '"' || c == '\\' then "\\" ++ c.toString
    else if c.val < 0x20 || c.val > 0x7e then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else c.toString
  "\"" ++ String.join (cs.map char) ++ "\""

/-- Arrays element by element; objects as maps, each distinct name with the value `Value.lookup`
gives it, in increasing order of names. This is `Value.Equiv` read as a normal form. -/
partial def canonical : Value → String
  | .null => "null"
  | .bool b => toString b
  | .number d => canonicalNumber d
  | .string s => canonicalString s
  | .array vs => "[" ++ ",".intercalate (vs.map canonical) ++ "]"
  | .object ms =>
    let names := ((ms.map (String.ofList ·.1)).eraseDups.toArray.qsort (· < ·)).toList
    let member (k : String) := (Value.lookup ms k.toList).map (canonicalString k.toList ++ ":" ++ canonical ·)
    "{" ++ ",".intercalate (names.filterMap member) ++ "}"

/-! ## Commands -/

inductive Outcome (α : Type) where
  | ok (a : α)               -- parsed the value as the following
  | badUtf8                  -- couldn't decode the input bytes
  | rejected (msg : String)  -- the given input was rejected

def decode {α : Type} (bytes : ByteArray) (k : String → Outcome α) : Outcome α :=
  match String.fromUTF8? bytes with
  | none => .badUtf8
  | some s => k s

def parse (bytes : ByteArray) : Outcome Json :=
  decode bytes fun s => match Json.parse s with
    | .ok j => .ok j
    | .error e => .rejected e

def check (bytes : ByteArray) : Outcome Value :=
  decode bytes fun s => match Grammar.check .liberal Verif.implLimits s.toList with
    | some v => .ok v
    | none => .rejected "not a JSON text"

def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\n' || c == '\r' then ' ' else c)

def reply {α : Type} (rejection : String) : Outcome α → (α → String) → String
  | .ok a, render => s!"ok {render a}"
  | .badUtf8, _ => "err utf8 input is not UTF-8"
  | .rejected e, _ => s!"err {rejection} {oneLine e}"

def respond (line : String) : String :=
  let line := String.ofList (line.toList.filter (fun c => c != '\n' && c != '\r'))
  match line.splitOn " " with
  | [command, payload] =>
    match decodeHex payload.toList .empty, command with
    | some bytes, "parse" => reply "parse" (parse bytes) fun j =>
        s!"{encodeHex j.compress} {encodeHex (canonical j.toValue)}"
    | some bytes, "pretty" => reply "parse" (parse bytes) fun j => encodeHex j.pretty
    | some bytes, "check" => reply "reject" (check bytes) fun v => encodeHex (canonical v)
    | none, _ => "err protocol payload is not hex"
    | _, _ => s!"err protocol unknown command {command}"
  | _ => "err protocol expected `<command> <hex>`"

partial def serve (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return  -- end of input
  stdout.putStrLn (respond line)
  stdout.flush
  serve stdin stdout

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => serve (← IO.getStdin) (← IO.getStdout); return 0
  | [path] =>
    let bytes ← IO.FS.readBinFile path
    IO.println <| match parse bytes with
      | .ok j => s!"parse:   accepted\ncompact: {j.compress}\nvalue:   {canonical j.toValue}"
      | .badUtf8 => "parse:   rejected, input is not UTF-8"
      | .rejected e => s!"parse:   rejected, {e}"
    IO.println <| match check bytes with
      | .ok v => s!"check:   accepted\nvalue:   {canonical v}"
      | .badUtf8 => "check:   rejected, input is not UTF-8"
      | .rejected e => s!"check:   rejected, {e}"
    return 0
  | _ => IO.eprintln "usage: json_server [FILE]"; return 2
