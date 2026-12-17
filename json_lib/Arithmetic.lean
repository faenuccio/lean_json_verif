import JsonLib

/-!
# Is the arithmetic of numbers done on words?

`10 ^ k`, `2 ^ k` and `Nat.log2` look harmless, but each costs some hundred instructions even if the result is small: Lean has
the library for large integers (GMP) compute every power, and `log2` goes through the bits one by one. An `Int` outside the
32-bit range is a large integer too. No theorem and no result shows this, and it once cost six times the instructions in the
writing of a float. So this program counts the calls of these functions, of the operations on large integers and of the
conversions that make one, in the library and in Lean's core alike (`Arithmetic.c`), and fails if there are more than the number
given for each case. The names that derived writers write are counted too: each should be computed once. The count is the same in
every run and on every machine.

`lake exe arithmetic` runs it.
-/

open JsonLib

namespace Arithmetic

@[extern "arithmetic_calls"] opaque callsUntil (unused : UInt64) : UInt64

/-- Pseudo-random words. -/
def words {α : Type} (n : Nat) (f : UInt64 → α) : Array α := Id.run do
  let mut s : UInt64 := 42
  let mut r := #[]
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    r := r.push (f (s >>> 11))
  return r

def count : Nat := 1000
/-- With 16 and 17 digits. -/
def longFloats : Array Float := words count fun s => (s.toFloat / 9007199254740992.0 - 0.5) * 360
/-- With 16 and 17 digits, and exponents of ten from about -230 to 230. -/
def wideFloats : Array Float := words count fun s => Float.scaleB (1 + s.toFloat / 9007199254740992.0) ((s % 1500).toNat - 750)
def prices : Array Float := words count fun s => (s % 100000).toFloat / 100
def naturals : Array Nat := words count fun s => (s % 1000000).toNat
/-- Milliseconds since 1970, or large ids. -/
def times : Array Nat := words count fun s => (1700000000000 + s % 100000000000).toNat
/-- Integers with 30 digits. -/
def huge : Array Nat := times.map (· * 100000000000000001)
def times64 : Array Int64 := times.map .ofNat
def times64Large : Array UInt64 := words count fun s => 9223372036854775808 + s
def times32 : Array UInt32 := words count fun s => 4000000000 + (s % 100000000).toUInt32

/-- While all fields before may be left out, only the running program knows whether a comma is needed. -/
structure Sparse where
  first? : Option Nat
  second? : Option Nat
  third? : Option Nat
  last : Nat
  deriving ToJson
def sparse : Array Sparse := words count fun s =>
  let field (bit : UInt64) := if s &&& bit = 0 then none else some 1
  ⟨field 1, field 2, field 4, 1⟩

@[noinline] def delay {α : Type} (f : α → Nat) (x : α) : Unit → Nat := fun _ => f x

/-- The calls in `f x` must be from `least` to `bound`. The first run may make tables, and is not counted. -/
def check {α : Type} (name : String) (bound : Nat) (x : α) (f : α → Nat) (least : Nat := 0) : IO Bool := do
  let first ← IO.lazyPure (delay f x)
  let before ← IO.lazyPure fun _ => callsUntil first.toUInt64
  let second ← IO.lazyPure (delay f x)
  let after ← IO.lazyPure fun _ => callsUntil (first + second).toUInt64
  let calls := (after - before).toNat
  let ok := least ≤ calls && calls ≤ bound && first == second && first != 0
  IO.println s!"{if ok then "ok    " else "FAILED"} {name}: {calls} calls for {count} values, allowed are {least} to {bound}"
  return ok

def size (s : String) : Nat := s.utf8ByteSize

/-- 0 if the text is refused. -/
def readSize (α : Type) [FromJson α] (s : String) : Nat :=
  match fromString? (Array α) s with | .ok a => a.size | .error _ => 0

def tree (s : String) : Json := match Json.parse s with | .ok j => j | .error _ => .null

def main : IO UInt32 := do
  let long := toJsonString longFloats
  let wide := toJsonString wideFloats
  let short := toJsonString prices
  let whole := toJsonString naturals
  let late := toJsonString times
  -- The few floats that one product of words does not decide (`wordFloat`) still take large integers (`nearestFloat`). The bounds are close
  -- to the counts. If a new version of Lean changes the count without a loss of time, it may be raised.
  let results := [
    -- that the counting works at all
    ← check "powers, for comparison" (3 * count) naturals (fun a => a.foldl (fun s n => s + 10 ^ (n % 8)) 0) (least := count),
    ← check "write floats with 17 digits" 10 longFloats fun a => size (toJsonString a),
    ← check "write floats with two decimals" 0 prices fun a => size (toJsonString a),
    ← check "write natural numbers" 0 naturals fun a => size (toJsonString a),
    ← check "write a tree, 17 digits" 0 (tree long) fun j => size j.write,
    ← check "write a tree, two decimals" 0 (tree short) fun j => size j.write,
    ← check "read floats with 17 digits" 10 long (readSize Float),
    ← check "read floats of all sizes" 100 wide (readSize Float),
    ← check "read floats with two decimals" 0 short (readSize Float),
    ← check "read natural numbers" 0 whole (readSize Nat),
    ← check "read integers" 0 whole (readSize Int),
    ← check "read integers of 64 bits" 0 whole (readSize Int64),
    ← check "write times as Nat" 0 times fun a => size (toJsonString a),
    ← check "write times as Int64" 0 times64 fun a => size (toJsonString a),
    ← check "write large UInt64" 0 times64Large fun a => size (toJsonString a),
    ← check "write names of fields" 0 sparse fun a => size (toJsonString a),
    ← check "write large UInt32" 0 times32 fun a => size (toJsonString a),
    ← check "read times as Nat" 0 late (readSize Nat),
    ← check "read times as UInt64" 0 late (readSize UInt64),
    ← check "read times as Int64" 0 late (readSize Int64),
    ← check "read large UInt32" 0 (toJsonString times32) (readSize UInt32),
    -- an `Int` of this size is a large integer by itself
    ← check "read times as Int" 2000 late (readSize Int),
    ← check "read a tree, 17 digits" 0 long fun s => match tree s with | .arr a => a.size | _ => 0,
    -- a product and a sum, and no division
    ← check "read a tree, integers with 30 digits" 2000 (toJsonString huge) fun s => match tree s with | .arr a => a.size | _ => 0]
  return if results.all id then 0 else 1

end Arithmetic

def main : IO UInt32 := Arithmetic.main
