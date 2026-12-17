import JsonLib

/-!
# Is the arithmetic of numbers done on words?

`10 ^ k`, `2 ^ k` and `Nat.log2` look harmless, but each costs some hundred instructions even if the result is small: Lean has the
library for large integers (GMP) compute every power, and `log2` goes through the bits one by one. No theorem and no
result shows this, and it once cost six times the instructions in the writing of a float. So this program counts the calls
of these functions and of the operations on large integers, in the library and in Lean's core alike (`Arithmetic.c`), and
fails if there are more than the number given for each case. The count is the same in every run and on every machine.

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
def prices : Array Float := words count fun s => (s % 100000).toFloat / 100
def naturals : Array Nat := words count fun s => (s % 1000000).toNat

@[noinline] def delay {α : Type} (f : α → Nat) (x : α) : Unit → Nat := fun _ => f x

/-- The calls in `f x` must be at most `bound`. The first run may make tables, and is not counted. -/
def check {α : Type} (name : String) (bound : Nat) (x : α) (f : α → Nat) : IO Bool := do
  let first ← IO.lazyPure (delay f x)
  let before ← IO.lazyPure fun _ => callsUntil first.toUInt64
  let second ← IO.lazyPure (delay f x)
  let after ← IO.lazyPure fun _ => callsUntil (first + second).toUInt64
  let calls := (after - before).toNat
  let ok := calls ≤ bound && first == second && first != 0
  IO.println s!"{if ok then "ok    " else "FAILED"} {name}: {calls} calls for {count} numbers, allowed are {bound}"
  return ok

def size (s : String) : Nat := s.utf8ByteSize

/-- 0 if the text is refused. -/
def readSize (α : Type) [FromJson α] (s : String) : Nat :=
  match fromString? (Array α) s with | .ok a => a.size | .error _ => 0

def tree (s : String) : Json := match Json.parse s with | .ok j => j | .error _ => .null

def main : IO UInt32 := do
  let long := toJsonString longFloats
  let short := toJsonString prices
  let whole := toJsonString naturals
  -- a coefficient from 2^53 on is still multiplied as a large integer (`nearestFloat`); for these about half
  let results := [
    ← check "write floats with 17 digits" 1500 longFloats fun a => size (toJsonString a),
    ← check "write floats with two decimals" 0 prices fun a => size (toJsonString a),
    ← check "write natural numbers" 0 naturals fun a => size (toJsonString a),
    ← check "write a tree, 17 digits" 0 (tree long) fun j => size j.write,
    ← check "write a tree, two decimals" 0 (tree short) fun j => size j.write,
    ← check "read floats with 17 digits" 1500 long (readSize Float),
    ← check "read floats with two decimals" 0 short (readSize Float),
    ← check "read natural numbers" 0 whole (readSize Nat),
    ← check "read integers" 0 whole (readSize Int),
    ← check "read integers of 64 bits" 0 whole (readSize Int64),
    ← check "read a tree, 17 digits" 0 long fun s => match tree s with | .arr a => a.size | _ => 0]
  return if results.all id then 0 else 1

end Arithmetic

def main : IO UInt32 := Arithmetic.main
