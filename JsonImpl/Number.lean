/-
Copy of the number-printing functions of `Lean/Data/Json/Basic.lean`
(toolchain `leanprover/lean4:v4.34.0-rc1`).

The only change is that `countDigits`, declared `private partial` in the toolchain, is here
declared by well-founded recursion on `n`. `JsonNumber.toString` is copied verbatim so that it
refers to this total `countDigits`.
-/
import Lean.Data.Json.Basic

namespace JsonImpl.JsonNumber

open Lean

def countDigits (n : Nat) : Nat :=
  let rec loop (n digits : Nat) : Nat :=
    if n ≤ 9 then
      digits
    else
      loop (n/10) (digits+1)
  termination_by n
  decreasing_by omega
  loop n 1

protected def toString : JsonNumber → String
  | ⟨m, 0⟩ => m.repr
  | ⟨m, e⟩ =>
    let sign := if m ≥ 0 then "" else "-"
    let m := m.natAbs
    -- if there are too many zeroes after the decimal, we
    -- use exponents to compress the representation.
    -- this is mostly done for memory usage reasons:
    -- the size of the representation would otherwise
    -- grow exponentially in the value of exponent.
    let exp : Int := 9 + countDigits m - (e : Int)
    let exp := if exp < 0 then exp else 0
    let e' := 10 ^ (e - exp.natAbs)
    let left := (m / e').repr
    if m % e' = 0 && exp = 0 then
      s!"{sign}{left}"
    else
      let right := e' + m % e'
        |>.repr.toRawSubstring.drop 1
        |>.dropRightWhile (fun c => c = '0')
        |>.toString
      let exp := if exp = 0 then "" else "e" ++ exp.repr
      s!"{sign}{left}.{right}{exp}"

/-- This instance takes precedence over the toolchain's `ToString JsonNumber` in files that
import this one, so that the copied printer refers to the copied `toString`. -/
instance (priority := high) : ToString JsonNumber := ⟨JsonImpl.JsonNumber.toString⟩

end JsonImpl.JsonNumber
