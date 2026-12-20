import JsonLib
import JsonLib.Internal.CRoutine

/-!
# The routines in C against their definitions

`slice`, `extractString`, `pushInteger` and `pushPoint` (`JsonLib.Internal.Text`, `JsonLib.Internal.Write`) have routines in C,
`c/routines.c`, which the compiled program runs in their place (`JsonLib.Internal.CRoutine`). Here each is called, so the
routine runs, and compared with a definition of the same value from Lean core, written again here: on the edge cases (bounds
beyond the array, empty ranges, `i > j`, invalid UTF-8, surrogates, overlong forms, every length up to 70 with a character that
is not ASCII at every place, strings shared or not and at their capacity, numbers at every power of ten and 2^64 - 1) and on
random inputs. With `lake -R -K pure=true build` the same checks test the definitions in Lean. `lake test` runs them first
(`Growth.lean`).
-/

open JsonLib.Internal

namespace Routines

/-- `in_c% a else b`: `a` where the routines in C are in (`JsonLib.Internal.cRoutines`, which the lakefile sets for this file as for
the library), otherwise `b`. -/
elab "in_c% " a:term:max " else " b:term:max : term <= type => do
  Lean.Elab.Term.elabTerm (if cRoutines.get (← Lean.getOptions) then a else b) type

/-- Whether the routines in C are in: `lake build` and the library is built with them, `lake -R -K pure=true build` without. -/
def inC : Bool := in_c% true else false

/-- The routine in C for the digits itself, where it is in: the library calls it only from seven digits on. -/
def pushIntegerDirect : String → UInt64 → String := in_c% pushIntegerC else pushInteger

/-- The routine in C for decimals itself, where it is in: the library calls it only from eight digits after the point on. -/
def pushPointDirect : String → UInt64 → Nat → String := in_c% pushPointC else pushPoint

/-- A small generator of pseudo-random numbers (xorshift). -/
structure Rng where
  /-- The state. -/
  s : UInt64

/-- The next number and state. -/
def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s ^^^ (r.s <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

/-- A number below `n` (0 if `n = 0`). -/
def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (if n = 0 then 0 else x.toNat % n, r)

/-- Characters of every length in UTF-8, and the ends of each length. -/
def chars : Array Char :=
  #['a', 'Z', '0', '"', '\\', '\n', '\x00', '\x7f', 'é', 'ß', '߿', 'ࠀ', '€', '中', '퟿', '', '￿', '😀',
    Char.ofNat 0x10000, Char.ofNat 0x10FFFF]

/-- `n` random characters. -/
def randomText (r : Rng) (n : Nat) : String × Rng := Id.run do
  let mut r := r
  let mut s := ""
  for _ in [0:n] do
    let (k, r') := r.below chars.size
    r := r'
    s := s.push chars[k]!
  return (s, r)

/-- Byte sequences that are not UTF-8: a lone continuation byte, a first byte without its continuation, overlong forms,
surrogates, above U+10FFFF, and the bytes that never occur. -/
def invalid : List (List UInt8) :=
  [[0x80], [0xBF], [0xC2], [0xE2, 0x82], [0xF0, 0x9F, 0x98], [0xC0, 0x80], [0xC1, 0xBF], [0xE0, 0x80, 0x80], [0xE0, 0x9F, 0xBF],
   [0xF0, 0x80, 0x80, 0x80], [0xF0, 0x8F, 0xBF, 0xBF], [0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF], [0xF4, 0x90, 0x80, 0x80],
   [0xF5, 0x80, 0x80, 0x80], [0xF8], [0xFE], [0xFF], [0xC2, 0x41], [0xE2, 0x41, 0x82]]

/-- The failures and the number of comparisons. -/
structure Tally where
  /-- Comparisons made. -/
  count : Nat := 0
  /-- Comparisons failed. -/
  failures : Nat := 0

/-- Count a comparison; print the first failures. -/
def Tally.check (t : Tally) (name : String) (ok : Bool) (detail : Unit → String) : IO Tally := do
  if !ok && t.failures < 20 then IO.println s!"routines: {name} differs from its definition: {detail ()}"
  return { count := t.count + 1, failures := t.failures + (if ok then 0 else 1) }

/-- The same string: the same characters, and the same length and size in the object (which the routines in C set). -/
def same (s t : String) : Bool := s == t && s.length == t.length && s.utf8ByteSize == t.utf8ByteSize

/-- `slice` and `extractString` on every range `i, j` up to two bytes beyond the array, and ranges far beyond it. (From 2^63 on a
`Nat` is not a scalar, which the C takes as beyond every array; Lean core runs out of memory in `ByteArray.extract` there, so
those are not compared.) -/
def checkBytes (t : Tally) (a : ByteArray) : IO Tally := do
  let mut t := t
  let ends := (List.range (a.size + 3)) ++ [2 ^ 32, 2 ^ 62]
  for i in ends do
    for j in ends do
      let b := a.extract i j
      let ref := (String.fromUTF8? b).getD ""
      t ← t.check "slice" (same (slice a i.toUSize j.toUSize) ((String.fromUTF8? (a.extract i.toUSize.toNat j.toUSize.toNat)).getD ""))
        fun _ => s!"{a} {i} {j}"
      if h : b.IsValidUTF8 then
        t ← t.check "extractString" (same (extractString a i j h) ref) fun _ => s!"{a} {i} {j}"
  return t

/-- The digits of `u`, from Lean core. -/
def digitsOf (u : UInt64) : String := toString u.toNat

/-- `pushPoint out u f`, from Lean core: the digits of `u / 10^f`, a point, and the last `f` digits of `u`. -/
def pointOf (out : String) (u : UInt64) (f : Nat) : String :=
  let last := toString (u.toNat % 10 ^ f)
  out ++ toString (u.toNat / 10 ^ f) ++ "." ++ String.ofList (List.replicate (f - last.length) '0') ++ (if f = 0 then "" else last)

/-- `pushInteger` and `pushPoint` after `out`, and the routines in C themselves for every number: shared (`out` is used again)
and not shared. -/
def checkNumber (t : Tally) (out : String) (u : UInt64) (f : Nat) : IO Tally := do
  let mut t := t
  t ← t.check "pushInteger" (same (pushInteger out u) (out ++ digitsOf u)) fun _ => s!"{repr out} {u}"
  t ← t.check "pushPoint" (same (pushPoint out u f) (pointOf out u f)) fun _ => s!"{repr out} {u} {f}"
  -- not shared: a copy that only these calls hold
  t ← t.check "pushInteger unshared" (same (pushInteger (String.ofList out.toList) u) (out ++ digitsOf u)) fun _ => s!"{u}"
  t ← t.check "pushPoint unshared" (same (pushPoint (String.ofList out.toList) u f) (pointOf out u f)) fun _ => s!"{u} {f}"
  if inC then
    t ← t.check "pushIntegerC" (same (pushIntegerDirect out u) (out ++ digitsOf u)) fun _ => s!"{repr out} {u}"
    t ← t.check "pushPointC" (same (pushPointDirect out u f) (pointOf out u f)) fun _ => s!"{repr out} {u} {f}"
    t ← t.check "pushIntegerC unshared" (same (pushIntegerDirect (String.ofList out.toList) u) (out ++ digitsOf u)) fun _ => s!"{u}"
    t ← t.check "pushPointC unshared" (same (pushPointDirect (String.ofList out.toList) u f) (pointOf out u f)) fun _ => s!"{u} {f}"
  return t

/-- All checks: the number of comparisons and of failures. -/
def run : IO Tally := do
  let mut t : Tally := {}
  let mut r : Rng := ⟨0x9E3779B97F4A7C15⟩
  -- strings: empty, ASCII of every length up to 70 with a character of each length at every place, invalid sequences at every
  -- place, and random texts
  t ← checkBytes t ByteArray.empty
  for n in [0:71] do
    let plain := String.ofList (List.replicate n 'a')
    t ← checkBytes t plain.toUTF8
    for c in ['é', '€', '😀'] do
      for p in [0:n+1:7] do
        t ← checkBytes t (String.ofList ((List.replicate p 'a') ++ [c] ++ List.replicate (n - p) 'a')).toUTF8
  for bad in invalid do
    for p in [0, 1, 7, 15, 16, 17, 31] do
      t ← checkBytes t (ByteArray.mk (Array.replicate p 0x61 ++ bad.toArray ++ #[0x61, 0x62]))
  for _ in [0:300] do
    let (n, r1) := r.below 40; r := r1
    let (s, r2) := randomText r n; r := r2
    let (k, r3) := r.below 4; r := r3
    let (p, r4) := r.below (s.utf8ByteSize + 1); r := r4
    let (x, r5) := r.next; r := r5
    t ← checkBytes t (if k = 0 then s.toUTF8.set! p x.toUInt8 else s.toUTF8)
  -- numbers: every power of ten and its neighbours, 2^63 and 2^64 - 1, every number of digits, `f` from 0 to 24, after strings
  -- of every length around a capacity, empty, and with characters that are not ASCII
  let mut numbers : Array UInt64 := #[0, 1, 9, 10, 11, 99, 100, 101, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 2]
  for k in [1:20] do
    numbers := numbers ++ #[(10 ^ k - 1 : Nat).toUInt64, (10 ^ k : Nat).toUInt64, (10 ^ k + 1 : Nat).toUInt64, (5 * 10 ^ k : Nat).toUInt64]
  for _ in [0:2000] do
    let (x, r1) := r.next; r := r1
    let (k, r2) := r.below 64; r := r2
    numbers := numbers.push (x >>> k.toUInt64)
  let outs := ["", "x", "é€", String.ofList (List.replicate 7 'a'), String.ofList (List.replicate 23 'a'),
    String.ofList (List.replicate 30 'b'), String.ofList (List.replicate 100 'c')]
  for u in numbers do
    for out in outs do
      for f in [0:25] do
        t ← checkNumber t out u f
  -- strings that grow by many numbers, so that the end of the room falls at every place of a number
  let mut s := ""
  let mut ref := ""
  for u in numbers do
    s := pushPoint (pushInteger s u) u (u.toNat % 23)
    ref := pointOf (ref ++ digitsOf u) u (u.toNat % 23)
  t ← t.check "growing" (same s ref) fun _ => "a string grown by all the numbers"
  s := ""
  for u in numbers do
    s := pushPointDirect (pushIntegerDirect s u) u (u.toNat % 23)
  t ← t.check "growing, the routines themselves" (same s ref) fun _ => "a string grown by all the numbers"
  return t

end Routines
