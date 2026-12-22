import JsonLib
import JsonLib.Internal.CRoutine

/-!
# The routines in C against their definitions

`slice`, `extractString`, `equalFrom`, `pushInteger`, `pushPoint` and `pushString` (`JsonLib.Internal.Text`, `JsonLib.Internal.Write`) have routines in C,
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

/-- The routine in C for strings itself, where it is in: the library calls it only for strings with a character to escape. -/
def pushStringDirect : Bool → String → String → String := in_c% pushStringC else pushString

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

/-- `equalFrom a i s j`, written again: the bytes of `s` from `j` on against those of `a` from `i` on, where a byte beyond the end
of `a` is 0 and a position wraps around at `USize.size`. -/
def equalRef (a : ByteArray) (i : Nat) (s : String) (j : Nat) : Bool :=
  let b := s.toUTF8
  (List.range (b.size - j)).all fun k =>
    let p := (i + k) % USize.size
    (if p < a.size then a.get! p else 0) == b.get! (j + k)

/-- `equalFrom` on `a` with `s` from every place up to two bytes beyond `a`, from places just below `USize.size`, so that the
positions wrap around into `a`, and with every `j` up to the end of `s` and beyond, and `j` that are not scalars. -/
def checkEqual (t : Tally) (a : ByteArray) (s : String) : IO Tally := do
  let mut t := t
  let starts := List.range (a.size + 3) ++ (List.range 18).map (USize.size - · - 1)
  let js := List.range (s.utf8ByteSize + 2) ++ [2 ^ 63, 2 ^ 64, 2 ^ 70]
  for i in starts do
    for j in js do
      t ← t.check "equalFrom" (equalFrom a i.toUSize s j == equalRef a i s j) fun _ => s!"{a} {i} {repr s} {j}"
  return t

/-- A hexadecimal digit, lowercase. -/
def hexOf (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

/-- `\u` and four hexadecimal digits. -/
def unitOf (n : Nat) : String := String.ofList ['\\', 'u', hexOf (n / 4096), hexOf (n / 256), hexOf (n / 16), hexOf n]

/-- A character as JSON writes it, written again: the two-character escapes, `\u00xx` below U+0020, and with `ascii` every
character from U+0080 on as `\uxxxx`, from U+10000 on as two halves of a surrogate pair. -/
def escapedOf (ascii : Bool) (c : Char) : String :=
  let n := c.toNat
  match c with
  | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
  | '\x08' => "\\b" | '\x0c' => "\\f"
  | _ =>
    if n < 0x20 then unitOf n
    else if ascii && 0x80 ≤ n then
      if n < 0x10000 then unitOf n else unitOf (0xD800 + (n - 0x10000) / 0x400) ++ unitOf (0xDC00 + (n - 0x10000) % 0x400)
    else c.toString

/-- `pushString ascii out s`, written again. -/
def stringOf (ascii : Bool) (out s : String) : String :=
  out ++ "\"" ++ String.join (s.toList.map (escapedOf ascii)) ++ "\""

/-- `pushString` after `out` with and without `ascii`, shared and not shared, and the routine in C itself. -/
def checkString (t : Tally) (out s : String) : IO Tally := do
  let mut t := t
  for ascii in [false, true] do
    let ref := stringOf ascii out s
    t ← t.check "pushString" (same (pushString ascii out s) ref) fun _ => s!"{ascii} {repr out} {repr s}"
    t ← t.check "pushString unshared" (same (pushString ascii (String.ofList out.toList) s) ref) fun _ => s!"{ascii} {repr s}"
    if inC then
      t ← t.check "pushStringC" (same (pushStringDirect ascii out s) ref) fun _ => s!"{ascii} {repr out} {repr s}"
      t ← t.check "pushStringC unshared" (same (pushStringDirect ascii (String.ofList out.toList) s) ref)
        fun _ => s!"{ascii} {repr s}"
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
  -- names: strings of every length up to 40 inside arrays at every place, the same with one byte changed, after and before the
  -- end of the array, and random arrays
  for n in [0:41] do
    let (str, r1) := randomText r (n / 2); r := r1
    let name := String.ofList ((List.replicate (n - n / 2) 'n')) ++ str
    for p in [0, 1, 3, 9] do
      let a := (ByteArray.mk (Array.replicate p 0x61)) ++ name.toUTF8 ++ (ByteArray.mk (Array.replicate (n % 5) 0x62))
      t ← checkEqual t a name
      if 0 < name.utf8ByteSize then
        let (k, r2) := r.below name.utf8ByteSize; r := r2
        t ← checkEqual t (a.set! (p + k) (a.get! (p + k) ^^^ 1)) name
      -- the name cut at the end of the array, so that its last bytes are compared with the 0 beyond it
      t ← checkEqual t (a.extract 0 (p + name.utf8ByteSize / 2)) name
  for _ in [0:200] do
    let (n, r1) := r.below 24; r := r1
    let (str, r2) := randomText r n; r := r2
    let (m, r3) := r.below 30; r := r3
    let mut a := ByteArray.empty
    for _ in [0:m] do
      let (x, r4) := r.below 4; r := r4
      a := a.push (if x = 0 then 0 else (str.toUTF8.get! (x % max 1 str.utf8ByteSize)))
    t ← checkEqual t a str
  -- a name of zero bytes, compared beyond the array
  t ← checkEqual t (ByteArray.mk #[0, 0, 0]) (String.ofList ['\x00', '\x00'])
  -- strings written: every character below U+0080 alone and amid text, every length up to 70 with each character of `chars`
  -- at every place, runs of escapes, random texts, after `out`s of every kind; and a string grown by them all
  let outs := ["", "x", "é€", String.ofList (List.replicate 7 'a'), String.ofList (List.replicate 23 'a'),
    String.ofList (List.replicate 30 'b'), String.ofList (List.replicate 100 'c')]
  let mut texts : Array String := #[]
  for n in [0:128] do
    let c := Char.ofNat n
    texts := texts ++ #[c.toString, s!"ab{c}cd", String.ofList (List.replicate 20 c)]
  for n in [0:71] do
    for c in chars do
      for p in [0:n+1:3] do
        texts := texts.push (String.ofList ((List.replicate p 'a') ++ [c] ++ List.replicate (n - p) 'b'))
  for _ in [0:3000] do
    let (n, r1) := r.below 80; r := r1
    let (str, r2) := randomText r n; r := r2
    texts := texts.push str
  for s in texts do
    for out in outs do
      t ← checkString t out s
  let mut grown := ""
  let mut grownRef := ""
  for s in texts do
    let ascii := s.length % 2 == 0
    grown := pushString ascii grown s
    grownRef := stringOf ascii grownRef s
  t ← t.check "pushString growing" (same grown grownRef) fun _ => "a string grown by all the texts"
  -- numbers: every power of ten and its neighbours, 2^63 and 2^64 - 1, every number of digits, `f` from 0 to 24, after strings
  -- of every length around a capacity, empty, and with characters that are not ASCII
  let mut numbers : Array UInt64 := #[0, 1, 9, 10, 11, 99, 100, 101, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 2]
  for k in [1:20] do
    numbers := numbers ++ #[(10 ^ k - 1 : Nat).toUInt64, (10 ^ k : Nat).toUInt64, (10 ^ k + 1 : Nat).toUInt64, (5 * 10 ^ k : Nat).toUInt64]
  for _ in [0:2000] do
    let (x, r1) := r.next; r := r1
    let (k, r2) := r.below 64; r := r2
    numbers := numbers.push (x >>> k.toUInt64)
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
