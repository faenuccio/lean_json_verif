import JsonLib
import JsonLib.Internal.CRoutine

/-!
# The routines in C against their definitions, and `numberScan` against `number`

`slice`, `extractString`, `equalFrom`, `ofBytes`, `pushInteger`, `pushPoint`, `pushString`, `scalarEnd`, `pushRun`, `floatOf`,
`floatAt`, `stringEnd` and `indexText` (`JsonLib.Internal.Text`, `JsonLib.Internal.Write`, `JsonLib.Internal.Runs`,
`JsonLib.OfFloat`, `JsonLib.Internal.Digits`, `JsonLib.Internal.Index`) have routines in C, `c/routines.c`, which the compiled
program runs in their place (`JsonLib.Internal.CRoutine`). Here each is called, so the routine runs, and compared with a
definition of the same value written again here from Lean core or from the definitions that have no routine, or for `floatAt` with
its definition compiled from Lean: on the edge cases (bounds beyond the array, positions that wrap around, empty ranges, `i > j`,
invalid UTF-8, surrogates, overlong forms, every length up to 70 with a character that is not ASCII at every place, every
character to escape, strings shared or not and at their capacity, numbers at every power of ten and 2^64 - 1, floats half-way
between two floats, subnormal and beyond the largest) and on random inputs. The routines for the ends of strings, the index and
`ofBytes` use vector instructions where the processor has them; they are compared at every level that it has (plain C, SSE2,
AVX2), on random JSON texts and the same with a byte changed, removed or added, some at every place, texts cut at every place,
every kind of value, deep nesting, entries too long for a word of the index, every class of UTF-8 error and escapes at every place
of a block of 16 and 32 bytes. They are in with the fast mode, `lake -R -K cRoutines=true build`. All in Lean, the default, the same
checks test the definitions in Lean against the second definitions written here. On the same numbers, in both modes, `numberScan`,
the path of `numberJson` that is written in Lean and proved equal to `number`, is compared with it. `lake test` runs them first
(`Growth.lean`).
-/

open JsonLib.Internal

namespace Routines

/-- `in_c% a else b`: `a` where the routines in C are in (`JsonLib.Internal.cRoutines`, which the lakefile sets for this file as for
the library), otherwise `b`. -/
elab "in_c% " a:term:max " else " b:term:max : term <= type => do
  Lean.Elab.Term.elabTerm (if cRoutines.get (← Lean.getOptions) then a else b) type

/-- Whether the routines in C are in: `lake -R -K cRoutines=true build` and the library is built with them, `lake -R build` without. -/
def inC : Bool := in_c% true else false

/-- The routine in C for the digits itself, where it is in: the library calls it only from seven digits on. -/
def pushIntegerDirect : String → UInt64 → String := in_c% pushIntegerC else pushInteger

/-- The routine in C for decimals itself, where it is in: the library calls it only from eight digits after the point on. -/
def pushPointDirect : String → UInt64 → Nat → String := in_c% pushPointC else pushPoint

/-- The routine in C for strings itself, where it is in: the library calls it only for strings with a character to escape. -/
def pushStringDirect : Bool → String → String → String := in_c% pushStringC else pushString

/-- `floatOf` compiled from its definition in Lean, where the routines in C are in; compiled here, `floatOf` is the routine. -/
def floatOfRef : Bool → Nat → Int → Float := in_c% JsonNumber.floatOfLean else JsonNumber.floatOf

/-- `unsureObject` compiled from its definition in Lean, where the routines in C are in; compiled here, `unsureObject` is the
routine. -/
def unsureRef : ByteArray → Array Nat → Nat → Nat := in_c% unsureObjectLean else unsureObject

/-- The routine in C for runs of scalars itself, where it is in. -/
def pushRunDirect : Bool → Bool → Array String → Array JsonLib.Json → Nat → Nat → String → String :=
  in_c% pushRunC else pushRun

/-- `scalarEnd`, with the routine in C where it is in. -/
def scalarEndDirect : Array JsonLib.Json → Nat → Nat → Nat := in_c% scalarEndC else scalarEnd

/-- `scalarEnd`, written again. In the fast mode `scalarEnd` itself is compiled to the routine in C (`@[csimp]`), so a check
against it would compare the routine with itself. -/
partial def scalarEndRef (values : Array JsonLib.Json) (n i : Nat) : Nat :=
  if i < n ∧ i < values.size then
    match values.getD i .null with
    | .arr _ | .obj _ _ => i
    | _ => scalarEndRef values n (i + 1)
  else i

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
  /-- Comparisons made, by the name of the check (`lake exe growth routines` prints them). -/
  byName : Std.HashMap String Nat := {}

/-- Count a comparison; print the first failures. -/
def Tally.check (t : Tally) (name : String) (ok : Bool) (detail : Unit → String) : IO Tally := do
  if !ok && t.failures < 20 then IO.println s!"routines: {name} differs from its definition: {detail ()}"
  return { count := t.count + 1, failures := t.failures + (if ok then 0 else 1),
           byName := t.byName.alter name (some <| ·.getD 0 + 1) }

/-- The comparisons of both. -/
def Tally.merge (t u : Tally) : Tally :=
  { count := t.count + u.count, failures := t.failures + u.failures,
    byName := u.byName.fold (init := t.byName) fun m k n => m.insert k (m.getD k 0 + n) }

/-- The comparisons by the name of the check, one line each. -/
def Tally.breakdown (t : Tally) : List String :=
  (t.byName.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (k, n) => s!"  {k}: {n}"

/-- The same string: the same characters, and the same length and size in the object (which the routines in C set). -/
def same (s t : String) : Bool := s == t && s.length == t.length && s.utf8ByteSize == t.utf8ByteSize

/-- `slice` and `extractString` on every range `i, j` up to two bytes beyond the array, and ranges far beyond it, up to 2^62
(`runBounds` tries positions from 2^63 on, which are not scalars). -/
def checkBytes (t : Tally) (a : ByteArray) : IO Tally := do
  let mut t := t
  let ends := (List.range (a.size + 3)) ++ [2 ^ 32, 2 ^ 62]
  for i in ends do
    for j in ends do
      let b := a.extract i j
      let ref := (String.fromUTF8? b).getD ""
      t ← t.check "slice" (same (slice a i.toUSize j.toUSize) ((String.fromUTF8? (a.extract i.toUSize.toNat j.toUSize.toNat)).getD ""))
        fun _ => s!"{a} {i} {j}"
      t ← t.check "ofBytes" (same (ofBytes b) ref) fun _ => s!"{a} {i} {j}"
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

/-- `floatAt a i e` against its definition compiled from Lean: the same 64 bits. -/
def checkFloatAt (t : Tally) (a : ByteArray) (i e : Nat) : IO Tally :=
  let ref := match number a i.toUSize e.toUSize with | ⟨neg, c, x, _⟩ => floatOfRef neg c x
  let got := floatAt a i.toUSize e.toUSize
  t.check "floatAt" (got.toBits == ref.toBits) fun _ => s!"{a} {i} {e}: {got} for {ref}"

/-- `numberScan a i e`, which `numberJson` runs for more than three bytes (`numberJson_fast`), against `number`: the same number.
It has no routine in C; the theorem `numberScan_eq` says the same, and this checks the compiled program. -/
def checkScanAt (t : Tally) (a : ByteArray) (i e : Nat) : IO Tally :=
  let ref := number a i.toUSize e.toUSize
  match numberScan a i.toUSize e.toUSize with
  | .number neg c x _ => t.check "numberScan" (neg == ref.neg && c == ref.coeff && x == ref.exp) fun _ =>
    s!"{a} {i} {e}: {neg} {c} {x} for {ref.neg} {ref.coeff} {ref.exp}"
  | _ => t.check "numberScan" false fun _ => s!"{a} {i} {e}: not a number"

/-- An end `e` far beyond the array, up to `USize.size - 1`, is taken as its size: `number`, `floatAt`, `wordAt` and `numberScan`
give at once what they give for `e = a.size`. Before, `number` went on to read about `e` positions for the digits. -/
def checkFarEnd (t : Tally) (a : ByteArray) : IO Tally := do
  let mut t := t
  let ref := number a 0 a.usize
  for e in [a.size + 1000, USize.size / 2, USize.size - 1] do
    let n := number a 0 e.toUSize
    t ← t.check "number, end far beyond" (n.neg == ref.neg && n.coeff == ref.coeff && n.exp == ref.exp) fun _ => s!"{a} {e}"
    t ← t.check "floatAt, end far beyond" ((floatAt a 0 e.toUSize).toBits == (floatAt a 0 a.usize).toBits) fun _ => s!"{a} {e}"
    t ← t.check "wordAt, end far beyond" (wordAt a 0 e.toUSize == wordAt a 0 a.usize) fun _ => s!"{a} {e}"
    t ← checkScanAt t a 0 e
  return t

/-- `floatAt` and `numberScan` on the text `s` of a number, alone and between bytes before and after it (a prefix of 1 to 3 bytes,
digits or others, and a suffix of digits, `e`, a point or a comma), so that `i > 0` and the bytes after `e` are not read; and
`numberScan` with `e` beyond the array, also far beyond (`checkFarEnd`). -/
def checkFloat (t : Tally) (s : String) : IO Tally := do
  let a := s.toUTF8
  let mut t ← checkFloatAt t a 0 a.size
  t ← checkScanAt t a 0 a.size
  t ← checkScanAt t a 0 (a.size + 1)
  t ← checkFarEnd t a
  let pre := ByteArray.mk #[0x37, 0x2D, 0x5B]
  for k in [1, 3] do
    let b := pre.extract 0 k ++ a ++ ByteArray.mk #[0x35, 0x65, 0x2E, 0x2C]
    t ← checkFloatAt t b k (k + a.size)
    t ← checkScanAt t b k (k + a.size)
  return t

/-- `floatOf neg c x` and `toFloat` against the definition compiled from Lean: the same 64 bits, for both signs. -/
def checkFloatOf (t : Tally) (c : Nat) (x : Int) : IO Tally := do
  let mut t := t
  for neg in [false, true] do
    let ref := floatOfRef neg c x
    let got := JsonNumber.floatOf neg c x
    t ← t.check "floatOf" (got.toBits == ref.toBits) fun _ => s!"{neg} {c} {x}: {got} for {ref}"
    if c % 10 ≠ 0 then
      let n := JsonLib.JsonNumber.make neg c x
      t ← t.check "toFloat" (n.toFloat.toBits == ref.toBits) fun _ => s!"{neg} {c} {x}: {n.toFloat} for {ref}"
  return t

/-- `n` random digits, the first not 0 if `lead`. -/
def randomDigits (r : Rng) (n : Nat) (lead : Bool) : String × Rng := Id.run do
  let mut r := r
  let mut s := ""
  for k in [0:n] do
    let (d, r') := if lead && k = 0 then let (d, r') := r.below 9; (d + 1, r') else r.below 10
    r := r'
    s := s.push (Char.ofNat (0x30 + d))
  return (s, r)

/-- A random number as JSON writes it: a sign or not, 1 to 25 digits before the point, 0 to 25 after it, and an exponent or not,
mostly from -30 to 30, sometimes up to ±400 or with zeros in front. -/
def randomNumber (r : Rng) : String × Rng := Id.run do
  let mut r := r
  let (sign, r1) := r.below 2; r := r1
  let (n, r2) := r.below 25; r := r2
  let (whole, r3) := if n = 0 then ("0", r) else randomDigits r n true; r := r3
  let (f, r4) := r.below 26; r := r4
  let (frac, r5) := randomDigits r f false; r := r5
  let (kind, r6) := r.below 8; r := r6
  let (x, r7) := r.below (if kind < 4 then 61 else if kind < 7 then 801 else 10); r := r7
  let (form, r8) := r.below 6; r := r8
  let ex := if kind < 4 then Int.ofNat x - 30 else if kind < 7 then Int.ofNat x - 400 else Int.ofNat x
  let exText := if kind = 7 then String.ofList (List.replicate (form + 3) '0') ++ toString x
    else if ex < 0 then "-" ++ toString ex.natAbs else (if form = 0 then "+" else "") ++ toString ex
  let e := if kind = 0 && form < 3 then "" else (if form % 2 = 0 then "e" else "E") ++ exText
  return ((if sign = 1 then "-" else "") ++ whole ++ (if f = 0 then "" else "." ++ frac) ++ e, r)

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

/-! ## The routines with vector instructions, at every level -/

c_routine /-- The level of vector instructions that the routines in C found: 0 (none: plain C), 1 (SSE2), 2 (AVX2). -/
@[extern "json_lib_vector_level"] opaque vectorLevelC : Unit → UInt8

/-- The levels at which the routines are compared: all from 0 to the one found; `[0]` without the routines in C. -/
def levels : List UInt8 := in_c% ((List.range ((vectorLevelC ()).toNat + 1)).map Nat.toUInt8) else [0]

c_routine /-- `indexText` by the routine in C at the level `l` at most: an argument of the routine, nothing global changes. -/
@[extern "json_lib_index_text_at"] def indexTextAtC (_ : UInt8) (a : @& ByteArray) : Indexed := indexText a

c_routine /-- `stringEnd` by the routine in C at the level `l` at most, from `i` itself (the library looks at the first 16 bytes in
Lean). -/
@[extern "json_lib_string_end_at"] def stringEndAtC (_ : UInt8) (a : @& ByteArray) (i : USize) (esc : Bool) : Nat :=
  stringEnd a i esc

c_routine /-- `ofBytes` by the routine in C at the level `l` at most. -/
@[extern "json_lib_of_bytes_at"] def ofBytesAtC (_ : UInt8) (b : @& ByteArray) : String := ofBytes b

/-- `indexText` at a level. -/
def indexTextAt : UInt8 → ByteArray → Indexed := in_c% indexTextAtC else fun _ a => indexText a

/-- `stringEnd` at a level. -/
def stringEndAt : UInt8 → ByteArray → USize → Bool → Nat := in_c% stringEndAtC else fun _ a i e => stringEnd a i e

/-- `ofBytes` at a level. -/
def ofBytesAt : UInt8 → ByteArray → String := in_c% ofBytesAtC else fun _ b => ofBytes b

/-- `stringEnd`, written again here (in a `partial def`, so that the routine in C does not take its place): inside a string from
`i`, `2 * (j + 1) + esc` for the closing quotation mark at `j`, or 0. -/
partial def stringEndRef (a : ByteArray) (i : USize) (esc : Bool) : Nat :=
  let j := plainEnd a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x22 then 2 * (j + 1).toNat + esc.toNat
    else if b = 0x5C then
      let k := escapeEnd a (j + 1)
      if i < k then stringEndRef a k true else 0
    else if b < 0x20 then 0
    else
      let k := utf8End a (j + 1) b
      if i < k then stringEndRef a k esc else 0
  else 0

/-- Escapes, right and wrong: every two-character escape, `\u` with digits of every kind, too few digits, a digit that is not
hexadecimal, and a byte after `\` that begins no escape. -/
def escapes : Array (List UInt8) :=
  #[[0x5C, 0x22], [0x5C, 0x5C], [0x5C, 0x2F], [0x5C, 0x62], [0x5C, 0x66], [0x5C, 0x6E], [0x5C, 0x72], [0x5C, 0x74],
    [0x5C, 0x75, 0x30, 0x41, 0x66, 0x46], [0x5C, 0x75, 0x39, 0x61, 0x46, 0x30], [0x5C, 0x75, 0x44, 0x38, 0x33, 0x44],
    [0x5C, 0x75, 0x30, 0x41, 0x66], [0x5C, 0x75, 0x30, 0x47, 0x66, 0x46], [0x5C, 0x75, 0x67, 0x30, 0x30, 0x30], [0x5C, 0x75],
    [0x5C, 0x78], [0x5C, 0x55, 0x30, 0x30, 0x30, 0x30], [0x5C, 0x00], [0x5C, 0x80], [0x5C]]

/-- Pieces of strings: plain bytes, the bytes that end a run, escapes right and wrong, characters of every length and sequences
that are not UTF-8. -/
def pieces : Array (List UInt8) :=
  #[[0x61], [0x61], [0x61], [0x61], [0x20], [0x7E], [0x22], [0x7F], [0x00], [0x1F], [0x0A], [0xC3, 0xA9], [0xDF, 0xBF],
    [0xE2, 0x82, 0xAC], [0xE0, 0xA0, 0x80], [0xED, 0x9F, 0xBF], [0xEF, 0xBF, 0xBF], [0xF0, 0x9F, 0x98, 0x80],
    [0xF4, 0x8F, 0xBF, 0xBF], [0xF0, 0x90, 0x80, 0x80]] ++ escapes ++ invalid.toArray

/-- `stringEnd` from every position of `a` and one beyond, with and without an escape before: in the library (the first 16 bytes
in Lean, then the routine) and by the routine at every level from the position itself. -/
def checkStringEnd (t : Tally) (a : ByteArray) : IO Tally := do
  let mut t := t
  for i in [0:a.size + 2] do
    for esc in [false, true] do
      let ref := stringEndRef a i.toUSize esc
      t ← t.check "stringEnd" (stringEnd a i.toUSize esc == ref) fun _ => s!"{a} {i} {esc}"
      for l in levels do
        t ← t.check "stringEnd at a level" (stringEndAt l a i.toUSize esc == ref) fun _ => s!"level {l}: {a} {i} {esc}"
  return t

/-- `ofBytes` at every level. -/
def checkOfBytes (t : Tally) (b : ByteArray) : IO Tally := do
  let mut t := t
  let ref := (String.fromUTF8? b).getD ""
  t ← t.check "ofBytes" (same (ofBytes b) ref) fun _ => s!"{b}"
  for l in levels do
    t ← t.check "ofBytes at a level" (same (ofBytesAt l b) ref) fun _ => s!"level {l}: {b}"
  return t

instance : Inhabited Indexed := ⟨.complete #[]⟩

/-- `go` (`JsonLib/Internal/Index.lean`), written again here with `stringEndRef` in place of `stringEnd`, which is compiled to the
routine in C for the ends of strings: so the index is compared with a reference that has no C in it. -/
partial def goRef (a : ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) : Indexed :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    match m with
    | .value =>
      if b = 0x22 then
        let v := stringEndRef a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then goRef a .after e (t.push (stringEntry j e v)) st else .stopped .value j t st
      else if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 2)
          if a.uget k (lt_size h') = 0x5D then goRef a .after (k + 1) (let n := t.size - o; setRest t o n) st
          else goRef a .value k t (.array o st)
        else .stopped .value j t st
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 3)
          if a.uget k (lt_size h') = 0x7D then goRef a .after (k + 1) (let n := t.size - o; setRest t o n) st
          else goRef a .name k t (.object o st)
        else .stopped .value j t st
      else if b = 0x2D ∨ isDigit b then
        let e := integerEnd a (if b = 0x2D then j + 1 else j)
        if i < e then goRef a .after e (t.push (scalarEntry j e 0)) st else .stopped .value j t st
      else if b = 0x6E then
        let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
        if i < e then goRef a .after e (t.push (scalarEntry j e 4)) st else .stopped .value j t st
      else if b = 0x74 then
        let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
        if i < e then goRef a .after e (t.push (scalarEntry j e 5)) st else .stopped .value j t st
      else if b = 0x66 then
        let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
        if i < e then goRef a .after e (t.push (scalarEntry j e 6)) st else .stopped .value j t st
      else .stopped .value j t st
    | .name =>
      if b = 0x22 then
        let v := stringEndRef a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          let c := skipWs a e
          if h' : c < a.usize then
            if a.uget c (lt_size h') = 0x3A then
              goRef a .value (c + 1) (t.push (stringEntry j e v)) st
            else .stopped .name j t st
          else .stopped .name j t st
        else .stopped .name j t st
      else .stopped .name j t st
    | .after =>
      match st with
      | .nil => .stopped .after j t .nil
      | .array o st' =>
        if b = 0x2C then goRef a .value (j + 1) t (.array o st')
        else if b = 0x5D then goRef a .after (j + 1) (let n := t.size - o; setRest t o n) st'
        else .stopped .after j t (.array o st')
      | .object o st' =>
        if b = 0x2C then goRef a .name (j + 1) t (.object o st')
        else if b = 0x7D then goRef a .after (j + 1) (let n := t.size - o; setRest t o n) st'
        else .stopped .after j t (.object o st')
  else
    match m, st with
    | .after, .nil => .complete t
    | m, st => .stopped m j t st

/-- `indexText`, from `goRef`. -/
def indexRef (a : ByteArray) : Indexed :=
  match goRef a .value 0 (Array.mkEmpty (reserved a.size)) .nil with
  | .complete t => .complete (tight a.size t)
  | o => o

/-- The same stack. -/
def sameStack : Stack → Stack → Bool
  | .nil, .nil => true
  | .array e s, .array e' s' => e == e' && sameStack s s'
  | .object e s, .object e' s' => e == e' && sameStack s s'
  | _, _ => false

/-- The same result of the indexer. -/
def sameIndexed : Indexed → Indexed → Bool
  | .complete t, .complete t' => t == t'
  | .stopped m i t s, .stopped m' i' t' s' => m.ctorIdx == m'.ctorIdx && i == i' && t == t' && sameStack s s'
  | _, _ => false

/-- Whether the result says the text is JSON. -/
def isComplete : Indexed → Bool
  | .complete _ => true
  | _ => false

/-- The comparisons of the index, and how many of the texts were JSON. -/
structure IndexTally where
  /-- The comparisons. -/
  t : Tally
  /-- Texts that are JSON. -/
  json : Nat := 0
  /-- Texts that are not. -/
  other : Nat := 0

/-- `indexText` on `b`, in the library and at every level, against `indexRef`. -/
def checkIndex (x : IndexTally) (b : ByteArray) : IO IndexTally := do
  let ref := indexRef b
  let mut t ← x.t.check "indexText" (sameIndexed (indexText b) ref) fun _ => s!"{b}"
  for l in levels do
    t ← t.check "indexText at a level" (sameIndexed (indexTextAt l b) ref) fun _ => s!"level {l}: {b}"
  return if isComplete ref then { x with t, json := x.json + 1 } else { x with t, other := x.other + 1 }

/-- The bytes of a string. -/
def bytes (s : String) : Array UInt8 := s.toUTF8.data

/-- `n` times the bytes `b`. -/
def times (n : Nat) (b : Array UInt8) : Array UInt8 := Id.run do
  let mut out := Array.mkEmpty (n * b.size)
  for _ in [0:n] do out := out ++ b
  return out

/-- Whitespace: often none or one byte, sometimes runs longer than a block of 32 bytes. -/
def spaces : Array String :=
  #["", "", "", "", " ", " ", "\n", "\r\n", "\t", "   ", "\n    ", " \t\r\n ", "\n                                       ",
    "                                                                      "]

/-- A random element of `a`. -/
def Rng.pick {α : Type} [Inhabited α] (r : Rng) (a : Array α) : α × Rng :=
  let (k, r) := r.below a.size
  (a[k]!, r)

/-- A random string with its quotation marks: runs of plain bytes of every length, so that the other pieces fall at every place
of a block, and characters and escapes; if `bad`, also pieces that end it early or make it wrong. -/
def randomString (r : Rng) (bad : Bool) : Array UInt8 × Rng := Id.run do
  let mut r := r
  let (n, r1) := r.below 8; r := r1
  let (long, r2) := r.below 3; r := r2
  let mut out : Array UInt8 := #[0x22]
  for _ in [0:n] do
    let (m, r3) := r.below (if long = 0 then 70 else 4); r := r3
    out := out ++ Array.replicate m 0x61
    let (k, r4) := r.below (if bad then pieces.size else 20); r := r4
    -- the right pieces: the first ones of `pieces` but `"`, control bytes and DEL, and the right escapes
    let p := if bad then pieces[k]! else if k < 11 then [#[0x61, 0x20, 0x7E, 0x61, 0x61, 0x2F, 0x5B, 0x7D, 0x2C, 0x3A, 0x65][k]!]
      else if k < 18 then pieces[k]! else escapes[k % 11]!
    out := out ++ p.toArray
  return (out.push 0x22, r)

/-- A random number: integers, decimals and exponents with runs of digits of every length up to 40, and some that are wrong. -/
def randomNumberBytes (r : Rng) (bad : Bool) : Array UInt8 × Rng := Id.run do
  let mut r := r
  let digits (r : Rng) (lo : Nat) : Array UInt8 × Rng := Id.run do
    let (n, r) := r.below 41
    let mut r := r
    let mut out := #[]
    for _ in [0:max lo n] do
      let (d, r') := r.below 10; r := r'
      out := out.push (0x30 + d.toUInt8)
    return (out, r)
  let mut out : Array UInt8 := #[]
  let (k, r1) := r.below 16; r := r1
  if k % 2 = 0 then out := out.push 0x2D
  let (z, r2) := r.below 5; r := r2
  if z = 0 then out := out.push 0x30
  else
    let (d, r3) := r.below 9; r := r3
    let (ds, r4) := digits r 0; r := r4
    out := (out.push (0x31 + d.toUInt8)) ++ ds
  if k % 4 < 2 then
    let (ds, r5) := digits r 1; r := r5
    out := (out.push 0x2E) ++ ds
  if k < 8 then
    let (e, r6) := r.pick (#[[0x65], [0x45], [0x65, 0x2B], [0x45, 0x2D]] : Array (List UInt8)); r := r6
    let (ds, r7) := digits r 1; r := r7
    out := out ++ e.toArray ++ ds.extract 0 6
  if bad then
    let wrong : Array (List UInt8) := #[[0x30, 0x31], [0x2E], [0x65], [0x2D], [0x2E, 0x65], [0x2B, 0x31], [0x30, 0x78], [0x41]]
    let (w, r8) := r.pick wrong; r := r8
    let (p, r9) := r.below (out.size + 1); r := r9
    out := out.extract 0 p ++ w.toArray ++ out.extract p out.size
  return (out, r)

/-- A random JSON text with about `budget` values, at most 8 deep: every kind of value, names, whitespace; if `bad`, some pieces
are wrong. -/
partial def randomJson (r : Rng) (bad : Bool) (depth budget : Nat) : Array UInt8 × Rng := Id.run do
  let mut r := r
  let (k, r1) := r.below (if depth > 8 || budget = 0 then 3 else 5); r := r1
  let (sp, r2) := r.pick spaces; r := r2
  let (b, r3) := r.below 30; r := r3
  let bad := bad && b = 0
  if k < 3 then
    let (v, r4) := if k = 0 then r.pick (#["true", "false", "null", "0", "-0", "[]", "{}", "[ ]", "{\n}", "\"\""].map bytes)
      else if k = 1 then randomString r bad else randomNumberBytes r bad
    return (bytes sp ++ v ++ bytes sp, r4)
  let (n, r5) := r.below 7; r := r5
  let mut out := bytes sp ++ (if k = 3 then #[0x5B] else #[0x7B])
  for c in [0:n] do
    if c > 0 then out := out.push 0x2C
    if k = 4 then
      let (name, r6) := randomString r bad; r := r6
      let (sp2, r7) := r.pick spaces; r := r7
      out := out ++ bytes sp2 ++ name ++ bytes sp2 ++ #[0x3A]
    let (v, r8) := randomJson r bad (depth + 1) (budget / (n + 1)); r := r8
    out := out ++ v
  out := out ++ bytes sp ++ (if k = 3 then #[0x5D] else #[0x7D])
  return (out, r)

/-- Bytes put into texts to make them wrong: those of the structure, of literals and numbers, a control byte, the first byte of a
character, a byte that never occurs, and whitespace that JSON does not have. -/
def wrongBytes : Array UInt8 :=
  #[0x22, 0x5C, 0x2C, 0x3A, 0x5B, 0x5D, 0x7B, 0x7D, 0x20, 0x30, 0x2D, 0x2E, 0x65, 0x74, 0x6E, 0xC3, 0xFF, 0x00, 0x0B, 0x0C]

/-- The index on random texts: each also with one byte changed, removed or added somewhere; the smaller ones also cut at every
place, and with a byte changed and one removed at every place. -/
def runIndexRandom (x : IndexTally) (r : Rng) (count : Nat) : IO (IndexTally × Rng) := do
  let mut x := x
  let mut r := r
  for c in [0:count] do
    let (budget, r0) := r.below 60; r := r0
    let (txt, r1) := randomJson r (c % 4 = 0) 0 budget; r := r1
    let b : ByteArray := ⟨txt⟩
    x ← checkIndex x b
    let (p, r2) := r.below (txt.size + 1); r := r2
    let (byte, r3) := r.pick wrongBytes; r := r3
    let (k, r4) := r.below 3; r := r4
    let b' : ByteArray := ⟨if k = 0 then (if p < txt.size then txt.set! p byte else txt.push byte)
      else if k = 1 then txt.eraseIdxIfInBounds p else txt.extract 0 p ++ #[byte] ++ txt.extract p txt.size⟩
    x ← checkIndex x b'
    if c % 64 = 0 && txt.size ≤ 400 then
      for q in [0:txt.size] do
        let (byte, r5) := r.pick wrongBytes; r := r5
        x ← checkIndex x ⟨txt.extract 0 q⟩
        x ← checkIndex x ⟨txt.set! q byte⟩
        x ← checkIndex x ⟨txt.eraseIdxIfInBounds q⟩
  return (x, r)

/-- The index on texts made to be hard for it. -/
def runIndexEdges (x : IndexTally) : IO IndexTally := do
  let mut x := x
  -- every class of UTF-8 error, and characters of every length, at every place of a string, in a name and in a value
  for bad in invalid ++ [[0xC3, 0xA9], [0xE2, 0x82, 0xAC], [0xF0, 0x9F, 0x98, 0x80], [0x7F], [0x1F], [0x00]] do
    for p in [0:70] do
      for after in [0, 1, 2, 3, 15, 16, 31, 32, 33] do
        let str := #[0x22] ++ Array.replicate p 0x61 ++ bad.toArray ++ Array.replicate after 0x62 ++ #[0x22]
        x ← checkIndex x ⟨bytes "{" ++ str ++ bytes ":" ++ str ++ bytes "}"⟩
        x ← checkIndex x ⟨bytes "[" ++ str ++ bytes ",1]"⟩
  -- escapes at every place of a block, alone, in a row, and where the text ends
  for e in escapes do
    for p in [0:70] do
      for after in [0, 1, 15, 16, 31, 32, 33] do
        let pre := #[0x5B, 0x22] ++ Array.replicate p 0x61 ++ e.toArray
        x ← checkIndex x ⟨pre ++ Array.replicate after 0x61 ++ bytes "\"]"⟩
        x ← checkIndex x ⟨pre ++ e.toArray ++ escapes[p % escapes.size]!.toArray ++ Array.replicate after 0x61 ++ bytes "\"]"⟩
      x ← checkIndex x ⟨#[0x22] ++ Array.replicate p 0x61 ++ e.toArray⟩
      x ← checkIndex x ⟨#[0x22] ++ Array.replicate p 0x61 ++ e.toArray ++ #[0x22]⟩
  -- runs of whitespace and of digits of every length, with every byte after them
  for p in [0:80] do
    for w in [" ", "\n", "\r", "\t", " \n\r\t"] do
      let run := bytes (String.join (List.replicate p w))
      x ← checkIndex x ⟨bytes "[" ++ run ++ bytes "1" ++ run ++ bytes "]"⟩
    for wrong in [0x0B, 0x0C, 0x00, 0xA0, 0x61] do
      x ← checkIndex x ⟨bytes "[" ++ Array.replicate p 0x20 ++ #[wrong] ++ Array.replicate 40 0x20 ++ bytes "1]"⟩
    let ds := Array.replicate p 0x37
    for after in ["", ",", "]", " ", "x", ".", "e", "E+", "\"", "-", "0"] do
      for num in [#[0x31] ++ ds, #[0x2D, 0x31] ++ ds, bytes "0." ++ ds, bytes "1e" ++ ds, bytes "-0.5E-" ++ ds ++ bytes ".",
          #[0x30] ++ ds] do
        x ← checkIndex x ⟨num ++ bytes after⟩
        x ← checkIndex x ⟨bytes "[" ++ num ++ bytes after ++ bytes "]"⟩
  -- numbers one after the other in an array, which the routine reads in a loop of their own: every pair of numbers right and
  -- wrong and of other values, with every separator, also in an object, and cut at every place
  let nums := ["0", "-0", "7", "-7", "10", "-10", "01", "-01", "00", "-00", "-", "--1", "0.5", "-0.5e+3", "1E5", "1.", "1e", "-a",
    "123456789012345678", "-98765432109876543210.25", "\"s\"", "[]", "true", "{}"]
  for a in nums do
    for b in nums do
      for sep in [",", ", ", " ,", ",\n  ", " , ", ",,", ""] do
        let t := bytes ("[" ++ a ++ sep ++ b ++ sep ++ a ++ "]")
        x ← checkIndex x ⟨t⟩
        x ← checkIndex x ⟨bytes ("{\"k\":[" ++ a ++ sep ++ b ++ "],\"l\":" ++ b ++ "}")⟩
        for q in [0:t.size] do x ← checkIndex x ⟨t.extract 0 q⟩
  -- literals, whole and cut, and every short text of the bytes of JSON
  for lit in ["true", "false", "null", "tru", "fals", "nul", "truex", "nulll", "True", "nan", "-", "--1", "+1", ".5", "01"] do
    x ← checkIndex x ⟨bytes lit⟩
    x ← checkIndex x ⟨bytes ("[" ++ lit ++ "]")⟩
    x ← checkIndex x ⟨bytes ("{\"a\":" ++ lit ++ "}")⟩
  let alphabet := bytes "[]{}\",:0 a\\"
  let mut texts : Array (Array UInt8) := #[#[]]
  for _ in [0:5] do
    texts := texts.flatMap fun t => alphabet.map t.push
    for t in texts do x ← checkIndex x ⟨t⟩
  -- deep nesting, beyond the stack of the routine on the machine stack, closed, not closed, and closed wrongly
  for d in [1, 2, 63, 64, 65, 66, 127, 128, 129, 1000, 100000] do
    x ← checkIndex x ⟨times d (bytes "[") ++ times d (bytes "]")⟩
    x ← checkIndex x ⟨times d (bytes "[") ++ times (d - 1) (bytes "]")⟩
    x ← checkIndex x ⟨times d (bytes "[") ++ times (d + 1) (bytes "]")⟩
    x ← checkIndex x ⟨times d (bytes "{\"a\":[") ++ bytes "0" ++ times d (bytes "]}")⟩
    x ← checkIndex x ⟨times d (bytes "{\"a\":[") ++ bytes "0" ++ times d (bytes "}]")⟩
    x ← checkIndex x ⟨times d (bytes "[{\"k\" : 1, \"l\":") ++ bytes "[]" ++ times d (bytes "}]")⟩
  -- the number of entries around 256, where the routine leaves the buffer on the machine stack, and texts around 1536 bytes, where
  -- it takes one from the heap at once
  for k in [250:270] do
    x ← checkIndex x ⟨bytes "[" ++ times k (bytes "0,") ++ bytes "0]"⟩
    x ← checkIndex x ⟨bytes "[" ++ times k (bytes "[],") ++ bytes "{}]"⟩
  for m in [1520:1560] do
    x ← checkIndex x ⟨bytes "[" ++ Array.replicate m 0x20 ++ bytes "0]"⟩
    x ← checkIndex x ⟨bytes "[" ++ times (m / 2) (bytes "0,") ++ bytes "0]"⟩
  return x

/-- The index on texts whose entries do not fit in a word, or only just: strings of 2^21 bytes, numbers of 2^22 and arrays of 2^22
entries, and one byte less or more. -/
def runIndexLarge (x : IndexTally) : IO IndexTally := do
  let mut x := x
  for k in [2 ^ 21 - 3, 2 ^ 21 - 2, 2 ^ 21 - 1, 2 ^ 21] do
    x ← checkIndex x ⟨bytes "[\"" ++ Array.replicate k 0x61 ++ bytes "\"]"⟩
  x ← checkIndex x ⟨bytes "[\"" ++ times (2 ^ 21 / 2) (bytes "\\n") ++ bytes "\"]"⟩
  for k in [2 ^ 22 - 2, 2 ^ 22 - 1, 2 ^ 22] do
    x ← checkIndex x ⟨bytes "[1" ++ Array.replicate k 0x30 ++ bytes "]"⟩
  for k in [2 ^ 22 - 3, 2 ^ 22 - 2, 2 ^ 22 - 1, 2 ^ 22] do
    x ← checkIndex x ⟨bytes "[" ++ times k (bytes "0,") ++ bytes "0]"⟩
  x ← checkIndex x ⟨bytes "{\"a\":[" ++ times (2 ^ 22) (bytes "0,") ++ bytes "0], \"b\":1}"⟩
  -- where `go` takes over from the routine: after entries, inside open arrays and objects, in a name, a value and the loop of
  -- numbers, then right or wrong after
  let long := Array.replicate (2 ^ 21) 0x61
  for after in ["", "]", ":1}]}", ",4]", ":[3]},4]"] do
    x ← checkIndex x ⟨bytes "[1,{\"x\":2,\"" ++ long ++ bytes "\"" ++ bytes after⟩
    x ← checkIndex x ⟨bytes "[[1,2],{\"a\":\"" ++ long ++ bytes "\"}" ++ bytes after⟩
    x ← checkIndex x ⟨bytes "{\"k\":[1,2,1" ++ Array.replicate (2 ^ 22) 0x30 ++ bytes "," ++ bytes after⟩
  return x

/-- The ends of strings on random strings of pieces, many with long plain runs so that characters, escapes and ends fall at every
place of a block of 16 or 32 bytes. -/
def runStringEnd (t : Tally) (r : Rng) (count : Nat) : IO (Tally × Rng) := do
  let mut t := t
  let mut r := r
  for _ in [0:count] do
    let (n, r1) := r.below 12; r := r1
    let (run, r2) := r.below 4; r := r2
    let mut bytes : Array UInt8 := #[]
    for _ in [0:n] do
      let (k, r3) := r.below pieces.size; r := r3
      let (m, r4) := r.below (if run = 0 then 70 else 3); r := r4
      bytes := bytes ++ Array.replicate m 0x61 ++ pieces[k]!.toArray
    let (q, r5) := r.below 3; r := r5
    if q = 0 then bytes := bytes.push 0x22
    t ← checkStringEnd t ⟨bytes⟩
  return (t, r)

/-- `ofBytes` on arrays of 32 bytes and more, which the routines check 32 at a time: an invalid sequence or a character at every
place, after plain bytes or characters of two and three bytes. -/
def runOfBytes (t : Tally) : IO Tally := do
  let mut t := t
  for bad in invalid ++ [[0xC3, 0xA9], [0xE2, 0x82, 0xAC], [0xF0, 0x9F, 0x98, 0x80]] do
    for p in [0:100] do
      for fill in [[0x61], [0xC3, 0xA9], [0xE2, 0x82, 0xAC]] do
        for after in [0, 1, 2, 3, 31, 32, 33, 40] do
          let pre := (List.replicate (p / fill.length) fill).flatten ++ List.replicate (p % fill.length) 0x61
          t ← checkOfBytes t (ByteArray.mk (pre ++ bad ++ List.replicate after 0x62).toArray)
  return t

/-- All checks of the routines with vector instructions: their tallies. -/
def runVectors (r : Rng) : IO (IndexTally × Tally × Tally) := do
  let (x, r) ← runIndexRandom {t := {}} r 150000
  let x ← runIndexEdges x
  let x ← runIndexLarge x
  let (s, _) ← runStringEnd {} r 6000
  let b ← runOfBytes {}
  return (x, s, b)

section
open JsonLib

/-! ## Runs of scalars

`pushRun` reads the values of a tree as the compiled program lays out `Json` in memory: the tag of each constructor, the fields of
`number` (the coefficient and the exponent, then the sign as a byte after them) and of `str` and `bool`. Each constructor is
checked by itself, then on random trees. The reference here is written again from `toString` and `stringOf`, with no routine in
C, and the whole writer is compared with `writeValue` in the compact layout, which has no runs. -/

/-- `pushParts out neg c x js limit`, written again from `toString` of Lean core, so with no routine in C (in the fast mode
`pushParts` itself calls `pushInteger`): the digits and up to `limit` zeros (with `js` up to 20 and only below 10^21), else
`d.ddde±y`; with places, below 10^-6 and more than six places `d.ddde-y`, else the places after `0.` or among the digits. -/
def partsRef (neg : Bool) (c : Nat) (x : Int) (js : Bool) (limit : Option Nat := some 5000) : String :=
  let ds := toString c
  let n := ds.length
  let zeros (k : Nat) := String.ofList (List.replicate k '0')
  let sci : String :=
    let y := x + ((n - 1 : Nat) : Int)
    (if n = 1 then ds else String.ofList (ds.toList.take 1) ++ "." ++ String.ofList (ds.toList.drop 1)) ++
      (if y < 0 then "e-" else "e+") ++ toString y.natAbs
  (if neg then "-" else "") ++
    if 0 ≤ x then
      let plain : Bool := if js then decide (x ≤ 20 ∧ c < 10 ^ (21 - x.toNat))
        else match limit with | none => true | some z => decide (x.toNat ≤ z)
      if plain then ds ++ String.ofList (List.replicate x.toNat '0') else sci
    else
      let f := x.natAbs
      if 6 < f ∧ n ≤ f - 6 then sci -- `c < 10^(f - 6)`
      else if n ≤ f then "0." ++ zeros (f - n) ++ ds
      else String.ofList (ds.toList.take (n - f)) ++ "." ++ String.ofList (ds.toList.drop (n - f))

/-- `pushRun`, written again: one value after the other, with `stringOf` and `partsRef`, so that no routine in C is in the
reference (`pushString` and `pushParts` are themselves routines, or call them, in the fast mode). Numbers in the usual form,
as `pushRun` writes them. -/
def runRef (ascii isObject : Bool) (names : Array String) (values : Array Json) (i j : Nat) (out : String) : String :=
  (List.range (j - i)).foldl (init := out) fun out d =>
    let k := i + d
    let out := if k = 0 then out else out ++ ","
    let out := if isObject then stringOf ascii out (names.getD k "") ++ ":" else out
    match values.getD k .null with
    | .null => out ++ "null"
    | .bool b => out ++ (if b then "true" else "false")
    | .number n c x _ => out ++ partsRef n c x false
    | .str s => stringOf ascii out s
    | _ => out

/-- A number from its parts. -/
def num (neg : Bool) (c : Nat) (e : Int) : Json := .num (JsonNumber.make neg c e)

/-- Numbers of every shape the routine distinguishes: integers at every power of ten and around 2^63 and 2^64, beyond 64 bits,
zeros at the end up to 21 (exponent above 20) and around 5000 (the default `plainZeros`), points at every place, tiny numbers, exponents that are not scalars. -/
def runNumbers : Array Json := Id.run do
  let mut a : Array Json := #[num false 0 0, num true 0 0]
  for k in [0:21] do
    for c in [10 ^ k - 1, 10 ^ k, 10 ^ k + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30 + 7, 123456789] do
      for neg in [false, true] do
        a := a.push (num neg c 0)
        a := a.push (num neg c (k : Int))
        a := a.push (num neg c (-(k : Int)))
        a := a.push (num neg c (-(k : Int) - 6))
  for e in [21, 22, 25, 30, 300, -300, -400, 400, 4999, 5000, 5001, 6000, 2 ^ 31, -(2 ^ 31), 2 ^ 40, -(2 ^ 40), 2 ^ 70, -(2 ^ 70)] do
    for c in [1, 7, 12345, 2 ^ 63 - 1, 2 ^ 64 + 3] do
      a := a.push (num false c e)
      a := a.push (num true c e)
  return a

/-- Strings of every class: empty, plain and short, plain of every length up to 40 (the routine looks at up to 32 bytes by words
of 8), long, with each escape at every place, not ASCII, characters from U+10000 (two halves with `ascii`), U+2028. -/
def runStrings : Array String := Id.run do
  let mut a : Array String := #["", "a", "id", "name", "\u2028", "a\u2029b", "😀", "é", "日本語", "\\", "\"", "\n\t\r\u0008\u000c",
    "\u0000", "\u001f", "\u007f", String.ofList (List.replicate 300 'x'), String.ofList (List.replicate 1000 'é')]
  for n in [0:41] do
    a := a.push (String.ofList (List.replicate n 'q'))
    for c in ['"', '\\', '\n', '\x01', '\x1f', 'é', '😀', '\u2028', '\x7f', ' ', '~'] do
      for p in [0:n+1:5] do
        a := a.push (String.ofList (List.replicate p 'q' ++ [c] ++ List.replicate (n - p) 'q'))
  return a

/-- A random scalar. -/
def randomScalar (r : Rng) : Json × Rng :=
  let (k, r) := r.below 10
  match k with
  | 0 => (.null, r)
  | 1 => let (b, r) := r.below 2; (.bool (b = 1), r)
  | 2 | 3 => let (i, r) := r.below runStrings.size; (.str runStrings[i]!, r)
  | 4 | 5 => let (i, r) := r.below runNumbers.size; (runNumbers[i]!, r)
  | _ =>
    let (x, r) := r.next
    let (d, r) := r.below 64
    let (e, r) := r.below 60
    let (n, r) := r.below 2
    (num (n = 1) (x >>> d.toUInt64).toNat (Int.ofNat e - 30), r)

/-- A random tree: arrays and objects up to `depth` levels, of up to `width` elements, runs of scalars of every length. -/
partial def randomTree (r : Rng) (depth width : Nat) : Json × Rng :=
  let (k, r) := r.below 5
  if depth = 0 || k < 2 then randomScalar r
  else
    let (n, r) := r.below (width + 1)
    let (vs, r) := (List.range n).foldl (init := (#[], r)) fun (vs, r) _ =>
      let (v, r) := randomTree r (depth - 1) width
      (vs.push v, r)
    if k = 2 then (.arr vs, r)
    else
      let ns := (List.range n).map (fun i => runStrings[(i * 7) % runStrings.size]! ++ toString i)
      (Json.mkObj (ns.zip vs.toList), r)

/-- The writer with runs (`write`, `appendTo`) against `writeValue` in the compact layout (no runs), with and without `ascii`,
and `appendTo` after a text. -/
def checkTree (t : Tally) (j : Json) : IO Tally := do
  let mut t := t
  for ascii in [false, true] do
    let ref := Id.run (writeValue pure (Layout.space .compact) ascii j "")
    t ← t.check "write, runs" (same (j.write { asciiOnly := ascii }) ref) fun _ => s!"{ascii} {ref}"
  let ref := Id.run (writeValue pure (Layout.space .compact) false j "é€")
  t ← t.check "appendTo, runs" (same (j.appendTo "é€") ref) fun _ => ref
  -- other settings of `plainZeros` take the writer without runs
  for z in [some 0, some 20, some 400] do
    let ref := Id.run (writeValue pure { Layout.space .compact with zeros := z } false j "")
    t ← t.check "write, plainZeros" (same (j.write { plainZeros := z }) ref) fun _ => s!"{z} {ref}"
  return t

/-- The routines for runs of scalars and the writer that uses them. -/
def runWriter (t : Tally) (r : Rng) : IO (Tally × Rng) := do
  let t0 := t
  let mut t := t
  let mut r := r
  let outs := ["", "x", "é€", String.ofList (List.replicate 7 'a'), String.ofList (List.replicate 79 'a'),
    String.ofList (List.replicate 100 'c')]
  -- every constructor by itself, in an array and in an object, first and not first: tags, fields, the sign after the fields
  let layout : List (String × Json) := [("null", .null), ("true", .bool true), ("false", .bool false),
    ("number", num false 12345 0), ("negative number", num true 12345 0), ("number with a point", num true 12345 (-2)),
    ("number with an exponent", num false 5 (-30)), ("coefficient that is not a scalar", num true (2 ^ 64 + 1) (-3)),
    ("exponent that is not a scalar", num true 7 (2 ^ 70)), ("string", .str "a\"b"), ("array", .arr #[.null]),
    ("object", Json.mkObj [("a", .null)])]
  for (name, v) in layout do
    for vs in [#[v], #[v, v], #[.null, v, .bool true]] do
      for i in [0:vs.size + 1] do
        t ← t.check "scalarEnd layout" (scalarEndDirect vs vs.size i == scalarEndRef vs vs.size i) fun _ => s!"{name} {i}"
      for o in [false, true] do
        let ns := #["n0", "n1", "n2"]
        for out in outs do
          t ← t.check s!"layout: {name}"
            (same (pushRunDirect false o ns vs 0 vs.size out) (runRef false o ns vs 0 vs.size out))
            fun _ => s!"{o} {repr out}"
  -- every number and every string in runs, at every place of a run, with and without `ascii`
  let mut vs : Array Json := runNumbers ++ runStrings.map .str
  let ns : Array String := runStrings ++ runStrings
  for ascii in [false, true] do
    for o in [false, true] do
      for out in outs do
        t ← t.check "pushRun" (same (pushRunDirect ascii o ns vs 0 vs.size out) (runRef ascii o ns vs 0 vs.size out))
          fun _ => s!"{ascii} {o} {repr out}"
  -- bounds: ranges beyond the values and the names, empty, reversed, starting inside
  for (i, j) in [(0, 0), (3, 2), (5, 5), (vs.size - 1, vs.size + 3), (0, ns.size + 5), (7, 40), (vs.size + 2, vs.size + 4)] do
    for o in [false, true] do
      t ← t.check "pushRun bounds"
        (same (pushRunDirect false o #["a", "b"] vs i j "x") (runRef false o #["a", "b"] vs i j "x"))
        fun _ => s!"{i} {j} {o}"
  for (n, i) in [(0, 0), (5, 0), (5, 3), (vs.size + 5, 0), (3, 10), (vs.size, vs.size)] do
    let ws := vs.push (.arr #[])
    t ← t.check "scalarEnd" (scalarEndDirect ws n i == scalarEndRef ws n i) fun _ => s!"{n} {i}"
    t ← t.check "scalarEnd" (scalarEnd ws n i == scalarEndRef ws n i) fun _ => s!"{n} {i}"
  -- shared and not shared texts, and texts whose room ends at every place of a run
  for k in [0:200] do
    let out := String.ofList (List.replicate k 'z')
    let small := #[num true 123 (-1), .str "ab", .null, .bool false, num false (2 ^ 62) 0]
    t ← t.check "pushRun shared"
      (same (pushRunDirect false false #[] small 0 5 out) (runRef false false #[] small 0 5 out))
      fun _ => s!"{k}"
    t ← t.check "pushRun unshared" (same (pushRunDirect false false #[] small 0 5 (String.ofList out.toList))
      (runRef false false #[] small 0 5 out)) fun _ => s!"{k}"
  -- one long run that grows the text many times
  let mut long : Array Json := #[]
  for _ in [0:100000] do
    let (v, r1) := randomScalar r; r := r1
    long := long.push v
  t ← t.check "pushRun long" (same (pushRunDirect false false #[] long 0 long.size "")
    (runRef false false #[] long 0 long.size "")) fun _ => "a run of 100000 scalars"
  t ← checkTree t (.arr long)
  -- random trees: deep and narrow, shallow and wide
  for (depth, width, count) in [(8, 4, 15000), (3, 30, 5000), (20, 2, 10000), (2, 200, 500), (1, 3000, 50)] do
    for _ in [0:count] do
      let (j, r1) := randomTree r depth width; r := r1
      t ← checkTree t j
  IO.println s!"runs of scalars in the writer: {t.count - t0.count} comparisons, {t.failures - t0.failures} failures"
  return (t, r)

end

/-! ## Direct tests at the bounds

Inputs that the checks above do not reach: positions near the largest `USize` and `Nat`s that are not scalars (which the C takes
as beyond every array), texts written at every length around their capacity when no one else holds them, an escape that makes
the room grow in the middle of a string, and arrays long enough for the loops of 32 bytes and their last bytes. -/

section
open JsonLib

/-- `slice` with the positions taken up to the size of the array, from Lean core: what `slice` gives for every `USize`. -/
def sliceRef (a : ByteArray) (i j : Nat) : String :=
  (String.fromUTF8? (a.extract (min i a.size) (min j a.size))).getD ""

/-- The direct tests at the bounds. -/
def runBounds (t : Tally) (r : Rng) : IO (Tally × Rng) := do
  let t0 := t
  let mut t := t
  let mut r := r
  -- Positions near the largest `USize`; from 2^63 on a position is not a scalar `Nat`.
  let far : List Nat := [2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1]
  let arrays : List ByteArray := [ByteArray.empty, "a".toUTF8, "é€😀 ok".toUTF8, ByteArray.mk #[0x61, 0xFF, 0x62],
    (String.ofList (List.replicate 40 'x')).toUTF8]
  for a in arrays do
    -- `slice` at positions near the largest `USize`: an empty string, or the bytes to the end
    let ends := List.range (a.size + 2) ++ far
    for i in ends do
      for j in ends do
        t ← t.check "slice far" (same (slice a i.toUSize j.toUSize) (sliceRef a i j)) fun _ => s!"{a} {i} {j}"
    -- `extractString` from a `Nat` beyond the array, also one that is not a scalar: the empty string. All in Lean,
    -- `extractString` runs out of memory for every `i` from 2^64 on, and for some `j` from 2^64 on (here 2^70 for every array,
    -- and 2^64 too for the empty one), which the library never gives: only the routine is tried there.
    let past : List Nat := if inC then [2 ^ 64, 2 ^ 70] else []
    for i in [a.size, a.size + 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1] ++ past do
      for j in [0, 1, a.size, a.size + 1, 2 ^ 63, 2 ^ 64 - 1] ++ past do
        if hi : a.size ≤ i then
          have h : (a.extract i j).IsValidUTF8 := by
            rw [ByteArray.extract_eq_empty_iff.2 (Nat.le_trans (Nat.min_le_right _ _) hi)]
            exact ByteArray.isValidUTF8_empty
          t ← t.check "extractString far" (same (extractString a i j h) "") fun _ => s!"{a} {i} {j}"
    -- the ends of strings from positions beyond the array
    for i in far do
      for esc in [false, true] do
        t ← t.check "stringEnd far" (stringEnd a i.toUSize esc == 0) fun _ => s!"{a} {i} {esc}"
        for l in levels do
          t ← t.check "stringEnd far at a level" (stringEndAt l a i.toUSize esc == 0) fun _ => s!"level {l}: {a} {i}"
    -- `floatAt` on every range, empty, reversed and beyond the array (from far positions `number` makes numbers of 2^63 digits)
    let num := "-12.5e3".toUTF8
    let b := a ++ num
    for i in List.range (b.size + 3) do
      for e in List.range (b.size + 3) do
        t ← checkFloatAt t b i e
  -- `floatAt` from 26 and 27 bytes on, where the routine leaves the number to Lean at once
  for n in [17, 18, 19, 20, 24, 25, 26, 27, 28] do
    for lead in ["", "-", "0.", "-0.000"] do
      t ← checkFloat t (lead ++ String.ofList (List.replicate n '7'))
      t ← checkFloat t (lead ++ "1" ++ String.ofList (List.replicate n '0') ++ "e-5")
  -- `scalarEnd` with positions and bounds that are not scalars
  let vs : Array Json := #[.null, .bool true, num false 1 0, .str "s", .arr #[], .null]
  for n in [0, 3, 6, 7, 2 ^ 63, 2 ^ 64, 2 ^ 70] do
    for i in [0, 1, 4, 5, 6, 7, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 70] do
      t ← t.check "scalarEnd far" (scalarEndDirect vs n i == scalarEndRef vs n i) fun _ => s!"{n} {i}"
  -- `pushRun` on an object with fewer names than values, from the first member: `""` for the names that are missing
  for names in [#[], #["a"]] do
    t ← t.check "pushRun without names"
      (same (pushRunDirect false true names vs 0 4 "x") (runRef false true names vs 0 4 "x")) fun _ => s!"{names}"
  -- `pushRun` with `i ≥ j`, also not scalars: `out` as it is
  for (i, j) in [(2 ^ 64, 2 ^ 64), (2 ^ 64, 3), (2 ^ 70, 2 ^ 64), (2 ^ 63, 2 ^ 63), (7, 2)] do
    for o in [false, true] do
      t ← t.check "pushRun far" (same (pushRunDirect false o #["a"] vs i j "x") (runRef false o #["a"] vs i j "x"))
        fun _ => s!"{i} {j} {o}"
  -- texts that only these calls hold, of every length up to 80, so that the end of their room falls at every place of what is
  -- written: the digits, a point, a string with escapes that make the room grow in the middle, a run
  let us : List UInt64 := [0, 7, 42, 99999999, 12345678901234567890, 18446744073709551615]
  let escapesOnly := String.ofList (List.replicate 40 '\x01')
  let run : Array Json := #[.str "ab", num true 123 (-1), .null, .str escapesOnly, num false (2 ^ 62) 0, .bool false]
  for k in [0:81] do
    let out := String.ofList (List.replicate k 'z')
    for u in us do
      t ← t.check "pushIntegerC owned" (same (pushIntegerDirect (String.ofList out.toList) u) (out ++ digitsOf u))
        fun _ => s!"{k} {u}"
      for f in [0, 1, 19, 20, 21, 25] do
        t ← t.check "pushPointC owned" (same (pushPointDirect (String.ofList out.toList) u f) (pointOf out u f))
          fun _ => s!"{k} {u} {f}"
    for s in ["", "a", "\"", escapesOnly, "é" ++ escapesOnly ++ "😀", String.ofList (List.replicate 33 'q') ++ "\n"] do
      for ascii in [false, true] do
        t ← t.check "pushStringC owned" (same (pushStringDirect ascii (String.ofList out.toList) s) (stringOf ascii out s))
          fun _ => s!"{k} {ascii} {repr s}"
    for o in [false, true] do
      t ← t.check "pushRun owned"
        (same (pushRunDirect true o #["n", escapesOnly] run 0 run.size (String.ofList out.toList))
          (runRef true o #["n", escapesOnly] run 0 run.size out)) fun _ => s!"{k} {o}"
  -- `ofBytes` and `slice` on long arrays, whose bytes are copied and checked 32 at a time: valid, and with one error near the end
  for n in [31, 32, 33, 63, 64, 65, 1023, 1024, 1025, 4097] do
    let (str, r1) := randomText r n; r := r1
    let a := str.toUTF8
    t ← checkOfBytes t a
    t ← t.check "slice long" (same (slice a 0 a.size.toUSize) str) fun _ => s!"{n}"
    for back in [1, 2, 3, 31, 32, 33] do
      if back ≤ a.size then
        t ← checkOfBytes t (a.set! (a.size - back) 0xFF)
  IO.println s!"direct tests at the bounds: {t.count - t0.count} comparisons, {t.failures - t0.failures} failures"
  return (t, r)

/-! ## The first object whose names are not seen to be distinct

`unsureObject` (`json_lib_unsure_object`) walks the index after the names of each object. Texts with many names: names from a few
letters, which repeat and share the number that `scanNames` keeps for them; names of 127 and 128 bytes, the same length beyond 126
bytes, which leave an object undecided; escapes; objects of up to 70 names, beyond the 64 that `scanNames` looks at. Then the index
with an entry changed (to a `Nat` that is not a scalar, a longer name, another kind) and the text cut, so that a name reaches
beyond it: the routine hands these to Lean. -/

/-- A name with its quotation marks. -/
def namePool : Array (Array UInt8) :=
  #["\"a\"", "\"b\"", "\"ab\"", "\"ba\"", "\"abc\"", "\"acb\"", "\"\"", "\"id\"", "\"ID\"", "\"a\\n\"", "\"\\u0061\""].map bytes ++
  #[bytes ("\"" ++ String.ofList (List.replicate 127 'a') ++ "\""), bytes ("\"" ++ String.ofList (List.replicate 128 'a') ++ "\""),
    bytes ("\"" ++ String.ofList (List.replicate 127 'a') ++ "b\""), bytes ("\"b" ++ String.ofList (List.replicate 127 'a') ++ "\""),
    bytes ("\"" ++ String.ofList (List.replicate 60 'a') ++ "\"")]

/-- A text with many names, nested up to `depth`. -/
partial def namesJson (r : Rng) (depth : Nat) : Array UInt8 × Rng := Id.run do
  let mut r := r
  let (k, r1) := r.below (if depth = 0 then 2 else 6); r := r1
  if k = 0 then return (bytes "1", r)
  if k = 1 then return (bytes "\"v\"", r)
  let (wide, r2) := r.below 6; r := r2
  let (n, r3) := r.below (if wide = 0 then 71 else 9); r := r3
  let (letters, r4) := r.below 3; r := r4
  let isArray := k = 5
  let mut out : Array UInt8 := if isArray then #[0x5B] else #[0x7B]
  for c in [0:n] do
    if c > 0 then out := out.push 0x2C
    if !isArray then
      let (m, r5) := r.below 3; r := r5
      if m = 0 then
        let (name, r6) := r.pick namePool; r := r6
        out := out ++ name
      else
        let (len, r6) := r.below (if wide = 0 then 4 else 7); r := r6
        out := out.push 0x22
        for _ in [0:len] do
          let (l, r7) := r.below (letters + 2); r := r7
          out := out.push (0x61 + l.toUInt8)
        out := out.push 0x22
      out := out.push 0x3A
    let (v, r8) := namesJson r (depth - 1); r := r8
    out := out ++ v
  out := out.push (if isArray then 0x5D else 0x7D)
  return (out, r)

/-- `unsureObject` on the index `t` of `a` from every entry and from entries far beyond. -/
def checkUnsure (t : Tally) (a : ByteArray) (tbl : Array Nat) : IO Tally := do
  let mut t := t
  for p in (List.range (tbl.size + 3)) ++ [2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 + 5] do
    t ← t.check "unsureObject" (unsureObject a tbl p == unsureRef a tbl p) fun _ => s!"{a} {tbl} {p}"
  return t

/-- The index of `a`, complete or not. -/
def tableOf (a : ByteArray) : Array Nat :=
  match indexText a with
  | .complete t => t
  | .stopped _ _ t _ => t

/-- `unsureObject` on `count` texts with many names, each also with an entry of its index changed and cut. -/
def runUnsure (t : Tally) (r : Rng) (count : Nat) : IO (Tally × Rng) := do
  let mut t := t
  let mut r := r
  for _ in [0:count] do
    let (depth, r1) := r.below 4; r := r1
    let (txt, r2) := namesJson r (depth + 1); r := r2
    let a : ByteArray := ⟨txt⟩
    let tbl := tableOf a
    t ← checkUnsure t a tbl
    -- an entry changed
    if tbl.size > 0 then
      let (q, r3) := r.below tbl.size; r := r3
      let (how, r4) := r.below 5; r := r4
      let (x, r5) := r.next; r := r5
      let e := tbl[q]!
      let e' := if how = 0 then 2 ^ 63 + x.toNat else if how = 1 then e + (x.toNat % 300) * 2 ^ 41
        else if how = 2 then (e - e % 8) + x.toNat % 8 else if how = 3 then x.toNat % 2 ^ 63 else 0
      t ← checkUnsure t a (tbl.set! q e')
    -- the text cut, the index kept
    let (cut, r6) := r.below (txt.size + 1); r := r6
    t ← checkUnsure t ⟨txt.extract 0 cut⟩ tbl
  return (t, r)

/-- `unsureObject` at the bounds: no entries, an index of entries that are not scalars, positions beyond, and an index of random
numbers. -/
def runUnsureBounds (t : Tally) (r : Rng) : IO (Tally × Rng) := do
  let mut t := t
  let mut r := r
  t ← checkUnsure t ByteArray.empty #[]
  t ← checkUnsure t ⟨bytes "{\"a\":1}"⟩ #[2 ^ 64, 2 ^ 63]
  for _ in [0:2000] do
    let (n, r1) := r.below 12; r := r1
    let mut tbl : Array Nat := #[]
    for _ in [0:n] do
      let (x, r2) := r.next; r := r2
      let (k, r3) := r.below 4; r := r3
      -- small positions and lengths, so that the entries point into the text
      tbl := tbl.push (if k = 0 then x.toNat else (x.toNat % 64) * 8 + (if k = 1 then 3 else 1) + (x.toNat / 64 % 16) * 2 ^ 41)
    let (m, r4) := r.below 80; r := r4
    let mut a : Array UInt8 := #[]
    for _ in [0:m] do
      let (x, r5) := r.next; r := r5
      a := a.push (if x % 3 = 0 then 0x22 else if x % 3 = 1 then 0x61 else x.toUInt8)
    t ← checkUnsure t ⟨a⟩ tbl
  return (t, r)

/-! ## A random differential fuzzer

`lake exe growth fuzz <seconds> <seed>` calls the routines for that long on inputs drawn from the seed, each against the same
reference as the checks above, and prints how many it made of each kind. It is deterministic for a seed (but for where the time
stops it). With the routines built under the sanitizers (`scripts/routines_sanitize.sh`) a fault in memory stops it at once. -/

/-- Random bytes: of the bytes that matter to the routines (JSON's own, digits, escapes, characters of every length, bytes that
never occur in UTF-8) or of all, at a length up to `max`. -/
def randomBytes (r : Rng) (max : Nat) : ByteArray × Rng := Id.run do
  let mut r := r
  let (n, r1) := r.below (max + 1); r := r1
  let (kind, r2) := r.below 3; r := r2
  let mut out : Array UInt8 := #[]
  while out.size < n do
    if kind = 0 then
      let (x, r3) := r.next; r := r3
      out := out.push x.toUInt8
    else
      let (k, r3) := r.below pieces.size; r := r3
      let (m, r4) := r.below (if kind = 1 then 3 else 40); r := r4
      out := out ++ Array.replicate m 0x61 ++ pieces[k]!.toArray
  return (⟨out.extract 0 n⟩, r)

/-- A position for an array of `n` bytes: mostly inside or just beyond it, sometimes anywhere below 2^64 (from 2^64 on, all in
Lean, `extractString` may run out of memory; see `runBounds`). -/
def randomPosition (r : Rng) (n : Nat) : Nat × Rng :=
  let (k, r) := r.below 16
  if k = 0 then let (x, r) := r.next; (x.toNat, r) else r.below (n + 3)

/-- The counts of the fuzzer, by routine. -/
abbrev Counts := Std.HashMap String Nat

/-- One input for one routine, chosen by `k`. -/
def fuzzOne (t : Tally) (r : Rng) (k : Nat) : IO (Tally × Rng × String) := do
  let mut r := r
  let mut t := t
  match k with
  | 0 =>
    let (a, r1) := randomBytes r 200; r := r1
    let (i, r2) := randomPosition r a.size; r := r2
    let (j, r3) := randomPosition r a.size; r := r3
    t ← t.check "fuzz slice" (same (slice a i.toUSize j.toUSize) (sliceRef a i.toUSize.toNat j.toUSize.toNat))
      fun _ => s!"{a} {i} {j}"
    let b := a.extract i j
    if h : b.IsValidUTF8 then
      t ← t.check "fuzz extractString" (same (extractString a i j h) (String.fromUTF8 b h)) fun _ => s!"{a} {i} {j}"
    return (t, r, "slice, extractString")
  | 1 =>
    let (a, r1) := randomBytes r 300; r := r1
    t ← checkOfBytes t a
    return (t, r, "ofBytes")
  | 2 =>
    let (n, r1) := r.below 40; r := r1
    let (s, r2) := randomText r n; r := r2
    let (a, r3) := randomBytes r 60; r := r3
    let (p, r4) := r.below (a.size + 1); r := r4
    let (c, r5) := r.below 3; r := r5
    -- the name itself in the array, or cut, or with a byte changed
    let a := if c = 0 then a.extract 0 p ++ s.toUTF8 ++ a.extract p a.size
      else if c = 1 then a.extract 0 p ++ (s.toUTF8.extract 0 (n / 2)) else a
    let (i, r6) := randomPosition r a.size; r := r6
    let i := if c < 2 then p else i
    let (j, r7) := r.below (s.utf8ByteSize + 2); r := r7
    t ← t.check "fuzz equalFrom" (equalFrom a i.toUSize s j == equalRef a i.toUSize.toNat s j) fun _ => s!"{a} {i} {repr s} {j}"
    return (t, r, "equalFrom")
  | 3 =>
    let (x, r1) := r.next; r := r1
    let (b, r2) := r.below 65; r := r2
    let u := x >>> b.toUInt64
    let (f, r3) := r.below 26; r := r3
    let (k, r4) := r.below 90; r := r4
    let out := String.ofList (List.replicate k 'z')
    t ← checkNumber t out u f
    return (t, r, "pushInteger, pushPoint")
  | 4 =>
    let (n, r1) := r.below 90; r := r1
    let (s, r2) := randomText r n; r := r2
    let (k, r3) := r.below 90; r := r3
    t ← checkString t (String.ofList (List.replicate k 'é')) s
    return (t, r, "pushString")
  | 5 =>
    let (c, r1) := r.below 2; r := r1
    if c = 0 then
      let (s, r2) := randomNumber r; r := r2
      t ← checkFloat t s
    else
      let (a, r2) := randomBytes r 30; r := r2
      let (i, r3) := r.below (a.size + 3); r := r3
      let (e, r4) := r.below (a.size + 3); r := r4
      t ← checkFloatAt t a i e
    return (t, r, "floatAt")
  | 6 =>
    let (x, r1) := r.next; r := r1
    let (b, r2) := r.below 80; r := r2
    let (e, r3) := r.below 800; r := r3
    t ← checkFloatOf t ((x.toNat * (if b ≥ 64 then 2 ^ 20 + 1 else 1)) >>> (b % 64)) (Int.ofNat e - 400)
    return (t, r, "floatOf")
  | 7 =>
    let (a, r1) := randomBytes r 120; r := r1
    let (i, r2) := r.below (a.size + 2); r := r2
    for esc in [false, true] do
      let ref := stringEndRef a i.toUSize esc
      t ← t.check "fuzz stringEnd" (stringEnd a i.toUSize esc == ref) fun _ => s!"{a} {i} {esc}"
      for l in levels do
        t ← t.check "fuzz stringEnd at a level" (stringEndAt l a i.toUSize esc == ref) fun _ => s!"level {l}: {a} {i} {esc}"
    return (t, r, "stringEnd")
  | 8 =>
    let (budget, r1) := r.below 40; r := r1
    let (txt, r2) := randomJson r true 0 budget; r := r2
    let (m, r3) := r.below 4; r := r3
    let mut txt := txt
    for _ in [0:m] do
      let (p, r4) := r.below (txt.size + 1); r := r4
      let (x, r5) := r.next; r := r5
      txt := if p < txt.size then txt.set! p x.toUInt8 else txt.push x.toUInt8
    let x ← checkIndex { t } ⟨txt⟩
    return (x.t, r, "indexText")
  | 10 =>
    let (t', r') ← runUnsure t r 1
    return (t', r', "unsureObject")
  | _ =>
    let (n, r1) := r.below 40; r := r1
    let mut vs : Array Json := #[]
    for _ in [0:n] do
      let (c, r2) := r.below 8; r := r2
      let (v, r3) := if c = 0 then randomTree r 2 3 else randomScalar r; r := r3
      vs := vs.push v
    let (i, r4) := r.below (n + 2); r := r4
    let (j, r5) := r.below (n + 3); r := r5
    let (bits, r6) := r.below 8; r := r6
    let (k, r7) := r.below 90; r := r7
    let ns := (List.range (n / 2)).toArray.map fun q => runStrings[(q * 13) % runStrings.size]!
    let out := String.ofList (List.replicate k 'z')
    -- the bit `bits / 2 % 2` chose the form of ECMAScript, which runs no longer have; still drawn, so that a seed gives the
    -- same inputs as before
    let (ascii, o) := (bits % 2 == 1, bits / 4 == 1)
    t ← t.check "fuzz pushRun" (same (pushRunDirect ascii o ns vs i j out) (runRef ascii o ns vs i j out))
      fun _ => s!"{ascii} {o} {i} {j}"
    t ← t.check "fuzz pushRun owned"
      (same (pushRunDirect ascii o ns vs i j (String.ofList out.toList)) (runRef ascii o ns vs i j out))
      fun _ => s!"{ascii} {o} {i} {j}"
    let (m, r8) := r.below (n + 2); r := r8
    t ← t.check "fuzz scalarEnd" (scalarEndDirect vs m i == scalarEndRef vs m i) fun _ => s!"{m} {i}"
    return (t, r, "pushRun, scalarEnd")

/-- The fuzzer: inputs for every routine in turn for `seconds`, from `seed`. -/
def fuzz (seconds seed : Nat) : IO Tally := do
  let start ← IO.monoMsNow
  let mut t : Tally := {}
  let mut r : Rng := ⟨seed.toUInt64 * 0x9E3779B97F4A7C15 + 1⟩
  let mut counts : Counts := {}
  let mut rounds := 0
  while (← IO.monoMsNow) - start < seconds * 1000 do
    for k in [0:11] do
      let (t', r', name) ← fuzzOne t r k
      t := t'; r := r'
      counts := counts.insert name (counts.getD name 0 + 1)
    rounds := rounds + 1
    if t.failures ≥ 20 then break
  let parts := counts.toList.mergeSort (fun a b => a.1 ≤ b.1) |>.map fun (n, c) => s!"{n} {c}"
  IO.println s!"fuzz (routines in C: {if inC then "on" else "off"}, seed {seed}, levels {levels}): {rounds * 11} inputs \
    ({", ".intercalate parts}), {t.count} comparisons, {t.failures} failures"
  return t

end

/-- All checks: the number of comparisons and of failures. -/
def run : IO Tally := do
  let mut t : Tally := {}
  let mut r : Rng := ⟨0x9E3779B97F4A7C15⟩
  -- integers next to 2^63, where the compiled `pushParts` (`pushPartsFast`) leaves `pushInteger` for the general cases
  for (neg, coeff, text) in [(false, 0, "0"), (true, 0, "-0"), (false, 2 ^ 63 - 1, "9223372036854775807"),
      (true, 2 ^ 63 - 1, "-9223372036854775807"), (false, 2 ^ 63, "9223372036854775808"),
      (true, 2 ^ 63, "-9223372036854775808")] do
    for js in [false, true] do
      let got := JsonLib.Internal.pushParts "é" neg coeff 0 js (some 5000)
      t ← t.check "pushParts at 2^63" (got == "é" ++ text) fun _ => s!"{neg} {coeff} {js}: {got}"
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
  -- long strings whose escapes grow the text past 64 KiB and 640 KiB, where `with_room` jumps, in the middle of the string
  for s in [String.ofList (List.replicate 40000 '"'), String.ofList (List.replicate 30000 'é'),
      String.ofList (List.replicate 70000 'a' ++ ['\n']), String.ofList (List.replicate 400000 '\x01')] do
    for out in ["", String.ofList (List.replicate 65530 'a')] do
      t ← checkString t out s
  -- floats: edge cases, every power of ten, integers and decimals half-way between two floats and their neighbours, and random
  -- numbers of every length and exponent
  let edges := ["0", "-0", "0.0", "-0.0", "0e5", "0E-5", "-0.000e+10", "0.0000000000000000000000000001", "1", "-1", "0.1", "0.2",
    "0.3", "1e22", "1e23", "1e-22", "1e-23", "9007199254740991", "9007199254740992", "9007199254740993", "9007199254740994",
    "9007199254740995", "18014398509481985", "18014398509481987", "72057594037927933", "7.2057594037927933e16",
    "123456789012345678", "1234567890123456789", "12345678901234567890", "9999999999999999999", "10000000000000000000",
    "18446744073709551615", "18446744073709551616", "0.12345678901234567890",
    "1.00000000000000011102230246251565404236316680908203125",
    "1.0000000000000002220446049250313080847263336181640625", "1.00000000000000011102230246251565404236316680908203124",
    "4.9e-324", "5e-324", "2e-324", "3e-324", "2.4703282292062327e-324", "2.4703282292062328e-324", "1e-400", "-1e-400",
    "2.2250738585072014e-308", "2.2250738585072011e-308", "2.2250738585072012e-308", "2.225073858507201e-308",
    "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308", "1.797693134862315807e308",
    "-1.7976931348623159e308",
    "1e308", "1e309", "1e400", "-1e400", "1e-292", "1e-293", "9.999999999999999e-293", "1e324", "1e-324", "1e-325",
    "1e0000001", "1e-0000000400", "1e+999999", "1e-999999", "123e0000000", "1e1000000", "0.000001e1000000",
    "8.98846567431158e307", "4.940656458412465441765687928682213723651e-324", "3.141592653589793238462643383279"]
  for s in edges do
    t ← checkFloat t s
  -- zeros in every form, and texts that are not numbers (the indexer accepts none of them, the definition is still the meaning)
  for s in ["0", "-0", "0.0", "-0.0", "0e5", "-0e5", "0E+5", "0.000e-400", "-0.000e+400", "0e0000001", "00", "-00.0", "000e1",
      "-", "", ".", "e", "0.", "0e", "-e5", ".5", "1.", "1e", "1e+", "--1", "1.2.3", "1e5e5", "0x1", " 1", "1 ", "+1"] do
    t ← checkFloat t s
  -- digits that end in 0, which `numberScan` makes with `numberTail`: fractions and digits before an exponent, short and long
  for s in ["12.50", "0.00", "-0.00", "1.0e5", "100.000", "-0.0", "0.000000000000000000", "0.0000000000000000000", "10.0",
      "1.10", "0.10", "9999.90", "1.50E3", "120.0e-5", "100.000e-3", "0.0e0", "10e3", "-10E+3", "1000e-2", "100000000000000000e1",
      "1.000000000000000000", "1.00000000000000000", "12345678901234567.0", "123456789012345678.0", "1.234567890123456780",
      "12345678901234567.80", "1234567890123456789.0", "123456789012345678e1", "1234567890123456780e2", "1.23456789012345670e9",
      "-99.990", "5.000e-1", "50.00"] do
    t ← checkFloat t s
  for _ in [0:200000] do
    let (n, r1) := r.below 30; r := r1
    let mut s := ""
    for _ in [0:n] do
      let (k, r2) := r.below 13; r := r2
      s := s.push "0123456789.e-".toList[k]!
      let (z, r3) := r.below 3; r := r3
      if z = 0 then s := s.push '0'
    t ← checkFloat t s
  for k in [0:701] do
    for m in ["1", "9", "5", "12345678901234567", "1234567890123456789", "12345678901234567891"] do
      t ← checkFloat t s!"{m}e{Int.ofNat k - 350}"
  for _ in [0:4000] do
    -- `m · 2^j` with `m` odd and of 54 binary digits is half-way between two floats; also `m / 2^k`, as decimals
    let (x, r1) := r.next; r := r1
    let m := (x >>> 10 ||| (1 : UInt64) <<< 53 ||| 1).toNat
    for j in [0:11] do
      for d in [0, 1, 2] do
        let n := m * 2 ^ j + d - 1
        if n < 10 ^ 19 then t ← checkFloat t (toString n)
    for k in [1:4] do
      let digits := toString (m * 5 ^ k)
      let cut := digits.length - k
      t ← checkFloat t (String.ofList (digits.toList.take cut) ++ "." ++ String.ofList (digits.toList.drop cut))
  for _ in [0:1000000] do
    let (s, r1) := randomNumber r; r := r1
    t ← checkFloat t s
  -- `floatOf` on its parts: coefficients of every size up to beyond 2^64 at every exponent in and beyond the tables, half-way cases
  -- and their neighbours, and random coefficients and exponents
  let coeffs : List Nat := [0, 1, 2, 5, 9, 10, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 54 + 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1,
    2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 18 + 1, 10 ^ 19 - 1, 10 ^ 19 + 1, 10 ^ 20 - 1, 12345678901234567, 1234567890123456789,
    17976931348623157, 17976931348623158, 17976931348623159, 49406564584124654, 24703282292062327, 24703282292062328,
    22250738585072014, 22250738585072011, 9007199254740993, 72057594037927933, 4503599627370497]
  for c in coeffs do
    for k in [0:761] do
      t ← checkFloatOf t c (Int.ofNat k - 380)
    for x in [(-1000000 : Int), -100000, -2147483649, -2147483648, 2147483647, 2147483648, 1000000, 9223372036854775807] do
      t ← checkFloatOf t c x
  for _ in [0:4000] do
    let (x, r1) := r.next; r := r1
    let m := (x >>> 10 ||| (1 : UInt64) <<< 53 ||| 1).toNat
    for j in [0:11] do
      for d in [0, 1, 2] do
        t ← checkFloatOf t (m * 2 ^ j + d - 1) 0
    for k in [1:4] do
      t ← checkFloatOf t (m * 5 ^ k) (-(k : Int))
      t ← checkFloatOf t (m * 5 ^ k + 1) (-(k : Int))
  for _ in [0:1000000] do
    let (x, r1) := r.next; r := r1
    let (b, r2) := r.below 65; r := r2
    let (e, r3) := r.below 700; r := r3
    t ← checkFloatOf t (x >>> b.toUInt64).toNat (Int.ofNat e - 350)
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
  -- runs of scalars in the writer
  let (t', r') ← runWriter t r
  t := t'; r := r'
  -- the first object whose names are not seen to be distinct
  let (t', r') ← runUnsure t r 4000
  t := t'; r := r'
  let (t', r') ← runUnsureBounds t r
  t := t'; r := r'
  -- the bounds that the checks above do not reach
  let (t', r') ← runBounds t r
  t := t'; r := r'
  -- the routines with vector instructions
  let (x, se, ob) ← runVectors r
  IO.println s!"routines with vector instructions, at the levels {levels}: indexText {x.t.count} comparisons ({x.json} texts JSON, \
    {x.other} not), stringEnd {se.count}, ofBytes {ob.count}; {x.t.failures + se.failures + ob.failures} failures"
  return ((t.merge x.t).merge se).merge ob

end Routines
