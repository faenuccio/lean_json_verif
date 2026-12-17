/-
# Writing a tree

Everything is appended to one string. `writeFrom` goes through the tree with a stack of the open arrays and
objects, so nesting is limited by memory only. The whitespace between the parts is a parameter (`Space`).
-/
module

public import JsonLib.Internal.Digits
public import JsonLib.Types

@[expose] public section

namespace JsonLib.Internal

/-! ## Strings -/

/-- A byte of a string that is copied. From 0x80 on it belongs to a longer character. -/
@[inline] def isCopied (ascii : Bool) (b : UInt8) : Bool :=
  0x20 ≤ b && b != 0x22 && b != 0x5C && (!ascii || b < 0x80)

/-- All bytes from `i` on are copied. -/
def allCopied (ascii : Bool) (s : @& String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then isCopied ascii (s.getUTF8Byte ⟨i⟩ h) && allCopied ascii s (i + 1) else true
termination_by s.utf8ByteSize - i

/-- The escape `\uXXXX` of a code unit. -/
def pushUnit (out : String) (n : Nat) : String :=
  ((((out ++ "\\u").push (Nat.digitChar (n / 4096))).push (Nat.digitChar (n / 256 % 16))).push
    (Nat.digitChar (n / 16 % 16))).push (Nat.digitChar (n % 16))

/-- One character of a string. -/
def pushEscaped (ascii : Bool) (out : String) (c : Char) : String :=
  let n := c.toNat
  if c = '"' then out ++ "\\\""
  else if c = '\\' then out ++ "\\\\"
  else if 0x20 ≤ n then
    if ascii && 0x80 ≤ n then
      if n < 0x10000 then pushUnit out n
      else pushUnit (pushUnit out (0xD800 + (n - 0x10000) / 0x400)) (0xDC00 + (n - 0x10000) % 0x400)
    else out.push c
  else if c = '\n' then out ++ "\\n"
  else if c = '\t' then out ++ "\\t"
  else if c = '\r' then out ++ "\\r"
  else if c = '\x08' then out ++ "\\b"
  else if c = '\x0c' then out ++ "\\f"
  else pushUnit out n

/-- A string with its quotation marks; it is copied as a whole if nothing in it needs an escape. -/
def pushString (ascii : Bool) (out : String) (s : String) : String :=
  let out := out.push '"'
  let out := if allCopied ascii s 0 then out ++ s else s.foldl (pushEscaped ascii) out
  out.push '"'

/-! ## Numbers -/

/-- Append `n` times `c`. -/
def pushMany (c : Char) : (n : Nat) → (out : String) → String
  | 0, out => out
  | n + 1, out => pushMany c n (out.push c)

/-- `n` with exactly `w` digits, where `n < 10^w`, and `ps` are the powers `10^(w/2)`, …, `10^18`. -/
def pushPadded (out : String) (n : Nat) : List Nat → String
  | [] => let s := n.repr; pushMany '0' (18 - s.utf8ByteSize) out ++ s
  | p :: ps => pushPadded (pushPadded out (n / p) ps) (n % p) ps

/-- `n` without leading zeros; `ps` as in `pushPadded`. -/
def pushHalves (out : String) (n : Nat) : List Nat → String
  | [] => out ++ n.repr
  | p :: ps => if n < p then pushHalves out n ps else pushPadded (pushHalves out (n / p) ps) (n % p) ps

/-- The decimal digits of `n`, by halves from 2^64 on. `n` has at most `n.log2 / 3 + 1`. -/
def decimalDigits (n : Nat) : String :=
  if n < 18446744073709551616 then n.repr
  else pushHalves "" n (powers (log2 n / 3 + 1) 18 (10 ^ 18) [] (log2 n)).1

/-- `c · 10^(-f)`, with exactly `f` digits after the point; `c` alone if `f` is 0. -/
def pushFixed (out : String) (c f : Nat) : String :=
  if f = 0 then out ++ decimalDigits c
  else
    let p := pow10 f
    let s := decimalDigits (c % p)
    pushMany '0' (f - s.utf8ByteSize) ((out ++ decimalDigits (c / p)).push '.') ++ s

/-- `c · 10^x` with one digit before the point: `d.ddde±y`. -/
def pushScientific (out : String) (c : Nat) (x : Int) : String :=
  let k := (decimalDigits c).utf8ByteSize - 1
  let y := x + k
  ((pushFixed out c k) ++ (if y < 0 then "e-" else "e+")) ++ decimalDigits y.natAbs

/-- The number `c · 10^(-f)` is less than `10^(-6)`. No large power is computed. -/
def isTiny (c f : Nat) : Bool :=
  6 < f && if f ≤ 256 then c < pow10 (f - 6) else log2 c < f - 6 || c < 10 ^ (f - 6)

/-- A number, in a form that depends on the number only: with all its digits, unless this takes more than 20
zeros at the end or it is less than `10^(-6)`. If `js`, then as ECMAScript writes it: with an exponent also if there are
more than 21 digits before the point. -/
def pushNumber (out : String) (n : @& JsonNumber) (js : Bool := false) : String :=
  let out := if n.neg then out.push '-' else out
  if 0 ≤ n.exp then
    if n.exp ≤ 20 ∧ (js = false ∨ (decimalDigits n.coeff).utf8ByteSize + n.exp.toNat ≤ 21) then
      pushMany '0' n.exp.toNat (out ++ decimalDigits n.coeff)
    else pushScientific out n.coeff n.exp
  else if isTiny n.coeff n.exp.natAbs then pushScientific out n.coeff n.exp
  else pushFixed out n.coeff n.exp.natAbs

/-! ## Arrays and objects -/

/-- The whitespace that is inserted, and the form of numbers. The numbers are depths: that of the elements for `first`, `next`, and that of
the array or object itself for `last`. An array or object without elements is written as `[]` or `{}`. -/
structure Space where
  /-- before the first element or member -/
  first : Nat → String
  /-- after each comma -/
  next : Nat → String
  /-- before the closing bracket -/
  last : Nat → String
  /-- after a colon -/
  colon : String
  /-- Numbers are written as by ECMAScript (`pushNumber`). -/
  js : Bool := false

/-- The arrays and objects around the innermost one, and how many of their elements are written. -/
inductive Around where
  | nil
  | cons (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (rest : Around)

/-- What remains to be written. -/
noncomputable def Around.remaining : Around → Nat
  | .nil => 0
  | .cons _ _ vs i rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

/-- A value that is not an array or object. -/
@[inline] def pushScalar (ascii js : Bool) (out : String) : Json → String
  | .null => out ++ "null"
  | .bool true => out ++ "true"
  | .bool false => out ++ "false"
  | .num n => pushNumber out n js
  | .str s => pushString ascii out s
  | _ => out

theorem sizeOf_drop {vs : Array Json} {i : Nat} (h : i < vs.size) :
    sizeOf (vs.toList.drop i) = 1 + sizeOf vs[i] + sizeOf (vs.toList.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

/-- Write the elements `i`, `i + 1`, … of the array, or the members of the object, then what is around it. Members are
the pairs of names and values at equal positions. `flush` may take the text written so far away. -/
@[specialize] def writeFrom {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (depth : Nat) (rest : Around)
    (out : String) : m String := do
  let out ← flush out
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    let out := if i = 0 then out ++ sp.first depth else out.push ',' ++ sp.next depth
    let out := if isObject then (pushString ascii out (names.getD i "")).push ':' ++ sp.colon else out
    match _ : values[i] with
    | .arr es =>
      writeFrom flush sp ascii false #[] es 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '[')
    | .obj ns vs =>
      writeFrom flush sp ascii true ns.keys vs 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '{')
    | v => writeFrom flush sp ascii isObject names values (i + 1) depth rest (pushScalar ascii sp.js out v)
  else
    let out := if i = 0 then out else out ++ sp.last (depth - 1)
    let out := out.push (if isObject then '}' else ']')
    match rest with
    | .nil => return out
    | .cons o ns vs i rest => writeFrom flush sp ascii o ns vs i (depth - 1) rest out
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Around.remaining, List.drop_zero]
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    omega
  · omega

/-- Append a value. -/
@[specialize] def writeValue {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (j : Json) (out : String) : m String :=
  match j with
  | .arr es => writeFrom flush sp ascii false #[] es 0 1 .nil (out.push '[')
  | .obj ns vs => writeFrom flush sp ascii true ns.keys vs 0 1 .nil (out.push '{')
  | j => pure (pushScalar ascii sp.js out j)

end JsonLib.Internal
