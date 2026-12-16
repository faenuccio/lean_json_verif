/-
# Strings of the text

A string lies between the positions `i` and `e` of its first byte and of its closing quotation mark.
Without escapes it is copied as a whole. With escapes the pieces between them are copied and each escape
is decoded. A text that has been indexed is correct, so no function here reports an error in it; what they
return for another text does not matter.
-/
module

public import JsonLibNew.Internal.Scan

@[expose] public section

namespace JsonLib.Internal

/-- The byte at `i`, 0 after the end. -/
@[inline] def byteAt (a : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then a.uget i (lt_size h) else 0

/-- The bytes from `i` to `j` as a string; empty if they are not valid UTF-8. -/
@[inline] def slice (a : @& ByteArray) (i j : USize) : String :=
  let b := a.extract i.toNat j.toNat
  if h : b.validateUTF8 then String.fromUTF8 b (by simpa using h) else ""

/-- The first `\` from `i`, or `e`. -/
def escapeStart (a : @& ByteArray) (i e : USize) : USize :=
  if h : i < a.usize then
    if i < e then if a.uget i (lt_size h) = 0x5C then i else escapeStart a (i + 1) e else e
  else e
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

@[inline] def hexValue (b : UInt8) : UInt16 :=
  if b ≤ 0x39 then (b - 0x30).toUInt16 else ((b ||| 0x20) - 0x57).toUInt16

/-- Four hexadecimal digits. -/
@[inline] def hex4 (a : @& ByteArray) (i : USize) : UInt16 :=
  ((hexValue (byteAt a i) * 16 + hexValue (byteAt a (i + 1))) * 16 + hexValue (byteAt a (i + 2))) * 16 +
    hexValue (byteAt a (i + 3))

/-- The character for `\b`, where `b` is not `u`. -/
@[inline] def simpleEscape (b : UInt8) : Char :=
  if b = 0x6E then '\n' else if b = 0x74 then '\t' else if b = 0x72 then '\r'
  else if b = 0x62 then '\x08' else if b = 0x66 then '\x0c' else Char.ofUInt8 b

@[inline] def isHigh (u : UInt16) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF
@[inline] def isLow (u : UInt16) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- What an escape stands for. -/
inductive Escaped where
  | char (c : Char)
  | lone (u : UInt16)

/-- The escape at `i`, where `\` stands, and the position after it. A pair of surrogates is one
escape. -/
@[inline] def escapeAt (a : @& ByteArray) (i : USize) : Escaped × USize :=
  let b := byteAt a (i + 1)
  if b = 0x75 then
    let u := hex4 a (i + 2)
    if isHigh u then
      if byteAt a (i + 6) = 0x5C ∧ byteAt a (i + 7) = 0x75 ∧ isLow (hex4 a (i + 8)) then
        let v := hex4 a (i + 8)
        (.char (Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + (v.toNat - 0xDC00))), i + 12)
      else (.lone u, i + 6)
    else if isLow u then (.lone u, i + 6)
    else (.char (Char.ofNat u.toNat), i + 6)
  else (.char (simpleEscape b), i + 2)

/-- Decode from `i` to `e`, after `acc`. A lone surrogate is replaced by U+FFFD or gives `none`. -/
def decodeFrom (a : @& ByteArray) (replace : Bool) (i e : USize) (acc : String) : Option String :=
  let j := escapeStart a i e
  let acc := if i < j then acc ++ slice a i j else acc
  if j < e then
    let (x, k) := escapeAt a j
    if _ : i < k ∧ i < a.usize then
      match x with
      | .char c => decodeFrom a replace k e (acc.push c)
      | .lone _ => if replace then decodeFrom a replace k e (acc.push '�') else none
    else none
  else some acc
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < k ∧ i < a.usize := by assumption
    exact Nat.sub_lt_sub_left (lt_size h.2) (USize.lt_iff_toNat_lt.1 h.1)

/-- The string with the second number `v` of its entry, from position `i`. -/
@[inline] def string? (a : @& ByteArray) (replace : Bool) (i : USize) (v : Nat) : Option String :=
  let e := (v / 2 - 1).toUSize
  if v % 2 = 0 then some (slice a i e) else decodeFrom a replace i e ""

/-- Append the code units of a character. -/
@[inline] def pushUnits (acc : Array UInt16) (c : Char) : Array UInt16 :=
  let n := c.toNat
  if n < 0x10000 then acc.push n.toUInt16
  else (acc.push (0xD800 + (n - 0x10000) / 0x400).toUInt16).push (0xDC00 + (n - 0x10000) % 0x400).toUInt16

/-- The code units from `i` to `e`, after `acc`. -/
def unitsFrom (a : @& ByteArray) (i e : USize) (acc : Array UInt16) : Array UInt16 :=
  let j := escapeStart a i e
  let acc := (slice a i j).toList.foldl pushUnits acc
  if j < e then
    let (x, k) := escapeAt a j
    if _ : i < k ∧ i < a.usize then
      match x with
      | .char c => unitsFrom a k e (pushUnits acc c)
      | .lone u => unitsFrom a k e (acc.push u)
    else acc
  else acc
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < k ∧ i < a.usize := by assumption
    exact Nat.sub_lt_sub_left (lt_size h.2) (USize.lt_iff_toNat_lt.1 h.1)

/-- The first lone surrogate from `i` to `e`, with the position of its escape. -/
def loneFrom (a : @& ByteArray) (i e : USize) : Option (USize × UInt16) :=
  let j := escapeStart a i e
  if j < e then
    let (x, k) := escapeAt a j
    if _ : i < k ∧ i < a.usize then
      match x with
      | .char _ => loneFrom a k e
      | .lone u => some (j, u)
    else none
  else none
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < k ∧ i < a.usize := by assumption
    exact Nat.sub_lt_sub_left (lt_size h.2) (USize.lt_iff_toNat_lt.1 h.1)

/-- The bytes from `i` are those of `s` from `j`. -/
def equalFrom (a : @& ByteArray) (i : USize) (s : @& String) (j : Nat) : Bool :=
  if h : j < s.utf8ByteSize then
    byteAt a i == s.getUTF8Byte ⟨j⟩ h && equalFrom a (i + 1) s (j + 1)
  else true
termination_by s.utf8ByteSize - j

/-- The string at `i` with the second number `v` is `s`. Without escapes it is compared in place. -/
@[inline] def stringIs (a : @& ByteArray) (replace : Bool) (i : USize) (v : Nat) (s : @& String) : Bool :=
  if v % 2 = 0 then v / 2 - 1 - i.toNat == s.utf8ByteSize && equalFrom a i s 0
  else decodeFrom a replace i (v / 2 - 1).toUSize "" == some s

end JsonLib.Internal
