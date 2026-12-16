/-
# What particular sequences of bytes say

The examples of `JsonSpec.Tests.Values` give the values of texts, written as strings. Here the texts are
written as bytes, with the value beside them, so that the encoding in UTF-8 (the 8-bit Unicode
Transformation Format) is tested as well: characters of one to four bytes, the first and the last
character of each length, the sequences next to them that are invalid, and the byte order mark.

The byte `22` is the quotation mark, `5B` and `5D` are the square brackets, `7B` and `7D` the curly
ones. The lines have one of these forms, all without limits on numbers:

* `bytes ⟹ value`: the bytes are a JSON text, and every policy gives it this value and no other.
* `SaysBytes bytes content`: the bytes say this content, and nothing else.
* `NotJsonBytes bytes`: the bytes are not a JSON text.
* `IgnoringMark bytes content`: a parser that ignores a byte order mark reads this content, and nothing
  else.

Each is proved by evaluating the checker in the kernel, which is sound and complete
(`JsonSpec.BytesProperties`).
-/
module

public import JsonSpec.BytesProperties
public import JsonSpec.Tests.Values

@[expose] public section

namespace JsonSpec.Tests.ByteValues

open Values (int str arr obj)

/-! ## Notation -/

/-- The bytes say `c`, and nothing else. -/
def SaysBytes (bs : List UInt8) (c : Content) : Prop := ∀ c', JsonBytes Limits.none bs c' ↔ c' = c

/-- The bytes have the value `v` under every policy, and no other. -/
def Denotes (bs : List UInt8) (v : Value) : Prop := ∀ p v', HasValueBytes p Limits.none bs v' ↔ v' = v

@[inherit_doc] scoped infix:50 " ⟹ " => Denotes

/-- The bytes are not a JSON text. -/
abbrev NotJsonBytes (bs : List UInt8) : Prop := ¬ IsJsonBytes Limits.none bs

/-- A parser that ignores a byte order mark reads `c`, and nothing else. -/
def IgnoringMark (bs : List UInt8) (c : Content) : Prop :=
  ∀ c', JsonBytesIgnoringMark Limits.none bs c' ↔ c' = c

theorem says {bs : List UInt8} {c : Content} (h : checkBytes Limits.none bs = some c) :
    SaysBytes bs c := fun _ =>
  ⟨fun h' => h'.unique (checkBytes_iff.mp h), fun e => e ▸ checkBytes_iff.mp h⟩

theorem denotes {bs : List UInt8} {v : Value} (h : evaluateBytes .strict Limits.none bs = some v) :
    bs ⟹ v := fun p _ =>
  have hv := StrictBytes.hasValueBytes (evaluateBytes_iff.mp h) p
  ⟨fun h' => h'.unique hv, fun e => e ▸ hv⟩

theorem ignoringMark {bs : List UInt8} {c : Content}
    (h : checkBytesIgnoringMark Limits.none bs = some c) : IgnoringMark bs c := fun _ =>
  ⟨fun h' => h'.unique (checkBytesIgnoringMark_iff.mp h), fun e => e ▸ checkBytesIgnoringMark_iff.mp h⟩

/-- A string of one character, given by its number. -/
abbrev chr (n : Nat) : Value := str [Char.ofNat n]

/-! ## Characters of one to four bytes -/

example : [0x5B, 0x31, 0x2C, 0x20, 0x32, 0x5D] ⟹ arr [int 1, int 2] := denotes rfl -- `[1, 2]`
example : [0x22, 0x41, 0x22] ⟹ str ['A'] := denotes rfl
example : [0x22, 0xC3, 0xA9, 0x22] ⟹ str ['é'] := denotes rfl
example : [0x22, 0xE2, 0x82, 0xAC, 0x22] ⟹ str ['€'] := denotes rfl
example : [0x22, 0xF0, 0x9D, 0x84, 0x9E, 0x22] ⟹ str ['𝄞'] := denotes rfl -- the G clef of §7
example : [0x7B, 0x22, 0xC3, 0xA9, 0x22, 0x3A, 0x22, 0xE6, 0x97, 0xA5, 0x22, 0x7D] ⟹
    obj [(['é'], str ['日'])] := denotes rfl -- `{"é":"日"}`

-- The examples of RFC 3629 §7, between quotation marks.
example : [0x22, 0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E, 0x22] ⟹
    str ['A', '≢', 'Α', '.'] := denotes rfl
example : [0x22, 0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4, 0x22] ⟹
    str ['한', '국', '어'] := denotes rfl
example : [0x22, 0xE6, 0x97, 0xA5, 0xE6, 0x9C, 0xAC, 0xE8, 0xAA, 0x9E, 0x22] ⟹
    str ['日', '本', '語'] := denotes rfl
-- The last is preceded there by a byte order mark, which between quotation marks is a character.
example : [0x22, 0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4, 0x22] ⟹
    str [Char.ofNat 0xFEFF, Char.ofNat 0x233B4] := denotes rfl
example : [0x22, 0xF0, 0xA3, 0x8E, 0xB4, 0x22] ⟹ chr 0x233B4 := denotes rfl

/-! ## The first and the last character of each length -/

example : utf8 (Char.ofNat 0x00) = [0x00] := rfl -- must be escaped in a string, see below
example : [0x22, 0x20, 0x22] ⟹ chr 0x20 := denotes rfl -- the first that need not be escaped
example : [0x22, 0x7F, 0x22] ⟹ chr 0x7F := denotes rfl
example : [0x22, 0xC2, 0x80, 0x22] ⟹ chr 0x80 := denotes rfl
example : [0x22, 0xDF, 0xBF, 0x22] ⟹ chr 0x7FF := denotes rfl
example : [0x22, 0xE0, 0xA0, 0x80, 0x22] ⟹ chr 0x800 := denotes rfl
example : [0x22, 0xED, 0x9F, 0xBF, 0x22] ⟹ chr 0xD7FF := denotes rfl -- the last before the surrogates
example : [0x22, 0xEE, 0x80, 0x80, 0x22] ⟹ chr 0xE000 := denotes rfl -- the first after them
example : [0x22, 0xEF, 0xBF, 0xBF, 0x22] ⟹ chr 0xFFFF := denotes rfl
example : [0x22, 0xF0, 0x90, 0x80, 0x80, 0x22] ⟹ chr 0x10000 := denotes rfl
example : [0x22, 0xF4, 0x8F, 0xBF, 0xBF, 0x22] ⟹ chr 0x10FFFF := denotes rfl

/-! ## Invalid sequences -/

-- Overlong forms: the last of each length, and U+0000 in two bytes, the example of RFC 3629 §3.
example : NotJsonBytes [0x22, 0xC0, 0x80, 0x22] := by decide
example : NotJsonBytes [0x22, 0xC1, 0xBF, 0x22] := by decide
example : NotJsonBytes [0x22, 0xE0, 0x9F, 0xBF, 0x22] := by decide
example : NotJsonBytes [0x22, 0xF0, 0x8F, 0xBF, 0xBF, 0x22] := by decide
-- An overlong quotation mark does not end a string, nor is an overlong bracket a bracket.
example : NotJsonBytes [0x22, 0xC0, 0xA2] := by decide
example : NotJsonBytes [0xC1, 0x9B, 0xC1, 0x9D] := by decide
-- The first and the last surrogate, and the pair of the example of RFC 3629 §3.
example : NotJsonBytes [0x22, 0xED, 0xA0, 0x80, 0x22] := by decide
example : NotJsonBytes [0x22, 0xED, 0xBF, 0xBF, 0x22] := by decide
example : NotJsonBytes [0x22, 0xED, 0xA1, 0x8C, 0xED, 0xBE, 0xB4, 0x22] := by decide
-- The escape of a surrogate is another matter: `"\uD800"` is a JSON text and says a lone surrogate.
example : SaysBytes [0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22] (.string [0xD800]) := says rfl
-- The number `110000`, and bytes that occur nowhere in UTF-8.
example : NotJsonBytes [0x22, 0xF4, 0x90, 0x80, 0x80, 0x22] := by decide
example : NotJsonBytes [0x22, 0xF5, 0x80, 0x80, 0x80, 0x22] := by decide
example : NotJsonBytes [0x22, 0xFF, 0x22] := by decide
-- Truncated characters, inside a string and at the end of the input, and a byte `10xxxxxx` alone.
example : NotJsonBytes [0x22, 0xC3, 0x22] := by decide
example : NotJsonBytes [0x22, 0xE2, 0x82, 0x22] := by decide
example : NotJsonBytes [0x22, 0xF0, 0x9D, 0x84, 0x22] := by decide
example : NotJsonBytes [0x22, 0x41, 0x22, 0xE2, 0x82] := by decide
example : NotJsonBytes [0x22, 0x80, 0x22] := by decide

/-! ## Valid UTF-8 that is not a JSON text -/

example : NotJsonBytes [] := by decide
example : NotJsonBytes [0x22, 0x00, 0x22] := by decide -- a control character must be escaped
example : NotJsonBytes [0xC2, 0xA0, 0x31] := by decide -- U+00A0, no-break space, is not whitespace
-- `1` in UTF-16 (the 16-bit Unicode Transformation Format), in either byte order.
example : NotJsonBytes [0x31, 0x00] := by decide
example : NotJsonBytes [0x00, 0x31] := by decide

/-! ## The byte order mark -/

example : NotJsonBytes [0xEF, 0xBB, 0xBF, 0x7B, 0x7D] := by decide
example : IgnoringMark [0xEF, 0xBB, 0xBF, 0x7B, 0x7D] (.object []) := ignoringMark rfl
example : IgnoringMark [0x7B, 0x7D] (.object []) := ignoringMark rfl
-- Two marks, a mark after whitespace, at the end, alone, or incomplete, are not ignored.
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF, 0x7B, 0x7D] c := by
  decide
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0x20, 0xEF, 0xBB, 0xBF, 0x7B, 0x7D] c := by decide
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0x7B, 0x7D, 0xEF, 0xBB, 0xBF] c := by decide
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0xEF, 0xBB, 0xBF] c := by decide
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0xEF, 0xBB, 0x7B, 0x7D] c := by decide
-- The mark of UTF-16, in either byte order, is not ignored either.
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0xFE, 0xFF, 0x7B, 0x7D] c := by decide
example : ¬ ∃ c, JsonBytesIgnoringMark .none [0xFF, 0xFE, 0x7B, 0x7D] c := by decide
-- Inside a string U+FEFF is a character like any other.
example : [0x22, 0xEF, 0xBB, 0xBF, 0x22] ⟹ str ['\uFEFF'] := denotes rfl

end JsonSpec.Tests.ByteValues
