/-
# The string printer writes a `string` production

The printer of `JsonLib` writes a string `s` as `renderString s acc`, which appends to
the accumulator `acc` a quotation mark, the escaped text of `s`, and a closing quotation mark.
The escaped text is computed by `escape`, which has a fast path and a slow path: `needEscape`
scans the UTF-8 (Unicode Transformation Format, 8-bit) bytes of `s` and looks each one up in
`escapeTable`; when no byte is flagged, `s` is appended as it is, otherwise `s` is folded with
`escapeAux`, which escapes `"`, `\`, line feed and carriage return by their two-character
escapes, writes the other control characters (below U+0020) as `\uXXXX` escapes, and copies every
other character.

This file proves that the text written by `renderString` is a `string` production of the strict
grammar of RFC 8259 (`StringText .strict`, see `JsonSpec.Chars`) denoting `s.toList`
(`renderString_stringText`), and gives the exact text (`toList_renderString`).

The proof has two halves.

* The slow path. `escapeChar c` is the text that `escapeAux` appends for one character `c`
  (`toList_escapeAux`); it is one `char` production denoting `c` (`escapeChar_charsText`).
  Folding over the characters concatenates these texts (`toList_foldl_escapeAux`,
  `escapeList_charsText`).
* The fast path. When `needEscape s = false`, every character of `s` is `unescaped`
  (`isUnescaped_of_needEscape_eq_false`): a character that is not `unescaped` lies below
  U+0080, so its UTF-8 encoding is the single byte of its code, and `escapeTable` flags these
  bytes (`escapeTable_get_ne_zero`). The table flags no byte from `0x80` on, so a string with
  other characters from U+0080 on also takes the fast path; this is sound because such characters
  are `unescaped`, and `escapeAux` copies them (`escapeChar_eq_singleton`). Hence the two paths
  agree (`escape_eq_foldl`), and everything downstream uses only the fold.

Note that the escaped text may contain the character `"` itself, inside the escape `\"`; only
the grammar, not the absence of `"`, delimits the string.
-/
module

public import JsonLib.Printer
public import JsonSpec.Chars
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib.Json

/-! ## The slow path: `escapeAux` -/

/-- The text that `escapeAux` appends for the character `c` (see `toList_escapeAux`). -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\x0d' then ['\\', 'r']
  else if 0x20 ≤ c.toNat then [c]
  else
    let n := c.toNat
    ['\\', 'u', Nat.digitChar (n / 4096), Nat.digitChar ((n % 4096) / 256),
      Nat.digitChar ((n % 256) / 16), Nat.digitChar (n % 16)]

/-- Every scalar value is at most `0x10FFFF`. -/
theorem Char.toNat_le (c : Char) : c.toNat ≤ 0x10ffff := by
  have := c.valid
  simp [UInt32.isValidChar, Nat.isValidChar] at this
  omega

/-- The upper bound tested by `escapeAux` is redundant (as its comment says). -/
theorem le_val_and_val_le_iff (c : Char) :
    (0x0020 ≤ c.val ∧ c.val ≤ 0x10ffff) ↔ 0x20 ≤ c.toNat := by
  have := Char.toNat_le c
  rw [UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  simp only [UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Char.toNat] at this ⊢
  omega

theorem toList_escapeAux (acc : String) (c : Char) :
    (escapeAux acc c).toList = acc.toList ++ escapeChar c := by
  unfold escapeAux escapeChar
  simp only [le_val_and_val_le_iff]
  by_cases hq : c = '"'
  · simp [hq, String.toList_append]
  by_cases hbs : c = '\\'
  · simp [hbs, String.toList_append]
  by_cases hn : c = '\n'
  · simp [hn, String.toList_append]
  by_cases hr : c = '\x0d'
  · simp [hr, String.toList_append]
  by_cases hge : 0x20 ≤ c.toNat
  · simp [hq, hbs, hn, hr, hge, String.toList_push]
  · simp [hq, hbs, hn, hr, hge, String.toList_append, String.toList_push]

/-- `Nat.digitChar` of a value below `16` is a hexadecimal digit of that value. -/
theorem digitChar_hexDig (d : Nat) (hd : d < 16) :
    IsHexDig (Nat.digitChar d) ∧ hexVal (Nat.digitChar d) = d := by
  revert d; decide

/-- The text of a control character other than line feed and carriage return is a `\uXXXX`
escape whose value is the code of the character. -/
theorem uEscape_escapeChar (c : Char) (h : c.toNat < 0x20) (hn : c ≠ '\n') (hr : c ≠ '\x0d') :
    UEscape (escapeChar c) c.toNat := by
  have h1 : c.toNat / 4096 < 16 := by omega
  have h2 : (c.toNat % 4096) / 256 < 16 := by omega
  have h3 : (c.toNat % 256) / 16 < 16 := by omega
  have h4 : c.toNat % 16 < 16 := by omega
  obtain ⟨ha, ha'⟩ := digitChar_hexDig _ h1
  obtain ⟨hb, hb'⟩ := digitChar_hexDig _ h2
  obtain ⟨hc, hc'⟩ := digitChar_hexDig _ h3
  obtain ⟨hd, hd'⟩ := digitChar_hexDig _ h4
  have hq : c ≠ '"' := by rintro rfl; simp at h
  have hbs : c ≠ '\\' := by rintro rfl; simp at h
  have hge : ¬ 0x20 ≤ c.toNat := by omega
  refine ⟨_, _, _, _, ?_, ha, hb, hc, hd, ?_⟩
  · simp [escapeChar, hq, hbs, hn, hr, hge]
  · rw [hex4, ha', hb', hc', hd']; omega

/-- The text of an `unescaped` character is the character itself. -/
theorem escapeChar_eq_singleton {c : Char} (h : IsUnescaped c) : escapeChar c = [c] := by
  obtain ⟨hge, hq, hbs⟩ := h
  have hn : c ≠ '\n' := by rintro rfl; simp at hge
  have hr : c ≠ '\x0d' := by rintro rfl; simp at hge
  simp [escapeChar, hq, hbs, hn, hr, hge]

/-- The text of one character is one `char` production (strict mode) denoting it. -/
theorem escapeChar_charsText (c : Char) {cs t : List Char} (h : CharsText .strict cs t) :
    CharsText .strict (escapeChar c ++ cs) (c :: t) := by
  by_cases hq : c = '"'
  · subst hq; exact .escape (e := '"') (by decide) h
  by_cases hbs : c = '\\'
  · subst hbs; exact .escape (e := '\\') (by decide) h
  by_cases hn : c = '\n'
  · subst hn; exact .escape (e := 'n') (by decide) h
  by_cases hr : c = '\x0d'
  · subst hr; exact .escape (e := 'r') (by decide) h
  by_cases hge : 0x20 ≤ c.toNat
  · rw [escapeChar_eq_singleton ⟨hge, hq, hbs⟩]
    exact .unescaped ⟨hge, hq, hbs⟩ h
  · have hu := uEscape_escapeChar c (by omega) hn hr
    have hs : ¬ IsSurrogate c.toNat := by simp [IsSurrogate]; omega
    have := CharsText.unicode (m := .strict) hu hs h
    rwa [Char.ofNat_toNat] at this

/-- `escapeAux` appends a text `u` that extends any sequence of `char` productions by one
denoting `c`. -/
theorem escapeAux_charsText (acc : String) (c : Char) :
    ∃ u, (escapeAux acc c).toList = acc.toList ++ u ∧
      ∀ cs t, CharsText .strict cs t → CharsText .strict (u ++ cs) (c :: t) :=
  ⟨escapeChar c, toList_escapeAux acc c, fun _ _ h => escapeChar_charsText c h⟩

/-- The escaped text of a list of characters. -/
def escapeList (l : List Char) : List Char := l.flatMap escapeChar

@[simp] theorem escapeList_nil : escapeList [] = [] := rfl

@[simp] theorem escapeList_cons (c : Char) (l : List Char) :
    escapeList (c :: l) = escapeChar c ++ escapeList l := rfl

theorem toList_foldl_escapeAux (l : List Char) (acc : String) :
    (l.foldl escapeAux acc).toList = acc.toList ++ escapeList l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp [List.foldl_cons, ih, toList_escapeAux]

/-- The escaped text of `l` is a sequence of `char` productions (strict mode) denoting `l`. -/
theorem escapeList_charsText (l : List Char) : CharsText .strict (escapeList l) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact escapeChar_charsText c ih

/-- The fold with `escapeAux` writes, after the accumulator, a sequence of `char` productions
denoting `s`. -/
theorem foldl_escapeAux_charsText (s acc : String) :
    ∃ body, (s.foldl escapeAux acc).toList = acc.toList ++ body ∧
      CharsText .strict body s.toList :=
  ⟨escapeList s.toList, by rw [String.foldl_eq_foldl_toList, toList_foldl_escapeAux],
    escapeList_charsText s.toList⟩

/-- When every character is `unescaped`, escaping changes nothing. -/
theorem escapeList_eq_self {l : List Char} (h : ∀ c ∈ l, IsUnescaped c) : escapeList l = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [escapeList_cons, escapeChar_eq_singleton (h c (List.mem_cons_self ..)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    rfl

/-! ## The fast path: `needEscape` -/

/-- The control characters are flagged in `escapeTable`. -/
theorem escapeTable_get_lt (n : Nat) (hn : n < 0x20) :
    escapeTable.val.get n (by rw [escapeTable.property]; omega) ≠ 0 := by
  revert n; decide

/-- The quotation mark (`0x22`) is flagged in `escapeTable`. -/
theorem escapeTable_get_quote : escapeTable.val.get 0x22 (by rw [escapeTable.property]; omega) ≠ 0 := by
  decide

/-- The reverse solidus (`0x5C`) is flagged in `escapeTable`. -/
theorem escapeTable_get_backslash :
    escapeTable.val.get 0x5c (by rw [escapeTable.property]; omega) ≠ 0 := by
  decide

/-- Among the bytes below `0x80`, `escapeTable` flags the control characters, `"` and `\`. -/
theorem escapeTable_get_ne_zero (n : Nat) (hn : n < 256)
    (h : n < 0x20 ∨ n = 0x22 ∨ n = 0x5c) :
    escapeTable.val.get n (by rw [escapeTable.property]; exact hn) ≠ 0 := by
  rcases h with h | rfl | rfl
  · exact escapeTable_get_lt n h
  · exact escapeTable_get_quote
  · exact escapeTable_get_backslash

/-- One step of the scan: if the scan from byte `i` finds nothing, byte `i` is not flagged and
the scan from `i + 1` finds nothing either. -/
theorem needEscape_go_eq_false_step (s : String) (i : Nat) (hi : i < s.utf8ByteSize)
    (h : needEscape.go s i = false) :
    escapeTable.val.get (s.getUTF8Byte ⟨i⟩ hi).toNat
        (by rw [escapeTable.property]; exact UInt8.toNat_lt_size _) = 0 ∧
      needEscape.go s (i + 1) = false := by
  rw [needEscape.go.eq_def] at h
  simp only [hi, dite_true] at h
  split at h
  · rename_i hb
    exact ⟨beq_iff_eq.mp hb, h⟩
  · exact absurd h (by simp)

/-- If the scan from byte `i` finds nothing, no byte from `i` on is flagged. -/
theorem needEscape_go_eq_false (s : String) (i : Nat) (h : needEscape.go s i = false) :
    ∀ k (hk : i + k < s.utf8ByteSize),
      escapeTable.val.get (s.getUTF8Byte ⟨i + k⟩ hk).toNat
        (by rw [escapeTable.property]; exact UInt8.toNat_lt_size _) = 0 := by
  intro k
  induction k generalizing i with
  | zero =>
    intro hk
    exact (needEscape_go_eq_false_step s i hk h).1
  | succ k ih =>
    intro hk
    have hi : i < s.utf8ByteSize := by omega
    have := ih (i + 1) (needEscape_go_eq_false_step s i hi h).2 (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- The UTF-8 encoding of a character below U+0080 is the single byte of its code. -/
theorem utf8EncodeChar_of_lt (c : Char) (h : c.toNat < 0x80) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have : c.toNat ≤ 127 := by omega
  simp [String.utf8EncodeChar, this]

/-- In the string `l₁ ++ c :: l₂`, the encoding of `c` starts at byte index
`l₁.utf8Encode.size`; for `c` below U+0080 that byte is the code of `c`. -/
theorem getUTF8Byte_ofList_append (l₁ l₂ : List Char) (c : Char) (h : c.toNat < 0x80) :
    ∃ hk : l₁.utf8Encode.size < (String.ofList (l₁ ++ c :: l₂)).utf8ByteSize,
      (String.ofList (l₁ ++ c :: l₂)).getUTF8Byte ⟨l₁.utf8Encode.size⟩ hk =
        UInt8.ofNat c.toNat := by
  have hbytes : (String.ofList (l₁ ++ c :: l₂)).toByteArray =
      l₁.utf8Encode ++ ([c].utf8Encode ++ l₂.utf8Encode) := by
    rw [String.toByteArray_ofList, List.utf8Encode_append, List.utf8Encode_cons]
  have hc : [c].utf8Encode = [UInt8.ofNat c.toNat].toByteArray := by
    rw [List.utf8Encode_singleton, utf8EncodeChar_of_lt c h]
  have hsz : 0 < [c].utf8Encode.size := by rw [hc, List.size_toByteArray]; simp
  have hk : l₁.utf8Encode.size < (String.ofList (l₁ ++ c :: l₂)).utf8ByteSize := by
    rw [← String.size_toByteArray, hbytes, ByteArray.size_append, ByteArray.size_append]
    omega
  refine ⟨hk, ?_⟩
  show (String.ofList (l₁ ++ c :: l₂)).toByteArray[l₁.utf8Encode.size] = _
  simp only [hbytes]
  rw [ByteArray.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self]
  rw [ByteArray.getElem_append_left hsz]
  simp [hc, List.getElem_toByteArray]

/-- When the byte scan finds nothing to escape, every character of `s` is `unescaped`. -/
theorem isUnescaped_of_needEscape_eq_false (s : String) (h : needEscape s = false) :
    ∀ c ∈ s.toList, IsUnescaped c := by
  intro c hc
  -- A character below U+0080 whose byte is flagged cannot occur in `s`.
  suffices key : c.toNat < 0x80 → (c.toNat < 0x20 ∨ c.toNat = 0x22 ∨ c.toNat = 0x5c) → False by
    by_cases h20 : 0x20 ≤ c.toNat
    · refine ⟨h20, ?_, ?_⟩
      · rintro rfl; exact key (by decide) (by decide)
      · rintro rfl; exact key (by decide) (by decide)
    · exact (key (by omega) (by omega)).elim
  intro hlt hflag
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
  have hs : s = String.ofList (l₁ ++ c :: l₂) := by rw [← hl, String.ofList_toList]
  subst hs
  obtain ⟨hk, hbyte⟩ := getUTF8Byte_ofList_append l₁ l₂ c hlt
  have h0 := needEscape_go_eq_false _ 0 h l₁.utf8Encode.size (by simpa using hk)
  simp only [Nat.zero_add] at h0
  have heq : ((String.ofList (l₁ ++ c :: l₂)).getUTF8Byte ⟨l₁.utf8Encode.size⟩ hk).toNat =
      c.toNat := by
    rw [hbyte]; simp [Nat.mod_eq_of_lt (show c.toNat < 256 by omega)]
  rw [← heq] at hflag
  exact escapeTable_get_ne_zero _ (UInt8.toNat_lt_size _) hflag h0

/-- The fast path agrees with the slow path: `escape` is the fold with `escapeAux`. -/
theorem escape_eq_foldl (s acc : String) : escape s acc = s.foldl escapeAux acc := by
  unfold escape
  split
  · rfl
  · rename_i h
    apply String.ext
    rw [String.foldl_eq_foldl_toList, toList_foldl_escapeAux, String.toList_append,
      escapeList_eq_self (isUnescaped_of_needEscape_eq_false s (by simpa using h))]

/-! ## `renderString` -/

/-- The exact text written by `renderString`. -/
theorem toList_renderString (s acc : String) :
    (renderString s acc).toList = acc.toList ++ ('"' :: escapeList s.toList ++ ['"']) := by
  show (escape s (acc ++ "\"") ++ "\"").toList = _
  rw [escape_eq_foldl, String.toList_append, String.foldl_eq_foldl_toList,
    toList_foldl_escapeAux, String.toList_append]
  simp

/-- `renderString` writes, after the accumulator, a `string` production of the strict grammar
denoting `s.toList`. -/
theorem renderString_stringText (s acc : String) :
    ∃ cs, (renderString s acc).toList = acc.toList ++ cs ∧ StringText .strict cs s.toList :=
  ⟨'"' :: escapeList s.toList ++ ['"'], toList_renderString s acc,
    escapeList s.toList, rfl, escapeList_charsText s.toList⟩

end Verif
