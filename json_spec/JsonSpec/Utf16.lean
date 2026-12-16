/-
# UTF-16 code units

A string of a JSON text is a sequence of UTF-16 code units. RFC 8259 (Request for Comments 8259)
speaks of them in three places: an escape `\uXXXX` states one; a character outside the Basic
Multilingual Plane "is represented as a 12-character sequence, encoding the UTF-16 surrogate pair"
(§7), that is, as two escapes; and two strings are to be compared "code unit by code unit" (§8.3).
UTF-16, the 16-bit Unicode Transformation Format, is defined in RFC 2781: a character below U+10000
is one code unit, its own code, and any other is two, a *high* surrogate (`D800` to `DBFF`) followed
by a *low* surrogate (`DC00` to `DFFF`).

Every sequence of characters is thus a sequence of code units (`utf16String`). The converse fails,
since a surrogate may stand alone: "a single unpaired UTF-16 surrogate" (§8.2). The function
`characters` reads a sequence of code units as characters and marks each lone surrogate as such.

**What has to be read.** The definitions, up to and including `characters`. That `characters` undoes `utf16String`, and that a sequence without
lone surrogates is the encoding of its characters, is `characters_eq_map_some_iff`; the rest is
proofs.
-/
module

@[expose] public section

namespace JsonSpec

/-- A high surrogate, the first code unit of a pair. -/
def IsHighSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDBFF
/-- A low surrogate, the second code unit of a pair. -/
def IsLowSurrogate (n : Nat) : Prop := 0xDC00 ≤ n ∧ n ≤ 0xDFFF
/-- A surrogate, high or low. These numbers are not codes of characters. -/
def IsSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDFFF

instance : DecidablePred IsHighSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsLowSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The code of the character that a surrogate pair encodes (RFC 2781 §2.2). -/
def surrogateVal (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- The code units of a character (RFC 2781 §2.1): its code, if that is below `10000`, and otherwise
the surrogate pair whose value (`surrogateVal`) is its code. -/
def utf16 (c : Char) : List UInt16 :=
  if c.toNat < 0x10000 then [.ofNat c.toNat]
  else [.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400), .ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)]

/-- The code units of a sequence of characters. -/
def utf16String (s : List Char) : List UInt16 := s.flatMap utf16

/-- The character that a code unit encodes by itself; `none` for a surrogate. -/
def character (u : UInt16) : Option Char :=
  if IsSurrogate u.toNat then none else some (Char.ofNat u.toNat)

/-- The characters that a sequence of code units encodes, with `none` in the place of each lone
surrogate. A high surrogate followed immediately by a low one is a pair and encodes one character;
every other surrogate is alone. -/
def characters : List UInt16 → List (Option Char)
  | [] => []
  | [u] => [character u]
  | u :: v :: us =>
    if IsHighSurrogate u.toNat ∧ IsLowSurrogate v.toNat then
      some (Char.ofNat (surrogateVal u.toNat v.toNat)) :: characters us
    else character u :: characters (v :: us)

/-! ## `Char.ofNat` is applied to codes of characters only

The function `Char.ofNat` returns U+0000 for a number that is not the code of a character. In
`character` and `characters` this never happens. -/

theorem toNat_ofNat_of_isValidChar {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  rfl

/-- The code of a character is not a surrogate and is at most `10FFFF`. -/
theorem toNat_range (c : Char) : ¬ IsSurrogate c.toNat ∧ c.toNat ≤ 0x10FFFF := by
  have h : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  unfold IsSurrogate
  omega

/-- A code unit that is not a surrogate is the code of a character. -/
theorem toNat_ofNat_codeUnit {u : UInt16} (h : ¬ IsSurrogate u.toNat) :
    (Char.ofNat u.toNat).toNat = u.toNat := by
  apply toNat_ofNat_of_isValidChar
  have := u.toNat_lt
  unfold IsSurrogate at h
  unfold Nat.isValidChar
  omega

/-- The number `surrogateVal hi lo` is the code of a character outside the Basic Multilingual
Plane. -/
theorem toNat_ofNat_surrogateVal {hi lo : Nat} (hhi : IsHighSurrogate hi)
    (hlo : IsLowSurrogate lo) :
    (Char.ofNat (surrogateVal hi lo)).toNat = surrogateVal hi lo ∧
      0x10000 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 0x10FFFF := by
  have h : 0x10000 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 0x10FFFF := by
    unfold IsHighSurrogate at hhi
    unfold IsLowSurrogate at hlo
    unfold surrogateVal
    omega
  refine ⟨toNat_ofNat_of_isValidChar ?_, h⟩
  unfold Nat.isValidChar
  omega

/-! ## Encoding -/

theorem utf16_of_lt {c : Char} (h : c.toNat < 0x10000) : utf16 c = [.ofNat c.toNat] :=
  ite_eq_left h

/-- A code unit that is not a surrogate is the encoding of the character with that code. -/
theorem utf16_ofNat {u : UInt16} (h : ¬ IsSurrogate u.toNat) : utf16 (Char.ofNat u.toNat) = [u] := by
  have e := toNat_ofNat_codeUnit h
  rw [utf16_of_lt (by rw [e]; exact u.toNat_lt), e, UInt16.ofNat_toNat]

/-- A surrogate pair is the encoding of the character with the code `surrogateVal hi lo`. -/
theorem utf16_ofNat_surrogateVal {hi lo : Nat} (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo) :
    utf16 (Char.ofNat (surrogateVal hi lo)) = [.ofNat hi, .ofNat lo] := by
  obtain ⟨e, h, -⟩ := toNat_ofNat_surrogateVal hhi hlo
  rw [utf16, e, ite_eq_right (by omega)]
  unfold IsHighSurrogate at hhi
  unfold IsLowSurrogate at hlo
  have e₁ : 0xD800 + (surrogateVal hi lo - 0x10000) / 0x400 = hi := by unfold surrogateVal; omega
  have e₂ : 0xDC00 + (surrogateVal hi lo - 0x10000) % 0x400 = lo := by unfold surrogateVal; omega
  rw [e₁, e₂]

/-- The code units of a character: either one, which is not a surrogate, or a surrogate pair. -/
theorem utf16_cases (c : Char) :
    (∃ u : UInt16, ¬ IsSurrogate u.toNat ∧ c = Char.ofNat u.toNat ∧ utf16 c = [u]) ∨
    (∃ u v : UInt16, IsHighSurrogate u.toNat ∧ IsLowSurrogate v.toNat ∧
      c = Char.ofNat (surrogateVal u.toNat v.toNat) ∧ utf16 c = [u, v]) := by
  obtain ⟨h₁, h₂⟩ := toNat_range c
  by_cases h : c.toNat < 0x10000
  · have e : (UInt16.ofNat c.toNat).toNat = c.toNat := UInt16.toNat_ofNat_of_lt' h
    exact .inl ⟨.ofNat c.toNat, by rwa [e], by rw [e, Char.ofNat_toNat], utf16_of_lt h⟩
  · have e₁ : (UInt16.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400)).toNat =
        0xD800 + (c.toNat - 0x10000) / 0x400 := UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)
    have e₂ : (UInt16.ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)).toNat =
        0xDC00 + (c.toNat - 0x10000) % 0x400 := UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)
    refine .inr ⟨_, _, ?_, ?_, ?_, ite_eq_right h⟩
    · rw [e₁]; unfold IsHighSurrogate; omega
    · rw [e₂]; unfold IsLowSurrogate; omega
    · have hv : surrogateVal (0xD800 + (c.toNat - 0x10000) / 0x400)
          (0xDC00 + (c.toNat - 0x10000) % 0x400) = c.toNat := by unfold surrogateVal; omega
      rw [e₁, e₂, hv, Char.ofNat_toNat]

/-! ## Decoding -/

theorem not_isSurrogate {n : Nat} (hhi : ¬ IsHighSurrogate n) (hlo : ¬ IsLowSurrogate n) :
    ¬ IsSurrogate n := by
  unfold IsHighSurrogate IsLowSurrogate IsSurrogate at *
  omega

theorem IsHighSurrogate.not_low {n : Nat} (h : IsHighSurrogate n) : ¬ IsLowSurrogate n := by
  unfold IsHighSurrogate IsLowSurrogate at *
  omega

theorem IsLowSurrogate.not_high {n : Nat} (h : IsLowSurrogate n) : ¬ IsHighSurrogate n :=
  fun h' => h'.not_low h

theorem not_high_of_not_isSurrogate {n : Nat} (h : ¬ IsSurrogate n) :
    ¬ IsHighSurrogate n ∧ ¬ IsLowSurrogate n := by
  unfold IsHighSurrogate IsLowSurrogate IsSurrogate at *
  omega

/-- A code unit that does not begin a pair is read by itself. -/
theorem characters_cons {u : UInt16} {us : List UInt16}
    (h : IsHighSurrogate u.toNat → ∀ v, us.head? = some v → ¬ IsLowSurrogate v.toNat) :
    characters (u :: us) = character u :: characters us := by
  cases us with
  | nil => rfl
  | cons v us => exact ite_eq_right fun ⟨h₁, h₂⟩ => h h₁ v rfl h₂

theorem characters_scalar {u : UInt16} (h : ¬ IsSurrogate u.toNat) (us : List UInt16) :
    characters (u :: us) = some (Char.ofNat u.toNat) :: characters us := by
  rw [characters_cons fun h' => absurd h' (not_high_of_not_isSurrogate h).1, character,
    ite_eq_right h]

theorem characters_pair {u v : UInt16} (hu : IsHighSurrogate u.toNat) (hv : IsLowSurrogate v.toNat)
    (us : List UInt16) :
    characters (u :: v :: us) =
      some (Char.ofNat (surrogateVal u.toNat v.toNat)) :: characters us :=
  ite_eq_left ⟨hu, hv⟩

theorem characters_loneLow {u : UInt16} (h : IsLowSurrogate u.toNat) (us : List UInt16) :
    characters (u :: us) = none :: characters us := by
  have hs : IsSurrogate u.toNat := by unfold IsLowSurrogate at h; unfold IsSurrogate; omega
  rw [characters_cons fun h' => absurd h h'.not_low, character, ite_eq_left hs]

theorem characters_loneHigh {u : UInt16} (h : IsHighSurrogate u.toNat) {us : List UInt16}
    (hus : ∀ v, us.head? = some v → ¬ IsLowSurrogate v.toNat) :
    characters (u :: us) = none :: characters us := by
  have hs : IsSurrogate u.toNat := by unfold IsHighSurrogate at h; unfold IsSurrogate; omega
  rw [characters_cons fun _ => hus, character, ite_eq_left hs]

/-- The code units of a character are read as that character, whatever follows. -/
theorem characters_utf16_append (c : Char) (us : List UInt16) :
    characters (utf16 c ++ us) = some c :: characters us := by
  rcases utf16_cases c with ⟨u, hu, hc, e⟩ | ⟨u, v, hu, hv, hc, e⟩ <;> rw [e]
  · exact (characters_scalar hu us).trans (by rw [← hc])
  · exact (characters_pair hu hv us).trans (by rw [← hc])

theorem characters_utf16String (s : List Char) : characters (utf16String s) = s.map some := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [utf16String, List.flatMap_cons, characters_utf16_append, List.map_cons]
    exact congrArg _ ih

/-- A sequence of code units contains no lone surrogate exactly when it is the encoding of a sequence
of characters, and it is then read as that sequence. -/
theorem characters_eq_map_some_iff {us : List UInt16} {s : List Char} :
    characters us = s.map some ↔ us = utf16String s := by
  refine ⟨fun h => ?_, fun h => h ▸ characters_utf16String s⟩
  induction s generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      cases us with
      | nil => cases h
      | cons v us => rw [characters] at h; split at h <;> cases h
  | cons c s ih =>
    cases us with
    | nil => cases h
    | cons u us =>
      rw [utf16String, List.flatMap_cons]
      by_cases hhi : IsHighSurrogate u.toNat
      · cases us with
        | nil => rw [characters_loneHigh hhi (fun _ e => by cases e)] at h; cases h
        | cons v us =>
          by_cases hlo : IsLowSurrogate v.toNat
          · rw [characters_pair hhi hlo, List.map_cons, List.cons.injEq, Option.some.injEq] at h
            rw [← h.1, utf16_ofNat_surrogateVal hhi hlo, ih h.2, UInt16.ofNat_toNat,
              UInt16.ofNat_toNat]
            rfl
          · rw [characters_loneHigh hhi (fun _ e => by cases e; exact hlo)] at h
            cases h
      · by_cases hlo : IsLowSurrogate u.toNat
        · rw [characters_loneLow hlo] at h
          cases h
        · have hs := not_isSurrogate hhi hlo
          rw [characters_scalar hs, List.map_cons, List.cons.injEq, Option.some.injEq] at h
          rw [← h.1, utf16_ofNat hs, ih h.2]
          rfl

/-- Different sequences of characters have different encodings. -/
theorem utf16String_inj {s t : List Char} : utf16String s = utf16String t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have e := (characters_utf16String s).symm.trans ((congrArg characters h).trans
    (characters_utf16String t))
  exact (List.map_inj_right fun _ _ => Option.some.inj).mp e

end JsonSpec
