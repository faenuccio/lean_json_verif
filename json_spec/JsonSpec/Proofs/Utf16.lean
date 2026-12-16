/-
# UTF-16: encoding and decoding

Proofs about the definitions of `JsonSpec.Spec.Utf16`. The function `characters` undoes `utf16String`, and a
sequence of code units contains no lone surrogate exactly when it is the encoding of a sequence of
characters (`characters_eq_map_some_iff`).
-/
module

public import JsonSpec.Spec.Utf16

@[expose] public section

namespace JsonSpec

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
