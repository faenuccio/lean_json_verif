/-
# What is proved about JSON texts

The relations of `JsonSpec.Relations` are convenient in proofs, and say the same as the specification
(`jsonText_iff`, in `JsonSpec.Proofs.Rfc8259`). Here what is proved about them is carried over to `JsonText`
and `HasValue`.

* *One meaning.* A text says at most one thing (`JsonText.unique`), and has at most one value under each policy
  (`HasValue.unique`).
* *Strings.* Which characters may be escaped and which must be, in the words of §7 (`unescaped_iff`,
  `unicodeEscape_exists`, `UnicodeEscape.matches_string_iff`).
* *The checker.* `check` and `evaluate`, without limits, compute `JsonText` and `HasValue` (`check_iff`,
  `evaluate_iff`), whence the `Decidable` instances.
-/
module

public import JsonSpec.Proofs.Rfc8259

@[expose] public section

namespace JsonSpec

theorem hasValue_iff {p : Policy} {cs : List Char} {v : Value} :
    HasValue p cs v ↔ HasValueWithin p NumberLimits.none cs v :=
  exists_congr fun _ => and_congr_left fun _ => jsonText_iff

/-! ## Texts within limits on numbers -/

theorem JsonTextWithin.jsonText {L : NumberLimits} {cs : List Char} {c : Content} (h : JsonTextWithin L cs c) :
    JsonText cs c :=
  jsonText_iff.mpr h.of_limits

theorem IsJsonTextWithin.isJsonText {L : NumberLimits} {cs : List Char} (h : IsJsonTextWithin L cs) :
    IsJsonText cs :=
  h.imp fun _ => JsonTextWithin.jsonText

theorem HasValueWithin.hasValue {p : Policy} {L : NumberLimits} {cs : List Char} {v : Value}
    (h : HasValueWithin p L cs v) : HasValue p cs v :=
  hasValue_iff.mpr h.of_limits

/-! ## One meaning -/

/-- **A JSON text says one thing.** -/
theorem JsonText.unique {cs : List Char} {c c' : Content} (h : JsonText cs c) (h' : JsonText cs c') : c = c' :=
  (jsonText_iff.mp h).unique (jsonText_iff.mp h')

/-- **Under each policy a text has at most one value.** -/
theorem HasValue.unique {p : Policy} {cs : List Char} {v v' : Value} (h : HasValue p cs v)
    (h' : HasValue p cs v') : v = v' :=
  (hasValue_iff.mp h).unique (hasValue_iff.mp h')

/-- A text that has a value under some policy is a JSON text. -/
theorem HasValue.isJsonText {p : Policy} {cs : List Char} {v : Value} (h : HasValue p cs v) : IsJsonText cs :=
  h.imp fun _ => And.left

/-! ## Strings (§7) -/

theorem matches_quoted_iff {cs : List Char} {us : List UInt16} :
    Rfc8259.Matches .string ('"' :: cs ++ ['"']) us ↔ CharsText cs us := by
  rw [Rfc8259.matches_string_iff]
  constructor
  · rintro ⟨body, e, h⟩
    exact List.append_cancel_right (List.cons.inj e).2 ▸ h
  · exact fun h => ⟨cs, rfl, h⟩

/-- **Some characters must be escaped.** A single character, written as it is between the quotation marks, is a
string exactly when the RFC does not say that it must be escaped; the string then consists of that character. -/
theorem unescaped_iff (c : Char) (us : List UInt16) :
    Rfc8259.Matches .string ['"', c, '"'] us ↔ ¬ MustBeEscaped c ∧ us = utf16 c :=
  matches_quoted_iff.trans (charsText_single_iff c us)

/-- The escape `\uXXXX` as it is stated with the grammar is the one of `JsonSpec.Relations.Chars`. -/
theorem codeEscape_iff {cs : List Char} {n : Nat} : CodeEscape cs n ↔ UEscape cs n := by
  have value (a b c d : Nat) : Rfc8259.ofDigits 16 [a, b, c, d] = ((a * 16 + b) * 16 + c) * 16 + d := by
    simp only [Rfc8259.ofDigits, List.foldl_cons, List.foldl_nil]
    omega
  constructor
  · rintro ⟨_, _, rfl, h, rfl⟩
    obtain ⟨⟨_, _, _, _⟩, ⟨_, _, rfl, ⟨a, rfl, ha, rfl⟩, _, _, rfl, ⟨b, rfl, hb, rfl⟩, _, _, rfl,
      ⟨c, rfl, hc, rfl⟩, d, rfl, hd, rfl⟩, rfl⟩ := h.reading
    exact ⟨a, b, c, d, rfl, ha, hb, hc, hd, value ..⟩
  · rintro ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
    have digit {c : Char} (h : IsHexDig c) : Rfc8259.Matches .HEXDIG [c] (hexVal c) :=
      Rfc8259.Below.HEXDIG _ _ (Nat.lt_succ_self _) ⟨c, rfl, h, rfl⟩
    exact ⟨_, _, rfl, .means (.concat (digit ha) (.concat (digit hb) (.concat (digit hc) (digit hd)))),
      (value ..).symm⟩

/-- Every number of at most sixteen bits has an escape `\uXXXX`. -/
theorem exists_codeEscape (n : Nat) (h : n ≤ 0xFFFF) : ∃ cs, CodeEscape cs n :=
  (exists_uEscape n h).imp fun _ => codeEscape_iff.mpr

/-- **Any character may be escaped**: every character has an escape by its code, which stands
for it by `UnicodeEscape.matches_string_iff`. -/
theorem unicodeEscape_exists (c : Char) : ∃ cs, UnicodeEscape cs c := by
  have hr := (toNat_range c).2
  by_cases h : c.toNat ≤ 0xFFFF
  · obtain ⟨cs, hcs⟩ := exists_codeEscape _ h
    exact ⟨cs, .inl ⟨h, hcs⟩⟩
  · obtain ⟨u₁, h₁⟩ := exists_codeEscape (0xD800 + (c.toNat - 0x10000) / 0x400) (by omega)
    obtain ⟨u₂, h₂⟩ := exists_codeEscape (0xDC00 + (c.toNat - 0x10000) % 0x400) (by omega)
    refine ⟨u₁ ++ u₂, .inr ⟨by omega, u₁, u₂, _, _, rfl, h₁, h₂, ?_, ?_, ?_⟩⟩
    · unfold IsHighSurrogate; omega
    · unfold IsLowSurrogate; omega
    · unfold surrogateVal; omega

/-- The escape of a character by its code may stand before the rest of any string, and stands for the
character there. -/
theorem UnicodeEscape.cons {u : List Char} {c : Char} (h : UnicodeEscape u c) {cs : List Char}
    {us : List UInt16} (ih : CharsText cs us) : CharsText (u ++ cs) (utf16 c ++ us) := by
  rcases h with ⟨hc, h⟩ | ⟨-, u₁, u₂, hi, lo, rfl, h₁, h₂, hhi, hlo, hv⟩
  · rw [utf16_of_lt (by omega)]
    exact .unicode (codeEscape_iff.mp h) ih
  · have e := utf16_ofNat_surrogateVal hhi hlo
    rw [hv, Char.ofNat_toNat] at e
    rw [e, List.append_assoc]
    exact .unicode (codeEscape_iff.mp h₁) (.unicode (codeEscape_iff.mp h₂) ih)

/-- **Any character may be escaped**: the escape of a character by its code stands for the
character, and for nothing else. -/
theorem UnicodeEscape.charsText_iff {cs : List Char} {c : Char} (h : UnicodeEscape cs c)
    {us : List UInt16} : CharsText cs us ↔ us = utf16 c := by
  have hc : CharsText cs (utf16 c) := by simpa using h.cons .nil
  exact ⟨fun h' => h'.unique hc, fun e => e ▸ hc⟩

/-- **Any character may be escaped**: the escape of a character by its code stands for the character, and for
nothing else. -/
theorem UnicodeEscape.matches_string_iff {cs : List Char} {c : Char} (h : UnicodeEscape cs c)
    {us : List UInt16} : Rfc8259.Matches .string ('"' :: cs ++ ['"']) us ↔ us = utf16 c :=
  matches_quoted_iff.trans h.charsText_iff

/-- The solidus may be written as it is or escaped: `"/"` and `"\/"` denote the same string. -/
theorem solidus : Rfc8259.Matches .string ['"', '/', '"'] (utf16 '/') ∧
    Rfc8259.Matches .string ['"', '\\', '/', '"'] (utf16 '/') :=
  ⟨matches_quoted_iff.mpr charsText_solidus.1, matches_quoted_iff.mpr charsText_solidus.2⟩

/-! ## The checker is right -/

/-- **The checker is sound and complete.** -/
theorem check_iff {cs : List Char} {c : Content} : check NumberLimits.none cs = some c ↔ JsonText cs c :=
  check_within_iff.trans jsonText_iff.symm

/-- The evaluator is sound and complete. -/
theorem evaluate_iff {p : Policy} {cs : List Char} {v : Value} :
    evaluate p NumberLimits.none cs = some v ↔ HasValue p cs v :=
  evaluate_within_iff.trans hasValue_iff.symm

theorem isSome_check_iff {cs : List Char} : (check NumberLimits.none cs).isSome ↔ IsJsonText cs :=
  isSome_check_within_iff.trans isJsonText_iff.symm

theorem isSome_evaluate_iff {p : Policy} {cs : List Char} :
    (evaluate p NumberLimits.none cs).isSome ↔ ∃ v, HasValue p cs v :=
  isSome_evaluate_within_iff.trans (exists_congr fun _ => hasValue_iff.symm)

/-- Whether a text is a JSON text is decidable, by the checker. -/
instance decidableIsJsonText (cs : List Char) : Decidable (IsJsonText cs) :=
  decidable_of_iff _ isSome_check_iff

/-- Whether a text has a value under a policy is decidable, by the evaluator. -/
instance decidableExistsHasValue (p : Policy) (cs : List Char) : Decidable (∃ v, HasValue p cs v) :=
  decidable_of_iff _ isSome_evaluate_iff

end JsonSpec
