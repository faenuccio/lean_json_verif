/-
# Theorems about JSON texts in bytes

The definitions are in `JsonSpec.Spec.Bytes`. Here it is proved that they have the properties that one
expects, and that the checker of `JsonSpec.Checker.Bytes` computes them.

* *One meaning.* A sequence of bytes says at most one thing (`JsonBytes.unique`), and has at most one
  value under each policy (`HasValueBytes.unique`); this also holds for a parser that ignores a byte
  order mark (`JsonBytesIgnoringMark.unique`).
* *Bytes and characters.* The encoding of a text says what the text says (`jsonBytes_utf8String`). The
  bytes of a Lean string say what its characters say (`jsonBytes_toByteArray`). A byte array says what
  the string says that `String.fromUTF8?` makes of it, and nothing if there is no such string
  (`jsonBytes_iff_fromUTF8?`). Every content is said by some bytes (`Content.exists_jsonBytes`).
* *Invalid UTF-8* (the 8-bit Unicode Transformation Format) is not a JSON text
  (`IsJsonBytes.utf8Octets`, `IsJsonBytes.isValidUTF8`).
* *The byte order mark.* No JSON text begins with it (`not_isJsonBytes_byteOrderMark_append`), so a
  parser that ignores the mark never has two ways to read the same bytes
  (`MarkedJsonBytes.not_isJsonBytes`). Such a parser ignores one mark and not two
  (`not_jsonBytesIgnoringMark_two`).
* *The checker* is sound and complete (`checkBytes_iff`, `evaluateBytes_iff`,
  `checkBytesIgnoringMark_iff`), whence the `Decidable` instances.

**What has to be read.** Nothing.
-/
module

public import JsonSpec.Checker.Bytes
public import JsonSpec.Proofs.Utf8
public import JsonSpec.Proofs.Properties

@[expose] public section

namespace JsonSpec

/-! ## Bytes and characters -/

/-- The encoding of a text says what the text says. -/
theorem jsonBytes_utf8String {L : Limits} {cs : List Char} {c : Content} :
    JsonBytes L (utf8String cs) c ↔ JsonText L cs c :=
  ⟨fun ⟨_, e, h⟩ => utf8String_inj.mp e ▸ h, fun h => ⟨cs, rfl, h⟩⟩

theorem isJsonBytes_utf8String {L : Limits} {cs : List Char} :
    IsJsonBytes L (utf8String cs) ↔ IsJsonText L cs :=
  exists_congr fun _ => jsonBytes_utf8String

theorem hasValueBytes_utf8String {p : Policy} {L : Limits} {cs : List Char} {v : Value} :
    HasValueBytes p L (utf8String cs) v ↔ HasValue p L cs v :=
  exists_congr fun _ => and_congr_left fun _ => jsonBytes_utf8String

/-- The bytes of a Lean string say what its characters say. -/
theorem jsonBytes_toByteArray {L : Limits} {s : String} {c : Content} :
    JsonBytes L s.toByteArray.data.toList c ↔ JsonText L s.toList c := by
  rw [← utf8String_toList, jsonBytes_utf8String]

/-- The bytes of a Lean string are a JSON text exactly when its characters are. -/
theorem isJsonBytes_toByteArray {L : Limits} {s : String} :
    IsJsonBytes L s.toByteArray.data.toList ↔ IsJsonText L s.toList :=
  exists_congr fun _ => jsonBytes_toByteArray

/-- The bytes of a Lean string have the values that its characters have. -/
theorem hasValueBytes_toByteArray {p : Policy} {L : Limits} {s : String} {v : Value} :
    HasValueBytes p L s.toByteArray.data.toList v ↔ HasValue p L s.toList v :=
  exists_congr fun _ => and_congr_left fun _ => jsonBytes_toByteArray

/-- `String.fromUTF8?` returns the string whose bytes are those of the array. -/
theorem fromUTF8?_eq_some_iff {b : ByteArray} {s : String} :
    String.fromUTF8? b = some s ↔ s.toByteArray = b := by
  unfold String.fromUTF8?
  split
  · rw [Option.some.injEq]
    exact ⟨fun h => h ▸ rfl, fun h => String.toByteArray_inj.mp h.symm⟩
  · rename_i h
    exact ⟨(nomatch ·), fun h' => (h (h' ▸ s.isValidUTF8)).elim⟩

/-- A byte array says what the string says that `String.fromUTF8?` makes of it. -/
theorem jsonBytes_iff_fromUTF8? {L : Limits} {b : ByteArray} {c : Content} :
    JsonBytes L b.data.toList c ↔ ∃ s, String.fromUTF8? b = some s ∧ JsonText L s.toList c := by
  constructor
  · rintro ⟨cs, e, h⟩
    refine ⟨String.ofList cs, fromUTF8?_eq_some_iff.mpr (ByteArray.ext (Array.toList_inj.mp ?_)), ?_⟩
    · rw [← e, ← utf8String_toList, String.toList_ofList]
    · rwa [String.toList_ofList]
  · rintro ⟨s, e, h⟩
    rw [← fromUTF8?_eq_some_iff.mp e]
    exact jsonBytes_toByteArray.mpr h

/-- Every content is said by some sequence of bytes. -/
theorem Content.exists_jsonBytes (L : Limits) (c : Content) : ∃ bs, JsonBytes L bs c :=
  let ⟨cs, h⟩ := Content.exists_jsonText L c
  ⟨utf8String cs, cs, rfl, h⟩

/-! ## One meaning -/

/-- **A sequence of bytes says at most one thing.** -/
theorem JsonBytes.unique {L L' : Limits} {bs : List UInt8} {c c' : Content} (h : JsonBytes L bs c)
    (h' : JsonBytes L' bs c') : c = c' := by
  obtain ⟨cs, rfl, h⟩ := h
  exact h.unique (jsonBytes_utf8String.mp h')

/-- Under each policy a sequence of bytes has at most one value. -/
theorem HasValueBytes.unique {p : Policy} {L L' : Limits} {bs : List UInt8} {v v' : Value}
    (h : HasValueBytes p L bs v) (h' : HasValueBytes p L' bs v') : v = v' := by
  obtain ⟨c, h, hv⟩ := h
  obtain ⟨c', h', hv'⟩ := h'
  cases h.unique h'
  exact Option.some.inj (hv.symm.trans hv')

/-- Bytes that have a value are a JSON text. -/
theorem HasValueBytes.isJsonBytes {p : Policy} {L : Limits} {bs : List UInt8} {v : Value}
    (h : HasValueBytes p L bs v) : IsJsonBytes L bs :=
  let ⟨c, h, _⟩ := h
  ⟨c, h⟩

/-- Bytes that have a value in the strict reading have the same value under every policy. -/
theorem StrictBytes.hasValueBytes {L : Limits} {bs : List UInt8} {v : Value} (h : StrictBytes L bs v)
    (p : Policy) : HasValueBytes p L bs v := by
  obtain ⟨c, ⟨cs, rfl, h⟩, hv⟩ := h
  exact hasValueBytes_utf8String.mpr (StrictText.hasValue ⟨c, h, hv⟩ p)

/-! ## Invalid UTF-8 -/

/-- A JSON text is valid UTF-8, according to the grammar of RFC 3629 §4. In particular it contains no
overlong form, no encoded surrogate and no number above `10FFFF`, and does not end in the middle of a
character. -/
theorem IsJsonBytes.utf8Octets {L : Limits} {bs : List UInt8} (h : IsJsonBytes L bs) :
    Rfc3629.Utf8Octets bs :=
  let ⟨_, cs, e, _⟩ := h
  Rfc3629.utf8Octets_iff.mpr ⟨cs, e⟩

/-- A byte array that is a JSON text is valid UTF-8, according to Lean core. -/
theorem IsJsonBytes.isValidUTF8 {L : Limits} {b : ByteArray} (h : IsJsonBytes L b.data.toList) :
    b.IsValidUTF8 :=
  let ⟨_, cs, e, _⟩ := h
  isValidUTF8_iff.mpr ⟨cs, e⟩

/-! ## The byte order mark -/

/-- In UTF-8 the byte order mark "will always appear as the octet sequence EF BB BF" (RFC 3629 §6). -/
theorem byteOrderMark_eq : byteOrderMark = [0xEF, 0xBB, 0xBF] := by decide

/-- No text of the grammar begins with U+FEFF. -/
theorem not_isJsonText_cons_mark {L : Limits} {cs : List Char} : ¬ IsJsonText L ('\uFEFF' :: cs) := by
  rintro ⟨c, h⟩
  have e : check L ('\uFEFF' :: cs) = none := rfl
  exact nomatch e.symm.trans (check_complete h)

/-- **No JSON text begins with a byte order mark.** Software that writes JSON texts in the sense of
`JsonBytes` therefore respects the prohibition of §8.1. -/
theorem not_isJsonBytes_byteOrderMark_append {L : Limits} {bs : List UInt8} :
    ¬ IsJsonBytes L (byteOrderMark ++ bs) := by
  rintro ⟨c, cs, e, h⟩
  -- Read as characters, bytes that begin with the mark begin with U+FEFF.
  have e' := congrArg String.Internal.utf8DecodeList e
  rw [utf8DecodeList_utf8String, byteOrderMark, utf8_eq_utf8EncodeChar,
    String.Internal.utf8DecodeList_utf8EncodeChar_append] at e'
  exact not_isJsonText_cons_mark ⟨c, e' ▸ h⟩

/-- Bytes that are read only because the mark is ignored are not a JSON text: the two cases of
`JsonBytesIgnoringMark` exclude each other. -/
theorem MarkedJsonBytes.not_isJsonBytes {L L' : Limits} {bs : List UInt8} {c : Content}
    (h : MarkedJsonBytes L bs c) : ¬ IsJsonBytes L' bs := by
  obtain ⟨bs', rfl, -⟩ := h
  exact not_isJsonBytes_byteOrderMark_append

/-- A parser that ignores the mark reads what stands after it, which has to be a JSON text. -/
theorem jsonBytesIgnoringMark_append {L : Limits} {bs : List UInt8} {c : Content} :
    JsonBytesIgnoringMark L (byteOrderMark ++ bs) c ↔ JsonBytes L bs c := by
  constructor
  · rintro (h | ⟨bs', e, h⟩)
    · exact (not_isJsonBytes_byteOrderMark_append ⟨c, h⟩).elim
    · exact List.append_cancel_left e ▸ h
  · exact fun h => .inr ⟨bs, rfl, h⟩

/-- Only one mark is ignored. -/
theorem not_jsonBytesIgnoringMark_two {L : Limits} {bs : List UInt8} {c : Content} :
    ¬ JsonBytesIgnoringMark L (byteOrderMark ++ (byteOrderMark ++ bs)) c := fun h =>
  not_isJsonBytes_byteOrderMark_append ⟨c, jsonBytesIgnoringMark_append.mp h⟩

/-- Also to a parser that ignores the mark, a sequence of bytes says at most one thing. -/
theorem JsonBytesIgnoringMark.unique {L L' : Limits} {bs : List UInt8} {c c' : Content}
    (h : JsonBytesIgnoringMark L bs c) (h' : JsonBytesIgnoringMark L' bs c') : c = c' := by
  rcases h with h | ⟨bs', rfl, h⟩
  · rcases h' with h' | h'
    · exact h.unique h'
    · exact (h'.not_isJsonBytes ⟨c, h⟩).elim
  · exact h.unique (jsonBytesIgnoringMark_append.mp h')

/-! ## The checker is right -/

/-- The decoder finds the characters that the bytes encode. -/
theorem decodeUtf8_iff {bs : List UInt8} {cs : List Char} :
    decodeUtf8 bs = some cs ↔ utf8String cs = bs := by
  unfold decodeUtf8
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i e
      exact Option.some.inj h ▸ e
    · cases h
  · rintro rfl
    rw [utf8DecodeList_utf8String, ite_eq_left rfl]

/-- **The checker for bytes is sound and complete.** -/
theorem checkBytes_iff {L : Limits} {bs : List UInt8} {c : Content} :
    checkBytes L bs = some c ↔ JsonBytes L bs c := by
  rw [checkBytes, Option.bind_eq_some_iff]
  exact exists_congr fun _ => and_congr decodeUtf8_iff check_iff

/-- The evaluator for bytes is sound and complete. -/
theorem evaluateBytes_iff {p : Policy} {L : Limits} {bs : List UInt8} {v : Value} :
    evaluateBytes p L bs = some v ↔ HasValueBytes p L bs v := by
  rw [evaluateBytes, Option.bind_eq_some_iff]
  exact exists_congr fun _ => and_congr_left fun _ => checkBytes_iff

theorem dropMark_append (bs : List UInt8) : dropMark (byteOrderMark ++ bs) = bs := by
  rw [byteOrderMark_eq]
  rfl

theorem dropMark_cases (bs : List UInt8) : bs = byteOrderMark ++ dropMark bs ∨ dropMark bs = bs := by
  unfold dropMark
  split
  · rw [byteOrderMark_eq]; exact .inl rfl
  · exact .inr rfl

/-- The checker that ignores a byte order mark is sound and complete. -/
theorem checkBytesIgnoringMark_iff {L : Limits} {bs : List UInt8} {c : Content} :
    checkBytesIgnoringMark L bs = some c ↔ JsonBytesIgnoringMark L bs c := by
  rw [checkBytesIgnoringMark, checkBytes_iff]
  constructor
  · intro h
    rcases dropMark_cases bs with e | e
    · exact .inr ⟨_, e, h⟩
    · exact .inl (e ▸ h)
  · rintro (h | ⟨bs', rfl, h⟩)
    · rcases dropMark_cases bs with e | e
      · exact (not_isJsonBytes_byteOrderMark_append ⟨c, e ▸ h⟩).elim
      · rwa [e]
    · rwa [dropMark_append]

theorem isSome_checkBytes_iff {L : Limits} {bs : List UInt8} :
    (checkBytes L bs).isSome = true ↔ IsJsonBytes L bs := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => checkBytes_iff

theorem isSome_evaluateBytes_iff {p : Policy} {L : Limits} {bs : List UInt8} :
    (evaluateBytes p L bs).isSome = true ↔ ∃ v, HasValueBytes p L bs v := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => evaluateBytes_iff

theorem isSome_checkBytesIgnoringMark_iff {L : Limits} {bs : List UInt8} :
    (checkBytesIgnoringMark L bs).isSome = true ↔ ∃ c, JsonBytesIgnoringMark L bs c := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => checkBytesIgnoringMark_iff

/-- Whether bytes are a JSON text is decidable, by the checker. -/
instance decidableIsJsonBytes (L : Limits) (bs : List UInt8) : Decidable (IsJsonBytes L bs) :=
  decidable_of_iff _ isSome_checkBytes_iff

/-- Whether bytes have a value under a policy is decidable, by the evaluator. -/
instance decidableExistsHasValueBytes (p : Policy) (L : Limits) (bs : List UInt8) :
    Decidable (∃ v, HasValueBytes p L bs v) :=
  decidable_of_iff _ isSome_evaluateBytes_iff

/-- Whether a parser that ignores a byte order mark reads something is decidable. -/
instance decidableExistsJsonBytesIgnoringMark (L : Limits) (bs : List UInt8) :
    Decidable (∃ c, JsonBytesIgnoringMark L bs c) :=
  decidable_of_iff _ isSome_checkBytesIgnoringMark_iff

end JsonSpec
