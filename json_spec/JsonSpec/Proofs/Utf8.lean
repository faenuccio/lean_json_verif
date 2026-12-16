/-
# The definition of UTF-8, compared with two others

`JsonSpec.Spec.Bytes` defines UTF-8 (the 8-bit Unicode Transformation Format) by the table of RFC 3629 §3
(Request for Comments 3629). Here it is proved that

* it is the encoding of Lean core, on which the type `String` rests (`utf8_eq_utf8EncodeChar`,
  `utf8String_eq_utf8Encode`); hence the bytes of a string are the encoding of its characters
  (`utf8String_toList`), and the bytes that core calls valid are those that encode some characters
  (`isValidUTF8_iff`);
* the sequences of bytes that encode some characters are those of the grammar that RFC 3629 §4 gives
  "For the convenience of implementors using ABNF" (Augmented Backus–Naur Form; `utf8Octets_iff`).
  That grammar shows directly which bytes are invalid: its ranges exclude overlong forms, surrogates
  and numbers above `10FFFF`;
* no two sequences of characters have the same encoding (`utf8String_inj`).

**What has to be read.** Nothing. A reader who doubts the definition of `utf8` may compare
`Rfc3629.Utf8Char` with the rules of the RFC instead, as far as the question is which bytes are valid.
-/
module

public import JsonSpec.Spec.Bytes
public import JsonSpec.Proofs.Utf16

@[expose] public section

namespace JsonSpec

/-! ## The encoding of Lean core -/

/-- The encoding of a character is the one of Lean core. -/
theorem utf8_eq_utf8EncodeChar (c : Char) : utf8 c = String.utf8EncodeChar c := by
  have h := (toNat_range c).2
  have hv : c.val.toNat = c.toNat := rfl
  unfold utf8 String.utf8EncodeChar
  simp only [hv]
  split
  · rfl
  split
  · simp only [List.cons.injEq, and_true]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega)⟩
  split
  · simp only [List.cons.injEq, and_true]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega)⟩
  · simp only [List.cons.injEq, and_true]
    exact ⟨congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega)⟩

/-- The encoding of a sequence of characters is the one of Lean core. -/
theorem utf8String_eq_utf8Encode (cs : List Char) : utf8String cs = cs.utf8Encode.data.toList :=
  congrArg (cs.flatMap ·) (funext utf8_eq_utf8EncodeChar)

/-- The bytes of a Lean string are the encoding of its characters. -/
theorem utf8String_toList (s : String) : utf8String s.toList = s.toByteArray.data.toList := by
  rw [utf8String_eq_utf8Encode, String.utf8Encode_toList]

/-- The byte arrays that Lean core calls valid are those that encode some characters. -/
theorem isValidUTF8_iff {b : ByteArray} : b.IsValidUTF8 ↔ ∃ cs, utf8String cs = b.data.toList := by
  constructor
  · rintro ⟨cs, rfl⟩
    exact ⟨cs, utf8String_eq_utf8Encode cs⟩
  · rintro ⟨cs, h⟩
    rw [utf8String_eq_utf8Encode] at h
    exact ⟨cs, (ByteArray.ext (Array.toList_inj.mp h)).symm⟩

/-- Lean core's structurally recursive decoder undoes the encoding. -/
theorem utf8DecodeList_utf8String (cs : List Char) :
    String.Internal.utf8DecodeList (utf8String cs) = cs := by
  rw [utf8String_eq_utf8Encode, String.Internal.utf8DecodeList_utf8Encode]

/-- Different sequences of characters have different encodings. -/
theorem utf8String_inj {cs cs' : List Char} : utf8String cs = utf8String cs' ↔ cs = cs' :=
  ⟨fun h => by rw [← utf8DecodeList_utf8String cs, h, utf8DecodeList_utf8String], congrArg _⟩

theorem utf8String_append (cs cs' : List Char) :
    utf8String (cs ++ cs') = utf8String cs ++ utf8String cs' := List.flatMap_append

/-! ## The grammar of RFC 3629 §4 -/

namespace Rfc3629

/-- `%xLO-HI`: a byte in the given range. -/
def InRange (lo hi : Nat) (b : UInt8) : Prop := lo ≤ b.toNat ∧ b.toNat ≤ hi

/-- `UTF8-tail = %x80-BF`. -/
abbrev Tail : UInt8 → Prop := InRange 0x80 0xBF

/-- `UTF8-char = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4`, with one constructor for each alternative of the
four rules. -/
inductive Utf8Char : List UInt8 → Prop
  /-- `UTF8-1 = %x00-7F`. -/
  | one {a : UInt8} : InRange 0x00 0x7F a → Utf8Char [a]
  /-- `UTF8-2 = %xC2-DF UTF8-tail`. -/
  | two {a b : UInt8} : InRange 0xC2 0xDF a → Tail b → Utf8Char [a, b]
  /-- `UTF8-3 = %xE0 %xA0-BF UTF8-tail / …`. -/
  | threeE0 {b c : UInt8} : InRange 0xA0 0xBF b → Tail c → Utf8Char [0xE0, b, c]
  /-- `… / %xE1-EC 2( UTF8-tail ) / …`. -/
  | threeE1 {a b c : UInt8} : InRange 0xE1 0xEC a → Tail b → Tail c → Utf8Char [a, b, c]
  /-- `… / %xED %x80-9F UTF8-tail / …`. -/
  | threeED {b c : UInt8} : InRange 0x80 0x9F b → Tail c → Utf8Char [0xED, b, c]
  /-- `… / %xEE-EF 2( UTF8-tail )`. -/
  | threeEE {a b c : UInt8} : InRange 0xEE 0xEF a → Tail b → Tail c → Utf8Char [a, b, c]
  /-- `UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / …`. -/
  | fourF0 {b c d : UInt8} : InRange 0x90 0xBF b → Tail c → Tail d → Utf8Char [0xF0, b, c, d]
  /-- `… / %xF1-F3 3( UTF8-tail ) / …`. -/
  | fourF1 {a b c d : UInt8} : InRange 0xF1 0xF3 a → Tail b → Tail c → Tail d → Utf8Char [a, b, c, d]
  /-- `… / %xF4 %x80-8F 2( UTF8-tail )`. -/
  | fourF4 {b c d : UInt8} : InRange 0x80 0x8F b → Tail c → Tail d → Utf8Char [0xF4, b, c, d]

/-- `UTF8-octets = *( UTF8-char )`. -/
inductive Utf8Octets : List UInt8 → Prop
  | nil : Utf8Octets []
  | cons {u bs : List UInt8} : Utf8Char u → Utf8Octets bs → Utf8Octets (u ++ bs)

theorem ofNat_eq {n : Nat} {b : UInt8} (h : n = b.toNat) : UInt8.ofNat n = b := by
  rw [h, UInt8.ofNat_toNat]

theorem toNat_ofNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' h

theorem utf8Char_utf8 (c : Char) : Utf8Char (utf8 c) := by
  obtain ⟨hs, hc⟩ := toNat_range c
  unfold IsSurrogate at hs
  unfold utf8
  generalize c.toNat = n at hs hc
  dsimp only
  have tail (m : Nat) : Tail (.ofNat (0b10000000 + m % 2 ^ 6)) := by
    unfold Tail InRange; rw [toNat_ofNat (by omega)]; omega
  have range {lo hi m : Nat} (h₁ : lo ≤ m) (h₂ : m ≤ hi) (h₃ : m < 256) : InRange lo hi (.ofNat m) := by
    unfold InRange; rw [toNat_ofNat h₃]; exact ⟨h₁, h₂⟩
  split
  · exact .one (range (by omega) (by omega) (by omega))
  split
  · exact .two (range (by omega) (by omega) (by omega)) (tail _)
  split
  · by_cases h0 : n / 2 ^ 12 = 0
    · rw [h0]; exact .threeE0 (range (by omega) (by omega) (by omega)) (tail _)
    by_cases h13 : n / 2 ^ 12 = 13
    · rw [h13]; exact .threeED (range (by omega) (by omega) (by omega)) (tail _)
    by_cases h12 : n / 2 ^ 12 ≤ 12
    · exact .threeE1 (range (by omega) (by omega) (by omega)) (tail _) (tail _)
    · exact .threeEE (range (by omega) (by omega) (by omega)) (tail _) (tail _)
  · by_cases h0 : n / 2 ^ 18 = 0
    · rw [h0]; exact .fourF0 (range (by omega) (by omega) (by omega)) (tail _) (tail _)
    by_cases h4 : n / 2 ^ 18 = 4
    · rw [h4]; exact .fourF4 (range (by omega) (by omega) (by omega)) (tail _) (tail _)
    · exact .fourF1 (range (by omega) (by omega) (by omega)) (tail _) (tail _) (tail _)

/-- A character with the number `n` has an encoding, which depends on `n` as the table says. -/
theorem exists_utf8 {n : Nat} (hn : n.isValidChar) {bs : List UInt8}
    (h : ∀ c : Char, c.toNat = n → utf8 c = bs) : ∃ c, utf8 c = bs :=
  ⟨Char.ofNat n, h _ (toNat_ofNat_of_isValidChar hn)⟩

theorem exists_utf8_three {a b c : UInt8} (ha : InRange 0xE0 0xEF a) (hb : Tail b) (hc : Tail c)
    (h0 : a.toNat = 0xE0 → 0xA0 ≤ b.toNat) (hD : a.toNat = 0xED → b.toNat ≤ 0x9F) :
    ∃ x, utf8 x = [a, b, c] := by
  simp only [Tail, InRange] at ha hb hc
  refine exists_utf8 (n := (a.toNat - 0xE0) * 2 ^ 12 + (b.toNat - 0x80) * 2 ^ 6 + (c.toNat - 0x80))
    (by unfold Nat.isValidChar; omega) fun x hx => ?_
  unfold utf8
  dsimp only
  rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ofNat_eq (b := a) (by omega), ofNat_eq (b := b) (by omega), ofNat_eq (b := c) (by omega)]

theorem exists_utf8_four {a b c d : UInt8} (ha : InRange 0xF0 0xF4 a) (hb : Tail b) (hc : Tail c)
    (hd : Tail d) (h0 : a.toNat = 0xF0 → 0x90 ≤ b.toNat) (h4 : a.toNat = 0xF4 → b.toNat ≤ 0x8F) :
    ∃ x, utf8 x = [a, b, c, d] := by
  simp only [Tail, InRange] at ha hb hc hd
  refine exists_utf8 (n := (a.toNat - 0xF0) * 2 ^ 18 + (b.toNat - 0x80) * 2 ^ 12 +
    (c.toNat - 0x80) * 2 ^ 6 + (d.toNat - 0x80)) (by unfold Nat.isValidChar; omega) fun x hx => ?_
  unfold utf8
  dsimp only
  rw [hx, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ofNat_eq (b := a) (by omega), ofNat_eq (b := b) (by omega), ofNat_eq (b := c) (by omega),
    ofNat_eq (b := d) (by omega)]

/-- The rule `UTF8-char` generates the encodings of the characters. -/
theorem utf8Char_iff {bs : List UInt8} : Utf8Char bs ↔ ∃ c, utf8 c = bs := by
  constructor
  · intro h
    have hE0 : (0xE0 : UInt8).toNat = 0xE0 := rfl
    have hED : (0xED : UInt8).toNat = 0xED := rfl
    have hF0 : (0xF0 : UInt8).toNat = 0xF0 := rfl
    have hF4 : (0xF4 : UInt8).toNat = 0xF4 := rfl
    cases h with
    | @one a ha =>
      unfold InRange at ha
      refine exists_utf8 (n := a.toNat) (by unfold Nat.isValidChar; omega) fun x hx => ?_
      unfold utf8
      dsimp only
      rw [hx, ite_eq_left (by omega), ofNat_eq rfl]
    | @two a b ha hb =>
      simp only [Tail, InRange] at ha hb
      refine exists_utf8 (n := (a.toNat - 0xC0) * 2 ^ 6 + (b.toNat - 0x80))
        (by unfold Nat.isValidChar; omega) fun x hx => ?_
      unfold utf8
      dsimp only
      rw [hx, ite_eq_right (by omega), ite_eq_left (by omega), ofNat_eq (b := a) (by omega),
        ofNat_eq (b := b) (by omega)]
    | threeE0 hb hc =>
      simp only [Tail, InRange] at hb hc
      apply exists_utf8_three <;> first | omega | (simp only [Tail, InRange]; omega)
    | threeE1 ha hb hc =>
      simp only [Tail, InRange] at ha hb hc
      apply exists_utf8_three <;> first | omega | (simp only [Tail, InRange]; omega)
    | threeED hb hc =>
      simp only [Tail, InRange] at hb hc
      apply exists_utf8_three <;> first | omega | (simp only [Tail, InRange]; omega)
    | threeEE ha hb hc =>
      simp only [Tail, InRange] at ha hb hc
      apply exists_utf8_three <;> first | omega | (simp only [Tail, InRange]; omega)
    | fourF0 hb hc hd =>
      simp only [Tail, InRange] at hb hc hd
      apply exists_utf8_four <;> first | omega | (simp only [Tail, InRange]; omega)
    | fourF1 ha hb hc hd =>
      simp only [Tail, InRange] at ha hb hc hd
      apply exists_utf8_four <;> first | omega | (simp only [Tail, InRange]; omega)
    | fourF4 hb hc hd =>
      simp only [Tail, InRange] at hb hc hd
      apply exists_utf8_four <;> first | omega | (simp only [Tail, InRange]; omega)
  · rintro ⟨c, rfl⟩
    exact utf8Char_utf8 c

/-- "An octet sequence is valid UTF-8 only if it matches the following syntax" (RFC 3629 §4): the rule
`UTF8-octets` generates the encodings of the sequences of characters. -/
theorem utf8Octets_iff {bs : List UInt8} : Utf8Octets bs ↔ ∃ cs, utf8String cs = bs := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl⟩
    | cons hu _ ih =>
      obtain ⟨c, rfl⟩ := utf8Char_iff.mp hu
      obtain ⟨cs, rfl⟩ := ih
      exact ⟨c :: cs, rfl⟩
  · rintro ⟨cs, rfl⟩
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (utf8Char_utf8 c) ih

end Rfc3629

end JsonSpec
