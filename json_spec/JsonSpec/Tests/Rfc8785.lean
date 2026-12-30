/-
# The JSON Canonicalization Scheme: the examples of RFC 8785

The examples of RFC 8785 (JCS), proved by evaluating the checkers in the kernel. RFC 8785 is an Independent Submission,
Copyright (c) 2020 IETF Trust and the persons identified as the document authors. Its examples are quoted here to cite
them; see `RFC8785-COVERAGE.md`.

* Appendix B: the texts of the finite numbers of its table. Each row is a binary64 number `m · 2^e`, with `m` and `e`
  read from the bits that the table gives, and the text that ECMAScript writes for it (`NumberText`).
* §3.2.2 and §3.2.4: the JSON text of §3.2.2 has the canonical form whose UTF-8 bytes §3.2.4 lists (`Canonicalizes`).
  Its numbers are rounded to binary64 on the way, as when ECMAScript parses it.
* §3.2.3: the members of the object of §3.2.3 are written in the order that it gives, and those of an object whose
  names lie on either side of the boundary of the Basic Multilingual Plane in the order of UTF-16 code units.
-/
module

public import JsonSpec.Proofs.Rfc8785
public import JsonSpec.Proofs.Bytes
public import JsonSpec.Checker.Decimal

@[expose] public section

namespace JsonSpec.Tests.Rfc8785

open JsonSpec.Rfc8785

set_option maxRecDepth 100000

/-! ## Appendix B -/

/-- The positive number `x` is written as `s`. -/
theorem positive {x : Rat} {s : String} (h : positiveText? x = some s.toList) : Rfc8785.NumberText x s.toList := by
  obtain ⟨hx, n, k, d, hS, he⟩ := positiveText?_iff.1 h
  rw [he]; exact .positive hx hS

/-- The negative number `-x` is written as `-` followed by `s`. -/
theorem negative {x : Rat} {s : String} (h : positiveText? x = some s.toList) :
    Rfc8785.NumberText (-x) ('-' :: s.toList) := by
  have hx := (positiveText?_iff.1 h).1
  refine .negative (by grind) ?_
  rw [Rat.neg_neg]; exact positive h

/-- `0000000000000000`, zero. -/
theorem zero : Rfc8785.NumberText 0 "0".toList := .zero
/-- `8000000000000000`, minus zero: in rationals it is zero. -/
theorem minus_zero : Rfc8785.NumberText (-0) "0".toList := by rw [Rat.neg_zero]; exact .zero
/-- `0000000000000001`, the least positive number. -/
theorem min_pos : Rfc8785.NumberText (1 * 2 ^ (-1074 : Int)) "5e-324".toList := positive (by decide +kernel)
/-- `8000000000000001`, the greatest negative number. -/
theorem min_neg : Rfc8785.NumberText (-(1 * 2 ^ (-1074 : Int))) ('-' :: "5e-324".toList) :=
  negative (by decide +kernel)
/-- `7fefffffffffffff`, the greatest number. -/
theorem max_pos : Rfc8785.NumberText (9007199254740991 * 2 ^ (971 : Int)) "1.7976931348623157e+308".toList :=
  positive (by decide +kernel)
/-- `ffefffffffffffff`, the least number. -/
theorem max_neg :
    Rfc8785.NumberText (-(9007199254740991 * 2 ^ (971 : Int))) ('-' :: "1.7976931348623157e+308".toList) :=
  negative (by decide +kernel)
/-- `4340000000000000`, 2^53. -/
theorem max_pos_int : Rfc8785.NumberText (1 * 2 ^ (53 : Int)) "9007199254740992".toList := positive (by decide +kernel)
/-- `c340000000000000`, -2^53. -/
theorem max_neg_int : Rfc8785.NumberText (-(1 * 2 ^ (53 : Int))) ('-' :: "9007199254740992".toList) :=
  negative (by decide +kernel)
/-- `4430000000000000`, 2^68. -/
theorem two_pow_68 : Rfc8785.NumberText (1 * 2 ^ (68 : Int)) "295147905179352830000".toList := positive (by decide +kernel)
/-- `44b52d02c7e14af5`. -/
theorem b_44b52d02c7e14af5 : Rfc8785.NumberText (5960464477539061 * 2 ^ (24 : Int)) "9.999999999999997e+22".toList :=
  positive (by decide +kernel)
/-- `44b52d02c7e14af6`. -/
theorem b_44b52d02c7e14af6 : Rfc8785.NumberText (2980232238769531 * 2 ^ (25 : Int)) "1e+23".toList :=
  positive (by decide +kernel)
/-- `44b52d02c7e14af7`. -/
theorem b_44b52d02c7e14af7 : Rfc8785.NumberText (5960464477539063 * 2 ^ (24 : Int)) "1.0000000000000001e+23".toList :=
  positive (by decide +kernel)
/-- `444b1ae4d6e2ef4e`. -/
theorem b_444b1ae4d6e2ef4e : Rfc8785.NumberText (3814697265624999 * 2 ^ (18 : Int)) "999999999999999700000".toList :=
  positive (by decide +kernel)
/-- `444b1ae4d6e2ef4f`. -/
theorem b_444b1ae4d6e2ef4f : Rfc8785.NumberText (7629394531249999 * 2 ^ (17 : Int)) "999999999999999900000".toList :=
  positive (by decide +kernel)
/-- `444b1ae4d6e2ef50`. -/
theorem b_444b1ae4d6e2ef50 : Rfc8785.NumberText (476837158203125 * 2 ^ (21 : Int)) "1e+21".toList :=
  positive (by decide +kernel)
/-- `3eb0c6f7a0b5ed8c`. -/
theorem b_3eb0c6f7a0b5ed8c : Rfc8785.NumberText (1180591620717411 * 2 ^ (-70 : Int)) "9.999999999999997e-7".toList :=
  positive (by decide +kernel)
/-- `3eb0c6f7a0b5ed8d`. -/
theorem b_3eb0c6f7a0b5ed8d : Rfc8785.NumberText (4722366482869645 * 2 ^ (-72 : Int)) "0.000001".toList :=
  positive (by decide +kernel)
/-- `41b3de4355555553`. -/
theorem b_41b3de4355555553 : Rfc8785.NumberText (5592405333333331 * 2 ^ (-24 : Int)) "333333333.3333332".toList :=
  positive (by decide +kernel)
/-- `41b3de4355555554`. -/
theorem b_41b3de4355555554 : Rfc8785.NumberText (1398101333333333 * 2 ^ (-22 : Int)) "333333333.33333325".toList :=
  positive (by decide +kernel)
/-- `41b3de4355555555`. -/
theorem b_41b3de4355555555 : Rfc8785.NumberText (5592405333333333 * 2 ^ (-24 : Int)) "333333333.3333333".toList :=
  positive (by decide +kernel)
/-- `41b3de4355555556`. -/
theorem b_41b3de4355555556 : Rfc8785.NumberText (2796202666666667 * 2 ^ (-23 : Int)) "333333333.3333334".toList :=
  positive (by decide +kernel)
/-- `41b3de4355555557`. -/
theorem b_41b3de4355555557 : Rfc8785.NumberText (5592405333333335 * 2 ^ (-24 : Int)) "333333333.33333343".toList :=
  positive (by decide +kernel)
/-- `becbf647612f3696`. -/
theorem b_becbf647612f3696 :
    Rfc8785.NumberText (-(3935305402391371 * 2 ^ (-70 : Int))) ('-' :: "0.0000033333333333333333".toList) :=
  negative (by decide +kernel)
/-- `43143ff3c1cb0959`: exactly 1424953923781206.25, written with the even last digit (note 4 of Appendix B). -/
theorem round_to_even : Rfc8785.NumberText (5699815695124825 * 2 ^ (-2 : Int)) "1424953923781206.2".toList :=
  positive (by decide +kernel)

/-! ## §3.2.2 to §3.2.4 -/

/-- Whether `d` is rounded to the positive binary64 number `d'`. -/
def roundsTo? (d d' : Decimal) : Bool :=
  match normal? d'.toRat with
  | some (M, E) => roundsTo M E d.toRat
  | none => false

theorem roundsTo?_sound {d d' : Decimal} (h : roundsTo? d d' = true) : RoundsToBinary64 d d' := by
  unfold roundsTo? at h
  split at h
  · rename_i M E hn
    obtain ⟨hN, he⟩ := normal?_sound hn
    show RatRoundsToBinary64 d.toRat d'.toRat
    rw [← he]
    exact (ratRoundsToBinary64_iff hN).2 h
  · cases h

mutual

/-- Whether `w` is `v` with its numbers rounded to positive binary64 numbers (`RoundsNumbers`). -/
def rounds : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .number d, .number d' => roundsTo? d d'
  | .string s, .string t => s == t
  | .array vs, .array ws => roundsElements vs ws
  | .object ms, .object ws => roundsMembers ms ws
  | _, _ => false

/-- `rounds` for the elements of arrays. -/
def roundsElements : List Value → List Value → Bool
  | [], [] => true
  | v :: vs, w :: ws => rounds v w && roundsElements vs ws
  | _, _ => false

/-- `rounds` for the members of objects. -/
def roundsMembers : List (List Char × Value) → List (List Char × Value) → Bool
  | [], [] => true
  | m :: ms, w :: ws => m.1 == w.1 && rounds m.2 w.2 && roundsMembers ms ws
  | _, _ => false

end

theorem roundsElements_sound {vs : List Value} (ih : ∀ v ∈ vs, ∀ w, rounds v w = true → RoundsNumbers v w) :
    ∀ {ws}, roundsElements vs ws = true → vs.length = ws.length ∧
      ∀ (i : Nat) (v w : Value), vs[i]? = some v → ws[i]? = some w → RoundsNumbers v w := by
  induction vs with
  | nil =>
    intro ws h
    cases ws with
    | nil => exact ⟨rfl, fun i v w hv => (by cases hv)⟩
    | cons => cases h
  | cons v vs ihl =>
    intro ws h
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [roundsElements, Bool.and_eq_true] at h
      obtain ⟨hl, hall⟩ := ihl (fun u hu => ih u (List.mem_cons_of_mem _ hu)) h.2
      refine ⟨by simp [hl], fun i a b ha hb => ?_⟩
      cases i with
      | zero =>
        cases ha; cases hb
        exact ih v List.mem_cons_self _ h.1
      | succ i => exact hall i a b ha hb

theorem roundsMembers_sound {ms : List (List Char × Value)}
    (ih : ∀ m ∈ ms, ∀ w, rounds m.2 w = true → RoundsNumbers m.2 w) :
    ∀ {ws}, roundsMembers ms ws = true → ms.length = ws.length ∧
      (∀ (i : Nat) (m w : List Char × Value), ms[i]? = some m → ws[i]? = some w → m.1 = w.1) ∧
      ∀ (i : Nat) (m w : List Char × Value), ms[i]? = some m → ws[i]? = some w → RoundsNumbers m.2 w.2 := by
  induction ms with
  | nil =>
    intro ws h
    cases ws with
    | nil => exact ⟨rfl, fun i m w hm => (by cases hm), fun i m w hm => (by cases hm)⟩
    | cons => cases h
  | cons m ms ihl =>
    intro ws h
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [roundsMembers, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, hn, hall⟩ := ihl (fun u hu => ih u (List.mem_cons_of_mem _ hu)) h.2
      refine ⟨by simp [hl], fun i a b ha hb => ?_, fun i a b ha hb => ?_⟩
      · cases i with
        | zero => cases ha; cases hb; exact h.1.1
        | succ i => exact hn i a b ha hb
      · cases i with
        | zero => cases ha; cases hb; exact ih m List.mem_cons_self _ h.1.2
        | succ i => exact hall i a b ha hb

theorem rounds_sound {v : Value} : ∀ {w}, rounds v w = true → RoundsNumbers v w := by
  induction v using Value.inductionOn with
  | null => intro w h; cases w <;> first | exact .null | cases h
  | bool b =>
    intro w h
    cases w <;> try cases h
    rename_i b'
    simp only [rounds, beq_iff_eq] at h
    subst h; exact .bool b
  | number d =>
    intro w h
    cases w <;> try cases h
    exact .number (roundsTo?_sound h)
  | string s =>
    intro w h
    cases w <;> try cases h
    simp only [rounds, beq_iff_eq] at h
    subst h; exact .string s
  | array vs ih =>
    intro w h
    cases w <;> try cases h
    obtain ⟨hl, hall⟩ := roundsElements_sound (fun v hv w => ih v hv) h
    exact .array hl hall
  | object ms ih =>
    intro w h
    cases w <;> try cases h
    obtain ⟨hl, hn, hall⟩ := roundsMembers_sound (fun m hm w => ih m hm) h
    exact .object hl hn hall

/-- The JSON text of §3.2.2. -/
def input : String := r#"{
  "numbers": [333333333.33333329, 1E30, 4.50,
              2e-3, 0.000000000000000000000000001],
  "string": "\u20ac$\u000F\u000aA'\u0042\u0022\u005c\\\"\/",
  "literals": [null, true, false]
}"#

/-- The binary64 number `m · 2^e`, as a decimal. -/
def binary (m : Nat) (e : Int) : Decimal :=
  if 0 ≤ e then Decimal.normalize (m * 2 ^ e.toNat) 0 else Decimal.normalize (m * 5 ^ (-e).toNat) e

/-- What the text of §3.2.2 says, with its numbers rounded to binary64. -/
def rounded : Value :=
  .object [
    ("numbers".toList, .array [.number (binary 5592405333333333 (-24)), .number (binary 3552713678800501 48),
      .number (binary 9 (-1)), .number (binary 1152921504606847 (-59)), .number (binary 348449143727041 (-138))]),
    ("string".toList, .string ['€', '$', '\u000F', '\n', 'A', '\'', 'B', '"', '\\', '\\', '"', '/']),
    ("literals".toList, .array [.null, .bool true, .bool false])]

/-- The bytes of §3.2.4. -/
def output : List UInt8 := [
  0x7b, 0x22, 0x6c, 0x69, 0x74, 0x65, 0x72, 0x61, 0x6c, 0x73, 0x22, 0x3a, 0x5b, 0x6e, 0x75, 0x6c, 0x6c, 0x2c, 0x74, 0x72,
  0x75, 0x65, 0x2c, 0x66, 0x61, 0x6c, 0x73, 0x65, 0x5d, 0x2c, 0x22, 0x6e, 0x75, 0x6d, 0x62, 0x65, 0x72, 0x73, 0x22, 0x3a,
  0x5b, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x2e, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x2c, 0x31,
  0x65, 0x2b, 0x33, 0x30, 0x2c, 0x34, 0x2e, 0x35, 0x2c, 0x30, 0x2e, 0x30, 0x30, 0x32, 0x2c, 0x31, 0x65, 0x2d, 0x32, 0x37,
  0x5d, 0x2c, 0x22, 0x73, 0x74, 0x72, 0x69, 0x6e, 0x67, 0x22, 0x3a, 0x22, 0xe2, 0x82, 0xac, 0x24, 0x5c, 0x75, 0x30, 0x30,
  0x30, 0x66, 0x5c, 0x6e, 0x41, 0x27, 0x42, 0x5c, 0x22, 0x5c, 0x5c, 0x5c, 0x5c, 0x5c, 0x22, 0x2f, 0x22, 0x7d]

/-- The text of §3.2.2 and §3.2.3, with the line break of the RFC removed. -/
def outputText : String :=
  r#"{"literals":[null,true,false],"numbers":[333333333.3333333,1e+30,4.5,0.002,1e-27],"string":"€$\u000f\nA'B\"\\\\\"/"}"#

/-- What the text of §3.2.2 says. -/
def parsed : Value := (evaluateBytes .strict (utf8String input.toList)).getD .null

theorem output_eq : output = utf8String outputText.toList := by decide +kernel

/-- **The example of §3.2.2 to §3.2.4**: the canonical form of the text of §3.2.2 is the bytes of §3.2.4. -/
theorem example_3_2 : Canonicalizes (utf8String input.toList) output :=
  ⟨parsed, rounded, evaluateBytes_iff.mp rfl, rounds_sound (by decide +kernel),
    outputText.toList, canonical?_iff.mp (by decide +kernel), output_eq⟩

/-! ## §3.2.3 -/

/-- The object of §3.2.3. -/
def sortingInput : String := r#"{
  "\u20ac": "Euro Sign",
  "\r": "Carriage Return",
  "\ufb33": "Hebrew Letter Dalet With Dagesh",
  "1": "One",
  "\ud83d\ude00": "Emoji: Grinning Face",
  "\u0080": "Control",
  "\u00f6": "Latin Small Letter O With Diaeresis"
}"#

/-- The canonical text of the object of §3.2.3. The values come in the order that §3.2.3 expects: "Carriage Return",
"One", "Control", "Latin Small Letter O With Diaeresis", "Euro Sign", "Emoji: Grinning Face", "Hebrew Letter Dalet
With Dagesh". -/
def sortingOutput : String :=
  "{\"\\r\":\"Carriage Return\",\"1\":\"One\",\"\u0080\":\"Control\",\"ö\":\"Latin Small Letter O With Diaeresis\"," ++
    "\"€\":\"Euro Sign\",\"😀\":\"Emoji: Grinning Face\",\"\ufb33\":\"Hebrew Letter Dalet With Dagesh\"}"

/-- What the text of §3.2.3 says. -/
def sortingParsed : Value := (evaluateBytes .strict (utf8String sortingInput.toList)).getD .null

/-- **The example of §3.2.3**: the members are written in the order that it gives. -/
theorem example_3_2_3 : Canonicalizes (utf8String sortingInput.toList) (utf8String sortingOutput.toList) :=
  ⟨sortingParsed, sortingParsed, evaluateBytes_iff.mp rfl, rounds_sound (by decide +kernel),
    sortingOutput.toList, canonical?_iff.mp (by decide +kernel), rfl⟩

/-! ## The boundary of the BMP -/

/-- An object whose names are U+E000, a private-use character of the Basic Multilingual Plane, and U+10000, the first
character beyond it. In UTF-16, U+10000 is the code units 0xD800 0xDC00, which come before 0xE000, so it is written
first. In the order of scalar values or of UTF-8 bytes, U+E000 would come first. -/
def boundary : Value :=
  .object [(['\uE000'], .number ⟨1, 0, by decide⟩), (['𐀀'], .number ⟨2, 0, by decide⟩)]

/-- **The order of UTF-16 code units at the boundary of the BMP**: the supplementary character comes first. -/
theorem boundary_canonical : Rfc8785.Canonical boundary "{\"𐀀\":2,\"\uE000\":1}".toList :=
  canonical?_iff.mp (by decide +kernel)

/-- The same object, read from a JSON text with the names escaped, has the same canonical bytes. -/
theorem boundary_text : Canonicalizes (utf8String "{\"\\ue000\":1,\"\\ud800\\udc00\":2}".toList)
    (utf8String "{\"𐀀\":2,\"\uE000\":1}".toList) :=
  ⟨boundary, boundary, evaluateBytes_iff.mp rfl, rounds_sound (by decide +kernel),
    _, boundary_canonical, rfl⟩

end JsonSpec.Tests.Rfc8785
