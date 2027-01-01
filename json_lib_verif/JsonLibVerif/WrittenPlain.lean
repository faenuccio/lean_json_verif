/-
# Integers that are written in plain digits

`Json.ZerosWithin z j`: each number of the tree `j` has at most `z` zeros at its end, the option `plainZeros` of the writer.
`Json.numerals_text`: the numbers of the text of a tree, as `numerals` finds them, are the texts of its numbers
(`numberText`), in the layout and with the rule for numbers of the writer. `Json.written_plain`: so in a text that `write`
gives, a number whose value is an integer is written in plain digits if the tree has at most `plainZeros` zeros in each number.
-/
module

public import JsonLibVerif.WriteValid
public import JsonLibVerif.Numbers
public import JsonLibVerif.Number

public section

namespace JsonLib

open JsonSpec Internal

mutual
/-- Each number of the tree has the property `P`, also those of the elements of arrays and of the values of objects. -/
@[expose] def Json.AllNumbers (P : JsonNumber → Prop) : Json → Prop
  | .number n c x h => P ⟨n, c, x, h⟩
  | .arr ⟨es⟩ => Json.AllNumbersIn P es
  | .obj _ ⟨vs⟩ => Json.AllNumbersIn P vs
  | _ => True
/-- Each number of the trees has the property `P`. -/
@[expose] def Json.AllNumbersIn (P : JsonNumber → Prop) : List Json → Prop
  | [] => True
  | v :: vs => v.AllNumbers P ∧ Json.AllNumbersIn P vs
end

/-- **Each number of the tree has at most `z` zeros at its end**, with `some z`; with `none` nothing is asked. A number is kept
with no zero at the end of its coefficient, so this says that its exponent is at most `z`, as it is for the option `plainZeros`
of `WriteOptions`. -/
@[expose] def Json.ZerosWithin (z : Option Nat) (j : Json) : Prop := j.AllNumbers fun n => ZerosFit z n.exp.toNat

namespace Internal

/-- Characters that separate numbers and stand outside strings. -/
@[expose] def Sep (s : List Char) : Prop := ∀ c ∈ s, ¬ IsNumberChar c ∧ c ≠ '"'

theorem sep_ws {w : List Char} (hw : Ws w) : Sep w := fun c hc => (hw c hc).not_special

theorem sep_append {s s' : List Char} (h : Sep s) (h' : Sep s') : Sep (s ++ s') := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · exact h' c hc

theorem sep_char {c : Char} (h : ¬ IsNumberChar c ∧ c ≠ '"') : Sep [c] := by
  intro d hd; rw [List.mem_singleton.1 hd]; exact h

theorem numerals_sep {s b : List Char} (h : Sep s) : numerals (s ++ b) = numerals b :=
  numerals_separator_append (fun c hc => (h c hc).1) (fun c hc => (h c hc).2)

theorem numerals_sep_nil {s : List Char} (h : Sep s) : numerals s = [] := by
  have := numerals_sep (b := []) h
  rwa [List.append_nil] at this

theorem numerals_closed_sep {a s b : List Char} (ha : Closed a) (hne : s ≠ []) (h : Sep s) :
    numerals (a ++ (s ++ b)) = numerals a ++ numerals b := by
  rw [← List.append_assoc]
  exact numerals_append_separator ha hne (fun c hc => (h c hc).1) (fun c hc => (h c hc).2)

theorem stringText_numerals (ascii : Bool) (s : String) : numerals (stringText ascii s) = [] := by
  rw [numerals_eq, (stringText_stringText ascii s).outsideStrings_self]; decide

end Internal

variable {sp : Space}

/-- What follows an element or member that is not the first: a comma or the end, with whitespace. -/
theorem Json.elementsText_sep (hs : sp.Ok) (ascii : Bool) (d : Nat) (vs : List Json) :
    ∃ s r, Json.elementsText sp ascii d false vs = s ++ r ∧ s ≠ [] ∧ Sep s ∧
      numerals (Json.elementsText sp ascii d false vs) = numerals r := by
  cases vs with
  | nil =>
    refine ⟨(sp.last (d - 1)).toList ++ [']'], [], by simp [Json.elementsText, Space.closing], by simp,
      sep_append (sep_ws (hs.last _)) (sep_char (by decide)), ?_⟩
    simp only [Json.elementsText, Space.closing, Bool.false_eq_true, ite_false]
    exact numerals_sep_nil (sep_append (sep_ws (hs.last _)) (sep_char (by decide)))
  | cons v vs =>
    refine ⟨',' :: (sp.next d).toList, v.text sp ascii d ++ Json.elementsText sp ascii d false vs,
      by simp [Json.elementsText, Space.before], by simp, ?_, ?_⟩
    · exact sep_append (s := [',']) (sep_char (by decide)) (sep_ws (hs.next d))
    · rw [show Json.elementsText sp ascii d false (v :: vs) = (',' :: (sp.next d).toList) ++
        (v.text sp ascii d ++ Json.elementsText sp ascii d false vs) by simp [Json.elementsText, Space.before]]
      exact numerals_sep (sep_append (s := [',']) (sep_char (by decide)) (sep_ws (hs.next d)))

theorem Json.membersText_sep (hs : sp.Ok) (ascii : Bool) (d : Nat) (ks : List String) (vs : List Json) :
    ∃ s r, Json.membersText sp ascii d false ks vs = s ++ r ∧ s ≠ [] ∧ Sep s ∧
      numerals (Json.membersText sp ascii d false ks vs) = numerals r := by
  have close : ∃ s r, sp.closing d false '}' = s ++ r ∧ s ≠ [] ∧ Sep s ∧ numerals (sp.closing d false '}') = numerals r :=
    ⟨(sp.last (d - 1)).toList ++ ['}'], [], by simp [Space.closing], by simp,
      sep_append (sep_ws (hs.last _)) (sep_char (by decide)), by
        simp only [Space.closing, Bool.false_eq_true, ite_false]
        exact numerals_sep_nil (sep_append (sep_ws (hs.last _)) (sep_char (by decide)))⟩
  cases vs with
  | nil => simpa [Json.membersText] using close
  | cons v vs =>
    cases ks with
    | nil => simpa [Json.membersText] using close
    | cons k ks =>
      have hsep := sep_append (s := [',']) (sep_char (by decide)) (sep_ws (hs.next d))
      have e : Json.membersText sp ascii d false (k :: ks) (v :: vs) = (',' :: (sp.next d).toList) ++
          (stringText ascii k ++ ':' :: sp.colon.toList ++ v.text sp ascii d ++ Json.membersText sp ascii d false ks vs) := by
        simp [Json.membersText, Space.before]
      exact ⟨_, _, e, by simp, hsep, by rw [e]; exact numerals_sep hsep⟩

mutual
/-- **The numbers of the text of a tree are the texts of its numbers**, as the writer puts them. -/
theorem Json.numerals_text (hs : sp.Ok) (ascii : Bool) (d : Nat) {P : JsonNumber → Prop} :
    ∀ j : Json, j.AllNumbers P → ∀ t ∈ numerals (j.text sp ascii d), ∃ m, P m ∧ t = numberText m sp.js sp.zeros
  | .null, _ => by
    intro t ht; rw [Json.text, show numerals ['n', 'u', 'l', 'l'] = [] by decide] at ht; cases ht
  | .bool true, _ => by
    intro t ht; rw [Json.text, show numerals ['t', 'r', 'u', 'e'] = [] by decide] at ht; cases ht
  | .bool false, _ => by
    intro t ht; rw [Json.text, show numerals ['f', 'a', 'l', 's', 'e'] = [] by decide] at ht; cases ht
  | .number n c x h, hP => by
    intro t ht
    rw [Json.text, (numberText_numberText ⟨n, c, x, h⟩ sp.js sp.zeros).numerals, List.mem_singleton] at ht
    exact ⟨_, hP, ht⟩
  | .str s, _ => by
    intro t ht
    rw [Json.text, stringText_numerals] at ht
    cases ht
  | .arr ⟨es⟩, hP => by
    intro t ht
    rw [Json.text, show '[' :: Json.elementsText sp ascii (d + 1) true es = ['['] ++ Json.elementsText sp ascii (d + 1) true es
      from rfl, numerals_sep (sep_char (by decide))] at ht
    exact Json.numerals_elementsText hs ascii (d + 1) true es hP t ht
  | .obj ns ⟨vs⟩, hP => by
    intro t ht
    rw [Json.text, show '{' :: Json.membersText sp ascii (d + 1) true ns.keys.toList vs =
      ['{'] ++ Json.membersText sp ascii (d + 1) true ns.keys.toList vs from rfl, numerals_sep (sep_char (by decide))] at ht
    exact Json.numerals_membersText hs ascii (d + 1) true ns.keys.toList vs hP t ht

theorem Json.numerals_elementsText (hs : sp.Ok) (ascii : Bool) (d : Nat) (first : Bool) {P : JsonNumber → Prop} :
    ∀ vs : List Json, Json.AllNumbersIn P vs →
      ∀ t ∈ numerals (Json.elementsText sp ascii d first vs), ∃ m, P m ∧ t = numberText m sp.js sp.zeros
  | [], _ => by
    intro t ht
    have hsep : Sep (sp.closing d first ']') := by
      unfold Space.closing
      refine sep_append ?_ (sep_char (by decide))
      split
      · intro c hc; cases hc
      · exact sep_ws (hs.last _)
    rw [Json.elementsText, numerals_sep_nil hsep] at ht
    cases ht
  | v :: vs, ⟨hv, hvs⟩ => by
    intro t ht
    have hb : Sep (sp.before d first) := by
      unfold Space.before
      split
      · exact sep_ws (hs.first d)
      · exact sep_append (s := [',']) (sep_char (by decide)) (sep_ws (hs.next d))
    obtain ⟨s, r, e, hne, hsep, hr⟩ := Json.elementsText_sep hs ascii d vs
    rw [Json.elementsText, List.append_assoc, numerals_sep hb, e,
      numerals_closed_sep (Json.text_valueText hs ascii d v).numbered.closed hne hsep, ← hr] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact Json.numerals_text hs ascii d v hv t ht
    · exact Json.numerals_elementsText hs ascii d false vs hvs t ht

theorem Json.numerals_membersText (hs : sp.Ok) (ascii : Bool) (d : Nat) (first : Bool) {P : JsonNumber → Prop} :
    ∀ (ks : List String) (vs : List Json), Json.AllNumbersIn P vs →
      ∀ t ∈ numerals (Json.membersText sp ascii d first ks vs), ∃ m, P m ∧ t = numberText m sp.js sp.zeros
  | ks, [], _ => by
    intro t ht
    have hsep : Sep (sp.closing d first '}') := by
      unfold Space.closing
      refine sep_append ?_ (sep_char (by decide))
      split
      · intro c hc; cases hc
      · exact sep_ws (hs.last _)
    rw [Json.membersText, numerals_sep_nil hsep] at ht
    cases ht
  | [], _ :: _, _ => by
    intro t ht
    have hsep : Sep (sp.closing d first '}') := by
      unfold Space.closing
      refine sep_append ?_ (sep_char (by decide))
      split
      · intro c hc; cases hc
      · exact sep_ws (hs.last _)
    rw [Json.membersText, numerals_sep_nil hsep] at ht
    cases ht
  | k :: ks, v :: vs, ⟨hv, hvs⟩ => by
    intro t ht
    have hb : Sep (sp.before d first) := by
      unfold Space.before
      split
      · exact sep_ws (hs.first d)
      · exact sep_append (s := [',']) (sep_char (by decide)) (sep_ws (hs.next d))
    have hcolon : Sep (':' :: sp.colon.toList) := sep_append (s := [':']) (sep_char (by decide)) (sep_ws hs.colon)
    obtain ⟨s, r, e, hne, hsep, hr⟩ := Json.membersText_sep hs ascii d ks vs
    have e' : Json.membersText sp ascii d first (k :: ks) (v :: vs) = sp.before d first ++ (stringText ascii k ++
        ((':' :: sp.colon.toList) ++ (v.text sp ascii d ++ Json.membersText sp ascii d false ks vs))) := by
      simp [Json.membersText]
    rw [e', numerals_sep hb, numerals_closed_sep (stringText_stringText ascii k).closed (by simp) hcolon,
      stringText_numerals, List.nil_append, e,
      numerals_closed_sep (Json.text_valueText hs ascii d v).numbered.closed hne hsep, ← hr] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact Json.numerals_text hs ascii d v hv t ht
    · exact Json.numerals_membersText hs ascii d false ks vs hvs t ht
end

namespace Internal

/-- An integer whose zeros at the end fit is written in plain digits. -/
theorem numberText_plain {m : JsonNumber} {zeros : Option Nat} (hz : ZerosFit zeros m.exp.toNat) (he : 0 ≤ m.exp) :
    PlainNumeral (numberText m false zeros) := by
  have hf : PlainFits false zeros m.coeff m.exp := by simpa [PlainFits] using hz
  unfold numberText
  simp only [he, hf, ite_true]
  have hint : IntText (Nat.toDigits 10 m.coeff ++ List.replicate m.exp.toNat '0') ∧
      (m.coeff ≠ 0 → Nat.toDigits 10 m.coeff ++ List.replicate m.exp.toNat '0' ≠ ['0']) := by
    by_cases hc : m.coeff = 0
    · have : m.exp = 0 := by
        rcases m.reduced with h | ⟨-, -, h⟩
        · rw [hc] at h; exact absurd rfl h
        · exact h
      rw [this, hc, Int.toNat_zero, List.replicate_zero, List.append_nil]
      exact ⟨intText_toDigits 0, fun h => absurd rfl h⟩
    · rw [toDigits_replicate hc]
      refine ⟨intText_toDigits _, fun _ h => ?_⟩
      have := digitsVal_toDigits (m.coeff * 10 ^ m.exp.toNat)
      rw [h] at this
      have hp : 0 < 10 ^ m.exp.toNat := Nat.pow_pos (by decide)
      have : m.coeff * 10 ^ m.exp.toNat = 0 := by rw [← this]; decide
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact hc h
      · omega
  refine ⟨m.neg, _, by simp [signText], hint.1, ?_⟩
  rintro ⟨hn, h0⟩
  have hc : m.coeff ≠ 0 := by
    rcases m.reduced with h | ⟨h, -, -⟩
    · intro h'; rw [h'] at h; exact h rfl
    · rw [hn] at h; cases h
  exact hint.2 hc h0

end Internal

theorem Internal.WriteOptions.space_js (o : WriteOptions) : (Internal.WriteOptions.space o).js = false := by
  show (Layout.space o.layout).js = false
  cases o.layout <;> rfl

/-- **The integers of a written text are in plain digits**, if each number of the tree has at most `plainZeros` zeros at its end
(`Json.ZerosWithin`), the option of the writer: then the document that is read from the text meets `Doc.PlainIntegers`, whatever
the options of the reader. With integers read as `.whole` nothing is asked. -/
theorem Json.written_plainIntegers (j : Json) {o : WriteOptions} {r : ReadOptions} {d : Doc}
    (hd : Doc.parseBytes (j.write o).toUTF8 r = .ok d) (hz : r.integers = .whole ∨ j.ZerosWithin o.plainZeros) :
    d.PlainIntegers := by
  obtain ⟨ho, hb, -, -⟩ := Doc.parse_says hd
  rcases hz with hw | hz
  · exact .inl (by rw [ho]; exact hw)
  refine .inr fun n x hn hi => ?_
  obtain ⟨t, T, ht, hx, hT, hm⟩ := hn.numerals_mem
  have hT0 : d.HasText (j.write o).toList := by
    have := (Doc.declaration_says (o := r) (a := (j.write o).toUTF8)).1
      ⟨.inl (Doc.utf8Array_eq.2 (utf8String_toList _)), Json.write_jsonText j o⟩
    unfold Doc.HasText; rw [hb]; exact this.1
  have e : T = (j.write o).toList := utf8String_inj.1 (hT.trans hT0.symm)
  subst e
  rw [Json.write_toList] at hm
  obtain ⟨m, hzm, rfl⟩ := Json.numerals_text o.space_ok o.asciiOnly 0 j hz t hm
  have ex := hx.unique' (numberText_numberText m _ _)
  obtain ⟨i, hi⟩ := hi
  rw [ex] at hi
  have he := (JsonNumber.toRat_eq_int.1 hi).1
  refine ⟨_, ht, ?_⟩
  rw [Internal.WriteOptions.space_js]
  exact numberText_plain hzm he

/-- The same for a text given as a string. -/
theorem Json.written_plainIntegers' (j : Json) {o : WriteOptions} {r : ReadOptions} {d : Doc}
    (hd : Doc.parse (j.write o) r = .ok d) (hz : r.integers = .whole ∨ j.ZerosWithin o.plainZeros) : d.PlainIntegers :=
  j.written_plainIntegers hd hz

end JsonLib
