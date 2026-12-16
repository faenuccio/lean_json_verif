/-
# The library conforms: proofs

That `JsonLib.Json.parse` is a parser and `JsonLib.Json.compress` a generator in the sense of
`JsonSpec.Spec.Conformance`, with the declaration `implDeclaration`. The statements are collected in
`JsonLibVerif.Theorems`. They follow from what was proved of the two functions before: soundness
(`parse_sound'`) and completeness (`parse_ok_of_isJsonText'`) of the parser, and what the printed text says
(`compress_jsonText'`).

The second section is about any library whose parser takes a `String`, as this one does: such a parser conforms for
bytes, if they are decoded first. It does not mention `JsonLib`.
-/
module

public import JsonLibVerif.Proofs.Parser.Value
public import JsonLibVerif.Proofs.Printer.Text

@[expose] public section

/-! ## From strings to bytes -/

namespace JsonSpec

/-- The treatment that returns all that a text says changes nothing. -/
theorem Content.treat?_keepAll (c : Content) : c.treat? .keepAll = some c := by
  induction c using Content.inductionOn with
  | null | bool | number | string => rfl
  | array es ih => exact treat?_array_eq_self.mpr ih
  | object ms ih => exact treat?_object_eq_self.mpr ⟨fun m hm => ⟨rfl, ih m hm⟩, .inl rfl⟩

theorem encode_string_iff {cs : List Char} {s : String} : Encoding.string.encode cs = s ↔ cs = s.toList :=
  ⟨fun h => h ▸ String.toList_ofList.symm, fun h => h ▸ String.ofList_toList⟩

theorem encode_utf8Array (cs : List Char) : Encoding.utf8Array.encode cs = (String.ofList cs).toByteArray := by
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  have := utf8String_toList (String.ofList cs)
  rwa [String.toList_ofList] at this

/-- The declaration of a parser for strings, for bytes that are decoded before they are parsed. -/
def ParserDeclaration.onBytes (P : ParserDeclaration String) : ParserDeclaration ByteArray where
  encoding := .utf8Array
  ignoresMark := P.ignoresMark
  limits := P.limits
  treatment := P.treatment
  rounding := P.rounding
  readsAs b cs := ∃ s : String, s.toByteArray = b ∧ P.readsAs s cs
  extension b v := ∃ s : String, s.toByteArray = b ∧ P.extension s v

theorem ParserDeclaration.onBytes_says {P : ParserDeclaration String} (he : P.encoding = .string) {b : ByteArray}
    {cs : List Char} {c : Content} :
    P.onBytes.Says b cs c ↔ ∃ s : String, s.toByteArray = b ∧ P.Says s cs c := by
  simp only [ParserDeclaration.Says, onBytes, he, encode_utf8Array]
  constructor
  · rintro ⟨h | ⟨hm, h⟩, hc⟩
    · exact ⟨_, h, .inl rfl, hc⟩
    · exact ⟨_, h, .inr ⟨hm, rfl⟩, hc⟩
  · rintro ⟨s, rfl, rfl | ⟨hm, rfl⟩, hc⟩
    · exact ⟨.inl rfl, hc⟩
    · exact ⟨.inr ⟨hm, rfl⟩, hc⟩

/-- **A parser for strings conforms for bytes**, if they are decoded by `String.fromUTF8?` first. Bytes that cannot be
decoded are not a JSON text, and may be reported as such. -/
theorem Parser.Conforms.onBytes {D : Type} {P : ParserDeclaration String} (he : P.encoding = .string)
    {view : D → Option Content} {parse : String → Outcome D} (h : Parser.Conforms P view parse)
    {read : ByteArray → Outcome D} (hs : ∀ s : String, read s.toByteArray = parse s)
    (hn : ∀ b, String.fromUTF8? b = none → read b = .notJson) : Parser.Conforms P.onBytes view read := by
  have isJson : ∀ {s : String}, P.IsJson s → P.onBytes.IsJson s.toByteArray := fun ⟨cs, c, hi⟩ =>
    ⟨cs, c, (ParserDeclaration.onBytes_says he).mpr ⟨_, rfl, hi⟩⟩
  refine ⟨fun hi hL ht => ?_, fun hi hd => ?_, fun {b d} hj hd => ?_, fun {b} hd hj => ?_⟩
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs]; exact h.accepts hi' hL ht
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h.returns hi' hd
  · cases hb : String.fromUTF8? b with
    | none => rw [hn b hb] at hd; cases hd
    | some s =>
      obtain rfl := fromUTF8?_eq_some_iff.mp hb
      rw [hs] at hd
      exact (h.extends_ (fun hi => hj (isJson hi)) hd).imp
        (fun ⟨cs, c, hr, hc⟩ => ⟨cs, c, ⟨s, rfl, hr⟩, hc⟩) fun hx => ⟨s, rfl, hx⟩
  · obtain ⟨cs, c, hi⟩ := hj
    obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h.truthful hd ⟨cs, c, hi'⟩

/-- The limits that a parser enforces for strings it enforces for bytes. -/
theorem Parser.Enforces.onBytes {D : Type} {P : ParserDeclaration String} (he : P.encoding = .string)
    {parse : String → Outcome D} (h : Parser.Enforces P parse) {read : ByteArray → Outcome D}
    (hs : ∀ s : String, read s.toByteArray = parse s) : Parser.Enforces P.onBytes read := by
  intro b cs c d hi hd
  rcases hi with hi | ⟨hj, ⟨s, rfl, hr⟩, hc⟩
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h (.inl hi') hd
  · rw [hs] at hd
    exact h (.inr ⟨fun ⟨cs, c, hi⟩ => hj ⟨cs, c, (ParserDeclaration.onBytes_says he).mpr ⟨s, rfl, hi⟩⟩, hr, hc⟩) hd

/-- **A generator of strings conforms for bytes**, if it writes the bytes of the string. -/
theorem Generator.Conforms.onBytes {D : Type} {view : D → Option Content} {write : D → Option String}
    {t : Treatment} {R : Decimal → Decimal → Prop} (h : Generator.Conforms .string view write t R) :
    Generator.Conforms .utf8Array view (fun d => (write d).map String.toByteArray) t R where
  writes := fun hd => by
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨cs, c, v, rfl, h⟩ := h.writes hs
    exact ⟨cs, c, v, encode_utf8Array cs, h⟩
  total := fun hv ht => (h.total hv ht).imp' String.toByteArray fun _ h => by rw [h]; rfl

end JsonSpec

namespace Verif

open JsonSpec JsonLib

/-! ## The view

That `view` says what the operations show is for a reader to judge. For the members of an object, which the library
keeps in a tree map, it can be stated: `getObjVal?` finds a name exactly if the value of the datum has a
member with that name, and returns that member. -/

theorem getObjVal?_eq_ok_iff {kvs : Std.TreeMap.Raw String JsonLib.Json} (h : kvs.WF) {k : String}
    {j : JsonLib.Json} : (JsonLib.Json.obj kvs).getObjVal? k = .ok j ↔ (k, j) ∈ kvs.toList := by
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some h]
  simp only [JsonLib.Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?]
  cases kvs[k]? <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## The parser -/

theorem implDeclaration_says {s : String} {cs : List Char} {c : Content} :
    (implDeclaration .string).Says s cs c ↔ cs = s.toList ∧ JsonText Limits.none cs c := by
  simp [ParserDeclaration.Says, implDeclaration, encode_string_iff]

/-- A text is within the declared limits exactly if it is a JSON text within `implLimits`, the form in which the
proofs about the parser speak of them. -/
theorem jsonText_implLimits_iff {cs : List Char} {c : Content} :
    JsonText implLimits cs c ↔ JsonText Limits.none cs c ∧ (implDeclaration Encoding.string).limits.Admits cs c :=
  jsonText_limits_iff

theorem outcome_eq_accepted {r : Except String JsonLib.Json} {j : JsonLib.Json} :
    outcome r = .accepted j ↔ r = .ok j := by
  cases r <;> simp [outcome]

theorem outcome_ne_notJson {r : Except String JsonLib.Json} : outcome r ≠ .notJson := by
  cases r <;> exact nofun

theorem parse_conforms' : Parser.Conforms (implDeclaration .string) view (fun s => outcome (parse s)) where
  accepts := fun {s cs c c'} hi hL _ => by
    obtain ⟨rfl, hc⟩ := implDeclaration_says.mp hi
    obtain ⟨j, hj⟩ := parse_ok_of_isJsonText' s.toList ⟨c, jsonText_implLimits_iff.mpr ⟨hc, hL⟩⟩
    rw [String.ofList_toList] at hj
    exact ⟨j, outcome_eq_accepted.mpr hj⟩
  returns := fun {s cs c j} hi hj => by
    obtain ⟨rfl, hc⟩ := implDeclaration_says.mp hi
    obtain ⟨⟨v, ⟨c', hc', hv⟩, he⟩, hwf⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
    cases hc.unique hc'
    refine ⟨v.content, _, ?_, rfl, (Value.content_matches_iff (Content.value?_namesDistinct hv)
      (namesDistinct_toValue _ j (Nat.le_refl _) hwf)).mpr he.symm⟩
    have := c.treat?_ofPolicy implPolicy
    rwa [hv] at this
  extends_ := fun {s j} hn hj => by
    obtain ⟨⟨_, ⟨c, hc, _⟩, _⟩, _⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
    exact (hn ⟨_, c, implDeclaration_says.mpr ⟨rfl, hc.of_limits⟩⟩).elim
  truthful := fun h => (outcome_ne_notJson h).elim

theorem parse_enforces' : Parser.Enforces (implDeclaration .string) (fun s => outcome (parse s)) := by
  intro s cs c j hi hj
  obtain ⟨rfl, hc⟩ := implDeclaration_says.mp (hi.resolve_right (·.2.1))
  obtain ⟨⟨_, ⟨c', hc', _⟩, _⟩, _⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
  cases hc.unique hc'.of_limits
  exact (jsonText_implLimits_iff.mp hc').2

theorem parseBytes_toByteArray (s : String) : parseBytes s.toByteArray = outcome (parse s) := by
  simp only [parseBytes, fromUTF8?_eq_some_iff.mpr rfl]

theorem onBytes_implDeclaration : (implDeclaration .string).onBytes = implDeclaration .utf8Array := by
  simp [ParserDeclaration.onBytes, implDeclaration]

theorem parseBytes_conforms' : Parser.Conforms (implDeclaration .utf8Array) view parseBytes :=
  onBytes_implDeclaration ▸ parse_conforms'.onBytes rfl parseBytes_toByteArray
    fun b hb => by simp only [parseBytes, hb]

theorem parseBytes_enforces' : Parser.Enforces (implDeclaration .utf8Array) parseBytes :=
  onBytes_implDeclaration ▸ Parser.Enforces.onBytes rfl parse_enforces' parseBytes_toByteArray

/-! ## The generator -/

theorem encode_toList (s : String) : Encoding.string.encode s.toList = s := encode_string_iff.mpr rfl

/-- For all data, also those that are not well-formed. -/
theorem compress_conforms_keepAll' :
    Generator.Conforms .string view (fun j => some (compress j)) .keepAll where
  writes := fun {j o} h => by
    cases h
    have ht : j.toValue.content.treat? .keepAll = some j.toValue.content := Content.treat?_keepAll _
    exact ⟨_, _, _, encode_toList _, (compress_jsonText' j).of_limits, rfl, ht, .refl (fun _ => rfl) _⟩
  total := fun _ _ => ⟨_, rfl⟩

theorem compress_conforms' : Generator.Conforms .string (fun j : { j : JsonLib.Json // j.WF } => view j.1)
    (fun j => some (compress j.1)) where
  writes := fun {j o} h => by
    cases h
    exact ⟨_, _, _, encode_toList _, (compress_jsonText' j.1).of_limits, rfl,
      (namesDistinct_toValue _ j.1 (Nat.le_refl _) j.2).treat?_content _, .refl (fun _ => rfl) _⟩
  total := fun _ _ => ⟨_, rfl⟩

/-! ## Writing and then reading -/

/-- What the general theorem `roundTrip` gives for this library. The text has no exponent without minus sign, and a
fraction cannot have more digits than the text has characters, so the numbers are within the limits. -/
theorem parse_compress' (j : JsonLib.Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue := by
  have hweaker : Limits.Weaker ⟨some 0, some (compress j).length⟩ implLimits := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;>
      exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
  have hL := (jsonText_implLimits_iff.mp ((compress_jsonText' j).weaken hweaker)).2
  obtain ⟨j', v', hp, hv, hm⟩ := roundTrip (P := implDeclaration .string) compress_conforms' parse_conforms'
    (d := ⟨j, hj⟩) rfl rfl (fun _ h => nomatch h) (fun _ _ => trivial) fun cs he => by
      cases encode_string_iff.mp he
      exact ⟨fun _ h => (nomatch h), hL.number⟩
  cases hv
  have hp := outcome_eq_accepted.mp hp
  have distinct : ∀ {j : JsonLib.Json}, j.WF → j.toValue.NamesDistinct :=
    fun h => namesDistinct_toValue _ _ (Nat.le_refl _) h
  exact ⟨j', hp, ((Value.content_matches_iff (distinct hj) (distinct (parse_sound' _ _ hp).2)).mp hm).symm⟩

end Verif
