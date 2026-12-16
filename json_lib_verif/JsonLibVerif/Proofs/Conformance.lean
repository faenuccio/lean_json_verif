/-
# The library conforms: proofs

That `JsonLib.Json.parse` is a parser and `JsonLib.Json.compress` a generator in the sense of
`JsonSpec.Spec.Conformance`, with the declaration `implDeclaration`. The statements are collected in
`JsonLibVerif.Theorems`. They follow from what was proved of the two functions before: soundness
(`parse_sound'`) and completeness (`parse_ok_of_isJsonText'`) of the parser, and what the printed text says
(`compress_jsonText'`). For bytes they follow from the general theorems `JsonSpec.Parser.Conforms.onBytes` and
`JsonSpec.Generator.Conforms.onBytes`.
-/
module

public import JsonLibVerif.Proofs.Parser.Value
public import JsonLibVerif.Proofs.Printer.Text

@[expose] public section

namespace Verif

open JsonSpec JsonLib

/-! ## The view

That `view` says what the operations show is for a reader to judge. For the members of an object, which the library
keeps in a tree map, one step can be stated: `getObjVal?` returns `j` for the name `k` exactly if the pair of the
two is in the list of the tree map. `Json.toValue` makes the members of the value from this list. -/

theorem getObjVal?_eq_ok_iff {kvs : Std.TreeMap.Raw String JsonLib.Json} (h : kvs.WF) {k : String}
    {j : JsonLib.Json} : (JsonLib.Json.obj kvs).getObjVal? k = .ok j ↔ (k, j) ∈ kvs.toList := by
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some h]
  simp only [JsonLib.Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?]
  cases kvs[k]? <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## The parser -/

theorem implDeclaration_says {s : String} {cs : List Char} {c : Content} :
    (implDeclaration .string).Says s cs c ↔ cs = s.toList ∧ JsonText cs c := by
  simp [ParserDeclaration.Says, implDeclaration, encode_string_iff]

/-- The limits of the relations, in terms of which the proofs about the parser proceed, are those declared. -/
theorem jsonTextWithin_implNumberLimits_iff {cs : List Char} {c : Content} :
    JsonTextWithin implNumberLimits cs c ↔ JsonText cs c ∧ implLimits.Admits cs c :=
  toLimits_implNumberLimits ▸ jsonTextWithin_iff

theorem outcome_eq_accepted {r : Except String JsonLib.Json} {j : JsonLib.Json} :
    outcome r = .accepted j ↔ r = .ok j := by
  cases r <;> simp [outcome]

theorem outcome_ne_notJson {r : Except String JsonLib.Json} : outcome r ≠ .notJson := by
  cases r <;> exact nofun

theorem parse_conforms' : Parser.Conforms (implDeclaration .string) view (fun s => outcome (parse s)) where
  accepts := fun {s cs c c'} hi hL _ => by
    obtain ⟨rfl, hc⟩ := implDeclaration_says.mp hi
    obtain ⟨j, hj⟩ := parse_ok_of_isJsonText' s.toList ⟨c, jsonTextWithin_implNumberLimits_iff.mpr ⟨hc, hL⟩⟩
    rw [String.ofList_toList] at hj
    exact ⟨j, outcome_eq_accepted.mpr hj⟩
  returns := fun {s cs c j} hi hj => by
    obtain ⟨rfl, hc⟩ := implDeclaration_says.mp hi
    obtain ⟨⟨v, ⟨c', hc', hv⟩, he⟩, hwf⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
    cases hc.unique hc'.jsonText
    refine ⟨v.content, _, ?_, rfl, (Value.content_matches_iff (Content.value?_namesDistinct hv)
      (namesDistinct_toValue _ j (Nat.le_refl _) hwf)).mpr he.symm⟩
    have := c.treat?_ofPolicy implPolicy
    rwa [hv] at this
  extends_ := fun {s j} hn hj => by
    obtain ⟨⟨_, ⟨c, hc, _⟩, _⟩, _⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
    exact (hn ⟨_, c, implDeclaration_says.mpr ⟨rfl, hc.jsonText⟩⟩).elim
  truthful := fun h => (outcome_ne_notJson h).elim

theorem parse_enforces' : Parser.Enforces (implDeclaration .string) (fun s => outcome (parse s)) := by
  intro s cs c j hi hj
  obtain ⟨rfl, hc⟩ := implDeclaration_says.mp (hi.resolve_right (·.2.1))
  obtain ⟨⟨_, ⟨c', hc', _⟩, _⟩, _⟩ := parse_sound' s j (outcome_eq_accepted.mp hj)
  cases hc.unique hc'.jsonText
  exact (jsonTextWithin_implNumberLimits_iff.mp hc').2

theorem parseBytes_toByteArray (s : String) : parseBytes s.toByteArray = outcome (parse s) := by
  simp only [parseBytes, fromUTF8?_eq_some_iff.mpr rfl]

theorem onBytes_implDeclaration : (implDeclaration .string).onBytes = implDeclaration .utf8Array := by
  simp [ParserDeclaration.onBytes, implDeclaration]

theorem parseBytes_conforms' : Parser.Conforms (implDeclaration .utf8Array) view parseBytes :=
  onBytes_implDeclaration ▸ parse_conforms'.onBytes rfl parseBytes_toByteArray
    fun b hb d => by simp only [parseBytes, hb]; exact nofun

theorem parseBytes_enforces' : Parser.Enforces (implDeclaration .utf8Array) parseBytes :=
  onBytes_implDeclaration ▸ Parser.Enforces.onBytes rfl parse_enforces' parseBytes_toByteArray

/-! ## The generator -/

theorem encode_toList (s : String) : Encoding.string.encode s.toList = s := encode_string_iff.mpr rfl

/-- A value contains no lone surrogates, so a treatment that refuses only these changes nothing. -/
theorem treat?_content_value (v : Value) : v.content.treat? ⟨some .reject, none⟩ = some v.content := by
  induction v using Value.inductionOn with
  | null | bool | number => rfl
  | string s => simp [Value.content, Content.treat?, Treatment.string_utf16String]
  | array vs ih =>
    simp only [Value.content, Content.treat?, Value.treatElements?_contents ih, Option.map_some]
  | object ms ih =>
    simp only [Value.content, Content.treat?, Value.treatMembers?_memberContents ih, Option.bind_some]
    rfl

/-- For all data, also those that are not well-formed. -/
theorem compress_conforms_all' :
    Generator.Conforms .string view (fun j => some (compress j)) ⟨some .reject, none⟩ where
  writes := fun {j o} h => by
    cases h
    exact ⟨_, _, _, encode_toList _, (compress_jsonText' j).jsonText, rfl, treat?_content_value _,
      .refl (fun _ => rfl) _⟩
  total := fun _ _ => ⟨_, rfl⟩

theorem compress_conforms' : Generator.Conforms .string (fun j : { j : JsonLib.Json // j.WF } => view j.1)
    (fun j => some (compress j.1)) where
  writes := fun {j o} h => by
    cases h
    exact ⟨_, _, _, encode_toList _, (compress_jsonText' j.1).jsonText, rfl,
      (namesDistinct_toValue _ j.1 (Nat.le_refl _) j.2).treat?_content _, .refl (fun _ => rfl) _⟩
  total := fun _ _ => ⟨_, rfl⟩

/-! ## Writing and then reading -/

/-- What the general theorem `roundTrip` gives for this library. The text has no exponent without minus sign, and a
fraction cannot have more digits than the text has characters, so the numbers are within the limits. -/
theorem parse_compress' (j : JsonLib.Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue := by
  have hweaker : NumberLimits.Weaker ⟨some 0, some (compress j).length⟩ implNumberLimits := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;>
      exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
  have hL := (jsonTextWithin_implNumberLimits_iff.mp ((compress_jsonText' j).weaken hweaker)).2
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
