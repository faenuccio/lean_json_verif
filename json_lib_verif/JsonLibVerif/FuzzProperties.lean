/-
# The library and the reference checker

`JsonSpec.evaluateBytes` computes the value of a text by the specification. Here the tree parser, the writer and `==` are
compared with it directly. The random tests in `json_lib_fuzz/tests/test_library.py` compare both sides with a model in Python
instead: `test_read`, `test_write` and `test_equal` the library, `test_value` the checker.

Texts are bytes, and a byte order mark is not skipped. Where a text has to be accepted, there are no limits and its size is
below `USize.size`.
-/
module

public import JsonLibVerif.Equal
public import JsonLibVerif.WriteValid

public section

open JsonSpec

namespace JsonLib.Fuzz

private theorem value_of_parse {a : ByteArray} {o : ReadOptions} (hb : o.skipBom = false) {j : Json}
    (h : Json.parseBytes a o = .ok j) :
    a.size < USize.size ∧ ∃ v, evaluateBytes o.policy a.data.toList = some v ∧ Value.Equiv v j.value := by
  rcases Json.parseBytes_cases a o with ⟨_, _, h1⟩ | ⟨d, j', h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
  · rw [h] at h1; cases h1
  · rw [h] at h3; cases h3
    obtain ⟨T, c, hs⟩ := Doc.parse_isJson h1
    obtain ⟨ho, hd, _, hr⟩ := Doc.parse_says h1
    obtain ⟨v, hv, he⟩ := (hr hs).toJson_ok h2
    rw [ho] at hv
    obtain ⟨hT, hj⟩ := Doc.declaration_says.1 hs
    have e : Doc.body a o = a := by simp [Doc.body, hb]
    rw [e] at hT hd
    exact ⟨hd ▸ d.small, v, evaluateBytes_iff.2 ⟨c, ⟨T, hT, hj⟩, hv⟩, he⟩
  · rw [h] at h1; cases h1

private theorem parse_of_value {a : ByteArray} {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) {v : Value}
    (h : evaluateBytes o.policy a.data.toList = some v) (hs : a.size < USize.size) :
    ∃ j, Json.parseBytes a o = .ok j ∧ Value.Equiv v j.value := by
  obtain ⟨c, ⟨T, hT, hj⟩, hv⟩ := evaluateBytes_iff.1 h
  have hS : (Json.declaration o).Says a T c :=
    Json.declaration_says.2 (Doc.declaration_says.2 ⟨by simpa [Doc.body, hb] using hT, hj⟩)
  have ht : c.treat? (Json.declaration o).treatment = some v.content := by
    show c.treat? o.policy.treatment = _
    rw [Content.treat?_ofPolicy, hv]; rfl
  have hA : o.limit.Admits T c := by
    unfold ReadOptions.limit
    rw [hl]
    refine ⟨?_, fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    rw [hT, Array.length_toList]
    show a.size ≤ _
    omega
  obtain ⟨j, hj'⟩ := (Json.parse_conforms o).accepts hS hA ht
  have hp := outcome_accepted hj'
  obtain ⟨-, v', hv', he⟩ := value_of_parse hb hp
  rw [h] at hv'
  cases hv'
  exact ⟨j, hp, he⟩

/-- The parser returns a tree for exactly the texts to which the checker gives a value under the policy of the options, and that
fit into memory. -/
theorem parse_iff_checker (a : ByteArray) {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) :
    (∃ j, Json.parseBytes a o = .ok j) ↔ (evaluateBytes o.policy a.data.toList).isSome ∧ a.size < USize.size := by
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨hs, v, hv, -⟩ := value_of_parse hb h
    rw [hv]
    exact ⟨rfl, hs⟩
  · rintro ⟨h, hs⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨j, hj, -⟩ := parse_of_value hl hb hv hs
    exact ⟨j, hj⟩

/-- The value of the tree is the one that the checker gives under the policy of the options, for every policy and with any
limits. -/
theorem parse_value_checker {a : ByteArray} {o : ReadOptions} (hb : o.skipBom = false) {j : Json}
    (h : Json.parseBytes a o = .ok j) : ∃ v, evaluateBytes o.policy a.data.toList = some v ∧ Value.Equiv v j.value :=
  (value_of_parse hb h).2

/-- The checker gives the value of the tree to the text that is written, under the strict policy and with any options for
writing. -/
theorem write_checker (j : Json) (o : WriteOptions) : evaluateBytes .strict (j.write o).toUTF8.data.toList = some j.value :=
  evaluateBytes_iff.2 (hasValueBytes_toByteArray.2 (Json.write_strict j o))

/-- Two texts are read as trees that are `==` exactly when the checker gives them equivalent values. So the order of members and
white space make no difference. -/
theorem equal_iff_checker {a b : ByteArray} {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) {v w : Value}
    (ha : evaluateBytes o.policy a.data.toList = some v) (hb' : evaluateBytes o.policy b.data.toList = some w)
    (hsa : a.size < USize.size) (hsb : b.size < USize.size) :
    ∃ j k, Json.parseBytes a o = .ok j ∧ Json.parseBytes b o = .ok k ∧ ((j == k) = true ↔ Value.Equiv v w) := by
  obtain ⟨j, hj, ej⟩ := parse_of_value hl hb ha hsa
  obtain ⟨k, hk, ek⟩ := parse_of_value hl hb hb' hsb
  refine ⟨j, k, hj, hk, Json.beq_iff.trans ⟨fun e => (ej.trans e).trans ek.symm, fun e => (ej.symm.trans e).trans ek⟩⟩

end JsonLib.Fuzz
