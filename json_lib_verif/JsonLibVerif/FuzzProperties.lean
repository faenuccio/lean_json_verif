/-
# The fuzzer's properties

The fuzzer (`json_lib_fuzz/tests/test_library.py`) compares `JsonLib` with a model in Python and with the reference checker
`evaluateBytes`. Here are, as theorems, the parts of its tests `test_value`, `test_write` and `test_equal` that follow in a few
lines from the other modules. Like the fuzzer they start from bytes, and read them without limits and without skipping a byte
order mark. The size of a text has to be below `USize.size`.
-/
module

public import JsonLibVerif.RoundTrip

public section

open JsonSpec

namespace JsonLib.Fuzz

theorem value_of_parse {a : ByteArray} {o : ReadOptions} (hb : o.skipBom = false) {j : Json}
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

theorem parse_of_value {a : ByteArray} {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) {v : Value}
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

/-- `test_value`, for what is accepted: the tree is read from exactly the texts to which the checker gives a value under the
policy of the options, and that fit into memory. -/
theorem test_value_accepted (a : ByteArray) {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) :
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

/-- `test_value`: the value of the tree is the one that the checker gives under the policy of the options, for every
policy and with any limits. -/
theorem test_value {a : ByteArray} {o : ReadOptions} (hb : o.skipBom = false) {j : Json}
    (h : Json.parseBytes a o = .ok j) : ∃ v, evaluateBytes o.policy a.data.toList = some v ∧ Value.Equiv v j.value :=
  (value_of_parse hb h).2

/-- `test_write`, that the text is JSON: the checker gives the tree's value to what is written, under the strict policy and
with any options for writing. -/
theorem test_write (j : Json) (o : WriteOptions) : evaluateBytes .strict (j.write o).toUTF8.data.toList = some j.value :=
  evaluateBytes_iff.2 (hasValueBytes_toByteArray.2 (Json.write_strict j o))

/-- `test_write`, reading back: what is written is read again as an equal tree, if it fits into memory. -/
theorem test_write_read (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.write o).utf8ByteSize < USize.size) :
    ∃ j', Json.parseBytes (j.write o).toUTF8 r = .ok j' ∧ Value.Equiv j'.value j.value := by
  obtain ⟨j', h, e⟩ := Json.parse_write j o hr hs
  exact ⟨j', h, Json.beq_iff.1 e⟩

/-- `test_equal`: two texts are read as trees that are `==` exactly when the checker gives them equivalent values. The order of
members and whitespace therefore make no difference. -/
theorem test_equal {a b : ByteArray} {o : ReadOptions} (hl : o.limits = {}) (hb : o.skipBom = false) {v w : Value}
    (ha : evaluateBytes o.policy a.data.toList = some v) (hb' : evaluateBytes o.policy b.data.toList = some w)
    (hsa : a.size < USize.size) (hsb : b.size < USize.size) :
    ∃ j k, Json.parseBytes a o = .ok j ∧ Json.parseBytes b o = .ok k ∧ ((j == k) = true ↔ Value.Equiv v w) := by
  obtain ⟨j, hj, ej⟩ := parse_of_value hl hb ha hsa
  obtain ⟨k, hk, ek⟩ := parse_of_value hl hb hb' hsb
  refine ⟨j, k, hj, hk, Json.beq_iff.trans ⟨fun e => (ej.trans e).trans ek.symm, fun e => (ej.symm.trans e).trans ek⟩⟩

end JsonLib.Fuzz
