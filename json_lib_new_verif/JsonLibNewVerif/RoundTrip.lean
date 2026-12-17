/-
# Reading back what was written

`Json.parse_write`: under the default options, and with every choice for repeated names and lone surrogates, the parser
returns a tree equal (`==`) to the one written.
-/
module

public import JsonLibNewVerif.Equal
public import JsonLibNewVerif.WriteValid

public section

namespace JsonLib.Json

open JsonSpec

/-- What was written is read back by every reader whose limits admit the text. -/
theorem parseBytes_writeBytes_of_admits {j : Json} {o : WriteOptions} {r : ReadOptions}
    (h : r.limit.Admits (j.write o).toList j.value.content) :
    ∃ j', parseBytes (j.writeBytes o) r = .ok j' ∧ (j' == j) = true := by
  have hs : (declaration r).Says (j.writeBytes o) (j.write o).toList j.value.content :=
    ⟨.inl (Doc.utf8Array_eq.2 (utf8String_toList _)), write_jsonText j o⟩
  have ht : j.value.content.treat? (declaration r).treatment = some j.value.content := by
    show j.value.content.treat? r.policy.treatment = _
    rw [Content.treat?_ofPolicy, (value_namesDistinct j).value?_content, Option.map_some]
  obtain ⟨j', hj⟩ := (parse_conforms r).accepts hs h ht
  obtain ⟨c, w, hc, hw, hm⟩ := (parse_conforms r).returns hs hj
  rw [ht] at hc; cases hc; cases hw
  exact ⟨j', outcome_accepted hj,
    beq_iff.2 ((Value.content_matches_iff (value_namesDistinct j) (value_namesDistinct j')).1 hm).symm⟩

/-- **Theorem 8.** What was written is read back, under the default options and with every choice for repeated names,
lone surrogates and the byte order mark. The only condition is that the text fits into the memory that a machine can
address. -/
theorem parse_write (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.write o).utf8ByteSize < USize.size) : ∃ j', parse (j.write o) r = .ok j' ∧ (j' == j) = true := by
  have hl : (utf8String (j.write o).toList).length = (j.write o).utf8ByteSize := by rw [utf8String_toList]; simp
  refine parseBytes_writeBytes_of_admits (j := j) (o := o) (r := r) ?_
  unfold ReadOptions.limit
  rw [hr]
  refine ⟨?_, fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  intro m hm
  have hm : some (USize.size - 1) = some m := hm
  cases hm
  omega

theorem parseBytes_writeBytes (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.writeBytes o).size < USize.size) : ∃ j', parseBytes (j.writeBytes o) r = .ok j' ∧ (j' == j) = true :=
  parse_write j o hr hs

end JsonLib.Json
