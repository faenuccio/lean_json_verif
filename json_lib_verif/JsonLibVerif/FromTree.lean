/-
# Typed data from a tree

`fromJson?` returns what is right for the value of the tree, in the sense of `FromJsonSpec`, and what `toJson` gives is
read back.
-/
module

public import JsonLibVerif.Lawful
public import JsonLib.FromTree

public section

namespace JsonLib

open JsonSpec

variable {α : Type} [FromJson α] {j : Json} {z : Option Nat}

/-- What `fromJson?` does if the text of the tree is short enough: it reads the root of a document that says the value of the
tree. -/
theorem fromJson?_eq (hs : j.write.utf8ByteSize < USize.size) :
    ∃ d : Doc, Doc.parse j.write { maxZeros := z } = .ok d ∧ d.options = { maxZeros := z } ∧ d.root.Says j.value.content ∧
    fromJson? α j z = match FromJson.read d.root with
      | .ok x => .ok x
      | .error e => .error { e.locate with pos := none } := by
  obtain ⟨d, hd, ho, h⟩ := j.parse_written hs (r := { maxZeros := z }) rfl
  refine ⟨d, hd, ho, h, ?_⟩
  unfold fromJson? Json.writeBytes
  rw [hd]
  rfl

/-- **No error of `fromJson?` has a position.** -/
theorem fromJson?_pos {e : DecodeError} (h : fromJson? α j z = .error e) : e.pos = none := by
  unfold fromJson? at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

section
variable [JsonMeans α] [FromJsonSpec α]

/-- **What `fromJson?` returns** is right for the value of the tree. -/
theorem fromJson?_ok {x : α} (h : fromJson? α j z = .ok x) : Means { maxZeros := z } j.value.content x := by
  unfold fromJson? at h
  split at h
  · next d hd =>
    split at h
    · next y hy =>
      cases h
      obtain ⟨ho, _, _, hs⟩ := Doc.parse_says hd
      have := hs (T := j.write.toList) (c := j.value.content)
        ⟨.inl (Doc.utf8Array_eq.2 (utf8String_toList _)), Json.write_jsonText j {}⟩
      exact ho ▸ FromJsonSpec.reads_ok this hy
    · cases h
  · cases h

/-- **It returns something** if there is something right, the integers of the text of the tree are written in plain digits (`hw`;
INTERIM: to be proved from the writer), and the text fits into the memory that a machine can address. -/
theorem fromJson?_exists (hs : j.write.utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse j.write { maxZeros := z } = .ok d → d.PlainIntegers)
    (hx : ∃ x : α, Means { maxZeros := z } j.value.content x) :
    ∃ x : α, fromJson? α j z = .ok x := by
  obtain ⟨d, hd, ho, h, e⟩ := fromJson?_eq (α := α) (z := z) hs
  obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists h (hw d hd) (ho ▸ hx)
  exact ⟨x, by rw [e, hx]⟩

end

/-- What `toJson` gives is read back, if `Ok` holds for the datum, its integers are written in plain digits (`hw`; INTERIM), and
the text of the tree fits into the memory. -/
theorem fromJson?_toJson [ToJson α] [JsonOk α] [LawfulJson α] (a : α) (ha : Ok none a)
    (hs : (toJson a).write.utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJson a).write { maxZeros := z } = .ok d → d.PlainIntegers) : fromJson? α (toJson a) z = .ok a := by
  obtain ⟨d, hd, ho, h, e⟩ := fromJson?_eq (α := α) (z := z) hs
  rw [e, LawfulJson.read_toJson h (hw d hd) ⟨_, (Json.value_namesDistinct _).value?_content _, .refl _⟩ (by rw [ho]; exact ha)]

end JsonLib
