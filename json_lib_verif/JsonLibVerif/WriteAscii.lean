/-
# The option `asciiOnly`

`Json.write_ascii`: with this option only characters below U+0080 are written. That the text still has the value of the
tree is part of `Json.write_strict`, which holds for all options.
-/
module

public import JsonLibVerif.WriteValid
import all Init.Data.Repr

public section

namespace JsonLib

open JsonSpec Internal

/-- Only characters below U+0080. -/
@[expose] def Ascii (cs : List Char) : Prop := ∀ c ∈ cs, c.toNat < 0x80

instance (cs : List Char) : Decidable (Ascii cs) := inferInstanceAs (Decidable (∀ c ∈ cs, _))

namespace Internal

theorem ascii_nil : Ascii [] := fun _ h => nomatch h
theorem ascii_cons {c : Char} {cs : List Char} : Ascii (c :: cs) ↔ c.toNat < 0x80 ∧ Ascii cs := List.forall_mem_cons
theorem ascii_append {cs ds : List Char} : Ascii (cs ++ ds) ↔ Ascii cs ∧ Ascii ds := List.forall_mem_append

theorem ascii_ws {cs : List Char} (h : Ws cs) : Ascii cs := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl | rfl <;> decide

theorem ascii_digits {cs : List Char} (h : ∀ c ∈ cs, IsDigit c) : Ascii cs := fun c hc => digit_ascii (h c hc)

theorem ascii_fixedText (c f : Nat) : Ascii (fixedText c f) := by
  rw [fixedText_eq]
  split
  · exact ascii_digits toDigits_digits
  · exact ascii_append.2 ⟨ascii_digits toDigits_digits, ascii_cons.2 ⟨by decide, ascii_digits lastDigits_digits⟩⟩

theorem ascii_scientificText (c : Nat) (x : Int) : Ascii (scientificText c x) := by
  unfold scientificText
  exact ascii_append.2 ⟨ascii_fixedText _ _, ascii_cons.2 ⟨by decide, ascii_cons.2 ⟨by split <;> decide, ascii_digits toDigits_digits⟩⟩⟩

theorem ascii_numberText (n : JsonNumber) (js : Bool) (zeros : Option Nat) : Ascii (numberText n js zeros) := by
  unfold numberText
  refine ascii_append.2 ⟨by unfold signText; split <;> simp [Ascii], ?_⟩
  repeat' split
  · exact ascii_append.2 ⟨ascii_digits toDigits_digits, fun c hc => by rw [List.eq_of_mem_replicate hc]; decide⟩
  · exact ascii_scientificText _ _
  · exact ascii_scientificText _ _
  · exact ascii_fixedText _ _

theorem digitChar_ascii : ∀ d < 16, (Nat.digitChar d).toNat < 0x80 := by decide

theorem ascii_unitText {n : Nat} (h : n < 65536) : Ascii (unitText n) := by
  have := digitChar_ascii
  simp only [unitText, ascii_cons]
  exact ⟨by decide, by decide, this _ (by omega), this _ (by omega), this _ (by omega), this _ (by omega), ascii_nil⟩

theorem ascii_escapedText (c : Char) : Ascii (escapedText true c) := by
  unfold escapedText
  split
  · decide
  split
  · decide
  split
  · split
    · intro d hd
      obtain ⟨u, _, hd⟩ := List.mem_flatMap.1 hd
      exact ascii_unitText u.toNat_lt d hd
    · next h => exact ascii_cons.2 ⟨by simp at h; omega, ascii_nil⟩
  repeat' split
  all_goals first
    | decide
    | exact ascii_unitText (n := c.toNat) (by omega)

theorem ascii_stringText (s : String) : Ascii (stringText true s) := by
  refine ascii_append.2 ⟨ascii_cons.2 ⟨by decide, fun d hd => ?_⟩, by decide⟩
  obtain ⟨c, _, hd⟩ := List.mem_flatMap.1 hd
  exact ascii_escapedText c d hd

variable {sp : Space}

theorem ascii_before (hs : sp.Ok) (d : Nat) (first : Bool) : Ascii (sp.before d first) := by
  unfold Space.before
  split
  · exact ascii_ws (hs.first d)
  · exact ascii_cons.2 ⟨by decide, ascii_ws (hs.next d)⟩

theorem ascii_closing (hs : sp.Ok) (d : Nat) (first : Bool) {c : Char} (hc : c.toNat < 0x80) :
    Ascii (sp.closing d first c) := by
  unfold Space.closing
  refine ascii_append.2 ⟨?_, ascii_cons.2 ⟨hc, ascii_nil⟩⟩
  split
  · exact ascii_nil
  · exact ascii_ws (hs.last _)

end Internal

variable {sp : Space}

mutual
theorem Json.ascii_text (hs : sp.Ok) (d : Nat) : ∀ j : Json, Ascii (j.text sp true d)
  | .null | .bool true | .bool false => by rw [Json.text]; decide
  | .number n c x h => ascii_numberText ⟨n, c, x, h⟩ sp.js sp.zeros
  | .str s => ascii_stringText s
  | .arr ⟨es⟩ => ascii_cons.2 ⟨by decide, Json.ascii_elementsText hs _ _ es⟩
  | .obj ns ⟨vs⟩ => ascii_cons.2 ⟨by decide, Json.ascii_membersText hs _ _ vs _⟩

theorem Json.ascii_elementsText (hs : sp.Ok) (d : Nat) (first : Bool) : ∀ vs : List Json,
    Ascii (Json.elementsText sp true d first vs)
  | [] => ascii_closing hs _ _ (by decide)
  | v :: vs => by
    rw [Json.elementsText]
    exact ascii_append.2 ⟨ascii_append.2 ⟨ascii_before hs _ _, Json.ascii_text hs d v⟩, Json.ascii_elementsText hs _ _ vs⟩

theorem Json.ascii_membersText (hs : sp.Ok) (d : Nat) (first : Bool) : ∀ (vs : List Json) (ks : List String),
    Ascii (Json.membersText sp true d first ks vs)
  | [], _ => ascii_closing hs _ _ (by decide)
  | v :: vs, [] => ascii_closing hs _ _ (by decide)
  | v :: vs, k :: ks => by
    rw [Json.membersText]
    exact ascii_append.2 ⟨ascii_append.2 ⟨ascii_append.2 ⟨ascii_append.2 ⟨ascii_before hs _ _, ascii_stringText k⟩,
      ascii_cons.2 ⟨by decide, ascii_ws hs.colon⟩⟩, Json.ascii_text hs d v⟩, Json.ascii_membersText hs _ _ vs ks⟩
end

/-- **With `asciiOnly` nothing beyond U+007F is written.** -/
theorem Json.write_ascii (j : Json) {o : WriteOptions} (ho : o.asciiOnly = true) : Ascii (j.write o).toList := by
  rw [write_toList, ho]
  exact j.ascii_text o.space_ok 0

end JsonLib
