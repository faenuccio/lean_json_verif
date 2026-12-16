/-
# What an index says about a text

`Entry T b es c`: the numbers `es`, which stand in the index from position `b`, describe a value of the text
`T` that says `c`. This is the specification of the index; the accessors of a document are to be proved
from it. Positions in the text count bytes of its UTF-8 encoding.
-/
module

public import JsonLibNewVerif.Feed

public section

namespace JsonLib.Internal

open JsonSpec

/-- The number of bytes of a text. -/
@[expose] def pos (T : List Char) : Nat := (utf8String T).length

/-- `k₁`, `k₂` are the entry of a string of `T` with the code units `us`. -/
@[expose] def StringEntry (T : List Char) (k₁ k₂ : Nat) (us : List UInt16) : Prop :=
  ∃ T₁ x T₂, T = T₁ ++ x ++ T₂ ∧ Rfc8259.Matches .string x us ∧ k₁ = 8 * pos T₁ + kString ∧
    k₂ = 2 * pos (T₁ ++ x) + (decide ('\\' ∈ x)).toNat

mutual
inductive Entry : List Char → Nat → List Nat → Content → Prop
  | null (T₁ T₂ : List Char) (b : Nat) :
      Entry (T₁ ++ ['n', 'u', 'l', 'l'] ++ T₂) b [8 * pos T₁ + kNull, pos (T₁ ++ ['n', 'u', 'l', 'l'])] .null
  | true_ (T₁ T₂ : List Char) (b : Nat) :
      Entry (T₁ ++ ['t', 'r', 'u', 'e'] ++ T₂) b [8 * pos T₁ + kTrue, pos (T₁ ++ ['t', 'r', 'u', 'e'])]
        (.bool true)
  | false_ (T₁ T₂ : List Char) (b : Nat) :
      Entry (T₁ ++ ['f', 'a', 'l', 's', 'e'] ++ T₂) b
        [8 * pos T₁ + kFalse, pos (T₁ ++ ['f', 'a', 'l', 's', 'e'])] (.bool false)
  | number {T₁ x T₂ : List Char} {d : Decimal} (b : Nat) (h : Rfc8259.Matches .number x d) :
      Entry (T₁ ++ x ++ T₂) b [8 * pos T₁ + kNumber, pos (T₁ ++ x)] (.number d)
  | string {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (b : Nat) (h : StringEntry T k₁ k₂ us) :
      Entry T b [k₁, k₂] (.string us)
  | array {T₁ x T₂ : List Char} {b : Nat} {es : List Nat} {cs : List Content}
      (hx : ValueText .none ('[' :: (x ++ [']'])) (.array cs))
      (h : Elements (T₁ ++ '[' :: (x ++ [']']) ++ T₂) (b + 2) es cs) :
      Entry (T₁ ++ '[' :: (x ++ [']']) ++ T₂) b ((8 * pos T₁ + kArray) :: (b + 2 + es.length) :: es) (.array cs)
  | object {T₁ x T₂ : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)}
      (hx : ValueText .none ('{' :: (x ++ ['}'])) (.object ms))
      (h : Members (T₁ ++ '{' :: (x ++ ['}']) ++ T₂) (b + 2) es ms) :
      Entry (T₁ ++ '{' :: (x ++ ['}']) ++ T₂) b ((8 * pos T₁ + kObject) :: (b + 2 + es.length) :: es) (.object ms)
/-- The entries of the elements of an array, one after the other. -/
inductive Elements : List Char → Nat → List Nat → List Content → Prop
  | nil (T : List Char) (b : Nat) : Elements T b [] []
  | snoc {T : List Char} {b : Nat} {es e : List Nat} {cs : List Content} {c : Content}
      (h : Elements T b es cs) (h' : Entry T (b + es.length) e c) : Elements T b (es ++ e) (cs ++ [c])
/-- The entries of the members of an object, each a name and a value. -/
inductive Members : List Char → Nat → List Nat → List (List UInt16 × Content) → Prop
  | nil (T : List Char) (b : Nat) : Members T b [] []
  | snoc {T : List Char} {b : Nat} {es e : List Nat} {k₁ k₂ : Nat} {k : List UInt16}
      {ms : List (List UInt16 × Content)} {c : Content} (h : Members T b es ms)
      (hk : StringEntry T k₁ k₂ k) (h' : Entry T (b + es.length + 2) e c) :
      Members T b (es ++ k₁ :: k₂ :: e) (ms ++ [(k, c)])
end

theorem StringEntry.append {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (U : List Char) : StringEntry (T ++ U) k₁ k₂ us := by
  obtain ⟨T₁, x, T₂, rfl, h⟩ := h
  exact ⟨T₁, x, T₂ ++ U, by simp, h⟩

mutual
/-- The description remains true when the text goes on. -/
theorem Entry.append {T : List Char} {b : Nat} {es : List Nat} {c : Content} (U : List Char) :
    Entry T b es c → Entry (T ++ U) b es c
  | .null T₁ T₂ b => by rw [List.append_assoc]; exact .null ..
  | .true_ T₁ T₂ b => by rw [List.append_assoc]; exact .true_ ..
  | .false_ T₁ T₂ b => by rw [List.append_assoc]; exact .false_ ..
  | .number b h => by rw [List.append_assoc]; exact .number b h
  | .string b h => .string b (h.append U)
  | .array hx h => by
    have := h.append U
    rw [List.append_assoc] at this ⊢; exact .array hx this
  | .object hx h => by
    have := h.append U
    rw [List.append_assoc] at this ⊢; exact .object hx this
theorem Elements.append {T : List Char} {b : Nat} {es : List Nat} {cs : List Content} (U : List Char) :
    Elements T b es cs → Elements (T ++ U) b es cs
  | .nil .. => .nil ..
  | .snoc h h' => .snoc (h.append U) (h'.append U)
theorem Members.append {T : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)}
    (U : List Char) : Members T b es ms → Members (T ++ U) b es ms
  | .nil .. => .nil ..
  | .snoc h hk h' => .snoc (h.append U) (hk.append U) (h'.append U)
end

/-! An index has two numbers for each entry. -/

mutual
theorem Entry.even {T : List Char} {b : Nat} {es : List Nat} {c : Content} : Entry T b es c → es.length % 2 = 0
  | .null .. | .true_ .. | .false_ .. | .number .. | .string .. => by simp
  | .array _ h => by have := h.even; simp only [List.length_cons]; omega
  | .object _ h => by have := h.even; simp only [List.length_cons]; omega
theorem Elements.even {T : List Char} {b : Nat} {es : List Nat} {cs : List Content} :
    Elements T b es cs → es.length % 2 = 0
  | .nil .. => rfl
  | .snoc h h' => by have := h.even; have := h'.even; simp only [List.length_append]; omega
theorem Members.even {T : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)} :
    Members T b es ms → es.length % 2 = 0
  | .nil .. => rfl
  | .snoc h _ h' => by
    have := h.even; have := h'.even
    simp only [List.length_append, List.length_cons]; omega
end

end JsonLib.Internal
