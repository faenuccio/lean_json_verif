/-
# The strict reading, without reference to a policy

**No definition of the specification uses this file.** The strict value of a text is defined by the policy
that rejects lone surrogates and repeated names (`StrictText`, in `JsonSpec.Spec.Policy`). It can be
described without policies: it is `v` exactly when the text says `v.content`, which is `v` with its strings
in UTF-16, and the names of `v` are distinct. This is the theorem `strictText_iff`
(`JsonSpec.Proofs.Properties`):

  `StrictText L cs v ↔ JsonText L cs v.content ∧ v.NamesDistinct`

A reader who needs the strict reading only may take that statement as its definition, and read this file in
place of `JsonSpec.Spec.Policy`. The definitions serve other theorems too: the values that texts have under
any policy are those with distinct names (`exists_hasValue_iff`).
-/
module

public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Value

@[expose] public section

namespace JsonSpec

namespace Value

/-- The names within every object of the value, at every depth, are pairwise distinct. -/
inductive NamesDistinct : Value → Prop
  | null : NamesDistinct .null
  | bool (b : Bool) : NamesDistinct (.bool b)
  | number (d : Decimal) : NamesDistinct (.number d)
  | string (s : List Char) : NamesDistinct (.string s)
  | array {vs : List Value} (h : ∀ v ∈ vs, NamesDistinct v) : NamesDistinct (.array vs)
  | object {ms : List (List Char × Value)} (hnd : (names ms).Nodup)
      (h : ∀ p ∈ ms, NamesDistinct p.2) : NamesDistinct (.object ms)

end Value

mutual

/-- The content that states the value `v`: the same, with every string and name in UTF-16. -/
def Value.content : Value → Content
  | .null => .null
  | .bool b => .bool b
  | .number d => .number d
  | .string s => .string (utf16String s)
  | .array vs => .array (Value.contents vs)
  | .object ms => .object (Value.memberContents ms)

/-- The contents of the elements of an array. -/
def Value.contents : List Value → List Content
  | [] => []
  | v :: vs => v.content :: Value.contents vs

/-- The contents of the members of an object. -/
def Value.memberContents : List (List Char × Value) → List (List UInt16 × Content)
  | [] => []
  | (k, v) :: ms => (utf16String k, v.content) :: Value.memberContents ms

end

end JsonSpec
