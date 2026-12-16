/-
# The grammar of JSON texts (RFC 8259 §2–§5)

```
JSON-text = ws value ws
begin-array     = ws %x5B ws  ; [ left square bracket
begin-object    = ws %x7B ws  ; { left curly bracket
end-array       = ws %x5D ws  ; ] right square bracket
end-object      = ws %x7D ws  ; } right curly bracket
name-separator  = ws %x3A ws  ; : colon
value-separator = ws %x2C ws  ; , comma
ws = *( %x20 / %x09 / %x0A / %x0D )
value = false / null / true / object / array / number / string
false = %x66.61.6c.73.65   ; false
null  = %x6e.75.6c.6c      ; null
true  = %x74.72.75.65      ; true
object = begin-object [ member *( value-separator member ) ] end-object
member = string name-separator value
array = begin-array [ value *( value-separator value ) ] end-array
```

"The names within an object SHOULD be unique. […] When the names within an object are not
unique, the behavior of software that receives such an object is unpredictable." (§4)

The relations below carry the mode `m` and the limits `L` of `JsonSpec.Basic`. In `strict` mode
the names of an object must be pairwise distinct and the object denotes its member list; in
`liberal` mode repeated names are admitted and the object denotes any selection of one member
per name (`Select`). The whitespace of `begin-array`, `end-array`, `value-separator`,
`begin-object`, `end-object` and `name-separator` is placed exactly as in the grammar of the
RFC, which is written in Augmented Backus–Naur Form (ABNF).

The grammar of the RFC is also transcribed on its own, without values, in `JsonSpec.Abnf`; the
theorem `isJsonText_iff_abnf` of `JsonSpec.AbnfEquiv` says that the relations below admit, in
liberal mode and without limits, exactly the texts of that grammar.

The sense in which these relations are a grammar, and the respects in which they go beyond one,
are explained in `docs/documentation/grammar.md`.
-/
module

public import JsonSpec.Value
public import JsonSpec.Chars
public import JsonSpec.Number

@[expose] public section

namespace JsonSpec

/-- `%x20 / %x09 / %x0A / %x0D`. -/
def IsWs (c : Char) : Prop := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0d'

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def Ws (cs : List Char) : Prop := ∀ c ∈ cs, IsWs c

instance : DecidablePred IsWs := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance : DecidablePred Ws := fun cs => inferInstanceAs (Decidable (∀ c ∈ cs, IsWs c))

theorem Ws.nil : Ws [] := fun _ h => nomatch h

/-- The names of a member list. -/
def names (ms : List (List Char × Value)) : List (List Char) := ms.map (·.1)

/-- `Select m ms ms'`: the member list `ms'` denoted by an object text whose members, in textual
order, are `ms`. In strict mode `ms' = ms` and the names are pairwise distinct. In liberal mode
`ms'` has pairwise distinct names, consists of members of `ms`, and has a member for every name
occurring in `ms`; thus every choice of one member per name is admitted (§4). -/
def Select (m : Mode) (ms ms' : List (List Char × Value)) : Prop :=
  match m with
  | .strict => ms' = ms ∧ (names ms).Nodup
  | .liberal => (names ms').Nodup ∧ (∀ p ∈ ms', p ∈ ms) ∧ (∀ p ∈ ms, ∃ q ∈ ms', q.1 = p.1)

theorem Select.weaken {m m' : Mode} (hm : Mode.Le m m') {ms ms' : List (List Char × Value)}
    (h : Select m ms ms') : Select m' ms ms' := by
  cases m with
  | liberal =>
    cases m' with
    | liberal => exact h
    | strict => exact absurd hm id
  | strict =>
    obtain ⟨rfl, hnd⟩ := h
    cases m' with
    | strict => exact ⟨rfl, hnd⟩
    | liberal => exact ⟨hnd, fun _ hp => hp, fun p hp => ⟨p, hp, rfl⟩⟩

mutual

/-- `value = false / null / true / object / array / number / string`, together with the
productions `array` and `object`; `ValueText m L cs v` states that `cs` is a `value` production
denoting `v`. -/
inductive ValueText (m : Mode) (L : Limits) : List Char → Value → Prop
  /-- `false = %x66.61.6c.73.65`. -/
  | false_ : ValueText m L ['f', 'a', 'l', 's', 'e'] (.bool false)
  /-- `null = %x6e.75.6c.6c`. -/
  | null_ : ValueText m L ['n', 'u', 'l', 'l'] .null
  /-- `true = %x74.72.75.65`. -/
  | true_ : ValueText m L ['t', 'r', 'u', 'e'] (.bool true)
  /-- `number`. -/
  | number {cs : List Char} {d : Decimal} (h : NumberText L cs d) : ValueText m L cs (.number d)
  /-- `string`. -/
  | string {cs t : List Char} (h : StringText m cs t) : ValueText m L cs (.string t)
  /-- `array = begin-array end-array` (no elements). -/
  | arrayEmpty {w₁ w₂ w₃ w₄ : List Char} (h₁ : Ws w₁) (h₂ : Ws w₂) (h₃ : Ws w₃) (h₄ : Ws w₄) :
      ValueText m L (w₁ ++ '[' :: w₂ ++ w₃ ++ ']' :: w₄) (.array [])
  /-- `array = begin-array value *( value-separator value ) end-array`. -/
  | array {w₁ w₂ inner w₃ w₄ : List Char} {vs : List Value}
      (h₁ : Ws w₁) (h₂ : Ws w₂) (h₃ : Ws w₃) (h₄ : Ws w₄) (h : ElementsText m L inner vs) :
      ValueText m L (w₁ ++ '[' :: w₂ ++ inner ++ w₃ ++ ']' :: w₄) (.array vs)
  /-- `object = begin-object end-object` (no members). -/
  | objectEmpty {w₁ w₂ w₃ w₄ : List Char} (h₁ : Ws w₁) (h₂ : Ws w₂) (h₃ : Ws w₃) (h₄ : Ws w₄) :
      ValueText m L (w₁ ++ '{' :: w₂ ++ w₃ ++ '}' :: w₄) (.object [])
  /-- `object = begin-object member *( value-separator member ) end-object`. -/
  | object {w₁ w₂ inner w₃ w₄ : List Char} {ms ms' : List (List Char × Value)}
      (h₁ : Ws w₁) (h₂ : Ws w₂) (h₃ : Ws w₃) (h₄ : Ws w₄) (h : MembersText m L inner ms)
      (hsel : Select m ms ms') :
      ValueText m L (w₁ ++ '{' :: w₂ ++ inner ++ w₃ ++ '}' :: w₄) (.object ms')

/-- `value *( value-separator value )`. -/
inductive ElementsText (m : Mode) (L : Limits) : List Char → List Value → Prop
  | single {cs : List Char} {v : Value} (h : ValueText m L cs v) : ElementsText m L cs [v]
  | cons {cs w₁ w₂ rest : List Char} {v : Value} {vs : List Value} (h : ValueText m L cs v)
      (h₁ : Ws w₁) (h₂ : Ws w₂) (ih : ElementsText m L rest vs) :
      ElementsText m L (cs ++ w₁ ++ ',' :: w₂ ++ rest) (v :: vs)

/-- `member *( value-separator member )` with `member = string name-separator value`; the
members are listed in textual order. -/
inductive MembersText (m : Mode) (L : Limits) : List Char → List (List Char × Value) → Prop
  | single {ks k w₁ w₂ cs : List Char} {v : Value} (hk : StringText m ks k) (h₁ : Ws w₁)
      (h₂ : Ws w₂) (h : ValueText m L cs v) :
      MembersText m L (ks ++ w₁ ++ ':' :: w₂ ++ cs) [(k, v)]
  | cons {ks k w₁ w₂ cs w₃ w₄ rest : List Char} {v : Value} {ms : List (List Char × Value)}
      (hk : StringText m ks k) (h₁ : Ws w₁) (h₂ : Ws w₂) (h : ValueText m L cs v) (h₃ : Ws w₃)
      (h₄ : Ws w₄) (ih : MembersText m L rest ms) :
      MembersText m L (ks ++ w₁ ++ ':' :: w₂ ++ cs ++ w₃ ++ ',' :: w₄ ++ rest) ((k, v) :: ms)

end

/-- `JSON-text = ws value ws`; `JsonText m L cs v` states that `cs` is a JSON text denoting `v`. -/
def JsonText (m : Mode) (L : Limits) (cs : List Char) (v : Value) : Prop :=
  ∃ w₁ body w₂, Ws w₁ ∧ Ws w₂ ∧ cs = w₁ ++ body ++ w₂ ∧ ValueText m L body v

/-- `cs` is a JSON text of RFC 8259 within the limits `L` (liberal mode, so that exactly the
texts admitted by the grammar of the RFC are admitted; for `L = Limits.none` this is the theorem
`isJsonText_iff_abnf` of `JsonSpec.AbnfEquiv`). -/
def IsJsonText (L : Limits) (cs : List Char) : Prop := ∃ v, JsonText .liberal L cs v

end JsonSpec
