/-
# The grammar of JSON texts as relations (RFC 8259 §2–§5)

**This is a tool for proofs, not a part of the specification.** The grammar that has to be compared with the RFC
is `JsonSpec.Spec.Rfc8259`. The relations of this directory say the same (`jsonText_iff`, in
`JsonSpec.Proofs.Rfc8259`). In a proof about a parser or a printer they are more convenient: there is one
constructor for each way in which a text can be built, and limits on numbers are carried along.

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

There is one relation for each of these rules, between a text and what it says (`JsonSpec.Content`), and
one constructor for each alternative of the rule; the optional part of `array` and of `object` gives two
alternatives, and the sequence `value *( value-separator value )` inside it, which has no name in the
RFC, a relation of its own (`ElementsText`), as does that of the members (`MembersText`). The names of
the constructors and of their hypotheses follow the rule. Each constructor states the meaning beside the
production: an array says the list of what its elements say, and an object the list of its members, all
of them, in the order of the text. What a production says is determined by what its parts say, and is
never a choice. No hypothesis denies that some text belongs to one of the relations, or looks at the text
before or after the production. A text says one thing (`JsonTextWithin.unique`, in `JsonSpec.Proofs.Complete`).

The RFC recommends that names be unique ("The names within an object SHOULD be unique." §4) and
describes what software does when they are not. That is not a property of the text; see
`JsonSpec.Spec.Policy`.

The relations carry the limits `L` of `JsonSpec.Relations.Limits`, which concern numbers only; `NumberLimits.none` gives
the grammar of the RFC. The sense in which these relations are a grammar, and the respects in which they go beyond one,
are explained in `docs/documentation/grammar.md`.
-/
module

public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Policy
public import JsonSpec.Relations.Chars
public import JsonSpec.Relations.Number

@[expose] public section

namespace JsonSpec

/-- `%x20 / %x09 / %x0A / %x0D`. -/
def IsWs (c : Char) : Prop := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0d'

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def Ws (cs : List Char) : Prop := ∀ c ∈ cs, IsWs c

/-- The form `ws %xNN ws` of the six structural characters: the character `c` with whitespace on either
side. -/
def Structural (c : Char) (cs : List Char) : Prop := ∃ w w', cs = w ++ c :: w' ∧ Ws w ∧ Ws w'

/-- `begin-array = ws %x5B ws`. -/
abbrev BeginArray := Structural '['
/-- `begin-object = ws %x7B ws`. -/
abbrev BeginObject := Structural '{'
/-- `end-array = ws %x5D ws`. -/
abbrev EndArray := Structural ']'
/-- `end-object = ws %x7D ws`. -/
abbrev EndObject := Structural '}'
/-- `name-separator = ws %x3A ws`. -/
abbrev NameSeparator := Structural ':'
/-- `value-separator = ws %x2C ws`. -/
abbrev ValueSeparator := Structural ','

mutual

/-- `value = false / null / true / object / array / number / string`; `ValueText L cs c` states that
`cs` is a `value` production which says `c`. -/
inductive ValueText (L : NumberLimits) : List Char → Content → Prop
  /-- `false = %x66.61.6c.73.65`. -/
  | false_ : ValueText L ['f', 'a', 'l', 's', 'e'] (.bool false)
  /-- `null = %x6e.75.6c.6c`. -/
  | null_ : ValueText L ['n', 'u', 'l', 'l'] .null
  /-- `true = %x74.72.75.65`. -/
  | true_ : ValueText L ['t', 'r', 'u', 'e'] (.bool true)
  /-- `object`. -/
  | object {cs : List Char} {ms : List (List UInt16 × Content)} (h : ObjectText L cs ms) :
      ValueText L cs (.object ms)
  /-- `array`. -/
  | array {cs : List Char} {es : List Content} (h : ArrayText L cs es) : ValueText L cs (.array es)
  /-- `number`. -/
  | number {cs : List Char} {d : Decimal} (h : NumberText L cs d) : ValueText L cs (.number d)
  /-- `string`. -/
  | string {cs : List Char} {us : List UInt16} (h : StringText cs us) : ValueText L cs (.string us)

/-- `object = begin-object [ member *( value-separator member ) ] end-object`. -/
inductive ObjectText (L : NumberLimits) : List Char → List (List UInt16 × Content) → Prop
  /-- `begin-object end-object`. -/
  | empty {b e : List Char} (hb : BeginObject b) (he : EndObject e) : ObjectText L (b ++ e) []
  /-- `begin-object member *( value-separator member ) end-object`. -/
  | members {b cs e : List Char} {ms : List (List UInt16 × Content)} (hb : BeginObject b)
      (h : MembersText L cs ms) (he : EndObject e) : ObjectText L (b ++ cs ++ e) ms

/-- `member *( value-separator member )`. -/
inductive MembersText (L : NumberLimits) : List Char → List (List UInt16 × Content) → Prop
  /-- `member`. -/
  | single {cs : List Char} {m : List UInt16 × Content} (h : MemberText L cs m) :
      MembersText L cs [m]
  /-- `member value-separator` and further members. -/
  | cons {cs s cs' : List Char} {m : List UInt16 × Content} {ms : List (List UInt16 × Content)}
      (h : MemberText L cs m) (hs : ValueSeparator s) (ih : MembersText L cs' ms) :
      MembersText L (cs ++ s ++ cs') (m :: ms)

/-- `member = string name-separator value`. -/
inductive MemberText (L : NumberLimits) : List Char → List UInt16 × Content → Prop
  | mk {ks s cs : List Char} {k : List UInt16} {c : Content} (hk : StringText ks k)
      (hs : NameSeparator s) (h : ValueText L cs c) : MemberText L (ks ++ s ++ cs) (k, c)

/-- `array = begin-array [ value *( value-separator value ) ] end-array`. -/
inductive ArrayText (L : NumberLimits) : List Char → List Content → Prop
  /-- `begin-array end-array`. -/
  | empty {b e : List Char} (hb : BeginArray b) (he : EndArray e) : ArrayText L (b ++ e) []
  /-- `begin-array value *( value-separator value ) end-array`. -/
  | elements {b cs e : List Char} {es : List Content} (hb : BeginArray b)
      (h : ElementsText L cs es) (he : EndArray e) : ArrayText L (b ++ cs ++ e) es

/-- `value *( value-separator value )`. -/
inductive ElementsText (L : NumberLimits) : List Char → List Content → Prop
  /-- `value`. -/
  | single {cs : List Char} {c : Content} (h : ValueText L cs c) : ElementsText L cs [c]
  /-- `value value-separator` and further values. -/
  | cons {cs s cs' : List Char} {c : Content} {es : List Content} (h : ValueText L cs c)
      (hs : ValueSeparator s) (ih : ElementsText L cs' es) :
      ElementsText L (cs ++ s ++ cs') (c :: es)

end

/-- `JSON-text = ws value ws`; `JsonTextWithin L cs c` states that `cs` is a JSON text, within the limits
`L`, which says `c`. -/
def JsonTextWithin (L : NumberLimits) (cs : List Char) (c : Content) : Prop :=
  ∃ w₁ body w₂, Ws w₁ ∧ Ws w₂ ∧ cs = w₁ ++ body ++ w₂ ∧ ValueText L body c

/-- `cs` is a JSON text within the limits `L`: it says something. -/
def IsJsonTextWithin (L : NumberLimits) (cs : List Char) : Prop := ∃ c, JsonTextWithin L cs c

/-- The text `cs` is a JSON text within the limits `L`, and the policy `p` gives the value `v` to what it
says. -/
def HasValueWithin (p : Policy) (L : NumberLimits) (cs : List Char) (v : Value) : Prop :=
  ∃ c, JsonTextWithin L cs c ∧ c.value? p = some v

end JsonSpec
