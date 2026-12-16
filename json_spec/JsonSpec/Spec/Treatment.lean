/-
# What software returns for a JSON text, as a content

`JsonSpec.Spec.Policy` turns what a text says into a `Value`. Not all software returns values in that sense: a
document may keep every member of an object, and `JSON.parse` of JavaScript keeps lone surrogates. This
file describes what software returns by a `Content` in every case, so that one definition of conformance
(`JsonSpec.Spec.Conformance`) covers all of it.

**The two choices.** RFC 8259 (Request for Comments 8259) observes that software differs on lone surrogates
(§8.2) and on repeated names (§4). A `Treatment` names what is done with each: one of the choices of
`JsonSpec.Spec.Policy`, or nothing, and then they are returned as they stand in the text. For example:

| | lone surrogates | repeated names |
|---|---|---|
| refuses both (`Treatment.strict`) | `some .reject` | `some .reject` |
| returns all that the text says (`Treatment.keepAll`) | `none` | `none` |
| JavaScript's `JSON.parse`, Python's `json` | `none` | `some .keepLast` |

The last line describes these two programs in this respect only. As they are, they do not conform, since they return
an infinity for `1E400`, which is not a number. With a function around them that refuses such numbers, they can
(see the field `rounding` of `ParserDeclaration`).

A document may also keep lone surrogates and refuse repeated names. Where both choices are those of a
`Policy`, the treatment (`Policy.treatment`) returns the value that the policy gives, with its
strings in UTF-16 (`Content.treat?_ofPolicy`, in `JsonSpec.Proofs.Conformance`).

**When the right content has been returned.** `Content.Matches` compares what should be returned with what
is. It disregards the order of members with different names ("An object is an unordered collection", §1),
and it allows each number to be rounded as the software declares. Members with the same name have to be
returned in the order of the text, since it decides which of them is the first and which the last.
-/
module

public import JsonSpec.Spec.Policy

@[expose] public section

namespace JsonSpec

/-- What software does with lone surrogates and with repeated names; `none` means that it returns them as they
stand in the text. -/
structure Treatment where
  loneSurrogates : Option LoneSurrogates
  repeatedNames : Option RepeatedNames
  deriving DecidableEq, Repr

/-- The treatment that returns all that the text says. A parser has it unless it declares another. -/
def Treatment.keepAll : Treatment := ⟨none, none⟩

/-- The treatment that refuses both. A generator has it unless it declares another. A content that it does not
refuse has neither lone surrogates nor repeated names, and every treatment returns it as it is. -/
def Treatment.strict : Treatment := ⟨some .reject, some .reject⟩

/-- The treatment that makes the choices of the policy `p`. -/
def Policy.treatment (p : Policy) : Treatment := ⟨some p.loneSurrogates, some p.repeatedNames⟩

/-- What becomes of a string or a name. -/
def Treatment.string (t : Treatment) (us : List UInt16) : Option (List UInt16) :=
  match t.loneSurrogates with
  | none => some us
  | some r => (r.apply us).map utf16String

/-- What becomes of the members of an object. Names are compared code unit by code unit (§8.3). -/
def Treatment.members (t : Treatment) (ms : List (List UInt16 × Content)) :
    Option (List (List UInt16 × Content)) :=
  match t.repeatedNames with
  | none => some ms
  | some r => r.apply ms

mutual

/-- What is returned for a content, or `none` if it is refused. As under a `Policy`, names are compared after
lone surrogates have been treated, and a content is refused when any part of it is. -/
def Content.treat? (t : Treatment) : Content → Option Content
  | .null => some .null
  | .bool b => some (.bool b)
  | .number d => some (.number d)
  | .string us => (t.string us).map .string
  | .array es => (Content.treatElements? t es).map .array
  | .object ms => ((Content.treatMembers? t ms).bind t.members).map .object

/-- What is returned for the elements of an array. -/
def Content.treatElements? (t : Treatment) : List Content → Option (List Content)
  | [] => some []
  | c :: es =>
    match Content.treat? t c, Content.treatElements? t es with
    | some c', some es' => some (c' :: es')
    | _, _ => none

/-- What is returned for the names and the contents of members, before repeated names are treated. -/
def Content.treatMembers? (t : Treatment) : List (List UInt16 × Content) →
    Option (List (List UInt16 × Content))
  | [] => some []
  | (k, c) :: ms =>
    match t.string k, Content.treat? t c, Content.treatMembers? t ms with
    | some k', some c', some ms' => some ((k', c') :: ms')
    | _, _, _ => none

end

/-- What the members named `k` say, in their order. -/
def Content.named (k : List UInt16) (ms : List (List UInt16 × Content)) : List Content :=
  (ms.filter (·.1 = k)).map (·.2)

/-- `Content.Matches R c c'`: `c'` is `c`, except that members with different names may be in another order, and
that a number `d` may have become a number `d'` with `R d d'`. With equality for `R`, numbers are the same.

Arrays are compared position by position. Objects are compared name by name: for each name both have
equally many members, and these are compared position by position. -/
inductive Content.Matches (R : Decimal → Decimal → Prop) : Content → Content → Prop
  | null : Matches R .null .null
  | bool (b : Bool) : Matches R (.bool b) (.bool b)
  | number {d d' : Decimal} (h : R d d') : Matches R (.number d) (.number d')
  | string (us : List UInt16) : Matches R (.string us) (.string us)
  | array {es es' : List Content} (hlen : es.length = es'.length)
      (h : ∀ i (hi : i < es.length) (hi' : i < es'.length), Matches R es[i] es'[i]) :
      Matches R (.array es) (.array es')
  | object {ms ms' : List (List UInt16 × Content)}
      (hlen : ∀ k, (named k ms).length = (named k ms').length)
      (h : ∀ k i (hi : i < (named k ms).length) (hi' : i < (named k ms').length),
        Matches R (named k ms)[i] (named k ms')[i]) :
      Matches R (.object ms) (.object ms')

end JsonSpec
