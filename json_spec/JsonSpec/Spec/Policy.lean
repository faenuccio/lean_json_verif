/-
# What software makes of a JSON text: policies

What a JSON text says is a `Content`, and there is exactly one for each text. RFC 8259 (Request for
Comments 8259) observes that software differs in what it makes of two kinds of content.

* *A lone surrogate* in a string: "The behavior of software that receives JSON texts containing such
  values is unpredictable; for example, implementations might return different values for the length of a
  string value or even suffer fatal runtime exceptions." (§8.2)
* *A repeated name* in an object: "When the names within an object are not unique, the behavior of
  software that receives such an object is unpredictable. Many implementations report the last name/value
  pair only. Other implementations report an error or fail to parse the object, and some implementations
  report all of the name/value pairs, including duplicates." (§4)

A `Policy` names what is done in either case, and `Content.value?` carries it out: it turns a content
into an ordinary value (`JsonSpec.Value`), in which strings consist of characters and the names
within an object are distinct, or refuses it (`none`). A content without lone surrogates and repeated names has
the same value under every policy (`Content.value?_of_strict`, in `JsonSpec.Proofs.Properties`).

**What is the RFC's.** It names three behaviours for repeated names: to report the last, to refuse, and to report all
(the content itself). To keep the first is an addition of this project. To refuse lone surrogates is within the limits
on the "character contents of strings" that §9 permits; to replace them by U+FFFD is an addition of this project.

**What is not a policy here.** Software that reports all members, and lone surrogates as they are,
returns the content itself. Other software does something in between. `JSON.parse` of JavaScript and
the module `json` of Python keep lone surrogates in strings and names, but of the members with the
same name only the last: this is neither a `Policy`, whose values have strings of characters, nor the
content. Such software is described by a `Treatment` (`JsonSpec.Spec.Treatment`), which makes the same choices
on the content itself.

**The order of the two steps, and a danger.** The strings are interpreted first, names included, and
the names are compared afterwards; this is why the names of a value are always distinct. When lone
surrogates are replaced by U+FFFD, different names may become equal: in `{"\uD800": 1, "\uDC00": 2}` the
names differ, code unit by code unit (§8.3), and both become U+FFFD. The policy for repeated names then
decides: with `reject` the text is refused, with `keepFirst` or `keepLast` a member is lost although
no name was repeated in the text. Other software, which compares the code units, sees two members.
Such a difference matters, for instance, when one program checks a text and another acts on it. If the
first refuses what `Policy.strict` refuses, the difference cannot arise: on the remaining texts all
policies agree (`StrictText.hasValue`), and by §4 and §8.2 software agrees on the strings and on which
name has which value. It need not agree on numbers: `[9007199254740993,1e400,-0]` has a value under
`Policy.strict`, and there is software that rounds the first number, overflows on the second, or
distinguishes the third from 0. The numbers on which the RFC expects agreement are the subject of
`JsonSpec.Related.Interoperability`. Software may also refuse a text for its size or depth (§9).

A content is refused when any part of it is, also when that part belongs to a member that would not be
kept.
-/
module

public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Value
public import JsonSpec.Spec.Rfc8259

@[expose] public section

namespace JsonSpec

/-- What is done with a lone surrogate in a string or a name. -/
inductive LoneSurrogates where
  /-- The content is refused. -/
  | reject
  /-- Each lone surrogate is replaced by U+FFFD, the replacement character. The RFC does not mention this. -/
  | replace
  deriving DecidableEq, Repr

/-- What is done with members of one object that have the same name. -/
inductive RepeatedNames where
  /-- The content is refused. -/
  | reject
  /-- Of the members with the same name the first is kept. The RFC does not mention this. -/
  | keepFirst
  /-- Of the members with the same name the last is kept. -/
  | keepLast
  deriving DecidableEq, Repr

/-- How a content is turned into a value. -/
structure Policy where
  loneSurrogates : LoneSurrogates
  repeatedNames : RepeatedNames
  deriving DecidableEq, Repr

/-- The policy that refuses both. It makes no choice on behalf of the author of the text. -/
def Policy.strict : Policy := ⟨.reject, .reject⟩

/-- The characters of a string, given by its code units. -/
def LoneSurrogates.apply : LoneSurrogates → List UInt16 → Option (List Char)
  | .reject, us => (characters us).mapM id
  | .replace, us => some ((characters us).map (·.getD '\uFFFD'))

/-- The members that are the first with their name. -/
def selectFirst {α β : Type} [DecidableEq α] : List (α × β) → List (α × β)
  | [] => []
  | p :: ms => p :: (selectFirst ms).filter (·.1 ≠ p.1)

/-- The members that are the last with their name, each in its own place. JavaScript puts the last value in
the place of the first member with the name instead; the order is immaterial, and values are to be
compared up to `Value.Equiv`, which disregards it. -/
def selectLast {α β : Type} [DecidableEq α] : List (α × β) → List (α × β)
  | [] => []
  | p :: ms => if p.1 ∈ names ms then selectLast ms else p :: selectLast ms

/-- The members of an object, given those of the text. -/
def RepeatedNames.apply {α β : Type} [DecidableEq α] : RepeatedNames → List (α × β) →
    Option (List (α × β))
  | .reject, ms => if (names ms).Nodup then some ms else none
  | .keepFirst, ms => some (selectFirst ms)
  | .keepLast, ms => some (selectLast ms)

mutual

/-- The value that the policy `p` gives to a content, or `none` if `p` refuses it. -/
def Content.value? (p : Policy) : Content → Option Value
  | .null => some .null
  | .bool b => some (.bool b)
  | .number d => some (.number d)
  | .string us => (p.loneSurrogates.apply us).map .string
  | .array es => (Content.values? p es).map .array
  | .object ms => ((Content.members? p ms).bind p.repeatedNames.apply).map .object

/-- The values of the elements of an array; all of them must have one. -/
def Content.values? (p : Policy) : List Content → Option (List Value)
  | [] => some []
  | c :: es =>
    match Content.value? p c, Content.values? p es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The members of an object with their names and contents interpreted, before the policy for repeated
names is applied; all of them must have a name and a value. -/
def Content.members? (p : Policy) : List (List UInt16 × Content) →
    Option (List (List Char × Value))
  | [] => some []
  | (k, c) :: ms =>
    match p.loneSurrogates.apply k, Content.value? p c, Content.members? p ms with
    | some k', some v, some ms' => some ((k', v) :: ms')
    | _, _, _ => none

end

/-- `HasValue p cs v`: the text `cs` is a JSON text, and the policy `p` gives the value `v` to what it
says. For each policy there is at most one such value
(`HasValue.unique`, in `JsonSpec.Proofs.Texts`).

**Stating that a parser is right.** This is done by `Parser.Conforms` (`JsonSpec.Spec.Conformance`). Whoever
states it directly in terms of `HasValue` has to observe the following. Fix the policy `p` first, and
then quantify over the texts: if the policy may depend on the text, the parser may choose one for each text
anew. *Soundness*: whatever the parser accepts has a value under `p`, and the parser returns it, up to `Value.Equiv`.
*Completeness*: the parser accepts every `cs` with `∃ v, HasValue p cs v`. For a policy that refuses
some contents, completeness must not be stated as `IsJsonText cs → …`: a parser that is sound for
`Policy.strict` has to refuse the JSON text `"\uD800"`. For a policy that rejects nothing the two
conditions are the same (`isJsonText_iff_exists_hasValue`). -/
def HasValue (p : Policy) (cs : List Char) (v : Value) : Prop :=
  ∃ c, JsonText cs c ∧ c.value? p = some v

/-- The strict reading: `cs` is a JSON text in which no surrogate stands alone and no name is repeated
within an object, and its value is `v`. All policies agree on such a text (`StrictText.hasValue`). A
generator does well to write such texts only, since software then agrees on the strings and on which
name has which value (§4, §8.2); for the numbers see `JsonSpec.Related.Interoperability`. -/
abbrev StrictText : List Char → Value → Prop := HasValue .strict

end JsonSpec
