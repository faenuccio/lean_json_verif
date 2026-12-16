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
within an object are distinct, or refuses it (`none`). Software that reports everything has no policy
here: what it returns is the content itself. A content without lone surrogates and repeated names has
the same value under every policy (`Content.value?_of_strict`, in `JsonSpec.Properties`).

**The order of the two steps, and a danger.** The strings are interpreted first, names included, and
the names are compared afterwards; this is why the names of a value are always distinct. When lone
surrogates are replaced by U+FFFD, different names may become equal: in `{"\uD800": 1, "\uDC00": 2}` the
names differ, code unit by code unit (§8.3), and both become U+FFFD. The policy for repeated names then
decides: with `reject` the text is refused, with `keepFirst` or `keepLast` a member is lost although
no name was repeated in the text. Other software, which compares the code units, sees two members.
Where such a difference matters, for instance when one program checks a text and another acts on it,
use `Policy.strict`, on whose values all software agrees.

A content is refused when any part of it is, also when that part belongs to a member that would not be
kept.

**What has to be read.** This file to its end.
-/
module

public import JsonSpec.Utf16
public import JsonSpec.Value
public import JsonSpec.Grammar

@[expose] public section

namespace JsonSpec

/-- What is done with a lone surrogate in a string or a name. -/
inductive LoneSurrogates where
  /-- The content is refused. -/
  | reject
  /-- Each lone surrogate is replaced by U+FFFD, the replacement character. -/
  | replace
  deriving DecidableEq, Repr

/-- What is done with members of one object that have the same name. -/
inductive RepeatedNames where
  /-- The content is refused. -/
  | reject
  /-- Of the members with the same name the first is kept. -/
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
def selectFirst : List (List Char × Value) → List (List Char × Value)
  | [] => []
  | p :: ms => p :: (selectFirst ms).filter (·.1 ≠ p.1)

/-- The members that are the last with their name. -/
def selectLast : List (List Char × Value) → List (List Char × Value)
  | [] => []
  | p :: ms => if p.1 ∈ names ms then selectLast ms else p :: selectLast ms

/-- The members of an object, given those of the text. -/
def RepeatedNames.apply : RepeatedNames → List (List Char × Value) →
    Option (List (List Char × Value))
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

/-- `HasValue p L cs v`: the text `cs` is a JSON text within the limits `L`, and the policy `p` gives
the value `v` to what it says. For each policy there is at most one such value
(`HasValue.unique`, in `JsonSpec.Complete`). -/
def HasValue (p : Policy) (L : Limits) (cs : List Char) (v : Value) : Prop :=
  ∃ c, JsonText L cs c ∧ c.value? p = some v

/-- The strict reading: `cs` is a JSON text in which no surrogate stands alone and no name is repeated
within an object, and its value is `v`. A generator does well to write such texts only, for all
software agrees on them. -/
abbrev StrictText : Limits → List Char → Value → Prop := HasValue .strict

end JsonSpec
