/-
# The main theorems about the specification

Each theorem is stated again below, as an `example` whose proof is the theorem itself, so that this file
declares nothing and Lean checks that what is written here is what has been proved. The proofs are in
`JsonSpec/Proofs/`. The statements use the definitions of `JsonSpec.Spec`, and where it is said those of
`JsonSpec.Related` and of the checker, `JsonSpec.Checker.Decide` and `JsonSpec.Checker.Bytes`.

None of these theorems has to be read in order to know what the specification says. They are evidence that
it says what was intended.
-/
module

public import JsonSpec.Proofs.AbnfEquiv
public import JsonSpec.Proofs.Properties
public import JsonSpec.Proofs.Bytes
public import JsonSpec.Proofs.Interoperability
public import JsonSpec.Related
public import JsonSpec.Spec

@[expose] public section

namespace JsonSpec

/-! ## The texts are those of the RFC -/

/-- `isJsonText_iff_abnf`. The JSON texts without limits are exactly the texts of the grammar of RFC 8259,
transcribed in `JsonSpec.Related.Abnf`. -/
example {cs : List Char} :
    IsJsonText Limits.none cs ↔ Abnf.Matches (.rule .«JSON-text») cs :=
  isJsonText_iff_abnf

/-- `JsonText.of_limits`. Limits only exclude texts: a JSON text within any limits is a JSON text without
limits, and says the same. -/
example {L : Limits} {cs : List Char} {c : Content} (h : JsonText L cs c) :
    JsonText Limits.none cs c :=
  h.of_limits

/-! ## Every text has one meaning -/

/-- `JsonText.unique`. A text says one thing, whatever the limits. -/
example {L L' : Limits} {cs : List Char} {c c' : Content} (h : JsonText L cs c)
    (h' : JsonText L' cs c') : c = c' :=
  h.unique h'

/-- `Content.exists_jsonText`. Every content is said by some text. -/
example (L : Limits) (c : Content) : ∃ cs, JsonText L cs c :=
  c.exists_jsonText L

/-- `Decimal.toRat_inj`. Decimals that denote the same number are equal, so that `1.0` and `1` say the same
content. -/
example {a b : Decimal} : a.toRat = b.toRat ↔ a = b :=
  Decimal.toRat_inj

/-! ## Values under a policy -/

/-- `HasValue.unique`. Under each policy a text has at most one value. -/
example {p : Policy} {L L' : Limits} {cs : List Char} {v v' : Value}
    (h : HasValue p L cs v) (h' : HasValue p L' cs v') : v = v' :=
  h.unique h'

/-- `exists_hasValue_iff`. Under any policy the values that texts have are those in which the names within
each object are distinct. -/
example (p : Policy) (L : Limits) (v : Value) : (∃ cs, HasValue p L cs v) ↔ v.NamesDistinct :=
  exists_hasValue_iff p L v

/-- `isJsonText_iff_exists_hasValue`. A policy that rejects nothing gives a value to every JSON text. -/
example {p : Policy} (hs : p.loneSurrogates ≠ .reject) (hn : p.repeatedNames ≠ .reject) {L : Limits}
    {cs : List Char} : IsJsonText L cs ↔ ∃ v, HasValue p L cs v :=
  isJsonText_iff_exists_hasValue hs hn

/-- `StrictText.hasValue`. On a text that has a value in the strict reading all policies agree. -/
example {L : Limits} {cs : List Char} {v : Value} (h : StrictText L cs v) (p : Policy) :
    HasValue p L cs v :=
  h.hasValue p

/-- `strictText_iff`. The strict reading without reference to a policy; `Value.content` and
`Value.NamesDistinct` are defined in `JsonSpec.Related.StrictReading`. -/
example {L : Limits} {cs : List Char} {v : Value} :
    StrictText L cs v ↔ JsonText L cs v.content ∧ v.NamesDistinct :=
  strictText_iff

/-- `Value.equiv_of_perm`. The order of the members of an object is immaterial. -/
example {ms ms' : List (List Char × Value)} (h : (names ms).Nodup) (hp : ms.Perm ms') :
    Value.Equiv (.object ms) (.object ms') :=
  Value.equiv_of_perm h hp

/-! ## Strings (§7)

`MustBeEscaped` and `UnicodeEscape` are defined in `JsonSpec.Related.Strings`. -/

/-- `unescaped_iff`. A character may stand for itself in a string exactly when the RFC does not say that it
must be escaped. -/
example (c : Char) (us : List UInt16) : CharsText [c] us ↔ ¬ MustBeEscaped c ∧ us = utf16 c :=
  unescaped_iff c us

/-- `unicodeEscape_exists`, `UnicodeEscape.charsText_iff`. "Any character may be escaped": every character
has an escape by its code, which stands for it and for nothing else. -/
example (c : Char) :
    (∃ cs, UnicodeEscape cs c) ∧
      ∀ {cs : List Char}, UnicodeEscape cs c → ∀ {us : List UInt16}, CharsText cs us ↔ us = utf16 c :=
  ⟨unicodeEscape_exists c, fun h => h.charsText_iff⟩

/-! ## The checker is right

The functions `check` and `evaluate` are defined in `JsonSpec.Checker.Decide`. By these two theorems their
definitions need not be read. Validity is therefore decidable (`decidableIsJsonText`,
`decidableExistsHasValue`), and `by decide` settles a concrete text. -/

/-- `check_iff`. The checker computes what a text says. -/
example {L : Limits} {cs : List Char} {c : Content} : check L cs = some c ↔ JsonText L cs c :=
  check_iff

/-- `evaluate_iff`. With a policy it computes the value of the text. -/
example {p : Policy} {L : Limits} {cs : List Char} {v : Value} :
    evaluate p L cs = some v ↔ HasValue p L cs v :=
  evaluate_iff

/-! ## Bytes (§8.1)

The encoding in UTF-8, the 8-bit Unicode Transformation Format. -/

/-- `JsonBytes.unique`. A sequence of bytes says at most one thing. -/
example {L L' : Limits} {bs : List UInt8} {c c' : Content} (h : JsonBytes L bs c)
    (h' : JsonBytes L' bs c') : c = c' :=
  h.unique h'

/-- `HasValueBytes.unique`. Under each policy it has at most one value. -/
example {p : Policy} {L L' : Limits} {bs : List UInt8} {v v' : Value} (h : HasValueBytes p L bs v)
    (h' : HasValueBytes p L' bs v') : v = v' :=
  h.unique h'

/-- `jsonBytes_utf8String`. The encoding of a text says what the text says. -/
example {L : Limits} {cs : List Char} {c : Content} : JsonBytes L (utf8String cs) c ↔ JsonText L cs c :=
  jsonBytes_utf8String

/-- `jsonBytes_iff_fromUTF8?`. A byte array says what the string says that Lean's `String.fromUTF8?` makes of
it, and nothing if there is no such string. -/
example {L : Limits} {b : ByteArray} {c : Content} :
    JsonBytes L b.data.toList c ↔ ∃ s, String.fromUTF8? b = some s ∧ JsonText L s.toList c :=
  jsonBytes_iff_fromUTF8?

/-- `Rfc3629.utf8Octets_iff`. The bytes that encode some characters are those of the grammar of RFC 3629 §4,
transcribed in `JsonSpec.Related.Utf8`; all others are not a JSON text (`IsJsonBytes.utf8Octets`). -/
example {bs : List UInt8} : Rfc3629.Utf8Octets bs ↔ ∃ cs, utf8String cs = bs :=
  Rfc3629.utf8Octets_iff

/-- `not_isJsonBytes_byteOrderMark_append`. No JSON text begins with a byte order mark. -/
example {L : Limits} {bs : List UInt8} : ¬ IsJsonBytes L (byteOrderMark ++ bs) :=
  not_isJsonBytes_byteOrderMark_append

/-- `JsonBytesIgnoringMark.unique`. To a parser that ignores the mark, bytes say at most one thing as well. -/
example {L L' : Limits} {bs : List UInt8} {c c' : Content} (h : JsonBytesIgnoringMark L bs c)
    (h' : JsonBytesIgnoringMark L' bs c') : c = c' :=
  h.unique h'

/-- `checkBytes_iff`, `evaluateBytes_iff`, `checkBytesIgnoringMark_iff`. The checker for bytes, defined in
`JsonSpec.Checker.Bytes`, is right. -/
example {p : Policy} {L : Limits} {bs : List UInt8} :
    (∀ {c : Content}, checkBytes L bs = some c ↔ JsonBytes L bs c) ∧
      (∀ {v : Value}, evaluateBytes p L bs = some v ↔ HasValueBytes p L bs v) ∧
        ∀ {c : Content}, checkBytesIgnoringMark L bs = some c ↔ JsonBytesIgnoringMark L bs c :=
  ⟨checkBytes_iff, evaluateBytes_iff, checkBytesIgnoringMark_iff⟩

/-! ## Interoperable integers (§6) -/

/-- `Decimal.IsInteroperableInteger.nearest_iff`. An integer in the range named by the RFC is rounded to
itself by software that uses binary64 numbers; see `JsonSpec.Related.Interoperability`. -/
example {d : Decimal} (h : d.IsInteroperableInteger) {x : Rat} :
    IsNearestBinary64 x d.toRat ↔ x = d.toRat :=
  h.nearest_iff

end JsonSpec
