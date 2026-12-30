/-
# The main theorems about the specification

Each theorem is stated again below, as an `example` whose proof is the theorem itself, so that this file
declares nothing and Lean checks that what is written here is what has been proved. The proofs are in
`JsonSpec/Proofs/`. The statements use the definitions of `JsonSpec.Spec`, and where it is said those of
`JsonSpec.Related`. Those about the checker (`JsonSpec.Checker.Decide`, `JsonSpec.Checker.Bytes` and
`JsonSpec.Checker.Conformance`) and `jsonTextWithin_iff`, which compares the specification with the relations used
in proofs, also use `JsonSpec.Relations`: the limits `NumberLimits`, and the relation `JsonTextWithin`.

The main ones are stated in `ChallengeSpec.lean`, beside the directory `JsonSpec/`, without proofs, for a reader who
wants to know only what is proved. A script (`scripts/check_challenge.sh`) checks that each of them is named here.

None of these theorems has to be read in order to know what the specification says. They are evidence that
it says what was intended.
-/
module

public import JsonSpec.Proofs.Rfc8259
public import JsonSpec.Proofs.Texts
public import JsonSpec.Proofs.Properties
public import JsonSpec.Proofs.Bytes
public import JsonSpec.Proofs.Interoperability
public import JsonSpec.Proofs.Binary64
public import JsonSpec.Proofs.Numerals
public import JsonSpec.Proofs.Conformance
public import JsonSpec.Proofs.Rfc6901
public import JsonSpec.Proofs.Rfc8785
public import JsonSpec.Proofs.Rfc7396
public import JsonSpec.Related
public import JsonSpec.Spec

@[expose] public section

namespace JsonSpec

/-! ## The texts are those of the RFC -/

/-- `isJsonText_iff_abnf`. The JSON texts are exactly the texts of the grammar of RFC 8259 as it is transcribed
without meanings in `JsonSpec.Related.Abnf`. So the meanings beside the rules, and the two forms that are added to
the notation for them, do not change which texts are admitted. -/
example {cs : List Char} :
    IsJsonText cs ↔ Abnf.Matches (.rule .«JSON-text») cs :=
  isJsonText_iff_abnf

/-! ## Every text has one meaning -/

/-- `JsonText.unique`. A text says one thing. -/
example {cs : List Char} {c c' : Content} (h : JsonText cs c) (h' : JsonText cs c') : c = c' :=
  h.unique h'

/-- `Content.exists_jsonText`. Every content is said by some text, also if the way in which numbers may be
written is limited (`Content.exists_jsonText_within`). -/
example (c : Content) : ∃ cs, JsonText cs c :=
  c.exists_jsonText

/-- `Decimal.toRat_inj`. Decimals that denote the same number are equal, so that `1.0` and `1` say the same
content. -/
example {a b : Decimal} : a.toRat = b.toRat ↔ a = b :=
  Decimal.toRat_inj

/-! ## Values under a policy -/

/-- `HasValue.unique`. Under each policy a text has at most one value. -/
example {p : Policy} {cs : List Char} {v v' : Value} (h : HasValue p cs v) (h' : HasValue p cs v') : v = v' :=
  h.unique h'

/-- `exists_hasValue_iff`. Under any policy the values that texts have are those in which the names within
each object are distinct. -/
example (p : Policy) (v : Value) : (∃ cs, HasValue p cs v) ↔ v.NamesDistinct :=
  exists_hasValue_iff p v

/-- `isJsonText_iff_exists_hasValue`. A policy that rejects nothing gives a value to every JSON text. -/
example {p : Policy} (hs : p.loneSurrogates ≠ .reject) (hn : p.repeatedNames ≠ .reject)
    {cs : List Char} : IsJsonText cs ↔ ∃ v, HasValue p cs v :=
  isJsonText_iff_exists_hasValue hs hn

/-- `StrictText.hasValue`. On a text that has a value in the strict reading all policies agree. -/
example {cs : List Char} {v : Value} (h : StrictText cs v) (p : Policy) : HasValue p cs v :=
  h.hasValue p

/-- `strictText_iff`. The strict reading without reference to a policy; `Value.NamesDistinct` is
defined in `JsonSpec.Related.StrictReading`. -/
example {cs : List Char} {v : Value} :
    StrictText cs v ↔ JsonText cs v.content ∧ v.NamesDistinct :=
  strictText_iff

/-- `Value.equiv_of_perm`. The order of the members of an object is immaterial. -/
example {ms ms' : List (List Char × Value)} (h : (names ms).Nodup) (hp : ms.Perm ms') :
    Value.Equiv (.object ms) (.object ms') :=
  Value.equiv_of_perm h hp

/-! ## Strings (§7)

`MustBeEscaped` and `UnicodeEscape` are defined in `JsonSpec.Related.Strings`. -/

/-- `unescaped_iff`. A character may stand for itself in a string exactly when the RFC does not say that it
must be escaped. -/
example (c : Char) (us : List UInt16) :
    Rfc8259.Matches .string ['"', c, '"'] us ↔ ¬ MustBeEscaped c ∧ us = utf16 c :=
  unescaped_iff c us

/-- `unicodeEscape_exists`, `UnicodeEscape.matches_string_iff`. "Any character may be escaped": every character
has an escape by its code, which stands for it and for nothing else. -/
example (c : Char) :
    (∃ cs, UnicodeEscape cs c) ∧
      ∀ {cs : List Char}, UnicodeEscape cs c →
        ∀ {us : List UInt16}, Rfc8259.Matches .string ('"' :: cs ++ ['"']) us ↔ us = utf16 c :=
  ⟨unicodeEscape_exists c, fun h => h.matches_string_iff⟩

/-! ## The checker is right

The functions `check` and `evaluate` are defined in `JsonSpec.Checker.Decide`. By these theorems their
definitions need not be read. They can also be given limits on the way in which numbers are written
(`NumberLimits`); `NumberLimits.none` are no limits. Validity is therefore decidable (`decidableIsJsonText`,
`decidableExistsHasValue`), and `by decide` settles a concrete text. -/

/-- `check_iff`. The checker computes what a text says. -/
example {cs : List Char} {c : Content} : check NumberLimits.none cs = some c ↔ JsonText cs c :=
  check_iff

/-- `evaluate_iff`. With a policy it computes the value of the text. -/
example {p : Policy} {cs : List Char} {v : Value} :
    evaluate p NumberLimits.none cs = some v ↔ HasValue p cs v :=
  evaluate_iff

/-- `check_within_iff`, `evaluate_within_iff`, with `jsonTextWithin_iff`, `hasValueWithin_iff`. With limits on
numbers the two functions compute the same for the texts within them, and give nothing for the others. -/
example {L : NumberLimits} {cs : List Char} :
    (∀ {c : Content}, check L cs = some c ↔ JsonText cs c ∧ L.toLimits.Admits cs c) ∧
      ∀ {p : Policy} {v : Value}, evaluate p L cs = some v ↔
        ∃ c, JsonText cs c ∧ L.toLimits.Admits cs c ∧ c.value? p = some v :=
  ⟨check_within_iff.trans jsonTextWithin_iff, evaluate_within_iff.trans hasValueWithin_iff⟩

/-! ## Bytes (§8.1)

The encoding in UTF-8, the 8-bit Unicode Transformation Format. -/

/-- `JsonBytes.unique`. A sequence of bytes says at most one thing. -/
example {bs : List UInt8} {c c' : Content} (h : JsonBytes bs c) (h' : JsonBytes bs c') : c = c' :=
  h.unique h'

/-- `HasValueBytes.unique`. Under each policy it has at most one value. -/
example {p : Policy} {bs : List UInt8} {v v' : Value} (h : HasValueBytes p bs v)
    (h' : HasValueBytes p bs v') : v = v' :=
  h.unique h'

/-- `jsonBytes_utf8String`. The encoding of a text says what the text says. -/
example {cs : List Char} {c : Content} : JsonBytes (utf8String cs) c ↔ JsonText cs c :=
  jsonBytes_utf8String

/-- `jsonBytes_iff_fromUTF8?`. A byte array says what the string says that Lean's `String.fromUTF8?` makes of
it, and nothing if there is no such string. -/
example {b : ByteArray} {c : Content} :
    JsonBytes b.data.toList c ↔ ∃ s, String.fromUTF8? b = some s ∧ JsonText s.toList c :=
  jsonBytes_iff_fromUTF8?

/-- `Rfc3629.utf8Octets_iff`. The bytes that encode some characters are those of the grammar of RFC 3629 §4,
transcribed in `JsonSpec.Related.Utf8`; all others are not a JSON text (`IsJsonBytes.utf8Octets`). -/
example {bs : List UInt8} : Rfc3629.Utf8Octets bs ↔ ∃ cs, utf8String cs = bs :=
  Rfc3629.utf8Octets_iff

/-- `not_isJsonBytes_byteOrderMark_append`. No JSON text begins with a byte order mark. -/
example {bs : List UInt8} : ¬ IsJsonBytes (byteOrderMark ++ bs) :=
  not_isJsonBytes_byteOrderMark_append

/-- `JsonBytesIgnoringMark.unique`. To a parser that ignores the mark, bytes say at most one thing as well. -/
example {bs : List UInt8} {c c' : Content} (h : JsonBytesIgnoringMark bs c)
    (h' : JsonBytesIgnoringMark bs c') : c = c' :=
  h.unique h'

/-- `checkBytes_iff`, `evaluateBytes_iff`, `checkBytesIgnoringMark_iff`. The checker for bytes, defined in
`JsonSpec.Checker.Bytes`, is right. -/
example {p : Policy} {bs : List UInt8} :
    (∀ {c : Content}, checkBytes bs = some c ↔ JsonBytes bs c) ∧
      (∀ {v : Value}, evaluateBytes p bs = some v ↔ HasValueBytes p bs v) ∧
        ∀ {c : Content}, checkBytesIgnoringMark bs = some c ↔ JsonBytesIgnoringMark bs c :=
  ⟨checkBytes_iff, evaluateBytes_iff, checkBytesIgnoringMark_iff⟩

/-! ## Parsers and generators (§9, §10) -/

/-- `numerals_denote`. The numbers on which limits are placed are those of the text: `numerals` finds exactly the
numbers that the text contains, as they are written and in order. `Content.numbers` and `Denote` are defined in
`JsonSpec.Related.Numerals`. -/
example {cs : List Char} {c : Content} (h : JsonText cs c) : Denote (numerals cs) c.numbers :=
  numerals_denote h

/-- `jsonTextWithin_iff`. The relations by which proofs about parsers proceed (`JsonSpec.Relations`) carry limits
on numbers. They say the same as the grammar of the specification together with these limits. -/
example {L : NumberLimits} {cs : List Char} {c : Content} :
    JsonTextWithin L cs c ↔ JsonText cs c ∧ L.toLimits.Admits cs c :=
  jsonTextWithin_iff

/-- `ParserDeclaration.Says.unique`. An input is at most one text and says at most one thing, whatever the form
of the input, and whether or not a byte order mark is ignored. -/
example {I : Type} {P Q : ParserDeclaration I} (he : P.encoding = Q.encoding) {i : I} {cs cs' : List Char}
    {c c' : Content} (h : P.Says i cs c) (h' : Q.Says i cs' c') : cs = cs' ∧ c = c' :=
  h.unique he h'

/-- `Parser.Conforms.agree`. Parsers with the same declaration agree on every JSON text that both accept, if
rounding is determined by the number. `Parser.Conforms.agree_binary64` is the case of rounding to binary64. -/
example {I D₁ D₂ : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁} {parse₂ : I → Outcome D₂}
    (h₁ : Parser.Conforms P view₁ parse₁) (h₂ : Parser.Conforms P view₂ parse₂)
    (hr : ∀ d a b, P.rounding d a → P.rounding d b → a = b) {i : I} (hi : P.IsJson i) {d₁ : D₁} {d₂ : D₂}
    (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ i = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧ v₁.Matches (fun a b => a = b) v₂ :=
  h₁.agree h₂ hr hi e₁ e₂

/-- `Parser.Conforms.agree_of_strict`. If a strict parser accepts a JSON text, every other conforming parser that
accepts it reads it in the same way, whatever it declares: the two results differ at most in how numbers are
rounded. This is why a strict parser is the safe choice in front of other software. The two may take the text in
different forms, the one as bytes and the other as a `String`. -/
example {I J D₁ D₂ : Type} {P₁ : ParserDeclaration I} {P₂ : ParserDeclaration J}
    {view₁ : D₁ → Option Content} {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁}
    {parse₂ : J → Outcome D₂} (h₁ : Parser.Conforms P₁ view₁ parse₁) (h₂ : Parser.Conforms P₂ view₂ parse₂)
    (hs : P₁.treatment = .strict) {i : I} {j : J} {cs cs' : List Char} {c : Content} (hi : P₁.Says i cs c)
    (hj : P₂.Says j cs' c) {d₁ : D₁} {d₂ : D₂} (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ j = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧
      v₁.Matches (fun a b => ∃ d, P₁.rounding d a ∧ P₂.rounding d b) v₂ :=
  h₁.agree_of_strict h₂ hs hi hj e₁ e₂

/-- `roundTrip`. What a generator writes for a datum that conforms without declaring anything, a conforming parser for
the same form of text reads as the same datum, up to its rounding, if the datum and the text are within its limits. -/
example {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write) (hp : Parser.Conforms P view₂ parse)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (htext : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length ∧
      ∀ n ∈ numerals cs, ∀ x, Rfc8259.Matches .number n x → P.limits.number n x) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches P.rounding v' :=
  roundTrip hw hp hd hv hdepth hstring htext

/-- `roundTrip_binary64`. Data with binary64 numbers are read again exactly, although the generator may write `0.1`
for the number nearest to 0.1. -/
example {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write .strict RoundsToBinary64) (hp : Parser.Conforms P view₂ parse)
    (hr : P.rounding = RoundsToBinary64) (hn : P.limits.number = fun _ d => d.InBinary64Range)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (hsize : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches (fun a b => a = b) v' :=
  roundTrip_binary64 hw hp hr hn hd hv hdepth hstring hsize

/-- `rewrite`. A text that is read and then written again says the same, after the treatment and the rounding of
the parser. -/
example {D I O : Type} {P : ParserDeclaration I} {view : D → Option Content} {e : Encoding O}
    {parse : I → Outcome D} {write : D → Option O} {t : Treatment} (hp : Parser.Conforms P view parse)
    (hw : Generator.Conforms e view write t) {i : I} {cs : List Char} {c : Content} (hi : P.Says i cs c)
    {d : D} {o : O} (hd : parse i = .accepted d) (ho : write d = some o) :
    ∃ c' cs₂ c₂, c.treat? P.treatment = some c' ∧ e.encode cs₂ = o ∧ JsonText cs₂ c₂ ∧
      c'.Matches P.rounding c₂ :=
  rewrite hp hw hi hd ho

/-- `Parser.Conforms.value`. If the data are read as values, and the datum returned has distinct names, it is the
value that the policy gives to the text. -/
example {D I : Type} {P : ParserDeclaration I} {toValue : D → Value} {parse : I → Outcome D}
    (h : Parser.Conforms P (fun d => some (toValue d).content) parse) {p : Policy}
    (hp : P.treatment = p.treatment) (hr : P.rounding = fun a b => a = b)
    {i : I} {cs : List Char} {c : Content} {d : D} (hn : (toValue d).NamesDistinct)
    (hi : P.Says i cs c) (hd : parse i = .accepted d) :
    ∃ v, HasValue p cs v ∧ Value.Equiv v (toValue d) :=
  h.value hp hr hn hi hd

/-- `Parser.Conforms.onBytes`, `Parser.Enforces.onBytes`. A parser for strings conforms for bytes in a `ByteArray`,
and enforces its limits there, if they are decoded by `String.fromUTF8?` first and bytes that cannot be decoded are
not accepted. The declaration `P.onBytes` is `P` with the encoding `.utf8Array`. Lists of bytes (`Encoding.utf8`)
are not covered. -/
example {D : Type} {P : ParserDeclaration String} (he : P.encoding = .string) {view : D → Option Content}
    {parse : String → Outcome D} (h : Parser.Conforms P view parse) {read : ByteArray → Outcome D}
    (hs : ∀ s : String, read s.toByteArray = parse s)
    (hn : ∀ b, String.fromUTF8? b = none → ∀ d, read b ≠ .accepted d) :
    Parser.Conforms P.onBytes view read ∧ (Parser.Enforces P parse → Parser.Enforces P.onBytes read) :=
  ⟨h.onBytes he hs hn, fun h' => h'.onBytes he hs⟩

/-- `Generator.Conforms.onBytes`. A generator of strings conforms for bytes in a `ByteArray`, if it writes the bytes
of the string. -/
example {D : Type} {view : D → Option Content} {write : D → Option String} {t : Treatment}
    {R : Decimal → Decimal → Prop} (h : Generator.Conforms .string view write t R) :
    Generator.Conforms .utf8Array view (fun d => (write d).map String.toByteArray) t R :=
  h.onBytes

/-- `exists_parser_conforms`, `exists_generator_conforms`. The definitions can be satisfied, whatever is declared, if
each number within the limits can be rounded, and if the numbers of the data are rounded to themselves. -/
example {I D O : Type} (P : ParserDeclaration I) (hP : ∀ n d, P.limits.number n d → ∃ d', P.rounding d d')
    (e : Encoding O) (view : D → Option Content) (t : Treatment) {R : Decimal → Decimal → Prop}
    (hR : ∀ d v, view d = some v → ∀ x ∈ v.numbers, R x x) :
    (∃ parse : I → Outcome Content, Parser.Conforms P some parse ∧ Parser.Enforces P parse) ∧
      ∃ write : D → Option O, Generator.Conforms e view write t R :=
  ⟨exists_parser_conforms P hP, exists_generator_conforms e view t hR⟩

/-- `referenceParseBytes_conforms`. For limits that can be decided and exact numbers, the parser made from the
checker (`JsonSpec.Checker.Conformance`) is one that can be run. -/
example (L : Limits) [L.Decides] (t : Treatment) (mark : Bool) :
    Parser.Conforms { encoding := .utf8, ignoresMark := mark, limits := L, treatment := t } some
      (referenceParseBytes L t mark) :=
  referenceParseBytes_conforms L t mark

/-! ## Rounding to binary64 (§6) -/

/-- `exists_roundsToBinary64`, `RoundsToBinary64.unique`. A number within the range of binary64 is rounded to exactly
one number; one beyond the range to none, by the definition of `RoundsToBinary64`
(`JsonSpec.Spec.Binary64`). -/
example {d : Decimal} (h : d.InBinary64Range) :
    ∃ d', RoundsToBinary64 d d' ∧ ∀ d'', RoundsToBinary64 d d'' → d'' = d' :=
  (exists_roundsToBinary64 h).imp fun _ h => ⟨h, fun _ h' => h'.unique h⟩

/-- `RoundsToBinary64.of_unique`. Where only one binary64 number is nearest, it is the result. -/
example {d d' : Decimal} (hd : d.InBinary64Range) (h : IsNearestBinary64 d'.toRat d.toRat)
    (hu : ∀ y, IsNearestBinary64 y d.toRat → y = d'.toRat) : RoundsToBinary64 d d' :=
  .of_unique hd h hu

/-- `Decimal.IsInteroperableInteger.nearest_iff`. An integer in the range named by the RFC is rounded to
itself by software that uses binary64 numbers; see `JsonSpec.Related.Interoperability`. -/
example {d : Decimal} (h : d.IsInteroperableInteger) {x : Rat} :
    IsNearestBinary64 x d.toRat ↔ x = d.toRat :=
  h.nearest_iff

/-! ## JSON Pointer (RFC 6901)

The grammar of RFC 6901 and the evaluation of a pointer are in `JsonSpec.Spec.Rfc6901`. -/

/-- `Rfc6901.jsonPointer_iff`. The texts of a pointer are its tokens, encoded as §3 says (`~` as `~0`, `/` as `~1`), each
behind a `/`. So every list of tokens has a text (`JsonPointer.text`). -/
example {cs : List Char} {ts : List (List Char)} : JsonPointer cs ts ↔ cs = Rfc6901.text ts :=
  Rfc6901.jsonPointer_iff

/-- `JsonPointer.unique`. A text has one list of tokens: the grammar is unambiguous. -/
example {cs : List Char} {ts ts' : List (List Char)} (h : JsonPointer cs ts) (h' : JsonPointer cs ts') : ts = ts' :=
  h.unique h'

/-- `Rfc6901.referenceToken_iff`. The texts of a token are its characters, encoded. Encoding is thus a bijection
between tokens and their texts. -/
example {cs t : List Char} : Rfc6901.Matches .«reference-token» cs t ↔ cs = Rfc6901.encode t :=
  Rfc6901.referenceToken_iff

/-- `Rfc6901.decode_of_matches`. The decoding of §4, first `~1` to `/` and then `~0` to `~`, gives the meaning of a
token in the grammar. -/
example {cs t : List Char} (h : Rfc6901.Matches .«reference-token» cs t) : Rfc6901.decode cs = t :=
  Rfc6901.decode_of_matches h

/-- `Rfc6901.arrayIndex_iff`. An array index is the decimal numeral of a number, as `toString` writes it. -/
example {cs : List Char} {i : Nat} : Rfc6901.Matches .«array-index» cs i ↔ cs = (toString i).toList :=
  Rfc6901.arrayIndex_iff

/-- `Rfc6901.evaluate_iff`. The function `Rfc6901.evaluate` (`JsonSpec.Checker.Rfc6901`) computes the evaluation of §4,
which thus has exactly one result (`Rfc6901.Evaluates.unique`). -/
example {n : Rfc6901.NonUniqueNames} {c : Content} {ts : List (List Char)} {r : Rfc6901.Result} :
    Rfc6901.evaluate n c ts = r ↔ Rfc6901.Evaluates n c ts r :=
  Rfc6901.evaluate_iff

/-- `Rfc6901.evaluate_content_of_namesDistinct`. In a value whose names are distinct in every object, as in every value
that a text has under a policy, the declared choice for names that are not unique makes no difference. -/
example (n n' : Rfc6901.NonUniqueNames) {v : Value} (hv : v.NamesDistinct) (ts : List (List Char)) :
    Rfc6901.evaluate n v.content ts = Rfc6901.evaluate n' v.content ts ∧
      Rfc6901.evaluate n v.content ts ≠ .nonUnique :=
  Rfc6901.evaluate_content_of_namesDistinct n n' hv ts

/-! ## The JSON Canonicalization Scheme (RFC 8785)

The canonical text of a value is defined in `JsonSpec.Spec.Rfc8785`, binary64 numbers and rounding in
`JsonSpec.Spec.Binary64`. -/

/-- `Rfc8785.precedes_iff_lt`. The order of the names of §3.2.3, on UTF-16 code units, is the lexicographic order of Lean
on lists. -/
example {a b : List UInt16} : Rfc8785.Precedes a b ↔ a < b := Rfc8785.precedes_iff_lt

/-- `Rfc8785.ratRoundsToBinary64_iff`. The numbers rounded to a positive binary64 number are those between the two
half-way points to its neighbours, and these points too if its last binary digit is 0. -/
example {M : Nat} {E : Int} (h : Rfc8785.Normal M E) {q : Rat} :
    RatRoundsToBinary64 q (Rfc8785.bin M E) ↔ Rfc8785.roundsTo M E q = true :=
  Rfc8785.ratRoundsToBinary64_iff h

/-- `Rfc8785.Shortest.unique`. The digits of step 5 of ECMA-262 §7.1.12.1, with Note 2, are unique for a positive
number. -/
example {x : Rat} {n n' : Int} {k k' s s' : Nat} (hx : 0 < x) (h : Rfc8785.Shortest x n k s)
    (h' : Rfc8785.Shortest x n' k' s') : n = n' ∧ k = k' ∧ s = s' :=
  Rfc8785.Shortest.unique hx h h'

/-- `Rfc8785.NumberText.unique`. A number has at most one text. -/
example {x : Rat} {a b : List Char} (ha : Rfc8785.NumberText x a) (hb : Rfc8785.NumberText x b) : a = b :=
  ha.unique hb

/-- `Rfc8785.exists_numberText_iff`. The numbers that have a text are exactly the binary64 numbers. -/
example {x : Rat} : (∃ cs, Rfc8785.NumberText x cs) ↔ IsBinary64 x := Rfc8785.exists_numberText_iff

/-- `Rfc8785.numberText?_iff`. The function `Rfc8785.numberText?` (`JsonSpec.Checker.Rfc8785`) computes the text of a
number. -/
example {d : Decimal} {cs : List Char} : Rfc8785.numberText? d = some cs ↔ Rfc8785.NumberText d.toRat cs :=
  Rfc8785.numberText?_iff

/-- `Rfc8785.Canonical.unique`. A value has at most one canonical text. -/
example {v : Value} {a b : List Char} (ha : Rfc8785.Canonical v a) (hb : Rfc8785.Canonical v b) : a = b :=
  ha.unique hb

/-- `Rfc8785.exists_canonical_iff`. A value has a canonical text exactly when no name is repeated in an object and every
number is a binary64 number. -/
example {v : Value} : (∃ cs, Rfc8785.Canonical v cs) ↔ Rfc8785.InputData v := Rfc8785.exists_canonical_iff

/-- `Rfc8785.canonical?_iff`. The function `Rfc8785.canonical?` (`JsonSpec.Checker.Rfc8785`) computes the canonical
text. -/
example {v : Value} {cs : List Char} : Rfc8785.canonical? v = some cs ↔ Rfc8785.Canonical v cs :=
  Rfc8785.canonical?_iff

/-! ## JSON Merge Patch (RFC 7396)

The function `MergePatch` of §2 is `Rfc7396.mergePatch`, in `JsonSpec.Spec.Rfc7396`. The target may be undefined (`none`).
`Value.NamesDistinct` is in `JsonSpec.Related.StrictReading`. -/

/-- `Rfc7396.mergePatch_not_object`. A patch that is no object replaces the target (§2). -/
example {target : Option Value} {patch : Value} (h : ∀ ps, patch ≠ .object ps) :
    Rfc7396.mergePatch target patch = patch :=
  Rfc7396.mergePatch_not_object h

/-- `Rfc7396.mergePatch_target_not_object`. A target that is no object is ignored, as an undefined one is (§2). -/
example {target patch : Value} (h : ∀ ms, target ≠ .object ms) :
    Rfc7396.mergePatch (some target) patch = Rfc7396.mergePatch none patch :=
  Rfc7396.mergePatch_target_not_object h

/-- `Rfc7396.lookup_mergePatch`. Member by member, for a patch whose names are distinct, what §1 says: a member with the
value `null` removes, any other is merged into the member of that name, and the members that the patch does not name stay. -/
example {target : Option Value} {ps : List (List Char × Value)} (hp : (names ps).Nodup) :
    ∃ ms, Rfc7396.mergePatch target (.object ps) = .object ms ∧ ∀ k,
      (Value.lookup ps k = none → Value.lookup ms k = Value.lookup (Rfc7396.targetMembers target) k) ∧
      ∀ w, Value.lookup ps k = some w → Value.lookup ms k = if Rfc7396.isNull w then none
        else some (Rfc7396.mergePatch (Value.lookup (Rfc7396.targetMembers target) k) w) :=
  Rfc7396.lookup_mergePatch hp

/-- `Rfc7396.lookup_mergePatch_ne_null`. A patch cannot set a member that it names to `null`. -/
example {target : Option Value} {ps ms : List (List Char × Value)} (hp : (names ps).Nodup)
    (h : Rfc7396.mergePatch target (.object ps) = .object ms) {k : List Char} (hk : k ∈ names ps) :
    Value.lookup ms k ≠ some .null :=
  Rfc7396.lookup_mergePatch_ne_null hp h hk

/-- `Rfc7396.mergePatch_object_eq`. The order of the members, as declared: those of the target in their order, each kept,
removed or merged, then those that the patch adds, in its order; when the names of target and patch are distinct. -/
example {target : Option Value} {ps : List (List Char × Value)} (ht : (names (Rfc7396.targetMembers target)).Nodup)
    (hp : (names ps).Nodup) :
    Rfc7396.mergePatch target (.object ps) = .object (
      (Rfc7396.targetMembers target).filterMap (fun m => (Value.lookup ps m.1).elim (some m)
        fun w => if Rfc7396.isNull w then none else some (m.1, Rfc7396.mergePatch (some m.2) w)) ++
      ps.filterMap (fun p => if Rfc7396.isNull p.2 || (Value.lookup (Rfc7396.targetMembers target) p.1).isSome then none
        else some (p.1, Rfc7396.mergePatch none p.2))) :=
  Rfc7396.mergePatch_object_eq ht hp

/-- `Rfc7396.namesDistinct_mergePatch`. Names that are distinct in target and patch are distinct in the result. -/
example {target patch : Value} (ht : target.NamesDistinct) (hp : patch.NamesDistinct) :
    (Rfc7396.mergePatch (some target) patch).NamesDistinct :=
  Rfc7396.namesDistinct_mergePatch ht hp

/-- `Rfc7396.mergePatch_idem`. A patch applied twice gives what it gives once, where names are distinct. -/
example {target patch : Value} (ht : target.NamesDistinct) (hp : patch.NamesDistinct) :
    Rfc7396.mergePatch (some (Rfc7396.mergePatch (some target) patch)) patch =
      Rfc7396.mergePatch (some target) patch :=
  Rfc7396.mergePatch_idem ht hp

end JsonSpec
