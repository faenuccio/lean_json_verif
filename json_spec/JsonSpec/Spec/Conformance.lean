/-
# Parsers and generators (RFC 8259 §9, §10)

"A JSON parser transforms a JSON text into another representation. A JSON parser MUST accept all texts that
conform to the JSON grammar. A JSON parser MAY accept non-JSON forms or extensions." (RFC 8259, Request for
Comments 8259, §9; the limits that §9 goes on to permit are in `JsonSpec.Spec.Limits`)

"A JSON generator produces JSON text. The resulting text MUST strictly conform to the JSON grammar." (§10)

This file says what it is for a program to be such a parser or such a generator: `Parser.Conforms` and
`Generator.Conforms`.

**The declaration.** The RFC leaves choices to a parser, and a parser conforms with respect to a
`ParserDeclaration` that states them. A parser that declares nothing does what the RFC says to the letter: it
accepts every JSON text and nothing else, and returns all that the text says, with exact numbers. That a parser
has to declare its choices is a rule of this project, not of the RFC. The declaration comes before the texts,
and so it cannot be chosen to suit a text. A reader who is told that a parser conforms has to read its
declaration. Conversely, whoever needs a parser can write down the declaration that it has to satisfy.

*A declaration must not mention the parser that it is about*, in any field. "The numbers that this parser accepts" is
no limit, and with the extension "whatever this parser returns" every input that is not JSON may be accepted, with any
result (`Warnings.extension_of_itself`; the theorems named `Warnings.…` are in `JsonSpec.Tests.Warnings`, and show
what conformance does not exclude).

**Two conforming programs need not agree.** If one parser keeps the first of repeated names and the other the last,
both may conform, and they return different data (`Warnings.parsers_differ`). A parser may refuse what a conforming
generator has written (`Warnings.written_and_refused`). What can be relied on depends on the declarations: see
`Parser.Conforms.agree`, `Parser.Conforms.agree_of_strict` and `roundTrip`, in `JsonSpec.Proofs.Conformance`.

**What users can read.** A program returns data of a type of its own, `D`. What they mean is stated by a
function `view : D → Option Content`, and `none` is for data that mean nothing in JSON, such as a
floating-point number that is an infinity. (A negative zero means the number 0.) A theorem about conformance is
only as good as this function. *It has to say what the operations available to users show*: if the function
`getNat` returns 42 for a datum, then the view of this datum has to be the number 42. Lean cannot check this,
and a reader has to. In the extreme, if the view is `none` for all data, a generator conforms that writes nothing
(`Warnings.nothing_written`). A type that keeps all that a text says, and a tree with a map for each object, both have
a view that says what their operations show. An operation may also fail: a document that keeps lone surrogates has
them in its view, although the operation that reads a string as characters reports an error for such a string.

**The word of the RFC, and our reading.** The RFC says in one sentence each what a parser must accept and what
a generator must write. It does not say that a parser has to return the right data, nor that a generator has
to write the datum that it is given; without that a conforming program could be useless. The comment on each
clause below says what is the RFC's and what is added here.

**What is not said.** How long a program takes, how much memory it needs, and whether compiled code does what
the definition in Lean says. Nor is a parser obliged to give a reason when it refuses an input, apart from
the one case in which the reason would be a statement about the RFC (`Outcome.notJson`).
-/
module

public import JsonSpec.Spec.Treatment
public import JsonSpec.Spec.Limits

@[expose] public section

namespace JsonSpec

/-! ## The form of the input and of the output -/

/-- How a text is given to a parser, or returned by a generator. The list is closed, so that nobody has to judge
an encoding that someone else has written.

An input need not be the form of any text: bytes may be invalid UTF-8, and a sequence of code units may contain a lone
surrogate. Such an input is not a JSON text, and a parser that accepts it has to declare this as an extension. For a
lone surrogate the field `readsAs` suffices: the input is read as the text that has the escape `\uD800` in its place.

A parser for input of another type can be composed with a function that converts one of these to that type. But *a
theorem about the composition says nothing about inputs that are not results of the conversion*: the parser may
accept them and return anything (`Warnings.garbage_composition`). They need a statement of their own. -/
inductive Encoding : Type → Type
  /-- By its characters. This form and the next are for use inside a closed ecosystem. -/
  | characters : Encoding (List Char)
  | string : Encoding String
  /-- By its bytes in UTF-8, as §8.1 requires outside a closed ecosystem. -/
  | utf8 : Encoding (List UInt8)
  | utf8Array : Encoding ByteArray
  /-- By its code units in UTF-16, as JavaScript, Java and others represent their strings. Inside a closed ecosystem
  only. In such a string a surrogate can stand alone without an escape. The range of the rule `unescaped` includes its
  number, but here it is not a JSON text: see the remarks at the head of `JsonSpec.Spec.Rfc8259`. The escape
  `\uD800` of a lone surrogate consists of ordinary characters and is not affected. -/
  | utf16 : Encoding (List UInt16)

/-- The text `cs` in the form `e`. Different texts have different forms (`Encoding.encode_inj`, in
`JsonSpec.Proofs.Conformance`). -/
def Encoding.encode {I : Type} : Encoding I → List Char → I
  | .characters, cs => cs
  | .string, cs => String.ofList cs
  | .utf8, cs => utf8String cs
  | .utf8Array, cs => ⟨(utf8String cs).toArray⟩
  | .utf16, cs => utf16String cs

/-! ## Parsers -/

/-- What a parser may answer. A parser in use has its own type of errors; it is brought to this form by saying
for each error which of the two last answers it is. -/
inductive Outcome (D : Type) where
  /-- The input is accepted, and `d` is what is returned for it. -/
  | accepted (d : D)
  /-- The input is refused because it is not a JSON text. -/
  | notJson
  /-- The input is refused, and nothing is said on whether it is a JSON text: it is beyond a limit, or is
  refused by the treatment, or the parser gives no reason. A parser may thus stop reading where a limit
  is exceeded. -/
  | refused

/-- The choices of a parser. `encoding` is the form of its input. Each of the other fields may be left out, and
then no choice is made: every JSON text is accepted, nothing else, and what it says is returned unchanged. -/
structure ParserDeclaration (I : Type) where
  encoding : Encoding I
  /-- Whether a byte order mark at the beginning is ignored: "implementations that parse JSON texts MAY ignore
  the presence of a byte order mark rather than treating it as an error" (§8.1). -/
  ignoresMark : Bool := false
  /-- The limits (§9). -/
  limits : Limits := {}
  /-- What is done with lone surrogates (§8.2) and repeated names (§4). Unless it is declared, they are returned
  as they stand in the text. To refuse strings with lone surrogates is within the letter of §9, which permits
  "limits on the length and character contents of strings"; to refuse repeated names is not. -/
  treatment : Treatment := .keepAll
  /-- How numbers are rounded (§6): `rounding d d'` means that `d'` may be returned for the number `d`. A number
  that is related to nothing must be refused, and the limits have to say so: if such a number is within them, no
  parser conforms. For rounding to the format binary64 there is `RoundsToBinary64`
  (`JsonSpec.Related.Interoperability`), with the limit `Decimal.InBinary64Range`.

  A relation that allows several results for one number gives weaker theorems: two parsers may then differ, and
  a number that is written and read again may change. And rounding sees the number, not how it is written.
  Software that reads `9007199254740993` exactly and rounds `9007199254740993.0`, as Python does, can only
  declare that a number is returned either exactly or rounded. -/
  rounding : Decimal → Decimal → Prop := fun d d' => d = d'
  /-- The usual kind of "non-JSON forms or extensions" (§9): `readsAs i cs` means that the input `i`, if it is
  *not* a JSON text, may be read as if it were the JSON text `cs`, for instance as `i` without its comments. The
  treatment and the rounding apply to `cs`. The input need not be accepted. -/
  readsAs : I → List Char → Prop := fun _ _ => False
  /-- Any other extension: `extension i v` means that for the input `i`, which is *not* a JSON text, data with the
  view `v` may be returned. It need not be accepted.

  *A warning:* neither the limits nor the treatment nor the rounding apply to what is written here. Use `readsAs`
  where it suffices. -/
  extension : I → Option Content → Prop := fun _ _ => False

/-- The input `i` is the JSON text `cs`, which says `c`; or it is that text after one byte order mark, if the
parser ignores the mark. No limits are applied. -/
def ParserDeclaration.Says {I : Type} (P : ParserDeclaration I) (i : I) (cs : List Char)
    (c : Content) : Prop :=
  (P.encoding.encode cs = i ∨ P.ignoresMark = true ∧ P.encoding.encode ('\uFEFF' :: cs) = i) ∧
    JsonText cs c

/-- The input `i` is a JSON text, or one after a mark that is ignored. -/
def ParserDeclaration.IsJson {I : Type} (P : ParserDeclaration I) (i : I) : Prop := ∃ cs c, P.Says i cs c

/-- Data with the view `v` are right for a text that says `c`: they mean what the treatment of `P` makes of `c`,
with its numbers rounded as `P` declares. -/
def ParserDeclaration.Right {I : Type} (P : ParserDeclaration I) (c : Content) (v : Option Content) : Prop :=
  ∃ c' w, c.treat? P.treatment = some c' ∧ v = some w ∧ c'.Matches P.rounding w

/-- The function `parse` is a JSON parser (§9) that makes the choices `P`; its data mean what `view` says. -/
structure Parser.Conforms {I D : Type} (P : ParserDeclaration I) (view : D → Option Content)
    (parse : I → Outcome D) : Prop where
  /-- It accepts every JSON text that is within its limits and that the treatment does not refuse.
  *The RFC:* "A JSON parser MUST accept all texts that conform to the JSON grammar", and it may set limits.
  *Our reading:* a parser may also refuse lone surrogates or repeated names, if it declares this. The former is a
  limit on the "character contents of strings". The latter is not permitted by the letter of §9. But §4
  describes such software ("Other implementations report an error or fail to parse the object"), and to refuse
  is the safest choice. -/
  accepts : ∀ {i cs c c'}, P.Says i cs c → P.limits.Admits cs c → c.treat? P.treatment = some c' →
    ∃ d, parse i = .accepted d
  /-- What it returns for a JSON text, within the limits or beyond them, is what the text says, after the
  treatment and up to rounding. *The RFC* says only that a parser "transforms a JSON text into another
  representation". *Our reading:* a representation of this text. -/
  returns : ∀ {i cs c d}, P.Says i cs c → parse i = .accepted d → P.Right c (view d)
  /-- What it accepts beyond the JSON texts are extensions that it declares: an input that is read as a JSON text,
  and then what is returned is right for that text; or another, with the result declared. *The RFC:* it "MAY
  accept non-JSON forms or extensions". *A rule of this project:* it has to declare them. -/
  extends_ : ∀ {i d}, ¬ P.IsJson i → parse i = .accepted d →
    (∃ cs c, P.readsAs i cs ∧ JsonText cs c ∧ P.Right c (view d)) ∨ P.extension i (view d)
  /-- It does not say of a JSON text that it is none. *A rule of this project:* the RFC says nothing about the
  reasons that a parser gives. -/
  truthful : ∀ {i}, parse i = .notJson → ¬ P.IsJson i

/-- The parser refuses every JSON text that is beyond its limits, and every other input that may be read as a
JSON text beyond them (`readsAs`). Conformance does not demand this. Nothing is said about inputs that are
accepted by the field `extension`: whoever relies on limits has to see that it is not used.

Not every parser can state its limits so that it both conforms and enforces them. `Limits` has no field for the number
of members or elements, for instance (`Warnings.elements_counted`). Such a parser can declare narrower limits and
conform, but it does not enforce those. A parser that ignores a byte order mark and counts it in the size cannot
declare this by `ignoresMark` and `limits` alone (`Warnings.mark_counted`), but it can with `readsAs`
(`Warnings.mark_declared`). -/
def Parser.Enforces {I D : Type} (P : ParserDeclaration I) (parse : I → Outcome D) : Prop :=
  ∀ {i cs c d}, P.Says i cs c ∨ ¬ P.IsJson i ∧ P.readsAs i cs ∧ JsonText cs c →
    parse i = .accepted d → P.limits.Admits cs c

/-! ## Generators -/

/-- The function `write` is a JSON generator (§10) for data that mean what `view` says. It returns `none` when
it refuses to write a datum. There are no extensions, no limits and no byte order mark to be declared.

*Lone surrogates and repeated names.* The grammar admits both, but software differs on them (§4, §8.2), and so a
generator refuses to write them, unless it declares another `treatment`: it writes the data that the treatment
would return unchanged. A treatment that does nothing, for instance, is that of a generator which writes
everything.

*Rounding.* This concerns data with rounded numbers only. A generator for floating-point numbers usually writes
`0.1` for the number nearest to 0.1, which is a different number. This is right if a reader who rounds obtains
the datum again, and so `rounding d d'` has the same sense as in a `ParserDeclaration`: the number `d` of
the text may be read as the number `d'` of the datum. Unless it is declared, numbers are written exactly.

*A warning:* the relation should allow no more than is needed. One that always holds allows `0` to be written for 5
(`Warnings.zero_written`). And it does not see whether a datum is an exact integer or a floating-point number. If a
generator has both and declares "exact or rounded to binary64", it may write `9007199254740993` for the integer 2^53
(`Warnings.wrong_integer`). To exclude this, let it declare that a number is exact or the datum is no integer
(`Warnings.exactIntegers`, `Warnings.integer_exact`). Then large floating-point numbers, which are integers, have to be
written exactly too, and not as `1e23` (`Warnings.large_not_shortened`).

*A generator that refuses data*, for their depth or their size, does not conform for all data, by the clause `total`.
It is described on a smaller type, the subtype of the data that it does write, for instance
`{ c : Content // c.depth ≤ 64 }` (`Warnings.limited_conforms`). The subtype has to be given by a property of the
data, not as "those for which `write` returns something". The type of the data is then part of what a reader has to read. -/
structure Generator.Conforms {D O : Type} (encoding : Encoding O) (view : D → Option Content)
    (write : D → Option O) (treatment : Treatment := .strict)
    (rounding : Decimal → Decimal → Prop := fun d d' => d = d') : Prop where
  /-- What it writes is a JSON text, and says what the datum means; the datum means something in JSON, and is one
  that the treatment leaves as it is. *The RFC:* "The resulting text MUST strictly conform to the JSON grammar."
  *Our reading:* it is a text of this datum, and not of another. So `null` is not written for an infinity or NaN, which
  `JSON.stringify` of JavaScript does. *A rule of this project:* lone surrogates and
  repeated names are not written unless this is declared. The RFC only recommends it for names ("The names within
  an object SHOULD be unique." §4). -/
  writes : ∀ {d o}, write d = some o → ∃ cs c v, encoding.encode cs = o ∧ JsonText cs c ∧
    view d = some v ∧ v.treat? treatment = some v ∧ c.Matches rounding v
  /-- It writes all these data. *A rule of this project:* the RFC only constrains what is written, and so would be
  satisfied by a generator that writes nothing. It also excludes a generator that refuses some data for a good reason,
  such as their depth, unless it is described on the others only (see above). -/
  total : ∀ {d v}, view d = some v → v.treat? treatment = some v → ∃ o, write d = some o

end JsonSpec
