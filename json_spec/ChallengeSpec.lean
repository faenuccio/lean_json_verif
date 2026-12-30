/-
# What is proved about the specification

**The proofs are left out of this file on purpose, and `sorry` stands in their place.** The file says *what* is
proved, so that it can be read without looking at a proof. The theorems are proved in this package, under the same
names. To check that, run

  lake comparator

in this directory, `json_spec` (on Linux, with `bubblewrap` installed, and best before anything has been built there).
It checks that the package proves exactly these statements, with no axioms but the three standard ones of Lean, and
has the kernel check the proofs again. `lake build` does not build this file, and nothing imports it.

**What has to be read.** The statements below, and the definitions that they use. These are the definitions of the
specification, in `JsonSpec/Spec/`, and where the comment above a theorem says so those of `JsonSpec/Related/`.
Nothing else is imported. Whether the definitions say what RFC 8259 (Request for Comments 8259), and in the last three
sections RFC 6901 (JSON Pointer), RFC 8785 (JSON Canonicalization Scheme) and RFC 7396 (JSON Merge Patch), say is for a
reader to judge. The theorems are evidence that they say what was intended.

This is a choice of the main theorems. `JsonSpec/Theorems.lean` states these and others with their proofs, and
explains them.
-/
module

public import JsonSpec.Spec
public import JsonSpec.Related

public section

open JsonSpec

/-! ## What a text says -/

/-- The JSON texts are exactly those of the grammar of the RFC as it is transcribed, without meanings, in
`Related/Abnf.lean`. So the meanings beside the rules do not change which texts are valid. -/
theorem JsonSpec.isJsonText_iff_abnf {cs : List Char} :
    IsJsonText cs ↔ Abnf.Matches (.rule .«JSON-text») cs := sorry

/-- A text says only one thing. -/
theorem JsonSpec.JsonText.unique {cs : List Char} {c c' : Content} (h : JsonText cs c) (h' : JsonText cs c') :
    c = c' := sorry

/-- Every content is said by some text. -/
theorem JsonSpec.Content.exists_jsonText (c : Content) : ∃ cs, JsonText cs c := sorry

/-- Decimals are equal exactly when they are the same number, so that `1.0` and `1` say the same. -/
theorem JsonSpec.Decimal.toRat_inj {a b : Decimal} : a.toRat = b.toRat ↔ a = b := sorry

/-! ## Escaping (§7)

`MustBeEscaped` and `UnicodeEscape` are defined in `Related/Strings.lean`. -/

/-- A character may stand for itself in a string exactly when the RFC does not say that it must be escaped. -/
theorem JsonSpec.unescaped_iff (c : Char) (us : List UInt16) :
    Rfc8259.Matches .string ['"', c, '"'] us ↔ ¬ MustBeEscaped c ∧ us = utf16 c := sorry

/-- Every character has an escape by its code: `\uXXXX`, or two of these. -/
theorem JsonSpec.unicodeEscape_exists (c : Char) : ∃ cs, UnicodeEscape cs c := sorry

/-- This escape stands for the character, and for nothing else. -/
theorem JsonSpec.UnicodeEscape.matches_string_iff {cs : List Char} {c : Char} (h : UnicodeEscape cs c)
    {us : List UInt16} : Rfc8259.Matches .string ('"' :: cs ++ ['"']) us ↔ us = utf16 c := sorry

/-! ## Values under a policy

A policy says what is done with lone surrogates and with repeated names. -/

/-- Under each policy a text has at most one value. -/
theorem JsonSpec.HasValue.unique {p : Policy} {cs : List Char} {v v' : Value} (h : HasValue p cs v)
    (h' : HasValue p cs v') : v = v' := sorry

/-- The values that texts have are those in which no object has two members with the same name
(`Value.NamesDistinct`, in `Related/StrictReading.lean`). -/
theorem JsonSpec.exists_hasValue_iff (p : Policy) (v : Value) :
    (∃ cs, HasValue p cs v) ↔ v.NamesDistinct := sorry

/-- A policy that rejects nothing gives a value to every JSON text. -/
theorem JsonSpec.isJsonText_iff_exists_hasValue {p : Policy} (hs : p.loneSurrogates ≠ .reject)
    (hn : p.repeatedNames ≠ .reject) {cs : List Char} : IsJsonText cs ↔ ∃ v, HasValue p cs v := sorry

/-- If a text has a value under the policy that rejects both, it has the same value under every policy. -/
theorem JsonSpec.StrictText.hasValue {cs : List Char} {v : Value} (h : StrictText cs v) (p : Policy) :
    HasValue p cs v := sorry

/-- That policy can be described without policies: the text says the value itself, and no object in it has two members
with the same name. -/
theorem JsonSpec.strictText_iff {cs : List Char} {v : Value} :
    StrictText cs v ↔ JsonText cs v.content ∧ v.NamesDistinct := sorry

/-! ## Bytes (§8.1) -/

/-- The bytes that encode some characters are those of the grammar that RFC 3629 gives for UTF-8 (the 8-bit Unicode
Transformation Format), transcribed in `Related/Utf8.lean`. -/
theorem JsonSpec.Rfc3629.utf8Octets_iff {bs : List UInt8} :
    Utf8Octets bs ↔ ∃ cs, utf8String cs = bs := sorry

/-- A sequence of bytes says at most one thing. -/
theorem JsonSpec.JsonBytes.unique {bs : List UInt8} {c c' : Content} (h : JsonBytes bs c)
    (h' : JsonBytes bs c') : c = c' := sorry

/-- The bytes of a text say what the text says. -/
theorem JsonSpec.jsonBytes_utf8String {cs : List Char} {c : Content} :
    JsonBytes (utf8String cs) c ↔ JsonText cs c := sorry

/-- Bytes say what the string says that Lean's `String.fromUTF8?` makes of them, and nothing if there is none. -/
theorem JsonSpec.jsonBytes_iff_fromUTF8? {b : ByteArray} {c : Content} :
    JsonBytes b.data.toList c ↔ ∃ s, String.fromUTF8? b = some s ∧ JsonText s.toList c := sorry

/-- No JSON text begins with a byte order mark. -/
theorem JsonSpec.not_isJsonBytes_byteOrderMark_append {bs : List UInt8} :
    ¬ IsJsonBytes (byteOrderMark ++ bs) := sorry

/-- To a parser that ignores such a mark, bytes say at most one thing as well. -/
theorem JsonSpec.JsonBytesIgnoringMark.unique {bs : List UInt8} {c c' : Content}
    (h : JsonBytesIgnoringMark bs c) (h' : JsonBytesIgnoringMark bs c') : c = c' := sorry

/-! ## The checker

Three functions. Their definitions are left out too, and need not be read, since the three theorems say exactly what
they compute. (In the package they are programs that can be run. This is a remark, and is not checked here.) The
checker for characters is not listed: the bytes of a text say what the text says (`jsonBytes_utf8String`). -/

/-- What the bytes say, if they are a JSON text. -/
def JsonSpec.checkBytes (bs : List UInt8) : Option Content := sorry

/-- The value of the bytes under a policy, if they have one. -/
def JsonSpec.evaluateBytes (p : Policy) (bs : List UInt8) : Option Value := sorry

/-- What the bytes say to a parser that ignores a byte order mark. -/
def JsonSpec.checkBytesIgnoringMark (bs : List UInt8) : Option Content := sorry

/-- `checkBytes` computes what bytes say; in particular, whether they are a JSON text. -/
theorem JsonSpec.checkBytes_iff {bs : List UInt8} {c : Content} :
    checkBytes bs = some c ↔ JsonBytes bs c := sorry

/-- `evaluateBytes` computes their value. -/
theorem JsonSpec.evaluateBytes_iff {p : Policy} {bs : List UInt8} {v : Value} :
    evaluateBytes p bs = some v ↔ HasValueBytes p bs v := sorry

/-- `checkBytesIgnoringMark` computes what they say if a byte order mark is ignored. -/
theorem JsonSpec.checkBytesIgnoringMark_iff {bs : List UInt8} {c : Content} :
    checkBytesIgnoringMark bs = some c ↔ JsonBytesIgnoringMark bs c := sorry

/-! ## Parsers and generators (§9, §10)

What they are is defined in `Spec/Conformance.lean`. They are functions, not programs: "there is a parser" means that
a function exists. Each has data of a type of its own, and a function `view` that says what a datum means, as a
`Content`. The theorems speak of data only through `view`. So two data are "the same" here if their views are, up to
the order of members with different names (`Content.Matches`, in `Spec/Treatment.lean`). -/

/-- Two parsers with the same declaration return the same for every JSON text that both accept, if the rounding that
they declare leaves no choice. -/
theorem JsonSpec.Parser.Conforms.agree {I D₁ D₂ : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁} {parse₂ : I → Outcome D₂}
    (h₁ : Parser.Conforms P view₁ parse₁) (h₂ : Parser.Conforms P view₂ parse₂)
    (hr : ∀ d a b, P.rounding d a → P.rounding d b → a = b) {i : I} (hi : P.IsJson i) {d₁ : D₁} {d₂ : D₂}
    (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ i = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧ v₁.Matches (fun a b => a = b) v₂ := sorry

/-- If a parser that refuses lone surrogates and repeated names accepts a JSON text, every other conforming parser
that accepts it, or another text that says the same, returns the same up to rounding, whatever it declares. -/
theorem JsonSpec.Parser.Conforms.agree_of_strict {I J D₁ D₂ : Type} {P₁ : ParserDeclaration I}
    {P₂ : ParserDeclaration J} {view₁ : D₁ → Option Content} {view₂ : D₂ → Option Content}
    {parse₁ : I → Outcome D₁} {parse₂ : J → Outcome D₂} (h₁ : Parser.Conforms P₁ view₁ parse₁)
    (h₂ : Parser.Conforms P₂ view₂ parse₂) (hs : P₁.treatment = .strict) {i : I} {j : J} {cs cs' : List Char}
    {c : Content} (hi : P₁.Says i cs c) (hj : P₂.Says j cs' c) {d₁ : D₁} {d₂ : D₂}
    (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ j = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧
      v₁.Matches (fun a b => ∃ d, P₁.rounding d a ∧ P₂.rounding d b) v₂ := sorry

/-- What a generator writes that conforms without declaring anything (it writes numbers exactly, and neither lone
surrogates nor repeated names), a conforming parser for the same form of text reads as the same datum, up to the order
of members and its rounding, if the datum and the text are within its limits. -/
theorem JsonSpec.roundTrip {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write) (hp : Parser.Conforms P view₂ parse)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (htext : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length ∧
      ∀ n ∈ numerals cs, ∀ x, Rfc8259.Matches .number n x → P.limits.number n x) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches P.rounding v' := sorry

/-- A text that is read and written again says the same, up to the order of members, after the treatment and the
rounding of the parser. The generator writes numbers exactly, and may declare any treatment. -/
theorem JsonSpec.rewrite {D I O : Type} {P : ParserDeclaration I} {view : D → Option Content} {e : Encoding O}
    {parse : I → Outcome D} {write : D → Option O} {t : Treatment} (hp : Parser.Conforms P view parse)
    (hw : Generator.Conforms e view write t) {i : I} {cs : List Char} {c : Content} (hi : P.Says i cs c)
    {d : D} {o : O} (hd : parse i = .accepted d) (ho : write d = some o) :
    ∃ c' cs₂ c₂, c.treat? P.treatment = some c' ∧ e.encode cs₂ = o ∧ JsonText cs₂ c₂ ∧
      c'.Matches P.rounding c₂ := sorry

/-- For every declaration there is a parser that conforms to it and enforces its limits, if each number within the
limits can be rounded. -/
theorem JsonSpec.exists_parser_conforms {I : Type} (P : ParserDeclaration I)
    (hR : ∀ n d, P.limits.number n d → ∃ d', P.rounding d d') :
    ∃ parse : I → Outcome Content, Parser.Conforms P some parse ∧ Parser.Enforces P parse := sorry

/-- For every kind of data there is a conforming generator, if their numbers are rounded to themselves
(`Content.numbers`, in `Related/Numerals.lean`). -/
theorem JsonSpec.exists_generator_conforms {D O : Type} (e : Encoding O) (view : D → Option Content) (t : Treatment)
    {R : Decimal → Decimal → Prop} (hR : ∀ d v, view d = some v → ∀ x ∈ v.numbers, R x x) :
    ∃ write : D → Option O, Generator.Conforms e view write t R := sorry

/-- The function `numerals`, by which limits on numbers are applied to a text, finds exactly the numbers that the
text contains, in their order (`Denote` and `Content.numbers`, in `Related/Numerals.lean`). -/
theorem JsonSpec.numerals_denote {cs : List Char} {c : Content} (h : JsonText cs c) :
    Denote (numerals cs) c.numbers := sorry

/-! ## JSON Pointer (RFC 6901)

The grammar of RFC 6901, the escapes, and the evaluation of a pointer are defined in `Spec/Rfc6901.lean`. -/

/-- The texts of a pointer are its tokens, encoded as §3 says (`~` as `~0`, `/` as `~1`), each behind a `/`. -/
theorem JsonSpec.Rfc6901.jsonPointer_iff {cs : List Char} {ts : List (List Char)} :
    JsonPointer cs ts ↔ cs = Rfc6901.text ts := sorry

/-- A text has one list of tokens: the grammar is unambiguous. -/
theorem JsonSpec.JsonPointer.unique {cs : List Char} {ts ts' : List (List Char)} (h : JsonPointer cs ts)
    (h' : JsonPointer cs ts') : ts = ts' := sorry

/-- The texts of a token are its characters, encoded; so encoding is a bijection between tokens and their texts. -/
theorem JsonSpec.Rfc6901.referenceToken_iff {cs t : List Char} :
    Rfc6901.Matches .«reference-token» cs t ↔ cs = Rfc6901.encode t := sorry

/-- The decoding of §4, first `~1` to `/` and then `~0` to `~`, gives the meaning of a token in the grammar. -/
theorem JsonSpec.Rfc6901.decode_of_matches {cs t : List Char} (h : Rfc6901.Matches .«reference-token» cs t) :
    Rfc6901.decode cs = t := sorry

/-- An array index is the decimal numeral of a number, as `toString` writes it: "0", or digits without a "0" in front. -/
theorem JsonSpec.Rfc6901.arrayIndex_iff {cs : List Char} {i : Nat} :
    Rfc6901.Matches .«array-index» cs i ↔ cs = (toString i).toList := sorry

/-- What a list of tokens refers to in a content. The definition is left out, since the next theorem says what it
computes. -/
def JsonSpec.Rfc6901.evaluate (n : Rfc6901.NonUniqueNames) : Content → List (List Char) → Rfc6901.Result := sorry

/-- `evaluate` computes the evaluation of §4, which thus has exactly one result. -/
theorem JsonSpec.Rfc6901.evaluate_iff {n : Rfc6901.NonUniqueNames} {c : Content} {ts : List (List Char)}
    {r : Rfc6901.Result} : Rfc6901.evaluate n c ts = r ↔ Rfc6901.Evaluates n c ts r := sorry

/-- In a value whose names are distinct in every object (`Value.NamesDistinct`, in `Related/StrictReading.lean`), as in
every value that a text has under a policy, the declared choice for names that are not unique makes no difference, and
evaluation does not fail for such a name. -/
theorem JsonSpec.Rfc6901.evaluate_content_of_namesDistinct (n n' : Rfc6901.NonUniqueNames) {v : Value}
    (hv : v.NamesDistinct) (ts : List (List Char)) :
    Rfc6901.evaluate n v.content ts = Rfc6901.evaluate n' v.content ts ∧
      Rfc6901.evaluate n v.content ts ≠ .nonUnique := sorry

/-! ## The JSON Canonicalization Scheme (RFC 8785)

The canonical text of a value and the text of a number are defined in `Spec/Rfc8785.lean`, binary64 numbers and rounding
in `Spec/Binary64.lean`. -/

/-- The order of the names of §3.2.3 is the lexicographic order of Lean on lists of UTF-16 code units. -/
theorem JsonSpec.Rfc8785.precedes_iff_lt {a b : List UInt16} : Rfc8785.Precedes a b ↔ a < b := sorry

/-- A number has at most one text: the digits of step 5 of ECMA-262 §7.1.12.1, with Note 2, are unique. -/
theorem JsonSpec.Rfc8785.NumberText.unique {x : Rat} {a b : List Char} (ha : Rfc8785.NumberText x a)
    (hb : Rfc8785.NumberText x b) : a = b := sorry

/-- The numbers that have a text are exactly the binary64 numbers. -/
theorem JsonSpec.Rfc8785.exists_numberText_iff {x : Rat} : (∃ cs, Rfc8785.NumberText x cs) ↔ IsBinary64 x := sorry

/-- The text of a number, if it is a binary64 number. The definition is left out, since the next theorem says what it
computes. -/
def JsonSpec.Rfc8785.numberText? : Decimal → Option (List Char) := sorry

/-- `numberText?` computes the text of a number. -/
theorem JsonSpec.Rfc8785.numberText?_iff {d : Decimal} {cs : List Char} :
    Rfc8785.numberText? d = some cs ↔ Rfc8785.NumberText d.toRat cs := sorry

/-- A value has at most one canonical text. -/
theorem JsonSpec.Rfc8785.Canonical.unique {v : Value} {a b : List Char} (ha : Rfc8785.Canonical v a)
    (hb : Rfc8785.Canonical v b) : a = b := sorry

/-- A value has a canonical text exactly when it is data for RFC 8785: no name is repeated in an object, and every
number is a binary64 number. -/
theorem JsonSpec.Rfc8785.exists_canonical_iff {v : Value} : (∃ cs, Rfc8785.Canonical v cs) ↔ Rfc8785.InputData v :=
  sorry

/-- The canonical text of a value, if it has one. The definition is left out, since the next theorem says what it
computes. -/
def JsonSpec.Rfc8785.canonical? : Value → Option (List Char) := sorry

/-- `canonical?` computes the canonical text. -/
theorem JsonSpec.Rfc8785.canonical?_iff {v : Value} {cs : List Char} :
    Rfc8785.canonical? v = some cs ↔ Rfc8785.Canonical v cs := sorry

/-! ## JSON Merge Patch (RFC 7396)

The function `MergePatch` of §2 is transcribed in `Spec/Rfc7396.lean` as `Rfc7396.mergePatch`, with the choices declared
there for what the RFC leaves open. `Value.NamesDistinct` is defined in `Related/StrictReading.lean`. -/

/-- A patch that is no object replaces the target: "If the patch is anything other than an object, the result will always
be to replace the entire target with the entire patch." (§2) -/
theorem JsonSpec.Rfc7396.mergePatch_not_object {target : Option Value} {patch : Value} (h : ∀ ps, patch ≠ .object ps) :
    Rfc7396.mergePatch target patch = patch := sorry

/-- A target that is no object is ignored, as if it were undefined: "it is not possible to patch part of a target that is
not an object, such as to replace just some of the values in an array" (§2). -/
theorem JsonSpec.Rfc7396.mergePatch_target_not_object {target patch : Value} (h : ∀ ms, target ≠ .object ms) :
    Rfc7396.mergePatch (some target) patch = Rfc7396.mergePatch none patch := sorry

/-- Member by member, for a patch whose names are distinct: a member of the patch with the value `null` removes the member
of that name, any other is merged into the member of the target of that name (undefined if there is none), and the members
that the patch does not name stay (§1, §2). -/
theorem JsonSpec.Rfc7396.lookup_mergePatch {target : Option Value} {ps : List (List Char × Value)}
    (hp : (names ps).Nodup) :
    ∃ ms, Rfc7396.mergePatch target (.object ps) = .object ms ∧ ∀ k,
      (Value.lookup ps k = none → Value.lookup ms k = Value.lookup (Rfc7396.targetMembers target) k) ∧
      ∀ w, Value.lookup ps k = some w → Value.lookup ms k = if Rfc7396.isNull w then none
        else some (Rfc7396.mergePatch (Value.lookup (Rfc7396.targetMembers target) k) w) := sorry

/-- A patch cannot set a member that it names to `null` (§1). -/
theorem JsonSpec.Rfc7396.lookup_mergePatch_ne_null {target : Option Value} {ps ms : List (List Char × Value)}
    (hp : (names ps).Nodup) (h : Rfc7396.mergePatch target (.object ps) = .object ms) {k : List Char}
    (hk : k ∈ names ps) : Value.lookup ms k ≠ some .null := sorry

/-- The order of the members of the result, when the names of target and patch are distinct: those of the target, in their
order, each kept, removed or merged; then those that the patch adds, in its order. -/
theorem JsonSpec.Rfc7396.mergePatch_object_eq {target : Option Value} {ps : List (List Char × Value)}
    (ht : (names (Rfc7396.targetMembers target)).Nodup) (hp : (names ps).Nodup) :
    Rfc7396.mergePatch target (.object ps) = .object (
      (Rfc7396.targetMembers target).filterMap (fun m => (Value.lookup ps m.1).elim (some m)
        fun w => if Rfc7396.isNull w then none else some (m.1, Rfc7396.mergePatch (some m.2) w)) ++
      ps.filterMap (fun p => if Rfc7396.isNull p.2 || (Value.lookup (Rfc7396.targetMembers target) p.1).isSome then none
        else some (p.1, Rfc7396.mergePatch none p.2))) := sorry

/-- If the names within every object of target and patch are distinct, so are those of the result. -/
theorem JsonSpec.Rfc7396.namesDistinct_mergePatch {target patch : Value} (ht : target.NamesDistinct)
    (hp : patch.NamesDistinct) : (Rfc7396.mergePatch (some target) patch).NamesDistinct := sorry

/-- A patch applied twice gives what it gives once, if the names within every object of target and patch are distinct. -/
theorem JsonSpec.Rfc7396.mergePatch_idem {target patch : Value} (ht : target.NamesDistinct)
    (hp : patch.NamesDistinct) :
    Rfc7396.mergePatch (some (Rfc7396.mergePatch (some target) patch)) patch =
      Rfc7396.mergePatch (some target) patch := sorry
