# Coverage of RFC 8259

This table lists every statement of sections 1 to 13 of
[RFC 8259](https://www.rfc-editor.org/rfc/rfc8259.txt) (Request for Comments 8259, "The JavaScript
Object Notation (JSON) Data Interchange Format") that prescribes something or gives a meaning to
something, and says where the package `JsonSpec` formalises it, or that it does not. It is meant for
a reader who wishes to know what a theorem stated in terms of `JsonSpec` does, and does not, entail.

The quotations are verbatim, with the line breaks of the RFC removed; `[…]` marks an
omission in the middle; a quotation may begin or end within a sentence. The
rules of the grammar are in Augmented Backus–Naur Form (ABNF, RFC 5234). Lean names are in the
namespace `JsonSpec`. "The rule" followed by a name means that rule in `Rfc8259.definition` (`Spec/Rfc8259.lean`),
where the grammar stands with the meaning of each rule beside it.

| Status | Meaning |
|---|---|
| **yes** | Formalised, by the definitions or theorems named. |
| **partly** | Formalised in part; the entry says what is missing. |
| **not yet** | It could and should be formalised, and is not. |
| **outside** | Not a property of texts and values, or an observation about existing software; the reason is given. |

## What is missing, in summary

* **Surrogates without an escape** (§7). The range of the rule `unescaped` includes their numbers; here they are not part
  of a text.
* **Advice on interoperability** (§2, §4, §8) is not formalised as such, except that on numbers (§6).

## Section 1: Introduction

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "JSON can represent four primitive types (strings, numbers, booleans, and null) and two structured types (objects and arrays)." | yes | The constructors of `Content`, and of `Value`. |
| "A string is a sequence of zero or more Unicode characters" | yes | What a text says is a string of UTF-16 code units (`Content.string`), since the grammar admits a lone surrogate (§8.2; erratum 7603 reads "code points" for "characters"). A `Value` has strings of characters (`Value.string`, a list of `Char`, the Unicode scalar values); a string of code units without lone surrogates is the encoding of exactly one of these (`characters_eq_map_some_iff`). |
| "An object is an unordered collection of zero or more name/value pairs, where a name is a string and a value is a string, number, boolean, null, object, or array." | yes | `Content.object` lists the members in the order of the text, `Value.object` those that the policy keeps; the order is immaterial by `Value.Equiv` and `Value.equiv_of_perm`. |
| "An array is an ordered sequence of zero or more values." | yes | `Content.array`, `Value.array`; `Value.Equiv` compares arrays position by position. |
| "The key words "MUST", "MUST NOT", […] are to be interpreted as described in BCP 14" (§1.1) | outside | A convention on the wording of the RFC. |
| "The grammatical rules in this document are to be interpreted as described in [RFC5234]." (§1.1) | yes | `Rfc5234.Element` and `Rfc5234.Matches` (`Spec/Rfc5234.lean`), for the part of the notation that the RFC uses, over the rules `Rfc8259.Rule`. |
| "there are no inconsistencies in the definition of the term "JSON text" in any of its specifications" (§1.2) | outside | A statement about another document, ECMA-404, which is not formalised. |
| "Note, however, that ECMA-404 allows several practices that this specification recommends avoiding in the interests of maximal interoperability." (§1.2) | outside | The same. The recommendations themselves are in the sections below. |

## Section 2: JSON Grammar

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A JSON text is a sequence of tokens. The set of tokens includes six structural characters, strings, numbers, and three literal names." | yes | There is no separate layer of tokens: as in the ABNF, the rules are over characters. |
| "A JSON text is a serialized value." | yes | `JsonText` relates a text to what it says, a `Content` of any kind; it says one thing (`JsonText.unique`), and every content has a text (`Content.exists_jsonText`). |
| "Note that certain previous specifications of JSON constrained a JSON text to be an object or an array." | outside | A statement about earlier documents. Here a text may be any value. |
| "Implementations that generate only objects or arrays where a JSON text is called for will be interoperable" | not yet | Advice on interoperability. |
| `JSON-text = ws value ws` | yes | The rule `JSON-text`; `JsonText`. A second transcription, without meanings, admits the same texts (`isJsonText_iff_abnf`). |
| The six structural characters, `begin-array = ws %x5B ws` and so on | yes | The six rules with these names. |
| "Insignificant whitespace is allowed before or after any of the six structural characters." | yes | The same rules. It is insignificant because nothing in what a text says depends on it; around the whole text, `JsonText.ws_append`. |
| `ws = *( %x20 / %x09 / %x0A / %x0D )` | yes | The rule `ws`. |

## Section 3: Values

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A JSON value MUST be an object, array, number, or string, or one of the following three literal names" | yes | The rule `value`. |
| "The literal names MUST be lowercase. No other literal names are allowed." | yes | The rules `false`, `null` and `true`; `Tests.n_structure_capitalized_True`. |
| `value = false / null / true / object / array / number / string`, and the rules for the three names | yes | The rules with these names. |

## Section 4: Objects

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "An object structure is represented as a pair of curly brackets surrounding zero or more name/value pairs (or members)." | yes | The rule `object`. |
| "A name is a string. A single colon comes after each name, separating the name from the value. A single comma separates a value from a following name." | yes | The rules `member` and `object`. |
| `object = begin-object [ member *( value-separator member ) ] end-object`, `member = string name-separator value` | yes | The rules `object` and `member`. |
| "The names within an object SHOULD be unique." | yes | A recommendation, so a text with repeated names says what it says, all members included. The policy `RepeatedNames.reject`, and with it the strict reading, requires unique names. |
| "An object whose names are all unique is interoperable in the sense that all software implementations receiving that object will agree on the name-value mappings." | yes | `RepeatedNames.apply_of_nodup`: if the names are distinct, every policy for repeated names keeps all members. For a whole text, `Content.value?_of_agree` and `StrictText.hasValue`; for parsers, `Parser.Conforms.agree_of_strict`. |
| "When the names within an object are not unique, the behavior of software that receives such an object is unpredictable." | yes | The text says all the members; what becomes of them is named by a policy (`RepeatedNames`), and each of the three behaviours that the RFC goes on to describe is one, or is the content itself. |
| "Many implementations report the last name/value pair only." | yes | `RepeatedNames.keepLast`; `Value.lookup_selectLast`. |
| "Other implementations report an error or fail to parse the object" | yes | `RepeatedNames.reject`. |
| "some implementations report all of the name/value pairs, including duplicates" | yes | The `Content` of the text. |
| "JSON parsing libraries have been observed to differ as to whether or not they make the ordering of object members visible to calling software." | outside | An observation about software. `Content` and `Value` keep the order and `Value.Equiv` disregards it. |
| "Implementations whose behavior does not depend on member ordering will be interoperable" | not yet | Advice on interoperability; `Value.equiv_of_perm` is the statement about values that it rests upon. |

## Section 5: Arrays

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "An array structure is represented as square brackets surrounding zero or more values (or elements). Elements are separated by commas." | yes | The rule `array`. |
| `array = begin-array [ value *( value-separator value ) ] end-array` | yes | The rule `array`. |
| "There is no requirement that the values in an array be of the same type." | yes | `Content.array` and `Value.array` take any list; an example is in `Tests/Values.lean`. |

## Section 6: Numbers

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A number is represented in base 10 using decimal digits." | yes | The rule `number`: the text `[-] I [. F] [e X]` denotes the rational number ±(I + F / 10^\|F\|) · 10^X, exactly and without rounding. It relates the text to the one `Decimal` that is this number (`Decimal.toRat`, `Decimal.toRat_inj`). |
| "It contains an integer component that may be prefixed with an optional minus sign, which may be followed by a fraction part and/or an exponent part." | yes | The rule `number`. The minus sign of a zero has no effect: `-0` denotes the number 0 (`numberText_negZero`). |
| "Leading zeros are not allowed." | yes | The rule `int`. This concerns the integer component beyond its units digit, as erratum 7600 makes explicit: `0.1` and `1E01` are numbers. |
| "A fraction part is a decimal point followed by one or more digits." | yes | The rule `frac`. |
| "An exponent part begins with the letter E in uppercase or lowercase, which may be followed by a plus or minus sign. The E and optional sign are followed by one or more digits." | yes | The rule `exp`. |
| "Numeric values that cannot be represented in the grammar below (such as Infinity and NaN) are not permitted." | yes | No rule admits them; `Tests.n_number_NaN`, `Tests.n_number_infinity`. |
| `number = [ minus ] int [ frac ] [ exp ]` and the rules it uses | yes | The rules with these names. |
| "This specification allows implementations to set limits on the range and precision of numbers accepted." | yes | `Limits.number`: a condition on each number of the text, as it is written and as the decimal that it denotes (`numerals`, `numerals_denote`). `NumberParts` gives the digits and the exponent of a number as it is written. The grammar itself contains no limits. |
| "good interoperability can be achieved by implementations that expect no more precision or range than these provide, in the sense that implementations will approximate JSON numbers within the expected precision" | yes | A parser may approximate numbers if it declares how (`ParserDeclaration.rounding`). For the format binary64 (double precision) of IEEE 754, the standard for floating-point numbers, the relation `RoundsToBinary64` (to the nearest number, with ties to even) states it, and `Decimal.InBinary64Range` the range. An infinity is not an approximation of a number: a parser that returns one for `1E400` does not conform, and one that refuses the number and declares the range does. |
| "A JSON number such as 1E400 or 3.141592653589793238462643383279 may indicate potential interoperability problems" | yes | Both texts denote their exact value. The first is not in the range of binary64, and the second is not a binary64 number: `Tests/Values.lean`. |
| "numbers that are integers and are in the range [-(2**53)+1, (2**53)-1] are interoperable in the sense that implementations will agree exactly on their numeric values" | yes | `Decimal.IsInteroperableInteger`; rounding such a number to the nearest binary64 number gives the number itself and no other (`Decimal.IsInteroperableInteger.nearest_iff`). |

## Section 7: Strings

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A string begins and ends with quotation marks." | yes | The rule `string`. |
| "All Unicode characters may be placed within the quotation marks, except for the characters that MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through U+001F)." | yes | The rule `unescaped`. That it agrees with this sentence is `unescaped_iff`, with `MustBeEscaped`; no control character occurs anywhere inside a string (`CharsText.not_control`). |
| "Any character may be escaped." | yes | `unicodeEscape_exists` with `UnicodeEscape.matches_string_iff`: the escape stands for the character and for nothing else. |
| "If the character is in the Basic Multilingual Plane (U+0000 through U+FFFF), then it may be represented as a six-character sequence: a reverse solidus, followed by the lowercase letter u, followed by four hexadecimal digits that encode the character's code point." | yes | The last alternative of the rule `char`; `UnicodeEscape`. The code unit is the one stated, by `codeEscape_iff` and `UEscape.toNat_ofNat`. |
| "The hexadecimal letters A through F can be uppercase or lowercase." | yes | The rule `HEXDIG`: quoted letters match in either case, as RFC 5234 says (`Rfc5234.Element.quoted`). |
| "a string containing only a single reverse solidus character may be represented as "\u005C"" | yes | An example in `Tests/Values.lean`. |
| "Alternatively, there are two-character sequence escape representations of some popular characters." | yes | The rule `char`. |
| "a string containing only a single reverse solidus character may be represented more compactly as "\\"" | yes | An example in `Tests/Values.lean`. |
| "To escape an extended character that is not in the Basic Multilingual Plane, the character is represented as a 12-character sequence, encoding the UTF-16 surrogate pair." | yes | `UnicodeEscape` and `UnicodeEscape.matches_string_iff`: the two escapes stand for the two code units of the character (`utf16`, `surrogateVal`, `utf16_ofNat_surrogateVal`). |
| "a string containing only the G clef character (U+1D11E) may be represented as "\uD834\uDD1E"" | yes | An example in `Tests/Values.lean`. |
| `string = quotation-mark *char quotation-mark` and the rules `char`, `escape`, `quotation-mark`, `unescaped` | partly | The rules with these names. Missing: surrogate code points without an escape, whose numbers are in the range `%x5D-10FFFF`. A text is here a sequence of Unicode scalar values (`Char`). This is a choice. Against it: the notes to erratum 7603 say that the grammar and the warning in §8.2 allow the unescaped form, and the erratum changes "characters" to "code points" in §1. For it: the unescaped form has no encoding in UTF-8 and so cannot occur outside a closed ecosystem, and the prose of this section, which the erratum does not change, speaks of Unicode characters. For input in UTF-16 (`Encoding.utf16`) a parser that accepts it has to declare an extension (`Warnings.rawSurrogate_declared`, in `Tests/Warnings.lean`). |

The unescaped solidus `/` is legal, against erratum 5318: see the errata below.

## Section 8: String and Character Issues

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "JSON text exchanged between systems that are not part of a closed ecosystem MUST be encoded using UTF-8" (§8.1) | yes | `JsonBytes`: the bytes are the UTF-8 (8-bit Unicode Transformation Format) encoding, by the table of RFC 3629 §3 (`utf8`), of a text that says the content; they say nothing else (`JsonBytes.unique`). Bytes that are not valid UTF-8 are not a JSON text (`IsJsonBytes.utf8Octets`, `Rfc3629.utf8Octets_iff`); examples are in `Tests/ByteValues.lean`. Inside a closed ecosystem the RFC prescribes no encoding; there the notions about characters apply, such as `JsonText`. |
| "Implementations MUST NOT add a byte order mark (U+FEFF) to the beginning of a networked-transmitted JSON text." (§8.1) | yes | No JSON text in bytes begins with the mark (`not_isJsonBytes_byteOrderMark_append`), so a generator for bytes that adds one does not conform (`Generator.Conforms`; an example is in `Tests/Conformance.lean`). |
| "implementations that parse JSON texts MAY ignore the presence of a byte order mark rather than treating it as an error" (§8.1) | yes | A parser that makes use of the permission declares it (`ParserDeclaration.ignoresMark`). What it then reads is `JsonBytesIgnoringMark`, a JSON text or one mark followed by a JSON text (`exists_says_iff_ignoringMark`). That it has to be declared is a rule of this project. |
| "When all the strings represented in a JSON text are composed entirely of Unicode characters [UNICODE] (however escaped), then that JSON text is interoperable in the sense that all software implementations that parse it will agree on the contents of names and of string values in objects and arrays." (§8.2) | yes | For each string: `LoneSurrogates.apply_utf16String`, the treatment of lone surrogates does not matter to a string that encodes characters, however escaped. For a whole text: `Content.value?_of_agree` (if a policy that rejects lone surrogates gives the text a value, then so does the same policy with `replace`, and it is the same value), and `StrictText.hasValue`. For parsers: `Parser.Conforms.agree_of_strict`. |
| "the ABNF in this specification allows member names and string values to contain bit sequences that cannot encode Unicode characters; for example, "\uDEAD" (a single unpaired UTF-16 surrogate)" (§8.2) | yes | The rule `char`: the escape of a surrogate stands for that code unit, paired or not. The policy `LoneSurrogates.reject` refuses lone surrogates. |
| "The behavior of software that receives JSON texts containing such values is unpredictable" (§8.2) | yes | The text says which surrogate stands there (`"\uDEAD"` says the code unit `DEAD`); what becomes of it is named by a policy (`LoneSurrogates`): the text is refused, or the surrogate is replaced by U+FFFD. A `Treatment` can also keep it. Software that does something else, such as dropping it, does not conform (`Parser.Conforms`). |
| "implementations might return different values for the length of a string value or even suffer fatal runtime exceptions" (§8.2) | outside | Examples of the behaviour of software. A parser that fails on such a text has to declare that it refuses it. |
| "Software implementations are typically required to test names of object members for equality." (§8.3) | outside | An observation about software. Where names are compared here, it is code unit by code unit (`Treatment.members`). |
| "Implementations that transform the textual representation into sequences of Unicode code units and then perform the comparison numerically, code unit by code unit, are interoperable in the sense that implementations will agree in all cases on equality or inequality of two strings." (§8.3) | yes | `sameUnits`, on the code units that the rule `string` means; it is equality (`sameUnits_iff`), and for strings without lone surrogates equality of the characters (`sameUnits_utf16String`, `LoneSurrogates.sameUnits_iff_of_reject`). A policy compares names after lone surrogates have been replaced, if it replaces them; two names that §8.3 distinguishes may then be equal, as explained in `Spec/Policy.lean`. |
| "implementations that compare strings with escaped characters unconverted may incorrectly find that "a\\b" and "a\u005Cb" are not equal" (§8.3) | yes | The two strings are equal by `sameUnits`: `Tests/Values.lean`. |

## Section 9: Parsers

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A JSON parser transforms a JSON text into another representation." | yes | `Parser.Conforms`, the clause `returns`: what is returned for a JSON text means what the text says. What data mean is stated by a function `view`. That the representation has to be the right one is our reading; the RFC does not say so. |
| "A JSON parser MUST accept all texts that conform to the JSON grammar." | yes | `Parser.Conforms`, the clause `accepts`, for the texts within the declared limits. A parser that declares nothing accepts every JSON text. One that declares that it refuses lone surrogates or repeated names may do so. The former is a limit on the "character contents of strings" (below); the latter is not permitted by the letter of this section, but §4 describes such software. |
| "A JSON parser MAY accept non-JSON forms or extensions." | yes | `ParserDeclaration.readsAs`, for inputs that are read as if they were a certain JSON text, and `ParserDeclaration.extension` for all others; the clause `extends_`. That extensions have to be declared is a rule of this project. |
| "An implementation may set limits on the size of texts that it accepts." | yes | `Limits.size`, in bytes of UTF-8. This and the next three limits say what a parser promises to accept; that it refuses everything else is `Parser.Enforces`, except for inputs accepted by `ParserDeclaration.extension`. |
| "An implementation may set limits on the maximum depth of nesting." | yes | `Limits.depth`, `Content.depth`. |
| "An implementation may set limits on the range and precision of numbers." | yes | `Limits.number`; see §6. |
| "An implementation may set limits on the length and character contents of strings." | yes | `Limits.string`: a condition on the UTF-16 code units of each string and name. |

## Section 10: Generators

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "A JSON generator produces JSON text. The resulting text MUST strictly conform to the JSON grammar." | yes | `Generator.Conforms`, the clause `writes`: what is written is a JSON text without any limits or extensions, and says what the datum means. It writes neither lone surrogates nor repeated names unless it declares this; that, and the clause `total`, by which other data are not refused, are rules of this project. A generator that refuses data for their depth or size is described on the subtype of those that it writes (`Warnings.limited_conforms`, in `Tests/Warnings.lean`). What a generator writes that conforms without declaring anything, a conforming parser reads back, up to its rounding, if it is within its limits (`roundTrip`). For the writers of `JsonLib` see the theorems `JsonLib.Guarantee.write_conforms` and `writeBytes_conforms` of the package `JsonLibVerif`. |

## Sections 11 to 13: IANA Considerations, Security Considerations, Examples

IANA is the Internet Assigned Numbers Authority.

| RFC 8259 | Status | Where, or why not |
|---|---|---|
| "No "charset" parameter is defined for this registration. Adding one really has no effect on compliant recipients." (§11) | outside | About the media type, which accompanies a text and is not part of it. |
| "certain characters such as U+2028 LINE SEPARATOR and U+2029 PARAGRAPH SEPARATOR are legal in JSON but not JavaScript" (§12) | yes | They need not be escaped (`unescaped_iff`); examples in `Tests/Values.lean`. JavaScript is not treated. |
| "JSON is a subset of JavaScript but excludes assignment and invocation." (§12) | outside | A statement about another language. |
| "This is a JSON object" (§13) | yes | The text and its value are in `Tests/Values.lean`. |
| "Its Image member is an object whose Thumbnail member is an object and whose IDs member is an array of numbers." (§13) | yes | The same. |
| "This is a JSON array containing two objects" (§13) | yes | The text and its value are in `Tests/Values.lean`. |
| "Here are three small JSON texts containing only values" (§13) | yes | The same, for each of the three. |

The rest of section 12 is advice against the use of `eval()`. The rest of section 11
registers the media type, section 14 lists references, and appendix A lists changes; they state nothing about texts and
values.

## Errata

The [errata of RFC 8259](https://www.rfc-editor.org/errata/rfc8259), as of 16 December 2026, that
bear on the sections above. (5210 and 8438 correct the title page and a link.)

| Erratum | Status given by the RFC Editor | Here |
|---|---|---|
| 5318 (§7): remove `/` from the rule `unescaped` | Verified, editorial | **Not followed**: an unescaped `/` is legal. §7 names the characters that must be escaped and `/` is not among them; the example in §13 contains an unescaped URL; the change would alter which texts are valid, although it is classed as editorial; and the JSONTestSuite requires `y_string_comments.json` to be accepted (`Tests.y_string_comments`). See the head of `JsonSpec/Related/Strings.lean`. |
| 7383 (§3): capital hexadecimal digits in `false` and `null` | Verified, technical | No effect on the texts. |
| 7600 (§6): leading zeros are excluded only "in the integer component beyond the units digit" | Verified, technical | In agreement with the rule `int`. |
| 7603 (§1): "code points" for "characters" | Verified, technical | In agreement with `Content.string`, whose code units may include lone surrogates. Its notes say that a surrogate outside of a pair is allowed "both in escaped and unescaped forms according to the ABNF grammar". The unescaped form is **not followed**: see the rule `unescaped` in §7 above. |
| 7650 (§7): rename the rule `char`, since RFC 5234 has a rule `CHAR` | Held for document update, technical | The name of the RFC is kept; `CHAR` is not used. |
| 5218 (§12): JSON is only "nearly" a subset of JavaScript, because of U+2028 and U+2029 | Rejected | No effect: both characters are legal unescaped. |
| 6208 (§8.1): let a byte order mark indicate another encoding | Rejected | In agreement: only the mark U+FEFF in UTF-8 may be ignored, and other encodings are not JSON texts. |
| 7307 (§3): `null` for numbers and `"null"` for strings | Rejected | |
| 7617 (§6): negative zero, and numbers read as rational numbers | Rejected | The RFC does not say what `-0` means; here a number is a rational number and `-0` is 0. |
| 7673 (§7): require U+007F and U+0080 to U+009F to be escaped | Rejected | They need not be: `unescaped_iff`. |
| 8622 (§4): the recommendation of unique names against ECMA-404 | Rejected | |
| 8874 (§6): specify serialisation and rounding | Rejected | |
| 5853 (§11): replace the sentence on compliant recipients | Rejected | |
| 9095 (§11): remove the note on `charset` | Held for document update, technical | No effect on the texts. |
