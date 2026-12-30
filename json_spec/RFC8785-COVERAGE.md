# Coverage of RFC 8785

This table lists every statement of sections 1 to 3 of [RFC 8785](https://www.rfc-editor.org/rfc/rfc8785.txt) (Request
for Comments 8785, "JSON Canonicalization Scheme (JCS)") that prescribes something or gives a meaning to something, and
says where the package `JsonSpec` formalises it, or that it does not. Sections 4 to 6 are about IANA, security and
references; the appendices are examples and advice, and are listed at the end. It is meant for a reader who wishes to
know what a theorem stated in terms of `JsonSpec.Rfc8785` does, and does not, entail. The column on the library says
what `JsonLib` does, and by which guarantee (`json_lib_verif/ChallengeLib.lean`, proved through
`json_lib_verif/JsonLibVerif/Rfc8785.lean`).

RFC 8785 is an Independent Submission, not an IETF standard. Copyright (c) 2020 IETF Trust and the persons identified as
the document authors. Its sentences are quoted here to cite them. The quotations are verbatim, with the line breaks of the
RFC removed; `[…]` marks an omission in the middle; a quotation may begin or end within a sentence. Lean names are in the
namespace `JsonSpec`. The definitions are in `Spec/Rfc8785.lean`, and the binary64 numbers in `Spec/Binary64.lean`.

The RFC defines the text of a number by Section 7.1.12.1 of ECMA-262, 10th edition (June 2019), "including the 'Note 2'
enhancement". The last part of this file goes through that section step by step.

| Status | Meaning |
|---|---|
| **yes** | Formalised, by the definitions or theorems named. |
| **partly** | Formalised in part; the entry says what is missing. |
| **not yet** | It could and should be formalised, and is not. |
| **outside** | Not a property of texts and values, or a matter for an application; the reason is given. |

## What is missing, in summary

* **Reading the canonical text back.** That the canonical text is a JSON text whose value is the given one, up to the
  rounding of numbers, is not proved. The examples of `Tests/Rfc8785.lean` check it for the RFC's samples.
* **NaN and the infinities** are not rational numbers, and so not data here (§3.2.2.3). The error that the RFC requires
  for them is outside a model whose numbers are rationals.
* **Noncharacters.** I-JSON forbids them (RFC 7493 §2.1); the three conditions that RFC 8785 §3.1 draws from I-JSON do not
  mention them. `Rfc8785.InputData` follows RFC 8785; `Rfc7493.IsMessage` states the whole of I-JSON beside it.
* **The library rounds no number.** `Json.writeCanonical` writes a number only if it is already the shortest form of a
  float, and otherwise gives an error (§3.1). For the numbers it writes, its text is that of the RFC.
* **Appendix F** (signatures) and the other appendices are not formalised, apart from the examples of appendix B.

## Section 1: Introduction

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "This document describes the JSON Canonicalization Scheme (JCS). This specification defines how to create a canonical representation of JSON [RFC8259] data by building on the strict serialization methods for JSON primitives defined by ECMAScript [ECMA-262], constraining JSON data to the I-JSON [RFC7493] subset, and by using deterministic property sorting." | yes | `Rfc8785.Canonical`: one text for each value (`Rfc8785.Canonical.unique`), defined for exactly the data of §3.1 (`Rfc8785.exists_canonical_iff`). | `Json.writeCanonical`. Its text is `Rfc8785.Canonical` of the tree's value, with the numbers rounded (`canonical_rfc8785`). |
| "The output from JCS is a "hashable" representation of JSON data that can be used by cryptographic methods." | outside | A use. | — |
| "Data is constrained to the I-JSON [RFC7493] subset." | yes | See §3.1. | See §3.1. |
| The other paragraphs of §1 (the rationale, XML signatures, implementations, audiences). | outside | Motivation. | — |

## Section 2: Terminology

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "The key words "MUST", "MUST NOT", […] are to be interpreted as described in BCP 14 [RFC2119] [RFC8174] […]." | outside | A convention on the wording of the RFC. | — |

## Section 3: Detailed Operation

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "Appendix F describes the RECOMMENDED way of adding JCS support to existing JSON tools." | outside | Advice; see the appendices. | — |

### Section 3.1: Creation of Input Data

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "Data to be canonically serialized is usually created by: Parsing previously generated JSON data. Programmatically creating data." | yes | The data are a `Value`, however made. `Rfc8785.Canonicalizes` covers the first way: it reads the bytes of a JSON text strictly (`StrictBytes`). | Both: a tree read by `Json.parseBytes`, or built. From bytes, read with `{ repeatedNames := .reject, loneSurrogates := .reject }`: then the text is `Rfc8785.Canonicalizes` of the bytes (`canonical_bytes`). A byte order mark is refused on this path (`skipBom` is `false` by default, and `StrictBytes` has none; `canonical_strict_read`). |
| "Irrespective of the method used, the data to be serialized MUST be adapted for I-JSON [RFC7493] formatting" | yes | `Rfc8785.InputData`, with the three conditions below; `Rfc7493.IsMessage` for the whole of I-JSON. | The strict options refuse repeated names and lone surrogates (`canonical_strict_read`). `writeCanonical` refuses a number outside its domain (`canonical_exists`). |
| "JSON objects MUST NOT exhibit duplicate property names." | yes | `Rfc8785.InputData.object`: the names are distinct (`(names ms).Nodup`). `StrictBytes` refuses a text that repeats a name. | A tree has distinct names. The default `keepLast` keeps the last member, also when the name is repeated by an escape: `{"a":true,"\u0061":false}` becomes `{"a":false}`. `repeatedNames := .reject` refuses it before a tree is built (`canonical_strict_read`). |
| "JSON string data MUST be expressible as Unicode [UNICODE]." | yes | A string of a `Value` is a list of `Char`, which are Unicode scalar values, so it cannot hold a lone surrogate. `StrictBytes` refuses a text with a lone surrogate. | A `String` holds no lone surrogate. `loneSurrogates := .reject` refuses one (`canonical_strict_read`). `.replace` reads it as U+FFFD, which can make two names equal. |
| "JSON number data MUST be expressible as IEEE 754 [IEEE754] double-precision values." | yes | `Rfc8785.InputData.number`: `IsBinary64`. A number has a text exactly when it is binary64 (`Rfc8785.exists_numberText_iff`). `Rfc8785.Canonicalizes` rounds the numbers of a parsed text first (`Rfc8785.RoundsNumbers`), as ECMAScript does when it parses. | **Deviation.** `writeCanonical` takes exactly the numbers that are the shortest form of a float. It refuses the others with the error `notCanonical`, whose path leads to the number, and does not round (`canonical_exists`). So `9007199254740993` is refused; `Json.write` writes it unchanged; a program that turns numbers into floats first writes `9007199254740992`. |
| "For applications needing higher precision or longer integers than offered by IEEE 754 double precision, it is RECOMMENDED to represent such numbers as JSON strings; see Appendix D" | outside | Advice to applications. | — |
| "An additional constraint is that parsed JSON string data MUST NOT be altered during subsequent serializations." | yes | `Rfc8785.Canonical.string`: a string is written as it is, with the escapes of §3.2.2.2 only; `Rfc8785.RoundsNumbers` leaves strings unchanged. | Strings are written as they are (`canonical_rfc8785`). |
| "JCS-compliant string processing does not take this [Unicode Normalization] into consideration. That is, all components involved in a scheme depending on JCS MUST preserve Unicode string data "as is"." | yes | No normalization occurs anywhere: strings are compared and written as lists of characters. | No normalization. |

### Section 3.2: Generation of Canonical JSON Data

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "Appendix A shows sample code for an ECMAScript-based canonicalizer, matching the JCS specification." | outside | Sample code. | — |

### Section 3.2.1: Whitespace

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "Whitespace between JSON tokens MUST NOT be emitted." | yes | `Rfc8785.Canonical`: elements and members are separated by `,` alone, a name is followed by `:` alone, and nothing else stands between tokens. | `canonical_rfc8785`. |

### Section 3.2.2: Serialization of Primitive Data Types

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| The example of a parsed object and its serialization. | yes | `Tests/Rfc8785.lean`, `example_3_2`, from the text to the bytes of §3.2.4. | `Examples.lean`, with `333333333.3333333` in place of `333333333.33333329`, which is refused (see §3.1). |
| "This part is identical to that of ECMAScript." | yes | Numbers by ECMA-262 §7.1.12.1 (below); strings by the two rules of §3.2.2.2, which the RFC states itself. | `canonical_rfc8785`. |

### Section 3.2.2.1: Serialization of Literals

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "the literals "null", "true", and "false" MUST be serialized as null, true, and false, respectively." | yes | `Rfc8785.Canonical.null`, `.true_`, `.false_`. | `canonical_rfc8785`. |

### Section 3.2.2.2: Serialization of Strings

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "For JSON string data (which includes JSON object property names as well), each Unicode code point MUST be serialized as described below" | yes | `Rfc8785.quote`, for values and for names (`Rfc8785.Canonical.string`, `.object`). | `canonicalString` is `Rfc8785.quote` (`canonicalString_eq_quote`, `JsonLibVerif/Rfc8785.lean`). |
| "If the Unicode value falls within the traditional ASCII control character range (U+0000 through U+001F), it MUST be serialized using lowercase hexadecimal Unicode notation (\uhhhh) unless it is in the set of predefined JSON control characters U+0008, U+0009, U+000A, U+000C, or U+000D, which MUST be serialized as \b, \t, \n, \f, and \r, respectively." | yes | `Rfc8785.escape`, with `Rfc8785.hexDigit` for the lowercase digits. | As above. |
| "If the Unicode value is outside of the ASCII control character range, it MUST be serialized "as is" unless it is equivalent to U+005C (\) or U+0022 ("), which MUST be serialized as \\ and \", respectively." | yes | `Rfc8785.escape`. | As above. |
| "Finally, the resulting sequence of Unicode code points MUST be enclosed in double quotes (")." | yes | `Rfc8785.quote`. | As above. |
| "occurrences of such data [lone surrogates] MUST cause a compliant JCS implementation to terminate with an appropriate error." | yes | A `Value` cannot hold a lone surrogate; `Rfc8785.Canonicalizes` relates no output to a text that has one, since `StrictBytes` refuses it. | Refused while reading, by `loneSurrogates := .reject` (`canonical_strict_read`). |

### Section 3.2.2.3: Serialization of Numbers

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "ECMAScript builds on the IEEE 754 [IEEE754] double-precision standard for representing JSON number data." | yes | `IsBinary64`, as rationals; rounding to the nearest, ties to even, `RatRoundsToBinary64` (`Spec/Binary64.lean`). | `floatValue` (`Float.lean`), and `JsonNumber.toFloat`, which rounds to the nearest (`float_rounds`). |
| "Such data MUST be serialized according to Section 7.1.12.1 of [ECMA-262], including the "Note 2" enhancement." | yes | `Rfc8785.NumberText`; see the last part of this file. A number has at most one text (`Rfc8785.NumberText.unique`), and a computable function finds it (`Rfc8785.numberText?_iff`). | The digits of `ofFloat?` are `Rfc8785.Shortest` (`shortest_of_ofFloat?`), and they are laid out by `Rfc8785.layout` (`ecmaScriptNumber_eq`). |
| "Appendix B holds a set of IEEE 754 sample values and their corresponding JSON serialization." | yes | All its finite rows are tests (`Tests/Rfc8785.lean`). | Covered by `canonical_rfc8785`, for every float. |
| "occurrences of NaN or Infinity MUST cause a compliant JCS implementation to terminate with an appropriate error." | outside | Numbers are rationals here, so these are not data. | A tree holds no NaN and no infinity: `JsonNumber.ofFloat?` gives `none` for them (`float_number`). |

### Section 3.2.3: Sorting of Object Properties

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| The sorted form of the example of §3.2.2. | yes | `Tests/Rfc8785.lean`, `example_3_2`. | `Examples.lean`. |
| "JSON object properties MUST be sorted recursively, which means that JSON child Objects MUST have their properties sorted as well." | yes | `Rfc8785.Canonical.object`, whose members' values are themselves `Canonical`. | `canonical_rfc8785`. |
| "JSON array data MUST also be scanned for the presence of JSON objects (if an object is found, then its properties MUST be sorted), but array element order MUST NOT be changed." | yes | `Rfc8785.Canonical.array` keeps the order, and its elements are `Canonical`. | `canonical_rfc8785`. |
| "The sorting process is applied to property name strings in their "raw" (unescaped) form. That is, a newline character is treated as U+000A." | yes | The names are compared as `utf16String` of their characters, before `Rfc8785.quote`. | `canonical_rfc8785`. |
| "Property name strings to be sorted are formatted as arrays of UTF-16 [UNICODE] code units. The sorting is based on pure value comparisons, where code units are treated as unsigned integers, independent of locale settings." | yes | `Rfc8785.Precedes` on `utf16String` of the names, `List UInt16`. | `canonical_rfc8785`. |
| "Property name strings either have different values at some index that is a valid index for both strings, or their lengths are different, or both. If they have different values at one or more index positions, let k be the smallest such index; then, the string whose value at position k has the smaller value, as determined by using the "<" operator, lexicographically precedes the other string. If there is no index position at which they differ, then the shorter string lexicographically precedes the longer string." | yes | `Rfc8785.Precedes`, word for word; it is the order `<` of Lean on lists (`Rfc8785.precedes_iff_lt`). | `canonical_rfc8785`. |
| The sample names and the expected order. | yes | `Tests/Rfc8785.lean`, `example_3_2_3`. | `Examples.lean`. |
| "sorting of data encoded in UTF-8 or UTF-32 would also work, but the outcome for JSON data like above would differ and thus be incompatible with this specification." | yes | The test of the sample shows the order of UTF-16 code units: U+1F600 comes before U+FB33. A second test, `boundary_canonical` and `boundary_text`, puts U+10000 (code units 0xD800 0xDC00) before the private-use U+E000, which comes first in the order of scalar values and of UTF-8 bytes. | `Examples.lean`: U+10000 comes before U+E000 and U+FFFD, and U+10FFFF before U+FFFF. |

### Section 3.2.4: UTF-8 Generation

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| "Finally, in order to create a platform-independent representation, the result of the preceding step MUST be encoded in UTF-8." | yes | `Rfc8785.CanonicalBytes`, with `utf8String` (`Spec/Bytes.lean`). | A `String` is written in UTF-8 (`canonical_bytes` states the bytes). |
| The bytes of the sample. | yes | `Tests/Rfc8785.lean`, `example_3_2` and `output_eq`. | `Examples.lean` compares the text. |

## Sections 4 to 6 and the appendices

| RFC 8785 | Status | Where, or why not | Library |
|---|---|---|---|
| §4, IANA Considerations; §6, References. | outside | No requirement on texts. | — |
| §5, Security Considerations: "applications MUST perform the following operations before acting upon received data: Parse the JSON data and verify that it adheres to I-JSON. […]" | partly | Adherence to I-JSON is `Rfc7493.IsMessage`; the rest is for applications. | The strict options check the names and strings while reading (`canonical_strict_read`), and `writeCanonical` the numbers. |
| Appendix A, sample canonicalizer; C, wire format; D, big numbers; E, string subtypes; G, implementations; H, other efforts; I, development portal. | outside | Code and advice. | — |
| Appendix B, number serialization samples. | yes | Every finite row is a test (`Tests/Rfc8785.lean`); the rows for NaN and Infinity are outside, as in §3.2.2.3. | See §3.2.2.3. |
| Appendix F, implementation guidelines (signatures). | outside | Advice on signatures. | — |

## ECMA-262, 10th edition, §7.1.12.1 NumberToString(m)

ECMA-262 is published by Ecma International. The steps are quoted beside their rules in `Spec/Rfc8785.lean`.

| Step | Status | Where, or why not | Library |
|---|---|---|---|
| 1. "If m is NaN, return the String "NaN"." | outside | Not a rational number. | No NaN in a tree (`float_number`). |
| 2. "If m is +0 or -0, return the String "0"." | yes | `Rfc8785.NumberText.zero`; the sign of zero is not represented. | `ofFloat?` gives `0` for both zeros. |
| 3. "If m is less than zero, return the string-concatenation of "-" and ! NumberToString(-m)." | yes | `Rfc8785.NumberText.negative`. | `CanonicalText.number` writes `-` for a negative number. |
| 4. "If m is +∞, return the String "Infinity"." | outside | Not a rational number. | No infinity in a tree (`float_number`). |
| 5. "Otherwise, let n, k, and s be integers such that k ≥ 1, 10^(k-1) ≤ s < 10^k, the Number value for s × 10^(n-k) is m, and k is as small as possible." | yes | In the version of Note 2, below. | See Note 2. |
| Note 2: "let n, k, and s be integers such that k ≥ 1, 10^(k-1) ≤ s < 10^k, the Number value for s × 10^(n-k) is m, and k is as small as possible. If there are multiple possibilities for s, choose the value of s for which s × 10^(n-k) is closest in value to m. If there are two such possible values of s, choose the one that is even." | yes | `Rfc8785.Shortest`, with "the Number value for" as `RatRoundsToBinary64`. The possibilities are compared by the numbers that they stand for. Such digits exist for every positive binary64 number and are unique (`Rfc8785.exists_shortest`, `Rfc8785.Shortest.unique`). | `shortest_of_ofFloat?`. |
| "Note that k is the number of digits in the decimal representation of s, that s is not divisible by 10, and that the least significant digit of s is not necessarily uniquely determined by these criteria." | yes | A remark; with Note 2 the digit is determined (`Rfc8785.Shortest.unique`). | — |
| 6. to 10., the layout of the digits: plain digits with zeros, a decimal point inside, `0.` with zeros, or an exponent with `e+` or `e-`. | yes | `Rfc8785.layout`, step by step, with `Nat.toDigits 10` of Lean core for "the decimal representation". | `ecmaScriptNumber_eq`. |
