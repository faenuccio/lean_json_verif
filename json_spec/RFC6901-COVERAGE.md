# Coverage of RFC 6901

This table lists every statement of sections 1 to 8 of [RFC 6901](https://www.rfc-editor.org/rfc/rfc6901.txt) (Request
for Comments 6901, "JavaScript Object Notation (JSON) Pointer") that prescribes something or gives a meaning to something,
and says where the package `JsonSpec` formalises it, or that it does not. Sections 9 and 10 are acknowledgements and
references. It is meant for a reader who wishes to know what a theorem stated in terms of `JsonSpec.Rfc6901` does, and does
not, entail. The column on the library says what `JsonLib` does, and by which guarantee
(`json_lib_verif/ChallengeLib.lean`).

The quotations are verbatim, with the line breaks of the RFC removed; `[…]` marks an omission in the middle; a quotation
may begin or end within a sentence. Lean names are in the namespace `JsonSpec`. "The rule" followed by a name means that rule
in `Rfc6901.definition` (`Spec/Rfc6901.lean`), where the grammar stands with the meaning of each rule beside it. The notation
of ABNF (RFC 5234) is that of `Spec/Rfc5234.lean`, the same as for RFC 8259.

| Status | Meaning |
|---|---|
| **yes** | Formalised, by the definitions or theorems named. |
| **partly** | Formalised in part; the entry says what is missing. |
| **not yet** | It could and should be formalised, and is not. |
| **outside** | Not a property of pointers, texts and values, or a matter for an application; the reason is given. |

## What is missing, in summary

* **URI fragments** (§6): percent-encoding is not formalised, and the library does not read a pointer in a fragment.
* **Surrogates in a pointer** (§3): the range of the rule `unescaped` includes their numbers; here a pointer is a sequence of
  characters, which excludes them, as for JSON texts.

## Section 1: Introduction

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "This specification defines JSON Pointer, a string syntax for identifying a specific value within a JavaScript Object Notation (JSON) document [RFC4627]." | yes | `JsonPointer` (the syntax) and `Rfc6901.Evaluates` (what is identified), on `Content`, what a JSON text says by RFC 8259, which has replaced RFC 4627. `PointerRefers` puts the two together. | `Pointer`, `Pointer.parse?`, `Json.atPointer?`, `Doc.Node.atPointer?`. |
| "JSON Pointer is intended to be easily expressed in JSON string values as well as Uniform Resource Identifier (URI) [RFC3986] fragment identifiers." | outside | An intention; see §5 and §6. | |

## Section 2: Conventions

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "The key words "MUST", "MUST NOT", […] are to be interpreted as described in [RFC2119]." | outside | A convention on the wording of the RFC. | |
| "This specification expresses normative syntax rules using Augmented Backus-Naur Form (ABNF) [RFC5234] notation." | yes | `Rfc5234.Element` and `Rfc5234.Matches` (`Spec/Rfc5234.lean`), for the part of the notation that RFC 6901 and RFC 8259 use; `Rfc6901.Matches`. | |

## Section 3: Syntax

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "A JSON Pointer is a Unicode string (see [RFC4627], Section 3) containing a sequence of zero or more reference tokens, each prefixed by a '/' (%x2F) character." | yes | A pointer is a `List Char`; the rule `json-pointer`; `Rfc6901.text`, and `Rfc6901.jsonPointer_iff`: the texts of the grammar are exactly the encoded tokens, each behind a `/`. A string with a lone surrogate is no `List Char` (see the head of `Spec/Rfc6901.lean`). | A `Pointer` is its array of tokens; `pointer_parse_rfc`. |
| "Because the characters '~' (%x7E) and '/' (%x2F) have special meanings in JSON Pointer, '~' needs to be encoded as '~0' and '/' needs to be encoded as '~1' when these characters appear in a reference token." | yes | `Rfc6901.encode`; `Rfc6901.referenceToken_iff`: the texts of a token are its characters encoded so, and only these. | `pointer_escapes`, `pointer_toString_rfc`. |
| `json-pointer = *( "/" reference-token )` | yes | The rule `json-pointer`; `JsonPointer`. A text has one list of tokens (`JsonPointer.unique`), and every list of tokens has a text (`JsonPointer.text`). | `pointer_parse_rfc`, `pointer_toString_rfc`; `pointer_text`. |
| `reference-token = *( unescaped / escaped )` | yes | The rule `reference-token`. | |
| `unescaped = %x00-2E / %x30-7D / %x7F-10FFFF` ; "%x2F ('/') and %x7E ('~') are excluded from 'unescaped'" | yes | The rule `unescaped`. Its range includes the numbers D800 to DFFF of the surrogates, which are not characters, and so not part of a text here; the same choice as for the rule `unescaped` of RFC 8259. | |
| `escaped = "~" ( "0" / "1" )` ; "representing '~' and '/', respectively" | yes | The rule `escaped`, with these meanings. The quoted characters of ABNF are case-insensitive, which changes nothing for `~`, `0`, `1` and `/`. | |
| "It is an error condition if a JSON Pointer value does not conform to this syntax (see Section 7)." | yes | `IsJsonPointer`. | `Pointer.parse?` returns `none` exactly for such a text: `pointer_parse_rfc`. |
| "Note that JSON Pointers are specified in characters, not as bytes." | yes | Pointers are lists of `Char`. | A pointer is read from a `String`. |

## Section 4: Evaluation

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "Evaluation of a JSON Pointer begins with a reference to the root value of a JSON document and completes with a reference to some value within the document." | yes | `Rfc6901.Evaluates`, from a `Content`; the empty pointer refers to it (`Evaluates.nil`). | `pointer_tree_rfc`, `pointer_doc_rfc`; from the root of a document, `d.root.atPointer?`. |
| "Each reference token in the JSON Pointer is evaluated sequentially." | yes | `Evaluates.cons`. | `pointer_step`, `pointer_node`. |
| "Evaluation of each reference token begins by decoding any escaped character sequence. This is performed by first transforming any occurrence of the sequence '~1' to '/', and then transforming any occurrence of the sequence '~0' to '~'." | yes | `Rfc6901.decode`, literally; `Rfc6901.decode_of_matches`: it gives the meaning of a token in the grammar. Evaluation is stated on decoded tokens. | `Pointer.parse?` decodes: `pointer_parse_rfc`. |
| "By performing the substitutions in this order, an implementation avoids the error of turning '~01' first into '~1' and then into '/', which would be incorrect (the string '~01' correctly becomes '~1' after transformation)." | yes | `Tests.Rfc6901.decode_tilde01`, `Tests.Rfc6901.tilde01`. | |
| "If the currently referenced value is a JSON object, the new referenced value is the object member with the name identified by the reference token." | yes | `Step.member`, `Step.noMember`. | |
| "The member name is equal to the token if it has the same number of Unicode characters as the token and their code points are byte-by-byte equal." | yes | `Rfc6901.named`: the code points of a name (`characters`) are those of the token. A name with a lone surrogate is equal to no token. | `pointer_doc_rfc` for every option but `loneSurrogates := .replace`; with that option a document compares names after lone surrogates have been replaced by U+FFFD, so that the token `�` finds a name `"\uD800"`. A tree has no lone surrogates. |
| "No Unicode character normalization is performed." | yes | Code points are compared for equality. | The same. |
| "If a referenced member name is not unique in an object, the member that is referenced is undefined, and evaluation fails (see below)." | yes | `Step.nonUnique`, `Result.nonUnique`, with the declared choice `Rfc6901.NonUniqueNames`: `fail` is what the RFC says; `first` and `last` are additions, for software that keeps one member of a name. In a value with distinct names the choice makes no difference (`Rfc6901.evaluate_content_of_namesDistinct`). | A tree has distinct names: `pointer_tree_rfc` holds for every choice, `fail` included. A document with `repeatedNames := .keepAll` fails (an error), as the RFC says; with `.keepFirst` or `.keepLast` it takes the member that it keeps (`ReadOptions.nonUniqueNames`); with `.reject` no name is repeated. |
| "If the currently referenced value is a JSON array, the reference token MUST contain either: characters comprised of digits (see ABNF below; note that leading zeros are not allowed) that represent an unsigned base-10 integer value, making the new referenced value the array element with the zero-based index identified by the token" | yes | `Step.element`, `Step.pastEnd`; the rule `array-index`; `Rfc6901.arrayIndex_iff`: an index is the numeral that `toString` writes. | `pointer_step`, `pointer_tree_rfc`, `pointer_doc_rfc`. |
| "or exactly the single character "-", making the new referenced value the (nonexistent) member after the last array element." | yes | `Step.afterLast`: `Result.nonexistent`. | `none`, as for every token that refers to nothing. |
| `array-index = %x30 / ( %x31-39 *(%x30-39) )` ; ""0", or digits without a leading "0"" | yes | The rule `array-index`; `Rfc6901.arrayIndex_iff`; `Tests.Rfc6901.leading_zero`. | |
| "Implementations will evaluate each reference token against the document's contents and will raise an error condition if it fails to resolve a concrete value for any of the JSON pointer's reference tokens." | yes | `Evaluates.stop`, with `Result.nonexistent`. A token applied to a value that is neither an object nor an array resolves nothing (`Step.scalar`): the RFC names no such case, and §4 gives a new referenced value only for an object or an array. | `none`, or `.ok none` for a document. |
| "For example, if an array is referenced with a non-numeric token, an error condition will be raised." | yes | `Step.notIndex`. | |
| "Note that the use of the "-" character to index an array will always result in such an error condition because by definition it refers to a nonexistent array element." | yes | `Step.afterLast`; `Tests.Rfc6901.dash`. | |
| "Thus, applications of JSON Pointer need to specify how that character is to be handled, if it is to be useful." | outside | A matter for an application, such as JSON Patch (RFC 6902), which is not implemented. | The library only evaluates pointers, and `-` refers to nothing. |
| "Any error condition for which a specific action is not defined by the JSON Pointer application results in termination of evaluation." | yes | `Evaluates.stop`: no token after an error is evaluated. | `pointer_step`, `pointer_node`: nothing, or an error, stays. |

## Section 5: JSON String Representation

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "A JSON Pointer can be represented in a JSON string value." | yes | By RFC 8259: a JSON text that is a string says code units, and the pointer is the sequence of their characters (`characters`); `Tests.Rfc6901`. | A pointer in a JSON string is read by `str?` or as a `String`, then by `Pointer.parse?`. |
| "Per [RFC4627], Section 2.5, all instances of quotation mark '"' (%x22), reverse solidus '\' (%x5C), and control (%x00-1F) characters MUST be escaped." | yes | The grammar of RFC 8259 (`unescaped_iff`, with `MustBeEscaped`). | The writer escapes them (`write_conforms`). |
| "Note that before processing a JSON string as a JSON Pointer, backslash escape sequences must be unescaped." | yes | What a JSON string says has no escapes (`Content.string`). | `str?` returns the string without escapes (`node_string`). |
| The JSON document of §5 and the twelve JSON strings with the values to which they evaluate | yes | `Tests.Rfc6901`: each string says the pointer, and the pointer refers to the value in the document. | `JsonLibVerif/Examples.lean`. |

## Section 6: URI Fragment Identifier Representation

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "A JSON Pointer can be represented in a URI fragment identifier by encoding it into octets using UTF-8 [RFC3629], while percent-encoding those characters not allowed by the fragment rule in [RFC3986]." | outside | Percent-encoding and the fragment rule of RFC 3986 are not formalised. | Not read: the fragment has to be decoded first (`JsonLib/Pointer.lean`). |
| "Note that a given media type needs to specify JSON Pointer as its fragment identifier syntax explicitly (usually, in its registration [RFC6838]). That is, just because a document is JSON does not imply that JSON Pointer can be used as its fragment identifier syntax. In particular, the fragment identifier syntax for application/json is not JSON Pointer." | outside | About media types. | |
| The twelve URI fragment identifiers with the values to which they evaluate | outside | Percent-encoded; decoded, they are the pointers of §5. | |

## Section 7: Error Handling

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "In the event of an error condition, evaluation of the JSON Pointer fails to complete." | yes | `Evaluates.stop`; the result is an error, not a value. | |
| "Error conditions include, but are not limited to: Invalid pointer syntax; A pointer that references a nonexistent value" | yes | `IsJsonPointer` (syntax), `Result.nonexistent`, and `Result.nonUnique` (§4). | `Pointer.parse?` gives `none`; `atPointer?` gives `none` or `.ok none`; a document gives an error for a name that is not unique under `keepAll`. |
| "This specification does not define how errors are handled. An application of JSON Pointer SHOULD specify the impact and handling of each type of error." | outside | A matter for applications. The specification distinguishes the three errors above. | The three are told apart, as above. |
| "For example, some applications might stop pointer processing upon an error, while others may attempt to recover from missing values by inserting default ones." | outside | An example. | |

## Section 8: Security Considerations

| RFC 6901 | Status | Where, or why not | Library |
|---|---|---|---|
| "A given JSON Pointer is not guaranteed to reference an actual JSON value. Therefore, applications using JSON Pointer should anticipate this situation by defining how a pointer that does not resolve ought to be handled." | outside | Advice to applications; `Result.nonexistent`. | `atPointer?` returns an `Option`. |
| "Note that JSON pointers can contain the NUL (Unicode U+0000) character. Care is needed not to misinterpret this character in programming languages that use NUL to mark the end of a string." | yes | The rule `unescaped` includes `%x00`; `Tests.Rfc6901.nul`. | A Lean `String` may contain U+0000; `pointer_parse_rfc` holds for every string. |

## Errata

The [errata of RFC 6901](https://www.rfc-editor.org/errata/rfc6901), as of 30 December 2026.

| Erratum | Status given by the RFC Editor | Here |
|---|---|---|
| 8314 (§5): the strings `"/i\\j"` and `"/k\"l"` "are no longer valid JSON Strings" under RFC 8259, and should be `"/i\\\\j"` and `"/k\\"l"` | Reported, technical | **Not followed**: they are JSON texts under RFC 8259 (`Tests.Rfc6901.i_and_k_are_json_strings`), and they say the pointers `/i\j` and `/k"l`, which refer to 5 and 6 as the RFC says (`Tests.Rfc6901.i_j`, `k_l`). The proposed strings would say other pointers. |
| 5745 (§5): write the pointers of the examples without the quotes and escapes of JSON | Reported, editorial | No effect: the RFC calls them "JSON strings", and they are read so. |
| 3981 (§3): another escape syntax | Rejected | |

## Summary

Of the 41 statements and examples above: 32 **yes**, 0 **partly**, 0 **not yet**, 9 **outside**.
