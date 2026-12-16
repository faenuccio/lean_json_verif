/-
# The expectation table of the test corpus

The corpus in `Tests/corpus/` is the directory `test_parsing/` of the JSONTestSuite
(https://github.com/nst/JSONTestSuite, MIT licence; see `corpus/SOURCE.txt` for the commit).
The name of each file begins with a prefix stating the expected outcome:

* `y_`: the text must be accepted, that is, it must be a JSON text of RFC 8259 (Request for
  Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format");
* `n_`: the text must be rejected;
* `i_`: the outcome is implementation-defined. For these files the table `iExpected` below gives
  the outcome decided from RFC 8259 as formalised in `JsonSpec`: whether the text is a JSON text
  (`JsonSpec.IsJsonText JsonSpec.Limits.none`) and, when meaningful, whether it has a value in the
  strict reading (`∃ v, JsonSpec.StrictText JsonSpec.Limits.none _ v`), that is, under the policy that
  rejects lone surrogates and repeated names.

The grammar of `JsonSpec` is over `List Char`, that is, over sequences of Unicode scalar values
(RFC 8259 §8.1 prescribes UTF-8 (Unicode Transformation Format, 8-bit) for interchange but places
the encoding outside the grammar). A file whose bytes are not valid UTF-8 cannot be represented as
a Lean `String`; it is outside the model and is skipped. The skipped files are listed here so that
the generating command can check that nothing else is skipped silently.
-/
module

@[expose] public section

namespace JsonSpec.Tests

/-- The expected outcome of an implementation-defined (`i_`) test file: whether the text is a JSON
text of RFC 8259 (`JsonSpec.IsJsonText JsonSpec.Limits.none`), and, when the strict reading is also
tested, whether it has a value there. -/
structure IExpected where
  /-- Is the text a JSON text, according to the grammar of RFC 8259? -/
  valid : Bool
  /-- Does the text have a value in the strict reading? `none` when that is not tested. -/
  strict : Option Bool
  deriving Repr, DecidableEq

/-- The implementation-defined files, with their expected outcome; `none` marks a file that is
skipped because its bytes are not valid UTF-8. Every `i_` file of the corpus must appear here.

**Numbers** (`i_number_*`). RFC 8259 §6: "This specification allows implementations to set limits on
the range and precision of numbers accepted." Under `JsonSpec.Limits.none` no limit is imposed, so
every syntactically correct number is accepted, however large its exponent or mantissa. All these
texts are well-formed numbers inside an array, so they are JSON texts, with a value in the strict reading.

**Unpaired surrogate escapes** (`i_object_key_lone_2nd_surrogate`, `i_string_*surrogate*`).
RFC 8259 §8.2: the grammar "allows member names and string values to contain bit sequences that
cannot encode Unicode characters; for example, `"\uDEAD"` (a single unpaired UTF-16 surrogate)".
In `JsonSpec` such an escape is a `char` like any other and denotes the code unit it states
(`CharText.unicode`), and the strict reading rejects the text. So: valid `true`, strict `false`. Each
case:
* `i_object_key_lone_2nd_surrogate` `{"\uDFAA":0}`: a lone low surrogate in a member name.
* `i_string_1st_surrogate_but_2nd_missing` `["\uDADA"]`: a lone high surrogate.
* `i_string_1st_valid_surrogate_2nd_invalid` `["\uD888\u1234"]`: a high surrogate followed by an
  escape that is not a low surrogate.
* `i_string_incomplete_surrogate_and_escape_valid` `["\uD800\n"]`: a lone high surrogate followed
  by a simple escape.
* `i_string_incomplete_surrogate_pair` `["\uDd1ea"]`: `\uDd1e` is a lone low surrogate (the
  hexadecimal digits are case-insensitive), followed by the unescaped character `a`.
* `i_string_incomplete_surrogates_escape_valid` `["\uD800\uD800\n"]`: two lone high surrogates.
* `i_string_invalid_lonely_surrogate` `["\ud800"]`, `i_string_invalid_surrogate` `["\ud800abc"]`:
  a lone high surrogate.
* `i_string_inverted_surrogates_U+1D11E` `["\uDd1e\uD834"]`: a low surrogate followed by a high
  surrogate; the two do not form a pair.
* `i_string_lone_second_surrogate` `["\uDFAA"]`: a lone low surrogate.

**Repeated member names**: no `i_` file of the corpus has repeated names (the files
`y_object_duplicated_key` and `y_object_duplicated_key_and_value` are `y_` files, and the grammar
admits repeated names, as their prefix requires).

**Nesting** (`i_structure_500_nested_arrays`): 500 nested arrays. The grammar has no depth limit,
so the text is a JSON text, with a value in the strict reading.

**Byte order mark** (`i_structure_UTF-8_BOM_empty_object`): the bytes `EF BB BF` followed by
`{}`. The bytes are valid UTF-8 and decode to U+FEFF `{` `}`. RFC 8259 §8.1: "Implementations
MUST NOT add a byte order mark (U+FEFF) to the beginning of a networked-transmitted JSON text. In
the interests of interoperability, implementations that parse JSON texts MAY ignore the presence
of a byte order mark rather than treating it as an error." U+FEFF is not `ws` and no production
begins with it, so according to the grammar the text is not a JSON text.

**Not valid UTF-8** (marked `none`, skipped): `i_string_UTF-16LE_with_BOM`,
`i_string_utf16BE_no_BOM` and `i_string_utf16LE_no_BOM` are UTF-16 encoded;
`i_string_UTF-8_invalid_sequence`, `i_string_invalid_utf-8`, `i_string_iso_latin_1`,
`i_string_lone_utf8_continuation_byte`, `i_string_truncated-utf-8` contain bytes that are not
UTF-8; `i_string_UTF8_surrogate_U+D800` encodes the surrogate U+D800 (not a scalar value);
`i_string_not_in_unicode_range` encodes a code point above U+10FFFF;
`i_string_overlong_sequence_2_bytes`, `i_string_overlong_sequence_6_bytes` and
`i_string_overlong_sequence_6_bytes_null` are overlong encodings. None of these is a sequence of
Unicode scalar values, so none is in the domain of the grammar. -/
def iExpected : List (String × Option IExpected) := [
  -- numbers: accepted without limits
  ("i_number_double_huge_neg_exp.json", some ⟨true, some true⟩),
  ("i_number_huge_exp.json", some ⟨true, some true⟩),
  ("i_number_neg_int_huge_exp.json", some ⟨true, some true⟩),
  ("i_number_pos_double_huge_exp.json", some ⟨true, some true⟩),
  ("i_number_real_neg_overflow.json", some ⟨true, some true⟩),
  ("i_number_real_pos_overflow.json", some ⟨true, some true⟩),
  ("i_number_real_underflow.json", some ⟨true, some true⟩),
  ("i_number_too_big_neg_int.json", some ⟨true, some true⟩),
  ("i_number_too_big_pos_int.json", some ⟨true, some true⟩),
  ("i_number_very_big_negative_int.json", some ⟨true, some true⟩),
  -- unpaired surrogate escapes: valid, but refused by the strict reading
  ("i_object_key_lone_2nd_surrogate.json", some ⟨true, some false⟩),
  ("i_string_1st_surrogate_but_2nd_missing.json", some ⟨true, some false⟩),
  ("i_string_1st_valid_surrogate_2nd_invalid.json", some ⟨true, some false⟩),
  ("i_string_incomplete_surrogate_and_escape_valid.json", some ⟨true, some false⟩),
  ("i_string_incomplete_surrogate_pair.json", some ⟨true, some false⟩),
  ("i_string_incomplete_surrogates_escape_valid.json", some ⟨true, some false⟩),
  ("i_string_invalid_lonely_surrogate.json", some ⟨true, some false⟩),
  ("i_string_invalid_surrogate.json", some ⟨true, some false⟩),
  ("i_string_inverted_surrogates_U+1D11E.json", some ⟨true, some false⟩),
  ("i_string_lone_second_surrogate.json", some ⟨true, some false⟩),
  -- not valid UTF-8: outside the model, skipped
  ("i_string_UTF-16LE_with_BOM.json", none),
  ("i_string_UTF-8_invalid_sequence.json", none),
  ("i_string_UTF8_surrogate_U+D800.json", none),
  ("i_string_invalid_utf-8.json", none),
  ("i_string_iso_latin_1.json", none),
  ("i_string_lone_utf8_continuation_byte.json", none),
  ("i_string_not_in_unicode_range.json", none),
  ("i_string_overlong_sequence_2_bytes.json", none),
  ("i_string_overlong_sequence_6_bytes.json", none),
  ("i_string_overlong_sequence_6_bytes_null.json", none),
  ("i_string_truncated-utf-8.json", none),
  ("i_string_utf16BE_no_BOM.json", none),
  ("i_string_utf16LE_no_BOM.json", none),
  -- structure
  ("i_structure_500_nested_arrays.json", some ⟨true, some true⟩),
  ("i_structure_UTF-8_BOM_empty_object.json", some ⟨false, some false⟩)]

/-- The `n_` files whose bytes are not valid UTF-8. They are outside the model (RFC 8259 §8.1
places the encoding outside the grammar) and are skipped rather than tested: each contains a byte
sequence (`FF`, `E9`, a lone continuation byte, a truncated byte order mark, …) that is not the
UTF-8 encoding of a Unicode scalar value. A rejection by a UTF-8 decoder is the expected outcome
of these tests, but it is not a statement about the grammar. No `y_` file is affected. -/
def skippedNonUtf8 : List String := [
  "n_array_a_invalid_utf8.json",
  "n_array_invalid_utf8.json",
  "n_number_invalid-utf-8-in-bigger-int.json",
  "n_number_invalid-utf-8-in-exponent.json",
  "n_number_invalid-utf-8-in-int.json",
  "n_number_real_with_invalid_utf8_after_e.json",
  "n_object_lone_continuation_byte_in_key_and_trailing_comma.json",
  "n_string_invalid-utf-8-in-escape.json",
  "n_string_invalid_utf8_after_escape.json",
  "n_structure_incomplete_UTF8_BOM.json",
  "n_structure_lone-invalid-utf-8.json",
  "n_structure_single_eacute.json"]

/-- What the generating command should do with a test file. -/
inductive Expected where
  /-- Generate the theorem(s): the text is (`valid = true`) or is not a JSON text; when
  `strict = some b`, also the theorem that it has or has not a value in the strict reading. -/
  | test (valid : Bool) (strict : Option Bool)
  /-- The file is not valid UTF-8; it is outside the model and skipped. -/
  | skip
  /-- No expectation is recorded for this file name. -/
  | unknown
  deriving Repr, DecidableEq

/-- The expectation for a test file, from its prefix (`y_`, `n_`) or from the table `iExpected`
(`i_`). -/
def expected (fileName : String) : Expected :=
  if fileName ∈ skippedNonUtf8 then .skip
  else if fileName.startsWith "y_" then .test true none
  else if fileName.startsWith "n_" then .test false none
  else if fileName.startsWith "i_" then
    match iExpected.lookup fileName with
    | some (some e) => .test e.valid e.strict
    | some none => .skip
    | none => .unknown
  else .unknown

end JsonSpec.Tests
