/-
# The expectation table of the test corpus

The corpus in `Tests/corpus/` is the directory `test_parsing/` of the JSONTestSuite
(https://github.com/nst/JSONTestSuite, MIT licence; see `corpus/SOURCE.txt` for the commit).
The name of each file begins with a prefix stating the expected outcome:

* `y_`: the text must be accepted, that is, it must be a JSON text of RFC 8259 (Request for
  Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format");
* `n_`: the text must be rejected;
* `i_`: the outcome is implementation-defined. For these files the table `iExpected` below gives
  the outcome decided from RFC 8259 as formalised in `JsonSpec`: whether the bytes of the file are a JSON
  text (`JsonSpec.IsJsonBytes JsonSpec.Limits.none`) and, when meaningful, whether they have a value in
  the strict reading (`∃ v, JsonSpec.StrictBytes JsonSpec.Limits.none _ v`), that is, under the policy
  that rejects lone surrogates and repeated names.
-/
module

@[expose] public section

namespace JsonSpec.Tests

/-- The expected outcome of an implementation-defined (`i_`) test file: whether its bytes are a JSON
text of RFC 8259 (`JsonSpec.IsJsonBytes JsonSpec.Limits.none`), and, when the strict reading is also
tested, whether they have a value there. -/
structure IExpected where
  /-- Are the bytes a JSON text, according to RFC 8259? -/
  valid : Bool
  /-- Do the bytes have a value in the strict reading? `none` when that is not tested. -/
  strict : Option Bool
  deriving Repr, DecidableEq

/-- The implementation-defined files, with their expected outcome. Every `i_` file of the corpus must
appear here. "Implementation-defined" is the word of the suite: the RFC permits a parser to refuse some
JSON texts (§9: limits) and to accept some things that are not JSON texts (§9: "A JSON parser MAY accept
non-JSON forms or extensions."). Which of the two a file is, the table says.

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
begins with it, so the file is not a JSON text. A parser that ignores the mark, as it may, reads `{}`
(`JsonSpec.JsonBytesIgnoringMark`; tested in `JsonSpec.Tests.ByteValues`).

**Not valid UTF-8**. §8.1: "JSON text exchanged between systems that are not part of a closed ecosystem
MUST be encoded using UTF-8". These files are not the encoding of any characters, so they are not JSON
texts. A parser that accepts one of them, by guessing another encoding or by replacing what it cannot
decode, accepts an extension. The strict reading is not tested separately, since what is not a JSON text
has no value. Each case, with the bytes that are at fault:
* `i_string_UTF-16LE_with_BOM`, `i_string_utf16BE_no_BOM`, `i_string_utf16LE_no_BOM`: `["é"]` in
  UTF-16 (the 16-bit Unicode Transformation Format), in either byte order. Earlier specifications of JSON
  admitted this encoding; RFC 8259 does not. The first begins with `FF`, which occurs nowhere in UTF-8;
  in the others `E9` is followed by `00`.
* `i_string_UTF-8_invalid_sequence`: `E6 97 A5` is a character (日) and so is `D1 88` (ш), but then
  follows `FA`, which occurs nowhere in UTF-8.
* `i_string_invalid_utf-8`: `FF`.
* `i_string_iso_latin_1`: `E9`, which is é in the encoding ISO 8859-1; in UTF-8 it begins a sequence of
  three bytes.
* `i_string_lone_utf8_continuation_byte`: `81`, a byte `10xxxxxx` that nothing precedes.
* `i_string_truncated-utf-8`: `E0 FF`, where `E0` should be followed by two bytes `10xxxxxx`.
* `i_string_UTF8_surrogate_U+D800`: `ED A0 80`, the surrogate U+D800 written as if it were a character.
  RFC 3629 §3: "The definition of UTF-8 prohibits encoding character numbers between U+D800 and U+DFFF".
  The escape `\uD800` is another matter: it is a JSON text (see above).
* `i_string_not_in_unicode_range`: `F4 BF BF BF`, a number above `10FFFF`.
* `i_string_overlong_sequence_2_bytes`: `C0 AF`, the character `/` in two bytes instead of one.
* `i_string_overlong_sequence_6_bytes`, `i_string_overlong_sequence_6_bytes_null`: sequences of six
  bytes, `FC 83 BF BF BF BF` and `FC 80 80 80 80 80`; UTF-8 has at most four. -/
def iExpected : List (String × IExpected) := [
  -- numbers: accepted without limits
  ("i_number_double_huge_neg_exp.json", ⟨true, some true⟩),
  ("i_number_huge_exp.json", ⟨true, some true⟩),
  ("i_number_neg_int_huge_exp.json", ⟨true, some true⟩),
  ("i_number_pos_double_huge_exp.json", ⟨true, some true⟩),
  ("i_number_real_neg_overflow.json", ⟨true, some true⟩),
  ("i_number_real_pos_overflow.json", ⟨true, some true⟩),
  ("i_number_real_underflow.json", ⟨true, some true⟩),
  ("i_number_too_big_neg_int.json", ⟨true, some true⟩),
  ("i_number_too_big_pos_int.json", ⟨true, some true⟩),
  ("i_number_very_big_negative_int.json", ⟨true, some true⟩),
  -- unpaired surrogate escapes: valid, but refused by the strict reading
  ("i_object_key_lone_2nd_surrogate.json", ⟨true, some false⟩),
  ("i_string_1st_surrogate_but_2nd_missing.json", ⟨true, some false⟩),
  ("i_string_1st_valid_surrogate_2nd_invalid.json", ⟨true, some false⟩),
  ("i_string_incomplete_surrogate_and_escape_valid.json", ⟨true, some false⟩),
  ("i_string_incomplete_surrogate_pair.json", ⟨true, some false⟩),
  ("i_string_incomplete_surrogates_escape_valid.json", ⟨true, some false⟩),
  ("i_string_invalid_lonely_surrogate.json", ⟨true, some false⟩),
  ("i_string_invalid_surrogate.json", ⟨true, some false⟩),
  ("i_string_inverted_surrogates_U+1D11E.json", ⟨true, some false⟩),
  ("i_string_lone_second_surrogate.json", ⟨true, some false⟩),
  -- not valid UTF-8: not JSON texts
  ("i_string_UTF-16LE_with_BOM.json", ⟨false, none⟩),
  ("i_string_UTF-8_invalid_sequence.json", ⟨false, none⟩),
  ("i_string_UTF8_surrogate_U+D800.json", ⟨false, none⟩),
  ("i_string_invalid_utf-8.json", ⟨false, none⟩),
  ("i_string_iso_latin_1.json", ⟨false, none⟩),
  ("i_string_lone_utf8_continuation_byte.json", ⟨false, none⟩),
  ("i_string_not_in_unicode_range.json", ⟨false, none⟩),
  ("i_string_overlong_sequence_2_bytes.json", ⟨false, none⟩),
  ("i_string_overlong_sequence_6_bytes.json", ⟨false, none⟩),
  ("i_string_overlong_sequence_6_bytes_null.json", ⟨false, none⟩),
  ("i_string_truncated-utf-8.json", ⟨false, none⟩),
  ("i_string_utf16BE_no_BOM.json", ⟨false, none⟩),
  ("i_string_utf16LE_no_BOM.json", ⟨false, none⟩),
  -- structure
  ("i_structure_500_nested_arrays.json", ⟨true, some true⟩),
  ("i_structure_UTF-8_BOM_empty_object.json", ⟨false, some false⟩)]

/-- What the generating command should do with a test file. -/
inductive Expected where
  /-- Generate the theorem(s): the file is (`valid = true`) or is not a JSON text; when
  `strict = some b`, also the theorem that it has or has not a value in the strict reading. -/
  | test (valid : Bool) (strict : Option Bool)
  /-- No expectation is recorded for this file name. -/
  | unknown
  deriving Repr, DecidableEq

/-- The expectation for a test file, from its prefix (`y_`, `n_`) or from the table `iExpected`
(`i_`). -/
def expected (fileName : String) : Expected :=
  if fileName.startsWith "y_" then .test true none
  else if fileName.startsWith "n_" then .test false none
  else if fileName.startsWith "i_" then
    match iExpected.lookup fileName with
    | some e => .test e.valid e.strict
    | none => .unknown
  else .unknown

end JsonSpec.Tests
