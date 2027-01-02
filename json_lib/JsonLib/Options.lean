/-
# Options for reading and writing
-/
module

@[expose] public section

namespace JsonLib

/-- Which member counts if a name is repeated in an object. -/
inductive RepeatedNames where
  /-- none: the text is refused; the default -/
  | reject
  /-- the first -/
  | keepFirst
  /-- the last, as in most software -/
  | keepLast
  /-- The text is accepted, and a repeated name is an error when it is looked up. `allMembers?` gives all its members. For a tree
  this is `reject`. -/
  | keepAll
  deriving DecidableEq, Repr

/-- What is done with a surrogate that stands alone, such as `"\ud800"`. -/
inductive LoneSurrogates where
  /-- The text is accepted, and it is an error when that string is asked for. `units?` gives its code units. For a tree this is
  `reject`. -/
  | onAccess
  /-- The text is refused. -/
  | reject
  /-- Each is read as U+FFFD, the replacement character. -/
  | replace
  deriving DecidableEq, Repr

/-- How an integer must be written to be read as a value of an integer type (`Nat`, `Int`, `UInt8` to `UInt64`, `Int8` to
`Int64`, `USize`, `ISize`). -/
inductive Integers where
  /-- Digits after an optional `-`, with no `0` before another digit, as `toJsonString` writes integers and as most other software
  reads them: `0`, `-7`, `1000`. `-0`, a fraction and an exponent are refused, as in `1.0`, `1e3` and `-0`. The option `maxZeros`
  does not apply: the zeros are in the text. The default. -/
  | plain
  /-- Any number whose value is a whole number of the type, as `1.0`, `1e3` or `-0`. For `Nat` and `Int`, at most `maxZeros` zeros
  after the digits. -/
  | whole
  deriving DecidableEq, Repr

/-- Limits on a text; `none`: no limit. A text beyond one of them is refused. -/
structure Limits where
  /-- Maximum input bytes, excluding a skipped byte order mark. `Doc.parseBytes` checks this before building the index,
  which has at most one entry per byte. The other text limits are checked after indexing. For input from a connection,
  bound the bytes received separately. -/
  maxBytes : Option Nat := none
  /-- of nested arrays and objects; `[]` has depth 1 -/
  maxDepth : Option Nat := none
  /-- Maximum digits in one number as written, including exponent digits. Signs and punctuation do not count. -/
  maxDigits : Option Nat := none
  /-- of one string or name, in UTF-16 code units -/
  maxStringLength : Option Nat := none
  deriving DecidableEq, Repr

/-- Policies and limits for reading JSON. Document parsing can retain repeated names and unpaired surrogate escapes.
Tree parsing requires distinct names and valid Lean strings. -/
structure ReadOptions where
  /-- which of several members with the same name counts; by default none: a text with a repeated name is refused -/
  repeatedNames : RepeatedNames := .reject
  /-- what is done with half of a surrogate pair, such as `"\ud800"`, which is no character -/
  loneSurrogates : LoneSurrogates := .onAccess
  /-- what is refused as too large; by default nothing -/
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  /-- With `integers := .whole`: maximum zeros appended per conversion to `Int` or `Nat`. This includes zeros present in the
  input. For example, `80` has coefficient 8 and exponent 1. Conversions over the limit return `tooManyZeros`. Parsing still
  stores the number exactly, and fixed-width integer and `Float` conversions are unaffected. With `integers := .plain`, the
  default, it does not apply, since the zeros are written out in the text.

  Defaults to 5000, as `WriteOptions.maxZeros`, the most zeros with which the writer puts a number in plain digits. With `none`,
  a short number can expand into a very large integer. Keep a limit if you don't control
  the input, and use `fromBytesWithin?` to also bound total expansion across the input. Whatever the limit, a number that would
  need more than `2^32 - 1` zeros is refused with `tooManyZeros`. -/
  maxZeros : Option Nat := some 5000
  /-- How an integer must be written to be read as an integer type; by default in plain digits. -/
  integers : Integers := .plain
  /-- Whether `UInt64` and `USize` are also read from the string of their digits, such as `"18446744073709551615"`, as Lean core
  and other programs write integers above 2^53; by default not. The string has to be what `toString` gives: no sign, space,
  exponent or zero in front. -/
  digitStrings : Bool := false
  deriving DecidableEq, Repr

/-- Where whitespace stands. -/
inductive Layout where
  /-- No whitespace between tokens. -/
  | compact
  /-- Each element and member stands on a line of its own, `width` spaces further to the right than what it belongs to. The size
  of the text can grow with the square of the depth. -/
  | indent (width : Nat := 2)
  deriving DecidableEq, Repr

/-- How a tree is written. -/
structure WriteOptions where
  /-- the whitespace between the parts -/
  layout : Layout := .compact
  /-- Write the characters from U+0080 on as `\u` escapes. -/
  asciiOnly : Bool := false
  /-- The most zeros at its end with which a number is written in plain digits, such as `1000`; a number that needs more is written
  with an exponent, such as `1e+5001`. `none`: always in plain digits. It pairs with `ReadOptions.maxZeros`, the most zeros that
  the reader writes out for an integer: the default of both is 5000, so what is written with the default is read back by default.
  Each setting gives one form for each number. `Json.writeCanonical` has its own rule, that of ECMAScript. -/
  maxZeros : Option Nat := some 5000
  deriving DecidableEq, Repr

end JsonLib
