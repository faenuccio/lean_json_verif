/-
# The JSON Canonicalization Scheme (RFC 8785)

RFC 8785 (Request for Comments 8785, "JSON Canonicalization Scheme (JCS)") "defines how to create a canonical
representation of JSON [RFC8259] data by building on the strict serialization methods for JSON primitives defined by
ECMAScript [ECMA-262], constraining JSON data to the I-JSON [RFC7493] subset, and by using deterministic property sorting"
(§1). This file states what the canonical text of a value is, rule by rule, with the RFC quoted beside each rule. It is the
text to compare with the RFC. It does not depend on any implementation.

The RFC is an Independent Submission. Copyright (c) 2020 IETF Trust and the persons identified as the document authors. The
short quotations here and in `JsonSpec.Tests.Rfc8785` are cited from it, with its section numbers.

**How to read it.** There are five parts, in the order of the RFC.

* §3.1, the input. "The data to be serialized MUST be adapted for I-JSON [RFC7493] formatting, which implies the following:
  JSON objects MUST NOT exhibit duplicate property names. JSON string data MUST be expressible as Unicode [UNICODE]. JSON
  number data MUST be expressible as IEEE 754 [IEEE754] double-precision values." The data are a `Value`, whose strings
  are sequences of characters, so of Unicode scalar values, and cannot hold a lone surrogate. `InputData` adds the other
  two conditions: the names in every object are distinct, and every number is a binary64 number
  (`JsonSpec.Spec.Binary64`). The whole of I-JSON is stated as well, `Rfc7493.IsMessage`, for what follows from it.
* §3.2.2.1 and §3.2.2.2, literals and strings: `escape` and `quote`.
* §3.2.2.3, numbers: `NumberText`. The RFC gives no algorithm here. It requires Section 7.1.12.1 of ECMA-262, 10th edition
  (ECMAScript 2019), "including the 'Note 2' enhancement". That section is quoted below, step by step, beside its rule. The
  digits are thus defined by what they must satisfy, not by a method to find them: `Shortest` is step 5 in the version
  of Note 2, and `layout` is steps 6 to 10.
* §3.2.3, the order of the members: `Precedes`, on the UTF-16 code units of the names.
* §3.2.1, §3.2.4 and the whole: `Canonical v cs` states that `cs` is the canonical text of `v`, without whitespace.
  `CanonicalBytes` encodes it in UTF-8. `Canonicalizes` goes from a JSON text to its canonical text: it reads the text
  strictly (`StrictBytes`, no lone surrogates and no repeated names), rounds every number to binary64, as ECMAScript does
  when it parses, and writes the result.

Besides these a reader needs `Value` (`JsonSpec.Spec.Value`), `utf16String` (`JsonSpec.Spec.Utf16`), `utf8String` and
`StrictBytes` (`JsonSpec.Spec.Bytes`), and `RatRoundsToBinary64` (`JsonSpec.Spec.Binary64`).

**Numbers.** A number is a rational number here, and the binary64 numbers are those of `IsBinary64`. The sign of zero is not
represented; ECMAScript writes both zeros as `0` (step 2). NaN and the infinities are not JSON numbers, and so not data here;
the RFC requires that they "MUST cause a compliant JCS implementation to terminate with an appropriate error" (§3.2.2.3).
ECMAScript's "the Number value for x" (ECMA-262 §6.1.6) is `RatRoundsToBinary64 x`, as long as that value is finite, which
it is for every number that step 5 needs.

**What is proved about it** (`JsonSpec.Proofs.Rfc8785`): a computable function finds the text of every number and of every
value, `Rfc8785.numberText?` and `Rfc8785.canonical?` (`JsonSpec.Checker.Rfc8785`), so that a value has at most one
canonical text; it has one exactly if it is `InputData`. `Precedes` is the lexicographic order of Lean on lists of code
units. Rounding to binary64 is decided by the two half-way points around a number (`Rfc8785.ratRoundsToBinary64_iff`).

**What is not here.** §3.1 also says that "parsed JSON string data MUST NOT be altered during subsequent serializations",
and that the Unicode data must be kept "as is". `Canonical` writes every string as it is, and nothing else here alters one.
Appendix F, on signatures, and the advice of the appendices are not formalised. `RFC8785-COVERAGE.md` goes through the RFC
statement by statement.
-/
module

public import JsonSpec.Spec.Binary64
public import JsonSpec.Spec.Bytes

@[expose] public section

namespace JsonSpec

namespace Rfc8785

/-! ## §3.1: the input -/

/-- The data that RFC 8785 serializes (§3.1): "JSON objects MUST NOT exhibit duplicate property names", and "JSON number
data MUST be expressible as IEEE 754 [IEEE754] double-precision values". That "JSON string data MUST be expressible as
Unicode" holds of every `Value`, whose strings are sequences of characters. -/
inductive InputData : Value → Prop
  | null : InputData .null
  | bool (b : Bool) : InputData (.bool b)
  | number {d : Decimal} (h : IsBinary64 d.toRat) : InputData (.number d)
  | string (s : List Char) : InputData (.string s)
  | array {vs : List Value} (h : ∀ v ∈ vs, InputData v) : InputData (.array vs)
  | object {ms : List (List Char × Value)} (hnd : (names ms).Nodup) (h : ∀ m ∈ ms, InputData m.2) :
      InputData (.object ms)

end Rfc8785

namespace Rfc7493

/-- A noncharacter of Unicode: U+FDD0 to U+FDEF, and the last two code points of each plane, such as U+FFFE and
U+FFFF. -/
def IsNoncharacter (c : Char) : Prop :=
  (0xFDD0 ≤ c.toNat ∧ c.toNat ≤ 0xFDEF) ∨ 0xFFFE ≤ c.toNat % 0x10000

/-- No string and no name of the value contains a noncharacter. -/
inductive WithoutNoncharacters : Value → Prop
  | null : WithoutNoncharacters .null
  | bool (b : Bool) : WithoutNoncharacters (.bool b)
  | number (d : Decimal) : WithoutNoncharacters (.number d)
  | string {s : List Char} (h : ∀ c ∈ s, ¬ IsNoncharacter c) : WithoutNoncharacters (.string s)
  | array {vs : List Value} (h : ∀ v ∈ vs, WithoutNoncharacters v) : WithoutNoncharacters (.array vs)
  | object {ms : List (List Char × Value)} (hn : ∀ m ∈ ms, ∀ c ∈ m.1, ¬ IsNoncharacter c)
      (h : ∀ m ∈ ms, WithoutNoncharacters m.2) : WithoutNoncharacters (.object ms)

/-- The bytes `bs` are an I-JSON message (RFC 7493, "The I-JSON Message Format") whose value is `v`. "An I-JSON message is
a JSON text" (§2). "I-JSON messages MUST be encoded using UTF-8 [RFC3629]." "Object member names, and string values in
arrays and object members, MUST NOT include code points that identify Surrogates or Noncharacters as defined by [UNICODE].
This applies both to characters encoded directly in UTF-8 and to those which are escaped" (§2.1). "Objects in I-JSON
messages MUST NOT have members with duplicate names" (§2.3). `StrictBytes` refuses lone surrogates and repeated names; a
surrogate pair encodes a character, which is allowed. On numbers I-JSON has no requirement: its messages "SHOULD NOT include
numbers that express greater magnitude or precision than an IEEE 754 double precision number provides" (§2.2). -/
def IsMessage (bs : List UInt8) (v : Value) : Prop := StrictBytes bs v ∧ WithoutNoncharacters v

end Rfc7493

namespace Rfc8785

/-! ## §3.2.2.1 and §3.2.2.2: literals and strings

"In accordance with JSON [RFC8259], the literals "null", "true", and "false" MUST be serialized as null, true, and false,
respectively" (§3.2.2.1). They are written in `Canonical` below. -/

/-- A hexadecimal digit, in lower case: `0` to `9` and `a` to `f`, for 0 to 15. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + n - 10)

/-- How a character of a string is written (§3.2.2.2). "If the Unicode value falls within the traditional ASCII control
character range (U+0000 through U+001F), it MUST be serialized using lowercase hexadecimal Unicode notation (\uhhhh)
unless it is in the set of predefined JSON control characters U+0008, U+0009, U+000A, U+000C, or U+000D, which MUST be
serialized as \b, \t, \n, \f, and \r, respectively." "If the Unicode value is outside of the ASCII control character
range, it MUST be serialized "as is" unless it is equivalent to U+005C (\) or U+0022 ("), which MUST be serialized as \\
and \", respectively." -/
def escape (c : Char) : List Char :=
  if c.toNat = 0x08 then ['\\', 'b']
  else if c.toNat = 0x09 then ['\\', 't']
  else if c.toNat = 0x0A then ['\\', 'n']
  else if c.toNat = 0x0C then ['\\', 'f']
  else if c.toNat = 0x0D then ['\\', 'r']
  else if c.toNat ≤ 0x1F then
    ['\\', 'u', hexDigit (c.toNat / 0x1000 % 16), hexDigit (c.toNat / 0x100 % 16), hexDigit (c.toNat / 0x10 % 16),
      hexDigit (c.toNat % 16)]
  else if c.toNat = 0x5C then ['\\', '\\']
  else if c.toNat = 0x22 then ['\\', '"']
  else [c]

/-- A string, or the name of a member (§3.2.2.2): "each Unicode code point MUST be serialized as described below", by
`escape`, and "Finally, the resulting sequence of Unicode code points MUST be enclosed in double quotes (")." A lone
surrogate, which "MUST cause a compliant JCS implementation to terminate with an appropriate error", cannot occur in a
`List Char`. -/
def quote (s : List Char) : List Char := '"' :: s.flatMap escape ++ ['"']

/-! ## §3.2.2.3: numbers

"ECMAScript builds on the IEEE 754 [IEEE754] double-precision standard for representing JSON number data. Such data MUST be
serialized according to Section 7.1.12.1 of [ECMA-262], including the "Note 2" enhancement." The section is quoted step by
step from ECMA-262, 10th edition, the edition that the RFC cites. Its `m` is a binary64 number, and the text is a sequence of
code units, here of characters, which are the same for the characters that occur. -/

/-- The number that the digits `s` stand for, with the point at position `n` of a text of `k` digits: `s × 10^(n-k)`. -/
def value (n : Int) (k s : Nat) : Rat := (s : Rat) * 10 ^ (n - k)

/-- The conditions of step 5, except the last: "let n, k, and s be integers such that k ≥ 1, 10^(k-1) ≤ s < 10^k, the
Number value for s × 10^(n-k) is m". The Number value for a number is the binary64 number to which it is rounded
(`RatRoundsToBinary64`). -/
def IsDigits (m : Rat) (n : Int) (k s : Nat) : Prop :=
  1 ≤ k ∧ 10 ^ (k - 1) ≤ s ∧ s < 10 ^ k ∧ RatRoundsToBinary64 (value n k s) m

/-- Step 5 in the version of Note 2: "Otherwise, let n, k, and s be integers such that k ≥ 1, 10^(k-1) ≤ s < 10^k, the
Number value for s × 10^(n-k) is m, and k is as small as possible. If there are multiple possibilities for s, choose the
value of s for which s × 10^(n-k) is closest in value to m. If there are two such possible values of s, choose the one that
is even." The possibilities are compared by the numbers that they stand for, `value`. -/
def Shortest (m : Rat) (n : Int) (k s : Nat) : Prop :=
  IsDigits m n k s ∧
    -- "k is as small as possible"
    (∀ n' k' s', IsDigits m n' k' s' → k ≤ k') ∧
    -- "closest in value to m"
    (∀ n' s', IsDigits m n' k s' → (value n k s - m).abs ≤ (value n' k s' - m).abs) ∧
    -- "If there are two such possible values of s, choose the one that is even."
    (∀ n' s', IsDigits m n' k s' → (value n' k s' - m).abs = (value n k s - m).abs →
      value n' k s' = value n k s ∨ s % 2 = 0)

/-- "the decimal representation of s", with no leading zeroes: `Nat.toDigits 10 s`, of Lean core. -/
def digits (s : Nat) : List Char := Nat.toDigits 10 s

/-- The sign of the exponent in steps 9 and 10: "the code unit 0x002B (PLUS SIGN) or the code unit 0x002D (HYPHEN-MINUS)
according to whether n - 1 is positive or negative". -/
def exponentSign (n : Int) : Char := if 0 < n - 1 then '+' else '-'

/-- Steps 6 to 10: the text for `n`, `k` and `s`. -/
def layout (n : Int) (k s : Nat) : List Char :=
  -- 6. "If k ≤ n ≤ 21, return the string-concatenation of: the code units of the k digits of the decimal representation
  -- of s (in order, with no leading zeroes); n - k occurrences of the code unit 0x0030 (DIGIT ZERO)"
  if (k : Int) ≤ n ∧ n ≤ 21 then digits s ++ List.replicate (n - k).toNat '0'
  -- 7. "If 0 < n ≤ 21, return the string-concatenation of: the code units of the most significant n digits of the decimal
  -- representation of s; the code unit 0x002E (FULL STOP); the code units of the remaining k - n digits of the decimal
  -- representation of s"
  else if 0 < n ∧ n ≤ 21 then (digits s).take n.toNat ++ '.' :: (digits s).drop n.toNat
  -- 8. "If -6 < n ≤ 0, return the string-concatenation of: the code unit 0x0030 (DIGIT ZERO); the code unit 0x002E
  -- (FULL STOP); -n occurrences of the code unit 0x0030 (DIGIT ZERO); the code units of the k digits of the decimal
  -- representation of s"
  else if -6 < n ∧ n ≤ 0 then '0' :: '.' :: List.replicate (-n).toNat '0' ++ digits s
  -- 9. "Otherwise, if k = 1, return the string-concatenation of: the code unit of the single digit of s; the code unit
  -- 0x0065 (LATIN SMALL LETTER E); the code unit 0x002B (PLUS SIGN) or the code unit 0x002D (HYPHEN-MINUS) according to
  -- whether n - 1 is positive or negative; the code units of the decimal representation of the integer abs(n - 1) (with
  -- no leading zeroes)"
  else if k = 1 then digits s ++ 'e' :: exponentSign n :: Nat.toDigits 10 (n - 1).natAbs
  -- 10. "Return the string-concatenation of: the code units of the most significant digit of the decimal representation
  -- of s; the code unit 0x002E (FULL STOP); the code units of the remaining k - 1 digits of the decimal representation of
  -- s; the code unit 0x0065 (LATIN SMALL LETTER E); the code unit 0x002B (PLUS SIGN) or the code unit 0x002D
  -- (HYPHEN-MINUS) according to whether n - 1 is positive or negative; the code units of the decimal representation of
  -- the integer abs(n - 1) (with no leading zeroes)"
  else (digits s).take 1 ++ '.' :: (digits s).drop 1 ++ 'e' :: exponentSign n :: Nat.toDigits 10 (n - 1).natAbs

/-- `NumberText m cs`: ECMAScript writes the binary64 number `m` as `cs` (ECMA-262 §7.1.12.1, with Note 2). Step 1 ("If m
is NaN, return the String "NaN".") and step 4 ("If m is +∞, return the String "Infinity".") are about numbers that are
not rational. A number that is not binary64 has no text. -/
inductive NumberText : Rat → List Char → Prop
  /-- 2. "If m is +0 or -0, return the String "0"." -/
  | zero : NumberText 0 ['0']
  /-- 3. "If m is less than zero, return the string-concatenation of "-" and ! NumberToString(-m)." -/
  | negative {m : Rat} {cs : List Char} (hm : m < 0) (h : NumberText (-m) cs) : NumberText m ('-' :: cs)
  /-- 5. to 10.: the digits of step 5, laid out by steps 6 to 10. -/
  | positive {m : Rat} {n : Int} {k s : Nat} (hm : 0 < m) (h : Shortest m n k s) : NumberText m (layout n k s)

/-! ## §3.2.3: the order of the members -/

/-- The order of the names, on their UTF-16 code units (§3.2.3). "Property name strings to be sorted are formatted as
arrays of UTF-16 [UNICODE] code units. The sorting is based on pure value comparisons, where code units are treated as
unsigned integers, independent of locale settings." "Property name strings either have different values at some index
that is a valid index for both strings, or their lengths are different, or both. If they have different values at one or
more index positions, let k be the smallest such index; then, the string whose value at position k has the smaller value,
as determined by using the "<" operator, lexicographically precedes the other string. If there is no index position at
which they differ, then the shorter string lexicographically precedes the longer string." This is the order `<` of Lean
on lists (`Rfc8785.precedes_iff_lt`). -/
def Precedes (a b : List UInt16) : Prop :=
  (∃ k, ∃ (ha : k < a.length) (hb : k < b.length), a.take k = b.take k ∧ a[k] < b[k]) ∨
    (a.length < b.length ∧ a = b.take a.length)

/-! ## The canonical text -/

/-- `Canonical v cs`: `cs` is the canonical text of `v`. "Whitespace between JSON tokens MUST NOT be emitted" (§3.2.1):
the elements and members are separated by `,` alone, and a name is followed by `:` alone. The order of the elements of an
array is kept, and the members of an object are written in the order `Precedes` of their names, which are distinct:
"JSON object properties MUST be sorted recursively, which means that JSON child Objects MUST have their properties sorted
as well." "JSON array data MUST also be scanned for the presence of JSON objects (if an object is found, then its
properties MUST be sorted), but array element order MUST NOT be changed." "The sorting process is applied to property name
strings in their "raw" (unescaped) form." (§3.2.3) -/
inductive Canonical : Value → List Char → Prop
  | null : Canonical .null ['n', 'u', 'l', 'l']
  | true_ : Canonical (.bool true) ['t', 'r', 'u', 'e']
  | false_ : Canonical (.bool false) ['f', 'a', 'l', 's', 'e']
  | number {d : Decimal} {cs : List Char} (h : NumberText d.toRat cs) : Canonical (.number d) cs
  | string (s : List Char) : Canonical (.string s) (quote s)
  | array {vs : List Value} {ts : List (List Char)} (hl : vs.length = ts.length)
      (h : ∀ (i : Nat) (v : Value) (t : List Char), vs[i]? = some v → ts[i]? = some t → Canonical v t) :
      Canonical (.array vs) ('[' :: List.intercalate [','] ts ++ [']'])
  /-- The members `ms`, sorted, are `sorted`, and `ts` are the texts of their values. -/
  | object {ms sorted : List (List Char × Value)} {ts : List (List Char)} (hp : ms.Perm sorted)
      (hs : sorted.Pairwise fun a b => Precedes (utf16String a.1) (utf16String b.1)) (hl : sorted.length = ts.length)
      (h : ∀ (i : Nat) (m : List Char × Value) (t : List Char), sorted[i]? = some m → ts[i]? = some t →
        Canonical m.2 t) :
      Canonical (.object ms)
        ('{' :: List.intercalate [','] (List.zipWith (fun m t => quote m.1 ++ ':' :: t) sorted ts) ++ ['}'])

/-- The canonical text of `v`, encoded in UTF-8 (§3.2.4): "Finally, in order to create a platform-independent
representation, the result of the preceding step MUST be encoded in UTF-8." -/
def CanonicalBytes (v : Value) (bs : List UInt8) : Prop := ∃ cs, Canonical v cs ∧ bs = utf8String cs

/-! ## From a JSON text to its canonical text -/

/-- `w` is `v` with every number rounded to binary64, as ECMAScript does when it parses a text, and nothing else changed.
A number too large for binary64 is rounded to nothing. -/
inductive RoundsNumbers : Value → Value → Prop
  | null : RoundsNumbers .null .null
  | bool (b : Bool) : RoundsNumbers (.bool b) (.bool b)
  | number {d d' : Decimal} (h : RoundsToBinary64 d d') : RoundsNumbers (.number d) (.number d')
  | string (s : List Char) : RoundsNumbers (.string s) (.string s)
  | array {vs ws : List Value} (hl : vs.length = ws.length)
      (h : ∀ (i : Nat) (v w : Value), vs[i]? = some v → ws[i]? = some w → RoundsNumbers v w) :
      RoundsNumbers (.array vs) (.array ws)
  | object {ms ws : List (List Char × Value)} (hl : ms.length = ws.length)
      (hn : ∀ (i : Nat) (m w : List Char × Value), ms[i]? = some m → ws[i]? = some w → m.1 = w.1)
      (h : ∀ (i : Nat) (m w : List Char × Value), ms[i]? = some m → ws[i]? = some w → RoundsNumbers m.2 w.2) :
      RoundsNumbers (.object ms) (.object ws)

/-- The bytes `out` are the canonical form of the JSON text in the bytes `bs`. The text is read in the strict way, which
refuses lone surrogates and repeated names (`StrictBytes`, and §3.1: "Parsing previously generated JSON data"); its
numbers are rounded to binary64, as in the example of §3.2.2, where `333333333.33333329` becomes `333333333.3333333`; and
the result is written as `CanonicalBytes`. -/
def Canonicalizes (bs out : List UInt8) : Prop :=
  ∃ v w, StrictBytes bs v ∧ RoundsNumbers v w ∧ CanonicalBytes w out

end Rfc8785

end JsonSpec
