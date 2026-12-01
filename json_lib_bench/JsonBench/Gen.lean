import JsonLib
import Lean.Data.Json

/-!
# Input generators

Synthetic JSON texts, and for the deeply nested cases also the values themselves, so that the
printers can be measured on depths that a parser rejects or cannot reach. Everything is
deterministic, so that every run of the benchmark sees the same inputs.
-/

namespace JsonBench.Gen

/-- `n` decimal digits `1234567890123…`; the first digit is `1`, so the text is a JSON integer. -/
def digits (n : Nat) : String := Id.run do
  let mut s := ""
  for i in 0...n do
    s := s.push (Char.ofNat (48 + (i + 1) % 10))
  return s

/-- An integer with `n` digits. -/
def integer (n : Nat) : String := digits n

/-- A fraction `0.123…` with `n` digits after the decimal point. -/
def fraction (n : Nat) : String := "0." ++ digits n

/-- A JSON array of `k` copies of the text `elem`. -/
def repeatArray (elem : String) (k : Nat) : String := Id.run do
  let mut s := "["
  for i in 0...k do
    if i > 0 then s := s.push ','
    s := s ++ elem
  return s.push ']'

/-- `d` nested arrays: `[[[…]]]`, the innermost one empty. -/
def deepArrayText (d : Nat) : String :=
  ("".pushn '[' d).pushn ']' d

/-- `d` nested objects: `{"a":{"a":…{}…}}`, the innermost one empty. -/
def deepObjectText (d : Nat) : String := Id.run do
  let mut s := ""
  for _ in 0...(d - 1) do
    s := s ++ "{\"a\":"
  s := s ++ "{}"
  return s.pushn '}' (d - 1)

/-- The value of `deepArrayText d`, built without the parser. -/
def deepArrayJsonLib (d : Nat) : JsonLib.Json := Id.run do
  let mut v : JsonLib.Json := .arr #[]
  for _ in 0...(d - 1) do
    v := .arr #[v]
  return v

/-- The value of `deepArrayText d` as a `Lean.Json`, built without the parser. -/
def deepArrayCore (d : Nat) : Lean.Json := Id.run do
  let mut v : Lean.Json := .arr #[]
  for _ in 0...(d - 1) do
    v := .arr #[v]
  return v

/-- The value of `deepObjectText d`, built without the parser. -/
def deepObjectJsonLib (d : Nat) : JsonLib.Json := Id.run do
  let mut v : JsonLib.Json := JsonLib.Json.mkObj []
  for _ in 0...(d - 1) do
    v := JsonLib.Json.mkObj [("a", v)]
  return v

/-- The value of `deepObjectText d` as a `Lean.Json`, built without the parser. -/
def deepObjectCore (d : Nat) : Lean.Json := Id.run do
  let mut v : Lean.Json := Lean.Json.mkObj []
  for _ in 0...(d - 1) do
    v := Lean.Json.mkObj [("a", v)]
  return v

/-- A string literal of `n` ASCII characters that need no escape. -/
def plainString (n : Nat) : String := Id.run do
  let mut s := "\""
  for i in 0...n do
    let c := if i % 8 == 7 then ' ' else Char.ofNat (97 + i % 26)
    s := s.push c
  return s.push '"'

/-- The body of `escapedString`, 38 characters of JSON text: two plain characters and ten
escapes, among them four `\u` escapes, two of which form a surrogate pair. -/
def escapePattern : String :=
  "ab\\n\\\"\\\\\\/\\t\\u00e9\\u4e2d\\ud83d\\ude00\\r"

/-- A string literal of about `n` characters of text, made of escapes for the most part. -/
def escapedString (n : Nat) : String := Id.run do
  let mut s := "\""
  for _ in 0...(n / escapePattern.length) do
    s := s ++ escapePattern
  return s.push '"'

/-- A string literal of `n` characters, cycling through 1-, 2-, 3- and 4-byte UTF-8 encodings
(`a`, `é`, `中`, `😀`), without escapes. -/
def unicodeString (n : Nat) : String := Id.run do
  let cs : Array Char := #['a', 'é', '中', '😀']
  let mut s := "\""
  for i in 0...n do
    s := s.push cs[i % 4]!
  return s.push '"'

/-- A distinct key for each `i < 2^32`, in an order unrelated to `i`: multiplication by an odd
constant is a bijection modulo `2^32`. -/
def key (i : Nat) : String := "k" ++ toString ((i * 2654435761) % 4294967296)

/-- An object with `n` members with distinct keys and small integer values. -/
def manyMembers (n : Nat) : String := Id.run do
  let mut s := "{"
  for i in 0...n do
    if i > 0 then s := s.push ','
    s := s ++ "\"" ++ key i ++ "\":" ++ toString (i % 1000)
  return s.push '}'

/-- An array of `n` small numbers: integers below 1000 alternating with a short decimal. -/
def smallNumbers (n : Nat) : String := Id.run do
  let mut s := "["
  for i in 0...n do
    if i > 0 then s := s.push ','
    s := s ++ (if i % 2 == 0 then toString (i % 1000) else "-12.25")
  return s.push ']'

end JsonBench.Gen
