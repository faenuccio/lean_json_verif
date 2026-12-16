/-
# The values of particular texts

The theorems of the corpus (`JsonSpec.Tests.Part1` to `Part16`) say of each text whether it is a
JSON text, not which value it denotes. The examples below give the values of texts chosen to
exercise every clause of the definitions that assigns a value: the escapes, the boundaries of the
surrogate pairs, unpaired surrogates, the parts of a number and its spellings, nesting, and objects
with repeated names. The examples of section 13 of the RFC come last.

Most lines are read `text ⟹ value`, that is `Denotes text value`: in strict mode and without limits,
the text denotes that value and no other. The texts are written as raw string literals `r#"…"#`, in
which nothing is escaped by Lean: what stands between the delimiters is the JSON text itself.
Values use the abbreviations `num c e` for the decimal c · 10^e, `int n` for the integer n, `str`
for a string, `arr` for an array and `obj` for an object.

Each such line is proved by evaluating the reference checker in the kernel (`rfl`, or for the two
longest texts `decide +kernel`), and is thereby a statement about the grammar, since the checker is
sound and complete (`JsonSpec.Sound`, `JsonSpec.Complete`).
-/
module

public import JsonSpec.Determinacy
public import JsonSpec.Interoperability
public import JsonSpec.Properties

@[expose] public section

namespace JsonSpec.Tests.Values

/-! ## Notation -/

/-- In strict mode and without limits, the text denotes the value `v` and no other value. -/
def Denotes (text : String) (v : Value) : Prop :=
  ∀ v' : Value, JsonText .strict Limits.none text.toList v' ↔ v' = v

@[inherit_doc] scoped infix:50 " ⟹ " => Denotes

/-- In strict mode the text denotes no value. -/
def NoValue (text : String) : Prop := ¬ ∃ v, JsonText .strict Limits.none text.toList v

theorem denotes {text : String} {v : Value}
    (h : check .strict Limits.none text.toList = some v) : text ⟹ v := fun _ =>
  ⟨fun h' => Option.some.inj ((check_eq_of_strict h').symm.trans h), fun e => e ▸ check_sound h⟩

theorem noValue {text : String} (h : check .strict Limits.none text.toList = none) :
    NoValue text := fun ⟨_, hv⟩ => nomatch (check_eq_of_strict hv).symm.trans h

/-- Whatever a text denotes in strict mode, it denotes in liberal mode only equivalent values. -/
theorem Denotes.liberal {text : String} {v v' : Value} (h : text ⟹ v)
    (h' : JsonText .liberal Limits.none text.toList v') : Value.Equiv v' v :=
  ((h v).mpr rfl).liberal_equiv_of_strict h'

/-- The number `c · 10^e`, in lowest terms: `c` does not end in the digit 0. -/
abbrev num (c e : Int) (h : c % 10 ≠ 0 ∨ c = 0 ∧ e = 0 := by decide) : Value := .number ⟨c, e, h⟩
/-- The integer `n`. -/
abbrev int (n : Int) : Value := .number (.normalize n 0)
/-- A string, given by its characters. -/
abbrev str (s : List Char) : Value := .string s
/-- An array. -/
abbrev arr (vs : List Value) : Value := .array vs
/-- An object; the names are given by their characters. -/
abbrev obj (ms : List (List Char × Value)) : Value := .object ms

/-! ## Literal names, empty array, empty object, whitespace -/

example : "null" ⟹ .null := denotes rfl
example : "false" ⟹ .bool false := denotes rfl
example : "true" ⟹ .bool true := denotes rfl
example : "[]" ⟹ arr [] := denotes rfl
example : "{}" ⟹ obj [] := denotes rfl
example : r#""""# ⟹ str [] := denotes rfl
example : " \t\n\r[ \t\n\r] \t\n\r" ⟹ arr [] := denotes rfl
example : " \t\n\r{ \t\n\r} \t\n\r" ⟹ obj [] := denotes rfl
example : " \t\n\r" ++ "null" ++ " \t\n\r" ⟹ .null := denotes rfl

/-! ## Strings

### The two-character escapes -/

example : r#""\"""# ⟹ str [Char.ofNat 0x22] := denotes rfl -- quotation mark
example : r#""\\""# ⟹ str [Char.ofNat 0x5C] := denotes rfl -- reverse solidus
example : r#""\/""# ⟹ str [Char.ofNat 0x2F] := denotes rfl -- solidus
example : r#""\b""# ⟹ str [Char.ofNat 0x08] := denotes rfl -- backspace
example : r#""\f""# ⟹ str [Char.ofNat 0x0C] := denotes rfl -- form feed
example : r#""\n""# ⟹ str [Char.ofNat 0x0A] := denotes rfl -- line feed
example : r#""\r""# ⟹ str [Char.ofNat 0x0D] := denotes rfl -- carriage return
example : r#""\t""# ⟹ str [Char.ofNat 0x09] := denotes rfl -- tab

/-! ### The escapes by code, with digits of either case -/

example : r#""\u005C""# ⟹ str ['\\'] := denotes rfl -- the example of §7
example : r#""\u005c""# ⟹ str ['\\'] := denotes rfl
example : r#""\u002F""# ⟹ str ['/'] := denotes rfl
example : r#""\u0061""# ⟹ str ['a'] := denotes rfl
example : r#""\uabcd""# ⟹ str [Char.ofNat 0xABCD] := denotes rfl
example : r#""\uABCD""# ⟹ str [Char.ofNat 0xABCD] := denotes rfl
example : r#""\uaBcD""# ⟹ str [Char.ofNat 0xABCD] := denotes rfl
example : r#""\uef01""# ⟹ str [Char.ofNat 0xEF01] := denotes rfl
example : r#""\uEF01""# ⟹ str [Char.ofNat 0xEF01] := denotes rfl
example : r#""\u2345""# ⟹ str [Char.ofNat 0x2345] := denotes rfl
example : r#""\u6789""# ⟹ str [Char.ofNat 0x6789] := denotes rfl
example : r#""\u0000""# ⟹ str [Char.ofNat 0] := denotes rfl
example : r#""\u001F""# ⟹ str [Char.ofNat 0x1F] := denotes rfl
example : r#""\u00410""# ⟹ str ['A', '0'] := denotes rfl -- exactly four digits are read

-- The two spellings that §8.3 gives as an example of equal strings.
example : r#""a\\b""# ⟹ str ['a', '\\', 'b'] := denotes rfl
example : r#""a\u005Cb""# ⟹ str ['a', '\\', 'b'] := denotes rfl

/-! ### Unescaped characters -/

example : r#""a/b""# ⟹ str ['a', '/', 'b'] := denotes rfl -- see erratum 5318 in `JsonSpec.Chars`
example : "\" \"" ⟹ str [Char.ofNat 0x20] := denotes rfl
example : "\"\x7f\"" ⟹ str [Char.ofNat 0x7F] := denotes rfl -- U+007F need not be escaped
example : "\"\u2028\"" ⟹ str [Char.ofNat 0x2028] := denotes rfl -- nor the line separator
example : "\"\u2029\"" ⟹ str [Char.ofNat 0x2029] := denotes rfl -- nor the paragraph separator
example : "\"\uFEFF\"" ⟹ str [Char.ofNat 0xFEFF] := denotes rfl -- inside a string it is a character
example : "\"é𝄞\"" ⟹ str [Char.ofNat 0xE9, Char.ofNat 0x1D11E] := denotes rfl
example : NoValue "\"\x00\"" := noValue rfl -- the control characters must be escaped
example : NoValue "\"\x1f\"" := noValue rfl
example : NoValue "\"\n\"" := noValue rfl

/-! ### Surrogate pairs: the bounds of the two ranges, and of their neighbours -/

example : r#""\uD834\uDD1E""# ⟹ str [Char.ofNat 0x1D11E] := denotes rfl -- the example of §7
example : r#""\ud834\udd1e""# ⟹ str [Char.ofNat 0x1D11E] := denotes rfl
example : r#""\uD800\uDC00""# ⟹ str [Char.ofNat 0x10000] := denotes rfl -- the first pair
example : r#""\uD800\uDFFF""# ⟹ str [Char.ofNat 0x103FF] := denotes rfl
example : r#""\uD801\uDC00""# ⟹ str [Char.ofNat 0x10400] := denotes rfl
example : r#""\uDBFF\uDC00""# ⟹ str [Char.ofNat 0x10FC00] := denotes rfl
example : r#""\uDBFF\uDFFF""# ⟹ str [Char.ofNat 0x10FFFF] := denotes rfl -- the last pair
example : r#""\uD7FF""# ⟹ str [Char.ofNat 0xD7FF] := denotes rfl -- just below the surrogates
example : r#""\uE000""# ⟹ str [Char.ofNat 0xE000] := denotes rfl -- just above them
example : r#""\uFFFF""# ⟹ str [Char.ofNat 0xFFFF] := denotes rfl
example : NoValue r#""\uD800""# := noValue rfl
example : NoValue r#""\uDBFF""# := noValue rfl
example : NoValue r#""\uDC00""# := noValue rfl
example : NoValue r#""\uDFFF""# := noValue rfl
example : NoValue r#""\uDC00\uD800""# := noValue rfl -- in the wrong order
example : NoValue r#""\uD800\uD800\uDC00""# := noValue rfl -- the first is unpaired

/-! ### Unpaired surrogates in liberal mode

Strict mode excludes these texts. In liberal mode an unpaired surrogate escape denotes every
character whatever, which is too permissive: the value does not record that a surrogate stood
there. The examples show the behaviour of the present definitions; it is to be replaced by one in
which each text has a single meaning. -/

/-- The escape of a high surrogate, followed by nothing, denotes any character `c`. -/
theorem jsonText_loneHigh (c : Char) :
    JsonText .liberal Limits.none r#""\uD800""#.toList (str [c]) :=
  ⟨[], _, [], Ws.nil, Ws.nil, (List.append_nil _).symm, .string ⟨r#"\uD800"#.toList, rfl,
    .loneHigh (u := r#"\uD800"#.toList) (cs := []) (hi := 0xD800) rfl
      ⟨'D', '8', '0', '0', rfl, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (fun ⟨_, _, h⟩ => nomatch h.length_eq) .nil⟩⟩

/-- The escape of a low surrogate denotes any character `c`. -/
theorem jsonText_loneLow (c : Char) :
    JsonText .liberal Limits.none r#""\uDC00""#.toList (str [c]) :=
  ⟨[], _, [], Ws.nil, Ws.nil, (List.append_nil _).symm, .string ⟨r#"\uDC00"#.toList, rfl,
    .loneLow (u := r#"\uDC00"#.toList) (cs := []) (lo := 0xDC00) rfl
      ⟨'D', 'C', '0', '0', rfl, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) .nil⟩⟩

example : JsonText .liberal Limits.none r#""\uD800""#.toList (str ['x']) := jsonText_loneHigh 'x'
example : JsonText .liberal Limits.none r#""\uD800""#.toList (str ['y']) := jsonText_loneHigh 'y'
example : JsonText .liberal Limits.none r#""\uDC00""#.toList (str ['x']) := jsonText_loneLow 'x'
example : JsonText .liberal Limits.none r#""\uDC00""#.toList (str ['y']) := jsonText_loneLow 'y'
-- The reference checker chooses U+FFFD, and what follows the escape is read as usual.
example : check .liberal Limits.none r#""\uD800""#.toList = some (str [Char.ofNat 0xFFFD]) := rfl
example : check .liberal Limits.none r#""\uDC00""#.toList = some (str [Char.ofNat 0xFFFD]) := rfl
example : NoValue r#""\uD800A""# := noValue rfl
example : JsonText .liberal Limits.none r#""\uD800A""#.toList (str [Char.ofNat 0xFFFD, 'A']) :=
  check_sound rfl

/-! ## Numbers

The text `[-] I [. F] [e X]` denotes ±(I + F / 10^|F|) · 10^X (`numeralValue`). -/

example : numeralValue false "12".toList "50".toList 0 = 25 / 2 := by decide +kernel -- `12.50`
example : numeralValue true "1".toList "05".toList 2 = -105 := by decide +kernel -- `-1.05e2`
example : numeralValue false "7".toList [] (-3) = 7 / 1000 := by decide +kernel -- `7e-3`
example : (Decimal.mk 125 (-1)).toRat = 25 / 2 := by decide +kernel
example : (Decimal.mk (-105) 0).toRat = -105 := by decide +kernel

/-! ### Integers -/

example : "0" ⟹ num 0 0 := denotes rfl
example : "7" ⟹ num 7 0 := denotes rfl
example : "-7" ⟹ num (-7) 0 := denotes rfl
example : "1234567890" ⟹ num 123456789 1 := denotes rfl -- the final zero is in the exponent
example : "1234567890" ⟹ int 1234567890 := denotes rfl -- which is the same number
example : "9007199254740993" ⟹ num 9007199254740993 0 := denotes rfl -- 2^53 + 1, exactly

/-! ### Fractions -/

example : "1.5" ⟹ num 15 (-1) := denotes rfl
example : "-1.5" ⟹ num (-15) (-1) := denotes rfl
example : "0.05" ⟹ num 5 (-2) := denotes rfl
example : "10.01" ⟹ num 1001 (-2) := denotes rfl
example : "3.141592653589793238462643383279" ⟹ num 3141592653589793238462643383279 (-30) :=
  denotes rfl -- the example of §6

/-! ### Exponents -/

example : "12e-3" ⟹ num 12 (-3) := denotes rfl
example : "-1.50E-3" ⟹ num (-15) (-4) := denotes rfl
example : "1e-0003" ⟹ num 1 (-3) := denotes rfl -- an exponent may have leading zeros
example : "1.25e1" ⟹ num 125 (-1) := denotes rfl
example : "-1.25e+1" ⟹ num (-125) (-1) := denotes rfl
example : "1.25E2" ⟹ num 125 0 := denotes rfl
example : "1.25e3" ⟹ num 125 1 := denotes rfl
example : "-1.25e+4" ⟹ num (-125) 2 := denotes rfl
example : "1E400" ⟹ num 1 400 := denotes rfl -- the example of §6

/-! ### One number in different spellings

Texts that denote the same number denote equal values. -/

example : "1" ⟹ num 1 0 := denotes rfl
example : "1.0" ⟹ num 1 0 := denotes rfl
example : "1.000" ⟹ num 1 0 := denotes rfl
example : "10e-1" ⟹ num 1 0 := denotes rfl
example : "0.1e1" ⟹ num 1 0 := denotes rfl
example : "0.01E+2" ⟹ num 1 0 := denotes rfl
example : "1e3" ⟹ num 1 3 := denotes rfl
example : "1E+3" ⟹ num 1 3 := denotes rfl
example : "1000" ⟹ num 1 3 := denotes rfl
example : "1000.0" ⟹ num 1 3 := denotes rfl
example : "100000e-2" ⟹ num 1 3 := denotes rfl
example : "12e0" ⟹ num 12 0 := denotes rfl
example : "12e-0" ⟹ num 12 0 := denotes rfl
example : "12e+0" ⟹ num 12 0 := denotes rfl
-- Different numbers are different values, and are not equivalent.
example : Decimal.mk 1 0 ≠ Decimal.mk 1 1 := by decide
example : ¬ Value.Equiv (num 1 0) (num 1 1) := nofun

/-! ### Zero: neither the minus sign nor the exponent has an effect -/

example : "-0" ⟹ num 0 0 := denotes rfl
example : "0.0" ⟹ num 0 0 := denotes rfl
example : "-0.0" ⟹ num 0 0 := denotes rfl
example : "-0e5" ⟹ num 0 0 := denotes rfl
example : "0e-5" ⟹ num 0 0 := denotes rfl
example : "0e99999999999999999999" ⟹ num 0 0 := denotes rfl

/-! ### Huge exponents: no power of ten is computed -/

example : "1e10000000000" ⟹ num 1 10000000000 := denotes rfl
example : "1e-99999999999999999999" ⟹ num 1 (-99999999999999999999) := denotes rfl
example : "-120.0e99999999999999999999" ⟹ num (-12) 100000000000000000000 := denotes rfl
example : "1e99999999999999999999" ⟹ num 1 99999999999999999999 := denotes rfl
example : Decimal.mk 1 99999999999999999999 ≠ Decimal.mk 1 99999999999999999998 := by decide

/-! ### The numbers on which implementations agree (§6)

These predicates are advice on interoperability. Every text above and below is a JSON text, and
denotes its exact value. -/

example : Decimal.IsInteroperableInteger (.mk 9007199254740991 0) := by decide -- 2^53 - 1
example : ¬ Decimal.IsInteroperableInteger (.mk 9007199254740992 0) := by decide -- 2^53
example : Decimal.IsInteroperableInteger (.mk (-9007199254740991) 0) := by decide
example : ¬ Decimal.IsInteroperableInteger (.mk (-9007199254740992) 0) := by decide
example : Decimal.IsInteroperableInteger (.mk 0 0) := by decide
example : Decimal.IsInteroperableInteger (.mk 9 15) := by decide
example : ¬ Decimal.IsInteroperableInteger (.mk 1 16) := by decide
example : ¬ Decimal.IsInteroperableInteger (.mk 15 (-1)) := by decide -- not an integer
example : ¬ Decimal.IsInteroperableInteger (.mk 1 99999999999999999999) := by decide

-- `1E400`, the first example of the RFC, is beyond the range of binary64.
example : ¬ Decimal.InBinary64Range (.mk 1 400) := by decide +kernel
example : Decimal.InBinary64Range (.mk 1 308) := by decide +kernel
example : Decimal.InBinary64Range (.mk 17976931348623157 292) := by decide +kernel -- the largest
example : ¬ Decimal.InBinary64Range (.mk 17976931348623159 292) := by decide +kernel
example : ¬ Decimal.InBinary64Range (.mk (-2) 308) := by decide +kernel
example : Decimal.InBinary64Range (.mk 0 0) := by decide +kernel
example : Decimal.InBinary64Range (.mk 12345 (-3)) := by decide +kernel
example : ¬ Decimal.InBinary64Range (.mk 1 99999999999999999999) := by decide +kernel
example : Decimal.InBinary64Range (.mk 1 (-99999999999999999999)) := by decide +kernel

-- `3.141592653589793238462643383279`, the second example, is not a binary64 number, so an
-- implementation that uses them has to round it; neither is `0.1`. But `0.5` is one.
example : ¬ IsBinary64 (Decimal.mk 3141592653589793238462643383279 (-30)).toRat := fun h =>
  absurd h.den_mul (by decide +kernel)
example : ¬ IsBinary64 (Decimal.mk 1 (-1)).toRat := fun h => absurd h.den_mul (by decide +kernel)
example : IsBinary64 (Decimal.mk 5 (-1)).toRat := ⟨1, -1, by decide +kernel, by decide⟩

/-! ### Not numbers -/

example : NoValue "01" := noValue rfl -- "Leading zeros are not allowed." (§6)
example : NoValue "-01" := noValue rfl
example : NoValue "+1" := noValue rfl
example : NoValue "1." := noValue rfl
example : NoValue ".5" := noValue rfl
example : NoValue "1e" := noValue rfl
example : NoValue "1e+" := noValue rfl
example : NoValue "-" := noValue rfl
example : NoValue "NaN" := noValue rfl
example : NoValue "-Infinity" := noValue rfl

/-! ## Arrays and objects: order and nesting -/

example : "[1,2,3]" ⟹ arr [num 1 0, num 2 0, num 3 0] := denotes rfl
example : r#"[null,false,0,"",[],{}]"# ⟹
    arr [.null, .bool false, num 0 0, str [], arr [], obj []] := denotes rfl
example : "[[[]],[]]" ⟹ arr [arr [arr []], arr []] := denotes rfl
example : "[ 1 , [ 2 ] ]" ⟹ arr [num 1 0, arr [num 2 0]] := denotes rfl
example : r#"{"a":1}"# ⟹ obj [(['a'], num 1 0)] := denotes rfl
example : r#"{"b":1,"a":2}"# ⟹ obj [(['b'], num 1 0), (['a'], num 2 0)] := denotes rfl
example : r#"{"":0}"# ⟹ obj [([], num 0 0)] := denotes rfl -- a name may be empty
example : r#" { "a" : { "a" : [ true ] } } "# ⟹
    obj [(['a'], obj [(['a'], arr [.bool true])])] := denotes rfl
example : r#"{"\u0061":1}"# ⟹ obj [(['a'], num 1 0)] := denotes rfl -- names are compared unescaped
example : r#"[{"a":1},{"a":2}]"# ⟹
    arr [obj [(['a'], num 1 0)], obj [(['a'], num 2 0)]] := denotes rfl

/-! ## Repeated names

In strict mode an object with repeated names has no value. In liberal mode it denotes every object
obtained by keeping one member for each name; the reference checker keeps the last. -/

example : NoValue r#"{"a":1,"a":2}"# := noValue rfl
example : NoValue r#"{"a":1,"a":1}"# := noValue rfl -- even with equal values
example : NoValue r#"{"a":1,"\u0061":2}"# := noValue rfl -- and however the names are spelt
example : NoValue r#"[{"b":{"a":1,"a":2}}]"# := noValue rfl -- at any depth

/-- The two members of the text `{"a":1,"a":2}`. -/
theorem membersText_repeated : MembersText .liberal Limits.none r#""a":1,"a":2"#.toList
    [(['a'], num 1 0), (['a'], num 2 0)] := by
  have name : StringText .liberal r#""a""#.toList ['a'] := ⟨['a'], rfl, .unescaped (by decide) .nil⟩
  have digit (c : Char) (hc : IsDigit19 c) :
      ValueText .liberal Limits.none [c] (int (digitsVal [c])) :=
    .number (.ofParts false [c] [] [] [] 0 (.nonzero hc (by simp)) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (Limits.within_none _) (fun _ => Limits.within_none _))
  exact .cons (w₁ := []) (w₂ := []) (w₃ := []) (w₄ := []) name Ws.nil Ws.nil
    (digit '1' (by decide)) Ws.nil Ws.nil
    (.single (w₁ := []) (w₂ := []) name Ws.nil Ws.nil (digit '2' (by decide)))

/-- A value that an admissible selection of the members gives is a value of `{"a":1,"a":2}`. -/
theorem jsonText_repeated {ms : List (List Char × Value)}
    (h : Select .liberal [(['a'], num 1 0), (['a'], num 2 0)] ms) :
    JsonText .liberal Limits.none r#"{"a":1,"a":2}"#.toList (obj ms) :=
  ⟨[], _, [], Ws.nil, Ws.nil, (List.append_nil _).symm,
    .object (w₁ := []) (w₂ := []) (w₃ := []) (w₄ := []) Ws.nil Ws.nil Ws.nil Ws.nil
      membersText_repeated h⟩

-- The first member may be kept, or the last.
example : JsonText .liberal Limits.none r#"{"a":1,"a":2}"#.toList (obj [(['a'], num 1 0)]) :=
  jsonText_repeated ⟨by decide, by simp, by simp⟩
example : JsonText .liberal Limits.none r#"{"a":1,"a":2}"#.toList (obj [(['a'], num 2 0)]) :=
  jsonText_repeated ⟨by decide, by simp, by simp⟩
-- Both may not: the names of a value are distinct.
example : ¬ JsonText .liberal Limits.none r#"{"a":1,"a":2}"#.toList
    (obj [(['a'], num 1 0), (['a'], num 2 0)]) := fun h => by
  cases h.namesDistinct with
  | object hnd _ => exact absurd hnd (by decide)
-- As an element of `Value`, such an object is equivalent to its first member alone (see the
-- docstring of `Value.Equiv`), which is why `Equiv` is meant for values with distinct names.
example : Value.Equiv (obj [(['a'], num 1 0), (['a'], num 2 0)]) (obj [(['a'], num 1 0)]) := by
  have e (k : List Char) : Value.lookup [(['a'], num 1 0), (['a'], num 2 0)] k =
      Value.lookup [(['a'], num 1 0)] k := by
    by_cases h : ['a'] = k <;> simp [Value.lookup, h]
  refine .object (fun k => by rw [e]) (fun k v v' h h' => ?_)
  rw [e, h'] at h
  cases h
  exact .refl _
-- The choice of the reference checker.
example : check .liberal Limits.none r#"{"a":1,"b":3,"a":2}"#.toList =
    some (obj [(['b'], num 3 0), (['a'], num 2 0)]) := rfl

/-! ## The examples of section 13 of the RFC

The texts are those of the RFC, less the indentation of its pages. -/

/-! The two long texts are beyond what `rfl` can compare within the default recursion depth of the
elaborator. For them equality of values is computed by `same`, and evaluated by the kernel alone. -/

mutual

/-- Equality of values, as a Boolean function. -/
def same : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => decide (a = b)
  | .number a, .number b => decide (a = b)
  | .string a, .string b => decide (a = b)
  | .array a, .array b => sameElements a b
  | .object a, .object b => sameMembers a b
  | _, _ => false

/-- Equality of lists of values. -/
def sameElements : List Value → List Value → Bool
  | [], [] => true
  | v :: vs, w :: ws => same v w && sameElements vs ws
  | _, _ => false

/-- Equality of lists of members. -/
def sameMembers : List (List Char × Value) → List (List Char × Value) → Bool
  | [], [] => true
  | (k, v) :: ms, (l, w) :: ns => decide (k = l) && same v w && sameMembers ms ns
  | _, _ => false

end

mutual

theorem eq_of_same : ∀ {v w : Value}, same v w = true → v = w
  | .null, w, h => by cases w <;> simp_all [same]
  | .bool _, w, h => by cases w <;> simp_all [same]
  | .number _, w, h => by cases w <;> simp_all [same]
  | .string _, w, h => by cases w <;> simp_all [same]
  | .array vs, w, h => by
    cases w with
    | array ws => rw [same] at h; rw [eq_of_sameElements h]
    | _ => simp [same] at h
  | .object ms, w, h => by
    cases w with
    | object ns => rw [same] at h; rw [eq_of_sameMembers h]
    | _ => simp [same] at h

theorem eq_of_sameElements : ∀ {vs ws : List Value}, sameElements vs ws = true → vs = ws
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameElements] at h
  | _ :: _, [], h => by simp [sameElements] at h
  | _ :: _, _ :: _, h => by
    rw [sameElements, Bool.and_eq_true] at h
    rw [eq_of_same h.1, eq_of_sameElements h.2]

theorem eq_of_sameMembers : ∀ {ms ns : List (List Char × Value)},
    sameMembers ms ns = true → ms = ns
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameMembers] at h
  | _ :: _, [], h => by simp [sameMembers] at h
  | (_, _) :: _, (_, _) :: _, h => by
    rw [sameMembers, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, eq_of_same h.1.2, eq_of_sameMembers h.2]

end

theorem denotes_of_same {text : String} {v : Value}
    (h : (check .strict Limits.none text.toList).any (same · v) = true) : text ⟹ v := by
  obtain ⟨w, hw, e⟩ := Option.any_eq_true .. |>.mp h
  exact denotes (eq_of_same e ▸ hw)

/-- "This is a JSON object". -/
example : r#"{
  "Image": {
      "Width":  800,
      "Height": 600,
      "Title":  "View from 15th Floor",
      "Thumbnail": {
          "Url":    "http://www.example.com/image/481989943",
          "Height": 125,
          "Width":  100
      },
      "Animated" : false,
      "IDs": [116, 943, 234, 38793]
    }
}"# ⟹
    obj [("Image".toList, obj [
      ("Width".toList, int 800),
      ("Height".toList, int 600),
      ("Title".toList, str "View from 15th Floor".toList),
      ("Thumbnail".toList, obj [
        ("Url".toList, str "http://www.example.com/image/481989943".toList),
        ("Height".toList, int 125),
        ("Width".toList, int 100)]),
      ("Animated".toList, .bool false),
      ("IDs".toList, arr [int 116, int 943, int 234, int 38793])])] :=
  denotes_of_same (by decide +kernel)

/-- "This is a JSON array containing two objects". -/
example : r#"[
  {
     "precision": "zip",
     "Latitude":  37.7668,
     "Longitude": -122.3959,
     "Address":   "",
     "City":      "SAN FRANCISCO",
     "State":     "CA",
     "Zip":       "94107",
     "Country":   "US"
  },
  {
     "precision": "zip",
     "Latitude":  37.371991,
     "Longitude": -122.026020,
     "Address":   "",
     "City":      "SUNNYVALE",
     "State":     "CA",
     "Zip":       "94085",
     "Country":   "US"
  }
]"# ⟹
    arr [
      obj [
        ("precision".toList, str "zip".toList),
        ("Latitude".toList, num 377668 (-4)),
        ("Longitude".toList, num (-1223959) (-4)),
        ("Address".toList, str []),
        ("City".toList, str "SAN FRANCISCO".toList),
        ("State".toList, str "CA".toList),
        ("Zip".toList, str "94107".toList),
        ("Country".toList, str "US".toList)],
      obj [
        ("precision".toList, str "zip".toList),
        ("Latitude".toList, num 37371991 (-6)),
        ("Longitude".toList, num (-12202602) (-5)),
        ("Address".toList, str []),
        ("City".toList, str "SUNNYVALE".toList),
        ("State".toList, str "CA".toList),
        ("Zip".toList, str "94085".toList),
        ("Country".toList, str "US".toList)]] := denotes_of_same (by decide +kernel)

/-! "Here are three small JSON texts containing only values" -/

example : r#""Hello world!""# ⟹ str "Hello world!".toList := denotes rfl
example : "42" ⟹ int 42 := denotes rfl
example : "true" ⟹ .bool true := denotes rfl

end JsonSpec.Tests.Values
