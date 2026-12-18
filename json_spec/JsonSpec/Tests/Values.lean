/-
# What particular texts say, and the values that they have

The theorems of the corpus (`JsonSpec.Tests.Corpus`) say of each text whether it is a
JSON text, not what it says. The examples below give the contents and the values of texts chosen to
exercise every clause of the definitions that assigns a meaning: the escapes, the boundaries of the
surrogate pairs, the parts of a number and its spellings, nesting, and then, under each policy, lone
surrogates and repeated names. The examples of section 13 of the RFC come last. They are Code Components of RFC 8259,
Copyright (c) 2017 IETF Trust and the persons identified as authors of the code, used under the Revised BSD License of
the IETF Trust Legal Provisions (https://trustee.ietf.org/license-info); see `LICENSES/IETF-Revised-BSD.txt`.

The lines have one of four forms. All are about texts without limits on numbers, and each says that the
text has the stated meaning and no other.

* `text ⟹ value`: the text says this value, with its strings in UTF-16, and every policy gives it this
  value.
* `Reads text content value`: the same, with what the text says written out.
* `Says text content`: the text says this content.
* `Under policy text result`: the policy gives the text the value `some v`, or refuses it (`none`).

The texts are written as raw string literals `r#"…"#`, in which nothing is escaped by Lean: what stands
between the delimiters is the JSON text itself. Values use the abbreviations `num c e` for the decimal
c · 10^e, `int n` for the integer n, `str` for a string, `arr` for an array and `obj` for an object.

Each such line is proved by evaluating the reference checker in the kernel (`rfl`, or for the two
longest texts `decide +kernel`), and is thereby a statement about the grammar, since the checker is
sound and complete (`JsonSpec.Proofs.Sound`, `JsonSpec.Proofs.Complete`).
-/
module

public import JsonSpec.Proofs.Interoperability
public import JsonSpec.Proofs.Properties

@[expose] public section

namespace JsonSpec.Tests.Values

/-! ## Notation -/

/-- The text says `c`, and nothing else. -/
def Says (text : String) (c : Content) : Prop :=
  ∀ c', JsonText text.toList c' ↔ c' = c

/-- Under the policy `p` the text has the value `v`, if `r` is `some v`, and no other; it has none if
`r` is `none`. -/
def Under (p : Policy) (text : String) (r : Option Value) : Prop :=
  ∀ v, HasValue p text.toList v ↔ r = some v

/-- The text says `c`, and has the value `v` under every policy. -/
def Reads (text : String) (c : Content) (v : Value) : Prop :=
  Says text c ∧ ∀ p, Under p text (some v)

/-- The text says the value `v`, and has this value under every policy. -/
def Denotes (text : String) (v : Value) : Prop := Reads text v.content v

@[inherit_doc] scoped infix:50 " ⟹ " => Denotes

/-- The text is not a JSON text. -/
def NotJson (text : String) : Prop := ¬ IsJsonText text.toList

theorem says {text : String} {c : Content} (h : check NumberLimits.none text.toList = some c) :
    Says text c := fun _ =>
  ⟨fun h' => h'.unique (check_iff.mp h), fun e => e ▸ check_iff.mp h⟩

theorem under {p : Policy} {text : String} {r : Option Value}
    (h : evaluate p NumberLimits.none text.toList = r) : Under p text r := fun _ => h ▸ evaluate_iff.symm

/-- The same in two steps: first what the text says, then the policy. -/
theorem under_of_says {p : Policy} {text : String} {c : Content} {r : Option Value}
    (h : Says text c) (h' : c.value? p = r) : Under p text r := fun _ =>
  ⟨fun ⟨_, hc, hv⟩ => h' ▸ (h _).mp hc ▸ hv, fun e => ⟨c, (h c).mpr rfl, h'.trans e⟩⟩

theorem denotes {text : String} {v : Value}
    (h : evaluate .strict NumberLimits.none text.toList = some v) : text ⟹ v := by
  have hs : StrictText text.toList v := evaluate_iff.mp h
  exact ⟨fun _ => ⟨fun h' => h'.unique (strictText_iff.mp hs).1, fun e => e ▸ (strictText_iff.mp hs).1⟩,
    fun p _ => ⟨fun h' => congrArg some ((hs.hasValue p).unique h'),
      fun e => Option.some.inj e ▸ hs.hasValue p⟩⟩

theorem reads {text : String} {c : Content} {v : Value} (h : check NumberLimits.none text.toList = some c)
    (h' : c.value? .strict = some v) : Reads text c v := by
  obtain ⟨rfl, -⟩ := Content.value?_strict_iff.mp h'
  exact denotes (by rw [evaluate, h]; exact h')

theorem notJson {text : String} (h : check NumberLimits.none text.toList = none) : NotJson text :=
  fun ⟨_, h'⟩ => nomatch h.symm.trans (check_iff.mpr h')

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

What the text says is on the left, in code units, and the value on the right, in characters.

### The two-character escapes -/

example : Reads r#""\"""# (.string [0x22]) (str [Char.ofNat 0x22]) := reads rfl rfl -- quotation mark
example : Reads r#""\\""# (.string [0x5C]) (str [Char.ofNat 0x5C]) := reads rfl rfl -- reverse solidus
example : Reads r#""\/""# (.string [0x2F]) (str [Char.ofNat 0x2F]) := reads rfl rfl -- solidus
example : Reads r#""\b""# (.string [0x08]) (str [Char.ofNat 0x08]) := reads rfl rfl -- backspace
example : Reads r#""\f""# (.string [0x0C]) (str [Char.ofNat 0x0C]) := reads rfl rfl -- form feed
example : Reads r#""\n""# (.string [0x0A]) (str [Char.ofNat 0x0A]) := reads rfl rfl -- line feed
example : Reads r#""\r""# (.string [0x0D]) (str [Char.ofNat 0x0D]) := reads rfl rfl -- carriage return
example : Reads r#""\t""# (.string [0x09]) (str [Char.ofNat 0x09]) := reads rfl rfl -- tab

/-! ### The escapes by code, with digits of either case -/

example : Reads r#""\u005C""# (.string [0x5C]) (str ['\\']) :=
  reads rfl rfl -- the example of §7
example : Reads r#""\u005c""# (.string [0x5C]) (str ['\\']) :=
  reads rfl rfl
example : Reads r#""\u002F""# (.string [0x2F]) (str ['/']) :=
  reads rfl rfl
example : Reads r#""\u0061""# (.string [0x61]) (str ['a']) :=
  reads rfl rfl
example : Reads r#""\uabcd""# (.string [0xABCD]) (str [Char.ofNat 0xABCD]) :=
  reads rfl rfl
example : Reads r#""\uABCD""# (.string [0xABCD]) (str [Char.ofNat 0xABCD]) :=
  reads rfl rfl
example : Reads r#""\uaBcD""# (.string [0xABCD]) (str [Char.ofNat 0xABCD]) :=
  reads rfl rfl
example : Reads r#""\uef01""# (.string [0xEF01]) (str [Char.ofNat 0xEF01]) :=
  reads rfl rfl
example : Reads r#""\uEF01""# (.string [0xEF01]) (str [Char.ofNat 0xEF01]) :=
  reads rfl rfl
example : Reads r#""\u2345""# (.string [0x2345]) (str [Char.ofNat 0x2345]) :=
  reads rfl rfl
example : Reads r#""\u6789""# (.string [0x6789]) (str [Char.ofNat 0x6789]) :=
  reads rfl rfl
example : Reads r#""\u0000""# (.string [0x00]) (str [Char.ofNat 0]) :=
  reads rfl rfl
example : Reads r#""\u001F""# (.string [0x1F]) (str [Char.ofNat 0x1F]) :=
  reads rfl rfl
example : Reads r#""\u00410""# (.string [0x41, 0x30]) (str ['A', '0']) :=
  reads rfl rfl -- exactly four digits are read

-- The two spellings that §8.3 gives as an example of equal strings.
example : Reads r#""a\\b""# (.string [0x61, 0x5C, 0x62]) (str ['a', '\\', 'b']) :=
  reads rfl rfl
example : Reads r#""a\u005Cb""# (.string [0x61, 0x5C, 0x62]) (str ['a', '\\', 'b']) :=
  reads rfl rfl

/-! ### Unescaped characters -/

example : Reads r#""a/b""# (.string [0x61, 0x2F, 0x62]) (str ['a', '/', 'b']) :=
  reads rfl rfl -- see erratum 5318 in `JsonSpec.Related.Strings`
example : Reads "\" \"" (.string [0x20]) (str [Char.ofNat 0x20]) :=
  reads rfl rfl
example : Reads "\"\x7f\"" (.string [0x7F]) (str [Char.ofNat 0x7F]) :=
  reads rfl rfl -- U+007F need not be escaped
example : Reads "\"\u2028\"" (.string [0x2028]) (str [Char.ofNat 0x2028]) :=
  reads rfl rfl -- nor the line separator
example : Reads "\"\u2029\"" (.string [0x2029]) (str [Char.ofNat 0x2029]) :=
  reads rfl rfl -- nor the paragraph separator
example : Reads "\"\uFEFF\"" (.string [0xFEFF]) (str [Char.ofNat 0xFEFF]) :=
  reads rfl rfl -- inside a string it is a character
example : Reads "\"é𝄞\"" (.string [0xE9, 0xD834, 0xDD1E]) (str [Char.ofNat 0xE9, Char.ofNat 0x1D11E]) :=
  reads rfl rfl
example : NotJson "\"\x00\"" := notJson rfl -- the control characters must be escaped
example : NotJson "\"\x1f\"" := notJson rfl
example : NotJson "\"\n\"" := notJson rfl
example : NotJson r#""\u12G4""# := notJson rfl -- four hexadecimal digits are required
example : NotJson r#""\x""# := notJson rfl -- no such escape

/-! ### Surrogate pairs: the bounds of the two ranges, and of their neighbours -/

example : Reads r#""\uD834\uDD1E""# (.string [0xD834, 0xDD1E]) (str [Char.ofNat 0x1D11E]) :=
  reads rfl rfl -- the example of §7
example : Reads r#""\ud834\udd1e""# (.string [0xD834, 0xDD1E]) (str [Char.ofNat 0x1D11E]) :=
  reads rfl rfl
example : Reads r#""\uD800\uDC00""# (.string [0xD800, 0xDC00]) (str [Char.ofNat 0x10000]) :=
  reads rfl rfl -- the first pair
example : Reads r#""\uD800\uDFFF""# (.string [0xD800, 0xDFFF]) (str [Char.ofNat 0x103FF]) :=
  reads rfl rfl
example : Reads r#""\uD801\uDC00""# (.string [0xD801, 0xDC00]) (str [Char.ofNat 0x10400]) :=
  reads rfl rfl
example : Reads r#""\uDBFF\uDC00""# (.string [0xDBFF, 0xDC00]) (str [Char.ofNat 0x10FC00]) :=
  reads rfl rfl
example : Reads r#""\uDBFF\uDFFF""# (.string [0xDBFF, 0xDFFF]) (str [Char.ofNat 0x10FFFF]) :=
  reads rfl rfl -- the last pair
example : Reads r#""\uD7FF""# (.string [0xD7FF]) (str [Char.ofNat 0xD7FF]) :=
  reads rfl rfl -- just below the surrogates
example : Reads r#""\uE000""# (.string [0xE000]) (str [Char.ofNat 0xE000]) :=
  reads rfl rfl -- just above them
example : Reads r#""\uFFFF""# (.string [0xFFFF]) (str [Char.ofNat 0xFFFF]) :=
  reads rfl rfl

/-! ### Lone surrogates

The text says which surrogate stands there. A policy refuses the text, or replaces each lone surrogate
by U+FFFD; the policy for repeated names is irrelevant to these texts. -/

example : Says r#""\uD800""# (.string [0xD800]) := says rfl
example : Under ⟨.reject, .keepLast⟩ r#""\uD800""# none := under rfl
example : Under ⟨.replace, .reject⟩ r#""\uD800""# (some (str ['\uFFFD'])) := under rfl

example : Says r#""\uDC00""# (.string [0xDC00]) := says rfl
example : Under ⟨.reject, .keepLast⟩ r#""\uDC00""# none := under rfl
example : Under ⟨.replace, .reject⟩ r#""\uDC00""# (some (str ['\uFFFD'])) := under rfl

-- The example of §8.2, and the last high and the last low surrogate.
example : Says r#""\uDEAD""# (.string [0xDEAD]) := says rfl
example : Under .strict r#""\uDEAD""# none := under rfl
example : Says r#""\uDBFF""# (.string [0xDBFF]) := says rfl
example : Under .strict r#""\uDBFF""# none := under rfl
example : Says r#""\uDFFF""# (.string [0xDFFF]) := says rfl
example : Under .strict r#""\uDFFF""# none := under rfl

-- Two surrogates in the wrong order are two lone ones.
example : Says r#""\uDC00\uD800""# (.string [0xDC00, 0xD800]) := says rfl
example : Under .strict r#""\uDC00\uD800""# none := under rfl
example : Under ⟨.replace, .reject⟩ r#""\uDC00\uD800""# (some (str ['\uFFFD', '\uFFFD'])) := under rfl

-- A high surrogate before a pair is alone; the pair remains a pair.
example : Says r#""\uD800\uD834\uDD1E""# (.string [0xD800, 0xD834, 0xDD1E]) := says rfl
example : Under ⟨.replace, .reject⟩ r#""\uD800\uD834\uDD1E""#
    (some (str ['\uFFFD', Char.ofNat 0x1D11E])) :=
  have h : LoneSurrogates.replace.apply [0xD800, 0xD834, 0xDD1E] =
      some ['\uFFFD', Char.ofNat 0x1D11E] := by decide
  under_of_says (says rfl) (Content.value?_string_iff.mpr ⟨_, h, rfl⟩)

-- Nor does a high surrogate form a pair with an escape or a character that is not a low surrogate, not
-- even with a supplementary character, whose own code units are a pair.
example : Says r#""\uD888\u1234""# (.string [0xD888, 0x1234]) := says rfl
example : Says r#""\uD888ሴ""# (.string [0xD888, 0x1234]) := says rfl
example : Under .strict r#""\uD888ሴ""# none := under rfl
example : Under ⟨.replace, .reject⟩ r#""\uD888ሴ""# (some (str ['\uFFFD', 'ሴ'])) := under rfl
example : Says r#""\uD834𝄞""# (.string [0xD834, 0xD834, 0xDD1E]) := says rfl
example : Under .strict r#""\uD834𝄞""# none := under rfl
example : Under ⟨.replace, .reject⟩ r#""\uD834𝄞""# (some (str ['\uFFFD', '𝄞'])) :=
  have h : LoneSurrogates.replace.apply [0xD834, 0xD834, 0xDD1E] = some ['\uFFFD', '𝄞'] := by decide
  under_of_says (says rfl) (Content.value?_string_iff.mpr ⟨_, h, rfl⟩)

-- What follows a lone surrogate is read as usual.
example : Says r#""\uD800A\n""# (.string [0xD800, 0x41, 0x0A]) := says rfl
example : Under ⟨.replace, .reject⟩ r#""\uD800A\n""# (some (str ['\uFFFD', 'A', '\n'])) := under rfl

-- The same escape means the same everywhere in a text, and different surrogates remain different.
example : Says r#"["\uD800","\uD800","\uD801"]"#
    (.array [.string [0xD800], .string [0xD800], .string [0xD801]]) := says rfl
-- A lone surrogate is refused at any depth, and in names as well.
example : Under .strict r#"[{"a":["\uD800"]}]"# none := under rfl
example : Under .strict r#"{"\uD800":0}"# none := under rfl

/-! ### The comparison of strings (§8.3)

The two spellings that the RFC gives as an example are equal, code unit by code unit, once the escapes
have been resolved. -/

example : ∀ us vs, StringText r#""a\\b""#.toList us → StringText r#""a\u005Cb""#.toList vs →
    sameUnits us vs = true := by
  have h₁ : StringText r#""a\\b""#.toList (utf16String ['a', '\\', 'b']) :=
    ⟨_, rfl, .unescaped (c := 'a') (by decide) (.escape (c := '\\') (by decide)
      (.unescaped (c := 'b') (by decide) .nil))⟩
  have h₂ : StringText r#""a\u005Cb""#.toList (utf16String ['a', '\\', 'b']) :=
    ⟨_, rfl, .unescaped (c := 'a') (by decide) (.unicode (u := r#"\u005C"#.toList) (n := 0x5C)
      ⟨'0', '0', '5', 'C', rfl, by decide, by decide, by decide, by decide, by decide⟩
      (.unescaped (c := 'b') (by decide) .nil))⟩
  intro us vs hu hv
  rw [hu.unique h₁, hv.unique h₂]
  exact sameUnits_iff.mpr rfl

example : sameUnits [0x61, 0xD800] [0x61, 0xD800] = true := rfl
example : sameUnits [0x61, 0xD800] [0x61, 0xDC00] = false := rfl
example : sameUnits [0x61] [0x61, 0x61] = false := rfl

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

example : NotJson "01" := notJson rfl -- "Leading zeros are not allowed." (§6)
example : NotJson "-01" := notJson rfl
example : NotJson "+1" := notJson rfl
example : NotJson "1." := notJson rfl
example : NotJson ".5" := notJson rfl
example : NotJson "1e" := notJson rfl
example : NotJson "1e+" := notJson rfl
example : NotJson "-" := notJson rfl
example : NotJson "NaN" := notJson rfl
example : NotJson "-Infinity" := notJson rfl

/-! ## Arrays and objects: order and nesting -/

example : "[1,2,3]" ⟹ arr [num 1 0, num 2 0, num 3 0] := denotes rfl
example : r#"[null,false,0,"",[],{}]"# ⟹
    arr [.null, .bool false, num 0 0, str [], arr [], obj []] := denotes rfl
example : NotJson "[1,]" := notJson rfl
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

The text says all its members, in order. A policy refuses the text or keeps one member for each name. -/

example : Says r#"{"a":1,"a":2}"#
    (.object [([0x61], .number (.mk 1 0)), ([0x61], .number (.mk 2 0))]) := says rfl
example : Under ⟨.reject, .reject⟩ r#"{"a":1,"a":2}"# none := under rfl
example : Under ⟨.reject, .keepFirst⟩ r#"{"a":1,"a":2}"# (some (obj [(['a'], num 1 0)])) := under rfl
example : Under ⟨.reject, .keepLast⟩ r#"{"a":1,"a":2}"# (some (obj [(['a'], num 2 0)])) := under rfl
-- The text contains no surrogate, so the other component of the policy has no effect.
example : Under ⟨.replace, .reject⟩ r#"{"a":1,"a":2}"# none := under rfl
example : Under ⟨.replace, .keepFirst⟩ r#"{"a":1,"a":2}"# (some (obj [(['a'], num 1 0)])) := under rfl
example : Under ⟨.replace, .keepLast⟩ r#"{"a":1,"a":2}"# (some (obj [(['a'], num 2 0)])) := under rfl

-- Three members with one name, among others.
example : Under ⟨.reject, .keepFirst⟩ r#"{"a":1,"b":2,"a":3,"c":4,"a":5}"#
    (some (obj [(['a'], num 1 0), (['b'], num 2 0), (['c'], num 4 0)])) := under rfl
example : Under ⟨.reject, .keepLast⟩ r#"{"a":1,"b":2,"a":3,"c":4,"a":5}"#
    (some (obj [(['b'], num 2 0), (['c'], num 4 0), (['a'], num 5 0)])) := under rfl

example : Under .strict r#"{"a":1,"a":1}"# none := under rfl -- refused even with equal values
example : Under .strict r#"{"a":1,"\u0061":2}"# none := under rfl -- and however the names are spelt
-- A supplementary character may be spelt as it is or by the escapes of its pair: it is one name.
example : Says r#"{"𝄞":1,"\uD834\uDD1E":2}"#
    (.object [([0xD834, 0xDD1E], .number (.mk 1 0)), ([0xD834, 0xDD1E], .number (.mk 2 0))]) := says rfl
example : Under .strict r#"{"𝄞":1,"\uD834\uDD1E":2}"# none := under rfl
example : Under ⟨.reject, .keepLast⟩ r#"{"𝄞":1,"\uD834\uDD1E":2}"#
    (some (obj [(['𝄞'], num 2 0)])) := under rfl
example : Under .strict r#"[{"b":{"a":1,"a":2}}]"# none := under rfl -- at any depth
example : Under ⟨.reject, .keepLast⟩ r#"[{"b":{"a":1,"a":2}}]"#
    (some (arr [obj [(['b'], obj [(['a'], num 2 0)])]])) := under rfl

-- A content is refused when any part of it is, also when that part would not have been kept.
example : Under ⟨.reject, .keepLast⟩ r#"{"a":"\uD800","a":1}"# none := under rfl
example : Under ⟨.reject, .keepFirst⟩ r#"{"a":1,"a":"\uD800"}"# none := under rfl
example : Under .strict r#"{"a":{"b":1,"b":2},"a":1}"# none := under rfl
example : Under ⟨.replace, .keepLast⟩ r#"{"a":"\uD800","a":1}"# (some (obj [(['a'], num 1 0)])) :=
  under rfl

-- As an element of `Value`, an object with a repeated name is equivalent to its first member alone (see
-- the docstring of `Value.Equiv`), which is why `Equiv` is meant for values with distinct names. No
-- text has such a value.
example : Value.Equiv (obj [(['a'], num 1 0), (['a'], num 2 0)]) (obj [(['a'], num 1 0)]) := by
  have e (k : List Char) : Value.lookup [(['a'], num 1 0), (['a'], num 2 0)] k =
      Value.lookup [(['a'], num 1 0)] k := by
    by_cases h : ['a'] = k <;> simp [Value.lookup, h]
  refine .object (fun k => by rw [e]) (fun k v v' h h' => ?_)
  rw [e, h'] at h
  cases h
  exact .refl _

/-! ### Names that differ in the text and are equal after replacement

The names `\uD800` and `\uDC00` are different, code unit by code unit. Once each is replaced by U+FFFD
they are equal, and the policy for repeated names decides: a member is lost, or the text is refused,
although no name is repeated in it. -/

example : Says r#"{"\uD800":1,"\uDC00":2}"#
    (.object [([0xD800], .number (.mk 1 0)), ([0xDC00], .number (.mk 2 0))]) := says rfl
example : Under ⟨.reject, .reject⟩ r#"{"\uD800":1,"\uDC00":2}"# none := under rfl
example : Under ⟨.reject, .keepFirst⟩ r#"{"\uD800":1,"\uDC00":2}"# none := under rfl
example : Under ⟨.reject, .keepLast⟩ r#"{"\uD800":1,"\uDC00":2}"# none := under rfl
example : Under ⟨.replace, .reject⟩ r#"{"\uD800":1,"\uDC00":2}"# none := under rfl
example : Under ⟨.replace, .keepFirst⟩ r#"{"\uD800":1,"\uDC00":2}"#
    (some (obj [(['\uFFFD'], num 1 0)])) := under rfl
example : Under ⟨.replace, .keepLast⟩ r#"{"\uD800":1,"\uDC00":2}"#
    (some (obj [(['\uFFFD'], num 2 0)])) := under rfl

-- A lone surrogate may also meet a U+FFFD that stands in the text.
example : Under ⟨.replace, .reject⟩ r#"{"\uFFFD":1,"\uD800":2}"# none := under rfl
example : Under ⟨.replace, .keepLast⟩ r#"{"\uFFFD":1,"\uD800":2}"#
    (some (obj [(['\uFFFD'], num 2 0)])) := under rfl

-- But it never becomes any other character: no policy reads the second name below as `role`.
example : Says r#"{"role":"user","\uDC00ole":"admin"}"#
    (.object [(utf16String "role".toList, .string (utf16String "user".toList)),
      (0xDC00 :: utf16String "ole".toList, .string (utf16String "admin".toList))]) := says rfl
example : Under ⟨.reject, .keepLast⟩ r#"{"role":"user","\uDC00ole":"admin"}"# none := under rfl
example : Under ⟨.replace, .reject⟩ r#"{"role":"user","\uDC00ole":"admin"}"#
    (some (obj [("role".toList, str "user".toList), ("\uFFFDole".toList, str "admin".toList)])) :=
  under rfl
example : Under ⟨.replace, .keepLast⟩ r#"{"role":"user","\uDC00ole":"admin"}"#
    (some (obj [("role".toList, str "user".toList), ("\uFFFDole".toList, str "admin".toList)])) :=
  under rfl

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
    (h : (evaluate .strict NumberLimits.none text.toList).any (same · v) = true) : text ⟹ v := by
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
