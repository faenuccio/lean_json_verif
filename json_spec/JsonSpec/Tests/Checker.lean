/-
# The checker on particular texts

Small texts on which the checker of `JsonSpec.Checker.Decide` is run at compile time. The corpus
(`JsonSpec.Tests`) tests far more; these examples show at a glance what the functions return.
-/
module

public import JsonSpec.Proofs.Texts

@[expose] public section

namespace JsonSpec

/-! ## The functions `check` and `evaluate`

The texts are checked by kernel reduction (`rfl`, `decide`), which also confirms
that the checker reduces without well-founded recursion. -/

example : check NumberLimits.none "[1, 2]".toList =
    some (.array [.number (.mk 1 0), .number (.mk 2 0)]) := by rfl
example : check NumberLimits.none " true ".toList = some (.bool true) := by rfl
example : check NumberLimits.none "null".toList = some .null := by rfl
example : check NumberLimits.none "-1.50e-3".toList = some (.number (.mk (-15) (-4))) := by rfl
example : check NumberLimits.none "1.5e1".toList = some (.number (.mk 15 0)) := by rfl
example : check NumberLimits.none "1E+3".toList = some (.number (.mk 1 3)) := by rfl
example : check NumberLimits.none "-0".toList = some (.number (.mk 0 0)) := by rfl
example : check NumberLimits.none "\"a\\\"b\\n\\u0041\"".toList =
    some (.string (utf16String ['a', '"', 'b', '\n', 'A'])) := by rfl
example : check NumberLimits.none "\"\\uD834\\uDD1E\"".toList = some (.string (utf16 '𝄞')) := by rfl
example : check NumberLimits.none "\"\\uD800A\"".toList = some (.string [0xD800, 0x41]) := by rfl
example : check NumberLimits.none "\"\\uDEAD\"".toList = some (.string [0xDEAD]) := by rfl
example : check NumberLimits.none "{\"a\":1,\"a\":2}".toList =
    some (.object [([0x61], .number (.mk 1 0)), ([0x61], .number (.mk 2 0))]) := by rfl
example : check NumberLimits.none " { \"a\" : [ ] , \"b\" : { } } ".toList =
    some (.object [([0x61], .array []), ([0x62], .object [])]) := by rfl
example : evaluate ⟨.replace, .keepLast⟩ NumberLimits.none "{\"a\":\"\\uDEAD\",\"a\":2}".toList =
    some (.object [(['a'], .number (.mk 2 0))]) := by rfl
example : evaluate .strict NumberLimits.none "{\"a\":1,\"a\":2}".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1.5e2".toList = some (.number (.mk 15 1)) := by rfl
example : check ⟨some 2, some 1⟩ "1.5e3".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1.55".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1e-99".toList = some (.number (.mk 1 (-99))) := by rfl

-- Rejected texts.
example : check NumberLimits.none "".toList = none := by rfl
example : check NumberLimits.none "01".toList = none := by rfl
example : check NumberLimits.none "-".toList = none := by rfl
example : check NumberLimits.none "1.".toList = none := by rfl
example : check NumberLimits.none "1e".toList = none := by rfl
example : check NumberLimits.none ".5".toList = none := by rfl
example : check NumberLimits.none "+1".toList = none := by rfl
example : check NumberLimits.none "[1,]".toList = none := by rfl
example : check NumberLimits.none "[,1]".toList = none := by rfl
example : check NumberLimits.none "[1 2]".toList = none := by rfl
example : check NumberLimits.none "{\"a\" 1}".toList = none := by rfl
example : check NumberLimits.none "{\"a\":}".toList = none := by rfl
example : check NumberLimits.none "{a:1}".toList = none := by rfl
example : check NumberLimits.none "truex".toList = none := by rfl
example : check NumberLimits.none "\"\\u12\"".toList = none := by rfl
example : check NumberLimits.none "\"\\x\"".toList = none := by rfl
example : check NumberLimits.none "\"a".toList = none := by rfl
example : check NumberLimits.none "\"\t\"".toList = none := by rfl
example : check NumberLimits.none "[".toList = none := by rfl
example : check NumberLimits.none "1 1".toList = none := by rfl

example : (check NumberLimits.none "[[[[[[[[[[1]]]]]]]]]]".toList).isSome = true := by decide
example : (check NumberLimits.none "[[[[[[[[[[1]]]]]]]]]".toList).isSome = false := by decide

/-! ## The decision procedure

Texts certified or refuted by `decide`. -/

example : IsJsonText "[1, 2]".toList := by decide
example : IsJsonText " {\"a\" : [true, null, -1.5e3], \"b\" : \"x\\ny\"} ".toList := by
  decide
example : ¬ IsJsonText "[1,]".toList := by decide
example : ¬ IsJsonText "".toList := by decide
example : ¬ IsJsonText "truex".toList := by decide
example : ¬ IsJsonText "01".toList := by decide
example : IsJsonText "{\"a\":1,\"a\":2}".toList := by decide
example : ¬ ∃ v, StrictText "{\"a\":1,\"a\":2}".toList v := by decide
example : ∃ v, StrictText "{\"a\":1,\"b\":2}".toList v := by decide
example : IsJsonText "\"\\uDEAD\"".toList := by decide
example : ¬ ∃ v, StrictText "\"\\uDEAD\"".toList v := by decide
example : ¬ IsJsonTextWithin ⟨some 2, some 1⟩ "1.55".toList := by decide
example : IsJsonTextWithin ⟨some 2, some 1⟩ "1.5".toList := by decide

end JsonSpec
