/-
# JSON Pointer: the examples of RFC 6901

The examples of §5 of RFC 6901, and a few more for the cases that the RFC describes in words. The examples are Code
Components of RFC 6901, Copyright (c) 2013 IETF Trust and the persons identified as the document authors, used under the
Revised BSD License of the IETF Trust Legal Provisions (https://trustee.ietf.org/license-info); see
`LICENSES/IETF-Revised-BSD.txt`.

§5 gives a JSON document and twelve JSON strings, each with the value to which the pointer that it says evaluates. Each
line `Example s ts r` below states: the JSON text `s` (a JSON string, as in the RFC, with the escapes of JSON) says the
pointer whose decoded tokens are `ts`, and that pointer refers in the document to what the JSON text `r` says. Each is
proved by evaluating the reference checker (`JsonSpec.Checker.Decide`) and `Rfc6901.evaluate` in the kernel.

The examples of §6 are the same pointers in URI fragments, percent-encoded. Percent-encoding is not formalised.

Two errata of RFC 6901 are reported, neither verified, both about the strings `"/i\\j"` and `"/k\"l"` of §5. Erratum
8314 says that they "are no longer valid JSON Strings" under RFC 8259. They are: `i_and_k_are_json_strings` below. Each
says the pointer with one token, `i\j` and `k"l`, which name the members `"i\\j"` and `"k\"l"` of the document.
-/
module

public import JsonSpec.Proofs.Rfc6901
public import JsonSpec.Proofs.Texts

@[expose] public section

namespace JsonSpec.Tests.Rfc6901

open JsonSpec.Rfc6901

/-- The document of §5. -/
def document : String := r#"{
      "foo": ["bar", "baz"],
      "": 0,
      "a/b": 1,
      "c%d": 2,
      "e^f": 3,
      "g|h": 4,
      "i\\j": 5,
      "k\"l": 6,
      " ": 7,
      "m~n": 8
   }"#

/-- The JSON text `s` says the pointer with the tokens `ts`, which refers in `document` to what the JSON text `r`
says. -/
def Example (s : String) (ts : List String) (r : String) : Prop :=
  ∃ d c, JsonText s.toList (.string (utf16String (text (ts.map String.toList)))) ∧ JsonText document.toList d ∧
    JsonText r.toList c ∧ PointerRefers .fail (text (ts.map String.toList)) d (.value c)

theorem example_of {s r : String} {ts : List String} {d c : Content}
    (hs : check NumberLimits.none s.toList = some (.string (utf16String (text (ts.map String.toList)))))
    (hd : check NumberLimits.none document.toList = some d) (hr : check NumberLimits.none r.toList = some c)
    (he : Rfc6901.evaluate .fail d (ts.map String.toList) = .value c) : Example s ts r :=
  ⟨d, c, check_iff.mp hs, check_iff.mp hd, check_iff.mp hr, _, JsonPointer.text _, Rfc6901.evaluate_iff.mp he⟩

set_option maxRecDepth 100000

/-- What the document of §5 says. -/
def documentContent : Content := (check NumberLimits.none document.toList).getD .null

theorem document_says : JsonText document.toList documentContent := check_iff.mp rfl

/-! ## The examples of §5 -/

theorem whole : Example r#""""# [] document := example_of rfl rfl rfl rfl
theorem foo : Example r#""/foo""# ["foo"] r#"["bar", "baz"]"# := example_of rfl rfl rfl rfl
theorem foo_0 : Example r#""/foo/0""# ["foo", "0"] r#""bar""# :=
  example_of rfl rfl rfl rfl
theorem empty : Example r#""/""# [""] "0" := example_of rfl rfl rfl rfl
theorem a_b : Example r#""/a~1b""# ["a/b"] "1" := example_of rfl rfl rfl rfl
theorem c_d : Example r#""/c%d""# ["c%d"] "2" := example_of rfl rfl rfl rfl
theorem e_f : Example r#""/e^f""# ["e^f"] "3" := example_of rfl rfl rfl rfl
theorem g_h : Example r#""/g|h""# ["g|h"] "4" := example_of rfl rfl rfl rfl
theorem i_j : Example r#""/i\\j""# ["i\\j"] "5" := example_of rfl rfl rfl rfl
theorem k_l : Example r#""/k\"l""# ["k\"l"] "6" := example_of rfl rfl rfl rfl
theorem space : Example r#""/ ""# [" "] "7" := example_of rfl rfl rfl rfl
theorem m_n : Example r#""/m~0n""# ["m~n"] "8" := example_of rfl rfl rfl rfl

/-- Against erratum 8314: the strings `"/i\\j"` and `"/k\"l"` of §5 are JSON texts by RFC 8259. -/
theorem i_and_k_are_json_strings : IsJsonText r#""/i\\j""#.toList ∧ IsJsonText r#""/k\"l""#.toList :=
  ⟨⟨_, check_iff.mp rfl⟩, ⟨_, check_iff.mp rfl⟩⟩

/-! ## The cases that the RFC describes in words -/

/-- "the string '~01' correctly becomes '~1' after transformation" (§4), and not `/`. -/
theorem decode_tilde01 : decode "~01".toList = "~1".toList := by
  rw [show "~01".toList = encode "~1".toList from rfl, decode_encode]

/-- The same in the grammar: `/~01` is the pointer with the one token `~1`. -/
theorem tilde01 : JsonPointer "/~01".toList ["~1".toList] := jsonPointer_iff.mpr rfl

/-- "-" refers to "the (nonexistent) member after the last array element" (§4). -/
theorem dash : Evaluates .fail documentContent ["foo".toList, "-".toList] .nonexistent :=
  Rfc6901.evaluate_iff.mp rfl

/-- An index without a zero in front: `/foo/01` refers to nothing, nor does `/foo/2`, beyond the last element. -/
theorem leading_zero : Evaluates .fail documentContent ["foo".toList, "01".toList] .nonexistent ∧
    Evaluates .fail documentContent ["foo".toList, "2".toList] .nonexistent :=
  ⟨Rfc6901.evaluate_iff.mp rfl, Rfc6901.evaluate_iff.mp rfl⟩

/-- An object with a name that is not unique. -/
def twice : Content := (check NumberLimits.none r#"{"a": 1, "a": 2}"#.toList).getD .null

theorem twice_says : JsonText r#"{"a": 1, "a": 2}"#.toList twice := check_iff.mp rfl

/-- A name that is not unique: evaluation fails, as the RFC says; the other two choices take the first or the last. -/
theorem nonUnique : Evaluates .fail twice ["a".toList] .nonUnique ∧
    Evaluates .first twice ["a".toList] (.value (.number ⟨1, 0, by decide⟩)) ∧
    Evaluates .last twice ["a".toList] (.value (.number ⟨2, 0, by decide⟩)) :=
  ⟨Rfc6901.evaluate_iff.mp rfl, Rfc6901.evaluate_iff.mp rfl, Rfc6901.evaluate_iff.mp rfl⟩

/-- "Note that JSON pointers can contain the NUL (Unicode U+0000) character." (§8) -/
theorem nul : JsonPointer ['/', '\x00'] [['\x00']] := jsonPointer_iff.mpr rfl

/-- A text that does not begin with `/`, and is not empty, is no pointer. -/
theorem not_slash : ¬ IsJsonPointer "a".toList := by
  rintro ⟨ts, h⟩
  rcases text_head ts with e | ⟨r, e⟩ <;> rw [← jsonPointer_iff.mp h] at e <;> cases e

end JsonSpec.Tests.Rfc6901
