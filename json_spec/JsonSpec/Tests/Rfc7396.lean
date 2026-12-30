/-
# JSON Merge Patch: the examples of RFC 7396

The examples of RFC 7396, proved by evaluating the reference checker (`JsonSpec.Checker.Decide`) and `Rfc7396.mergePatch` in
the kernel. The examples are Code Components of RFC 7396, Copyright (c) 2014 IETF Trust and the persons identified as the
document authors, used under the Revised BSD License of the IETF Trust Legal Provisions
(https://trustee.ietf.org/license-info); see `LICENSES/IETF-Revised-BSD.txt`.

Each line `Example t p r` below states: the JSON texts `t`, `p` and `r` have values under the strict policy (no lone
surrogate, no repeated name), and the merge patch of the value of `p` applied to the value of `t` is the value of `r`,
exactly, the order of the members included. The order of the results of the RFC is the order declared in
`JsonSpec.Spec.Rfc7396`: the members of the target first, then those that the patch adds.

* §1: the example of the introduction, whose result the RFC describes in words.
* §3: the example of a document, a patch and the resulting document.
* Appendix A: every row of the table "Example Test Cases".
* The choices that the RFC leaves open, on objects in which a name is repeated, which have no strict value and are stated
  as values here.

RFC 7396 has no reported errata.
-/
module

public import JsonSpec.Spec.Rfc7396
public import JsonSpec.Proofs.Texts

@[expose] public section

namespace JsonSpec.Tests.Rfc7396

open JsonSpec.Rfc7396

/-- The value of the JSON text `s` under the strict policy, if it has one. -/
def valueOf (s : String) : Option Value := (check NumberLimits.none s.toList).bind (Content.value? .strict)

/-- The JSON texts `target`, `patch` and `result` have strict values, and `patch` applied to `target` gives `result`. -/
def Example (target patch result : String) : Prop :=
  ∃ t p r, StrictText target.toList t ∧ StrictText patch.toList p ∧ StrictText result.toList r ∧
    mergePatch (some t) p = r

theorem strictText_of {s : String} {v : Value} (h : valueOf s = some v) : StrictText s.toList v := by
  obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨c, check_iff.mp hc, hv⟩

theorem example_of {target patch result : String}
    (h : (valueOf target).isSome ∧ (valueOf patch).isSome ∧ (valueOf result).isSome)
    (he : (valueOf target).bind (fun t => (valueOf patch).map (mergePatch (some t))) = valueOf result) :
    Example target patch result := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h.2.1
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h.2.2
  rw [ht, hp, hr] at he
  exact ⟨t, p, r, strictText_of ht, strictText_of hp, strictText_of hr, Option.some.inj he⟩

set_option maxRecDepth 100000

/-! ## §1 -/

/-- "Changing the value of "a" and removing "f" […] the value of the "a" member is replaced with "z" and "f" is removed,
leaving the remaining content untouched." -/
theorem introduction : Example r#"{
     "a": "b",
     "c": {
       "d": "e",
       "f": "g"
     }
   }"# r#"{
     "a":"z",
     "c": {
       "f": null
     }
   }"# r#"{"a": "z", "c": {"d": "e"}}"# := example_of ⟨rfl, rfl, rfl⟩ rfl

/-! ## §3 -/

/-- Change the value of "title", add "phoneNumber", remove "familyName" from "author", and replace "tags". -/
theorem document : Example r#"{
     "title": "Goodbye!",
     "author" : {
       "givenName" : "John",
       "familyName" : "Doe"
     },
     "tags":[ "example", "sample" ],
     "content": "This will be unchanged"
   }"# r#"{
     "title": "Hello!",
     "phoneNumber": "+01-123-456-7890",
     "author": {
       "familyName": null
     },
     "tags": [ "example" ]
   }"# r#"{
     "title": "Hello!",
     "author" : {
       "givenName" : "John"
     },
     "tags": [ "example" ],
     "content": "This will be unchanged",
     "phoneNumber": "+01-123-456-7890"
   }"# := example_of ⟨rfl, rfl, rfl⟩ rfl

/-! ## Appendix A: Example Test Cases -/

theorem a01 : Example r#"{"a":"b"}"# r#"{"a":"c"}"# r#"{"a":"c"}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a02 : Example r#"{"a":"b"}"# r#"{"b":"c"}"# r#"{"a":"b",
                                    "b":"c"}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a03 : Example r#"{"a":"b"}"# r#"{"a":null}"# r#"{}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a04 : Example r#"{"a":"b",
    "b":"c"}"# r#"{"a":null}"# r#"{"b":"c"}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a05 : Example r#"{"a":["b"]}"# r#"{"a":"c"}"# r#"{"a":"c"}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a06 : Example r#"{"a":"c"}"# r#"{"a":["b"]}"# r#"{"a":["b"]}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a07 : Example r#"{"a": {
     "b": "c"}
   }"# r#"{"a": {
                     "b": "d",
                     "c": null}
                   }"# r#"{"a": {
                                     "b": "d"
                                   }
                                 }"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a08 : Example r#"{"a": [
     {"b":"c"}
    ]
   }"# r#"{"a": [1]}"# r#"{"a": [1]}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a09 : Example r#"["a","b"]"# r#"["c","d"]"# r#"["c","d"]"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a10 : Example r#"{"a":"b"}"# r#"["c"]"# r#"["c"]"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a11 : Example r#"{"a":"foo"}"# r#"null"# r#"null"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a12 : Example r#"{"a":"foo"}"# r#""bar""# r#""bar""# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a13 : Example r#"{"e":null}"# r#"{"a":1}"# r#"{"e":null,
                                    "a":1}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a14 : Example r#"[1,2]"# r#"{"a":"b",
                    "c":null}"# r#"{"a":"b"}"# := example_of ⟨rfl, rfl, rfl⟩ rfl
theorem a15 : Example r#"{}"# r#"{"a":
                    {"bb":
                     {"ccc":
                      null}}}"# r#"{"a":
                                     {"bb":
                                      {}}}"# := example_of ⟨rfl, rfl, rfl⟩ rfl

/-! ## The choices that the RFC leaves open

"even if the target implementation allows multiple name/value pairs with the same name, the result of the MergePatch
operation on such objects is not defined" (§2). The choices declared in `JsonSpec.Spec.Rfc7396`, on values. -/

/-- A number that does not end in the digit 0, or zero. -/
def num (n : Nat) (h : (n : Int) % 10 ≠ 0 ∨ (n : Int) = 0 ∧ (0 : Int) = 0 := by decide) : Value := .number ⟨n, 0, h⟩

/-- An object, with names given as strings. -/
def obj (ms : List (String × Value)) : Value := .object (ms.map fun m => (m.1.toList, m.2))

/-- A name that the target has twice: `Target[Name] = …` leaves one member, in the place of the first, and "remove" removes
both. -/
theorem target_twice :
    mergePatch (some (obj [("a", num 1), ("b", num 2), ("a", num 3)])) (obj [("a", num 4)]) =
      obj [("a", num 4), ("b", num 2)] ∧
    mergePatch (some (obj [("a", num 1), ("b", num 2), ("a", num 3)])) (obj [("a", .null)]) = obj [("b", num 2)] :=
  ⟨rfl, rfl⟩

/-- `Target[Name]` is the first member with the name: merged into, the second is dropped. -/
theorem target_twice_merged :
    mergePatch (some (obj [("a", obj [("x", num 1)]), ("a", obj [("y", num 2)])])) (obj [("a", obj [("z", num 3)])]) =
      obj [("a", obj [("x", num 1), ("z", num 3)])] := by unfold obj; rfl

/-- A name that the patch has twice: each member is applied in turn, as the loop says. -/
theorem patch_twice :
    mergePatch (some (obj [])) (obj [("a", obj [("b", num 1)]), ("a", obj [("c", num 2)])]) =
      obj [("a", obj [("b", num 1), ("c", num 2)])] ∧
    mergePatch (some (obj [("a", num 0)])) (obj [("a", num 1), ("a", .null)]) = obj [] :=
  ⟨rfl, rfl⟩

/-- An undefined target, as `Target[Name]` is for a name that the target does not have: like `null`, it is no object. -/
theorem undefined_target : mergePatch none (obj [("a", .null), ("b", num 1)]) = obj [("b", num 1)] ∧
    mergePatch none (num 1) = num 1 :=
  ⟨rfl, rfl⟩

end JsonSpec.Tests.Rfc7396
