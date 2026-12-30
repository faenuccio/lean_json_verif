# Coverage of RFC 7396

This table lists every statement of sections 1 to 5 and appendix A of [RFC 7396](https://www.rfc-editor.org/rfc/rfc7396.txt)
(Request for Comments 7396, "JSON Merge Patch") that prescribes something or gives a meaning to something, and says where
the package `JsonSpec` formalises it, or that it does not. Section 6 lists references. It is meant for a reader who wishes
to know what a theorem stated in terms of `JsonSpec.Rfc7396` does, and does not, entail. RFC 7396 obsoletes RFC 7386, and
has no reported errata.

The quotations are verbatim, with the line breaks of the RFC removed; `[…]` marks an omission in the middle; a quotation
may begin or end within a sentence. Lean names are in the namespace `JsonSpec`. The definitions are in `Spec/Rfc7396.lean`,
the proofs in `Proofs/Rfc7396.lean`, and the examples in `Tests/Rfc7396.lean`.

| Status | Meaning |
|---|---|
| **yes** | Formalised, by the definitions or theorems named. |
| **partly** | Formalised in part; the entry says what is missing. |
| **not yet** | It could and should be formalised, and is not. |
| **outside** | Not a property of values, or a matter for an application or for HTTP; the reason is given. |

## What is declared, and what is missing, in summary

* **The order of the members of the result** is left open by the RFC (§2). It is declared: the members of the target keep
  their order, a member that the patch changes stays in its place, and one that it adds comes last, in the order of the
  patch (`Rfc7396.mergePatch_object_eq`). Values are compared up to `Value.Equiv`, which disregards the order.
* **Repeated names** in target or patch: the RFC says that "the result of the MergePatch operation on such objects is not
  defined" (§2). It is declared: `Target[Name]` is the first member with the name, `Target[Name] = …` leaves one member
  with it, in the place of the first, "remove" removes all, and the members of the patch are applied in their order. The
  theorems state their conditions: none for a patch or a target that is no object; distinct names in the patch for the
  result member by member; distinct names at the top of target and patch for the order; distinct names everywhere for
  `Rfc7396.namesDistinct_mergePatch` and `Rfc7396.mergePatch_idem`.
* **The library**: `Json.mergePatch` gives exactly the value of `Rfc7396.mergePatch`, the order of the members included, with
  no condition (`JsonLib.Guarantee.merge_patch_rfc7396`, in `json_lib_verif/ChallengeLib.lean`). The names of a tree are
  distinct, so the choices for repeated names never come into play. It does not deviate from the RFC. The column Library
  says this row by row.
* **The media type** (§4) and **HTTP PATCH** (§1, §5) are outside: they are not properties of values.

## Section 1: Introduction

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| "This specification defines the JSON merge patch document format, processing rules, and associated MIME media type identifier." | partly | The processing rules: `Rfc7396.mergePatch`. The format is any JSON value (§2), here a `Value`. The media type is §4, outside. | `Json.mergePatch`, equal to `Rfc7396.mergePatch` (`merge_patch_rfc7396`). |
| "The merge patch format is primarily intended for use with the HTTP PATCH method [RFC5789] as a means of describing a set of modifications to a target resource's content." | outside | An intention, and a matter of HTTP. | — |
| "A JSON merge patch document describes changes to be made to a target JSON document using a syntax that closely mimics the document being modified." | yes | Patch and target are both `Value`s; the patch names the members to change. | Patch and target are both trees, `Json`. |
| "Recipients of a merge patch document determine the exact set of changes being requested by comparing the content of the provided patch against the current content of the target document." | yes | `Rfc7396.mergePatch` takes both. | `target.mergePatch patch` takes both. |
| "If the provided merge patch contains members that do not appear within the target, those members are added." | yes | `Rfc7396.lookup_mergePatch`: for a name of the patch with a value other than `null` the result has the merge of that value into undefined, which is the value itself unless it is an object, whose `null` members are then dropped (`Rfc7396.mergePatch_not_object`, `Tests.Rfc7396.a15`). | By `merge_patch_rfc7396`; also `merge_patch`. |
| "If the target does contain the member, the value is replaced." | yes | `Rfc7396.lookup_mergePatch`: replaced by the merge of the value of the patch into it, as §2 says; a value that is no object replaces outright (`Rfc7396.mergePatch_not_object`). | By `merge_patch_rfc7396`; also `merge_patch`. |
| "Null values in the merge patch are given special meaning to indicate the removal of existing values in the target." | yes | `Rfc7396.lookup_mergePatch`: a member of the patch with the value `null` leaves no member of that name. | By `merge_patch_rfc7396`; also `merge_patch`. |
| The example of a target, the patch `{"a":"z","c":{"f":null}}`, and "the value of the "a" member is replaced with "z" and "f" is removed, leaving the remaining content untouched." | yes | `Tests.Rfc7396.introduction`, with the result `{"a": "z", "c": {"d": "e"}}`. | By `merge_patch_rfc7396`. |
| "This design means that merge patch documents are suitable for describing modifications to JSON documents that primarily use objects for their structure and do not make use of explicit null values." | yes | A patch cannot set a member that it names to `null`: `Rfc7396.lookup_mergePatch_ne_null`. A `null` that the target has and the patch does not name stays (`Tests.Rfc7396.a13`). | By `merge_patch_rfc7396`. |
| "The merge patch format is not appropriate for all JSON syntaxes." | outside | Advice. | — |

## Section 2: Processing Merge Patch Documents

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| "JSON merge patch documents describe, by example, a set of changes that are to be made to a target resource." | outside | A description; the changes are what `Rfc7396.mergePatch` does. | — |
| "Recipients of merge patch documents are responsible for comparing the merge patch with the current content of the target resource to determine the specific set of change operations to be applied to the target." | outside | A matter for the recipient; the result is determined by the function below. | — |
| "To apply the merge patch document to a target resource, the system realizes the effect of the following function, described in pseudocode." | yes | `Rfc7396.mergePatch` is the function; a program realizes its effect if it returns its result, up to `Value.Equiv` when it orders members otherwise. | `Json.mergePatch` returns its result exactly, the order of the members included (`merge_patch_rfc7396`). |
| "it takes two arguments: the target resource document and the merge patch document. The Target argument can be any JSON value or undefined. The Patch argument can be any JSON value." | yes | `Rfc7396.mergePatch (target : Option Value) (patch : Value)`; `none` is undefined. | `target.mergePatch patch`, for two trees. The target is a tree, never undefined, at the top; within, the case of the undefined target follows from `merge_patch_rfc7396`. |
| `define MergePatch(Target, Patch):` / `if Patch is an Object:` | yes | `Rfc7396.mergePatch`, the case `.object ps`. | By `merge_patch_rfc7396`. |
| `if Target is not an Object:` / `Target = {} # Ignore the contents and set it to an empty Object` | yes | `Rfc7396.targetMembers`; `Rfc7396.mergePatch_target_not_object`. | By `merge_patch_rfc7396`. |
| `for each Name/Value pair in Patch:` | yes | `Rfc7396.mergeMembers`, through the members of the patch in their order. A name that the patch has twice is applied twice (declared; `Tests.Rfc7396.patch_twice`). | By `merge_patch_rfc7396`. The names of a tree are distinct, so no name is applied twice. |
| `if Value is null:` / `if Name exists in Target:` / `remove the Name/Value pair from Target` | yes | `Rfc7396.isNull`, `Rfc7396.remove`, which removes nothing where the name does not exist. Every member with the name is removed (declared). | By `merge_patch_rfc7396`. The names of a tree are distinct, so at most one member is removed. |
| `else:` / `Target[Name] = MergePatch(Target[Name], Value)` | yes | `Rfc7396.assign` and `Value.lookup`. `Target[Name]` of a name that the target does not have is undefined, `none`. Of a name that it has twice it is the first, and the assignment leaves one member (declared; `Tests.Rfc7396.target_twice`). | By `merge_patch_rfc7396`. The names of a tree are distinct, so `Target[Name]` is the only member with the name. |
| `return Target` | yes | `.object (Rfc7396.mergeMembers …)`. | By `merge_patch_rfc7396`. |
| `else:` / `return Patch` | yes | `Rfc7396.mergePatch_not_object`. | By `merge_patch_rfc7396`; also `merge_patch_replace`. |
| "If the patch is anything other than an object, the result will always be to replace the entire target with the entire patch." | yes | `Rfc7396.mergePatch_not_object`; `Tests.Rfc7396.a09` to `a12`. | `merge_patch_replace`, and `merge_patch_rfc7396`. |
| "Also, it is not possible to patch part of a target that is not an object, such as to replace just some of the values in an array." | yes | `Rfc7396.mergePatch_target_not_object`: the target is then ignored; `Tests.Rfc7396.a08`, `a14`. | By `merge_patch_rfc7396`. |
| "The MergePatch operation is defined to operate at the level of data items, not at the level of textual representation." | yes | It is a function on `Value`, which has no textual features. That a text has a value is RFC 8259 (`HasValue`, `StrictText`). | A function on trees, `Json`, compared through their values, `Json.value`. |
| "There is no expectation that the MergePatch operation will preserve features at the textual-representation level such as white space, member ordering, number precision beyond what is available in the target's implementation, and so forth." | yes | A `Value` has no white space. Numbers are exact (`Decimal`), so nothing is lost. The order of the members is declared (`Rfc7396.mergePatch_object_eq`), and immaterial up to `Value.Equiv`. | The members are in the declared order (`merge_patch_rfc7396`), and numbers are kept as they are. |
| "In addition, even if the target implementation allows multiple name/value pairs with the same name, the result of the MergePatch operation on such objects is not defined." | yes | A choice is declared in `Spec/Rfc7396.lean` (see the summary above), and shown by `Tests.Rfc7396.target_twice`, `target_twice_merged` and `patch_twice`. For values whose names are distinct, as those of texts under every policy, it makes no difference: names stay distinct (`Rfc7396.namesDistinct_mergePatch`). | Does not arise: the names of a tree are distinct (`Names`), whatever the options of the reader. A name that a text repeats is resolved by the reader, as `repeatedNames` says, before the tree exists; merge patch acts on that tree. |
| (Not stated by the RFC.) A patch applied twice gives what it gives once. | yes | `Rfc7396.mergePatch_idem`, where the names of target and patch are distinct. | Follows from `merge_patch_rfc7396` and `Rfc7396.mergePatch_idem`, since the names of trees are distinct. |

## Section 3: Example

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| The example document, the patch that changes "title", adds "phoneNumber", removes "familyName" from "author" and replaces "tags", and "The resulting JSON document" | yes | `Tests.Rfc7396.document`, exactly, the order of the members included: "phoneNumber" comes last, as declared. | Checked in `json_lib_verif/JsonLibVerif/Examples.lean`, and by `merge_patch_rfc7396`. |
| The request line, `Host` and `Content-Type: application/merge-patch+json` | outside | HTTP. | — |

## Section 4: IANA Considerations

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| The registration of the media type `application/merge-patch+json`, with its parameters and contacts. | outside | A registration, not a property of values. | — |
| "Resources that use the "application/merge-patch+json" media type are required to conform to the "application/json" media type and are therefore subject to the same encoding considerations specified in Section 8 of [RFC7159]." | outside | The encoding of a JSON text is RFC 8259 §8 (which has replaced RFC 7159), formalised in `Spec/Bytes.lean`; the media type is not. | — |

## Section 5: Security Considerations

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| "The "application/merge-patch+json" media type allows user agents to indicate their intention for the server to determine the specific set of change operations to be applied to a target resource." | outside | HTTP. | — |
| "it is the server's responsibility to determine the appropriateness of any given change as well as the user agent's authorization to request such changes." | outside | A matter for servers. | — |
| "How such determinations are made is considered out of the scope of this specification." | outside | Outside the RFC itself. | — |
| "All of the security considerations discussed in Section 5 of [RFC5789] apply to all uses of the HTTP PATCH method with the "application/merge-patch+json" media type." | outside | HTTP. | — |

## Appendix A: Example Test Cases

| RFC 7396 | Status | Where, or why not | Library |
|---|---|---|---|
| The fifteen rows of the table, each an original, a patch and a result | yes | `Tests.Rfc7396.a01` to `a15`, one theorem per row in the order of the table, from the JSON texts to the value of the result, exactly, the order of the members included. | Checked in `json_lib_verif/JsonLibVerif/Examples.lean`, and by `merge_patch_rfc7396`. |
