/-
# JSON Merge Patch (RFC 7396)

RFC 7396 (Request for Comments 7396, "JSON Merge Patch") "defines the JSON merge patch format and processing rules"
(Abstract). A merge patch is a JSON value that describes changes to another, the target. §2 says what the result is, by a
function in pseudocode, `MergePatch`. This file transcribes that function, line by line, as `Rfc7396.mergePatch`, on values
(`JsonSpec.Spec.Value`), with the RFC quoted beside each line. It is the text to compare with the RFC. It does not depend on
any implementation.

The pseudocode quoted here is a Code Component of RFC 7396. Copyright (c) 2014 IETF Trust and the persons identified as the
document authors. All rights reserved. Redistribution and use in source and binary forms, with or without modification, is
permitted pursuant to, and subject to the license terms contained in, the Revised BSD License set forth in Section 4.c of the
IETF Trust's Legal Provisions Relating to IETF Documents (https://trustee.ietf.org/license-info), which in their version of
2014 named it the Simplified BSD License; the text is in `LICENSES/IETF-Revised-BSD.txt` at the root of the repository.

The pseudocode of §2:

    define MergePatch(Target, Patch):
      if Patch is an Object:
        if Target is not an Object:
          Target = {} # Ignore the contents and set it to an empty Object
        for each Name/Value pair in Patch:
          if Value is null:
            if Name exists in Target:
              remove the Name/Value pair from Target
          else:
            Target[Name] = MergePatch(Target[Name], Value)
        return Target
      else:
        return Patch

**How to read it.** "The Target argument can be any JSON value or undefined. The Patch argument can be any JSON value."
(§2) So the target is an `Option Value`, where `none` is "undefined", and the patch a `Value`. Undefined occurs in the
pseudocode as `Target[Name]` for a name that the target does not have; it is not an object, so it is replaced by `{}` when
the patch is an object, and ignored otherwise. The loop "for each Name/Value pair in Patch" is `mergeMembers`, which goes
through the members of the patch in their order, and changes the members of the target one after the other. `remove` and
`assign` are the two changes, "remove the Name/Value pair from Target" and "Target[Name] = …"; `Target[Name]` is
`Value.lookup` (`JsonSpec.Spec.Value`).

**What the RFC leaves open, and what is declared here.** The RFC says that the operation is "defined to operate at the level
of data items, not at the level of textual representation. There is no expectation that the MergePatch operation will
preserve features at the textual-representation level such as white space, member ordering, number precision beyond what is
available in the target's implementation, and so forth. In addition, even if the target implementation allows multiple
name/value pairs with the same name, the result of the MergePatch operation on such objects is not defined." (§2) A value
here has no white space, and its numbers are exact (`JsonSpec.Decimal`). The rest is declared:

* *The order of the members of the result.* The members of the target keep their order. A member that the patch changes stays
  in its place, and a member that the patch adds comes last, in the order of the patch. Values are compared up to
  `Value.Equiv`, which disregards the order; a program that orders the members otherwise is right up to `Value.Equiv`.
* *A name that the target has more than once.* `Target[Name]` is the first member with the name, as `Value.lookup` finds it
  and as `Value.Equiv` sees the object. `Target[Name] = …` leaves exactly one member with the name, in the place of the
  first, and removes the others; "remove the Name/Value pair" removes every member with the name. So a name that the patch
  mentions occurs at most once in the result.
* *A name that the patch has more than once.* Each member is applied, in the order of the patch, as the loop "for each
  Name/Value pair in Patch" says. When the names within every object of target and patch are distinct, as they are in the
  values that texts have (`JsonSpec.Spec.Policy`), these choices make no difference except to the order.

**What is proved about it** (`JsonSpec.Proofs.Rfc7396`): where the names of target and patch are distinct, the result is
the object whose members are those of the target, each removed, merged or kept as the patch says, followed by the members
that the patch adds (`Rfc7396.mergePatch_object_eq`); for a patch whose names are distinct, member by member what the prose
of §1 says (`Rfc7396.lookup_mergePatch`); a patch cannot set a member to `null`
(`Rfc7396.lookup_mergePatch_ne_null`); applying a patch twice gives what applying it once gives (`Rfc7396.mergePatch_idem`);
and names that are distinct stay distinct (`Rfc7396.namesDistinct_mergePatch`).

**What is not here.** §4 registers the media type `application/merge-patch+json`, and §5 is about the security of HTTP
PATCH; neither is a property of values. That a patch and a target are JSON texts, and what values they have, is RFC 8259
(`JsonSpec.Spec.Policy`). `RFC7396-COVERAGE.md` goes through the RFC statement by statement.
-/
module

public import JsonSpec.Spec.Value

@[expose] public section

namespace JsonSpec.Rfc7396

/-- "Value is null". -/
def isNull : Value → Bool
  | .null => true
  | _ => false

/-- "remove the Name/Value pair from Target": every member named `k` is removed, the others stay in their order. If there is
none, "if Name exists in Target" fails, and nothing changes, which is what removing nothing does. -/
def remove (k : List Char) (ms : List (List Char × Value)) : List (List Char × Value) :=
  ms.filter fun m => m.1 ≠ k

/-- "Target[Name] = v": the first member named `k` gets the value `v`, in its place, and the later members named `k` are
removed (the choice declared in the file header); if there is no member named `k`, a member `(k, v)` is added at the end. -/
def assign (k : List Char) (v : Value) : List (List Char × Value) → List (List Char × Value)
  | [] => [(k, v)]
  | m :: ms => if m.1 = k then (k, v) :: remove k ms else m :: assign k v ms

/-- The members of `Target` once it is an object: "if Target is not an Object: Target = {} # Ignore the contents and set it
to an empty Object". Undefined (`none`) is not an object. -/
def targetMembers : Option Value → List (List Char × Value)
  | some (.object ms) => ms
  | _ => []

mutual

/-- **`MergePatch(Target, Patch)`** of RFC 7396, §2. The target may be undefined (`none`). -/
def mergePatch (target : Option Value) : Value → Value
  -- if Patch is an Object:
  --   if Target is not an Object:
  --     Target = {} # Ignore the contents and set it to an empty Object
  --   for each Name/Value pair in Patch: …
  --   return Target
  | .object ps => .object (mergeMembers (targetMembers target) ps)
  -- else:
  --   return Patch
  | patch => patch

/-- The loop "for each Name/Value pair in Patch", on the members `t` of the target, through the members of the patch in
their order. -/
def mergeMembers (t : List (List Char × Value)) : List (List Char × Value) → List (List Char × Value)
  | [] => t
  | (k, v) :: ps =>
    mergeMembers
      -- if Value is null:
      --   if Name exists in Target:
      --     remove the Name/Value pair from Target
      (if isNull v then remove k t
      -- else:
      --   Target[Name] = MergePatch(Target[Name], Value)
      else assign k (mergePatch (Value.lookup t k) v) t) ps

end

end JsonSpec.Rfc7396
