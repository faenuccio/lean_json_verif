# A cache of names in the document

**Area:** reading. **Not adopted.** Linked from [Features of the earlier library](../../roadmap/earlier-library.md).

## Idea and expected gain

A walk of every value of a document with `foldMembers` takes 1.15 to 1.35 times as long as a walk of a tree, because each name is
made again ([V1](../proposals/performance.md#v1-values-looked-up-in-the-document)). A cache in the `Doc` would share the names as
a tree does: a table of 256 names made lazily from the first names of the text, consulted by `str?` with the length and the first
and last byte.

## What was built

A quick version without proof, with the table passed by hand, while `members?` was changed in V2. The commit is not recorded.

## How it was measured

Time of the walk with `foldMembers`, against the walk without the cache
([V2](../proposals/performance.md#v2-walking-a-document-members-without-a-search-tree)). The record does not state the method for
these figures; the rest of V2 was measured with the walk of the suite's `read-use` task and a program of its own, lower quartile
of 15 runs.

## Result

- records and size_10MB: 0.77 to 0.81 of the time; twitter 0.88 to 0.91; citm_catalog 1.00 (its names are mostly numbers, each
  once).
- One object of 100,000 names `k000000` to `k099999`: 1.19 to 1.21, as they fall on 10 slots of the table and every miss compares
  7 bytes.
- Small texts pay for making the table.

## Decision and reason

Not done. It would change the structure `Doc`, whose constructor is part of the interface, make `str?` of every string pay a
test, and lose on objects with many similar names.

## Reopen when

An explicit opt-in lifetime and workload, or a bounded cache with validated gains on repeated use and no unacceptable cost on a
miss ([X4](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)), or somebody asks for faster
walks of a document in an issue.
