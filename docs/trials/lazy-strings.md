# Lazy strings in the tree (S7)

**Area:** trees. **Rejected.**

## Idea and expected gain

A string node that refers to its bytes in the text, decoded only when asked for, would save the copy and the allocation of the
`String`.

## What was built

Two versions without proof on e2c470b: a bound, with each string without escapes one small allocation and nothing else; and one
`String` for the whole text, with each string cut from it by `String.extract`.

## How it was measured

Time to read a tree, against the present tree
([S7](../proposals/performance.md#s7-lazy-strings-in-the-tree-rejected)).

## Result

- The bound: twitter 0.75, github_events 0.66, records 0.68, size_100KB 0.69, texts_short 0.31, strings_non_ascii 0.35,
  texts_french 0.23, citm_catalog 0.96, canada 1.00. A real slice needs a larger node, so less.
- One `String` for the whole text: twitter 1.36, citm_catalog 1.94, github_events 1.39, canada 1.13, as the whole text must first
  be checked and copied. Without that check, still twitter 1.00, citm_catalog 1.24.

## Decision and reason

Rejected:
- writing pays the saving back, since Lean cannot append bytes of a `ByteArray` to a `String` without making a `String` of them;
- every access decodes the string again, so a program that uses every string loses;
- it changes `Json.str`, which users match on, and every proof about trees;
- the text stays in memory as long as one node refers to it: a string of 30 bytes kept from a text of 10 MB keeps 10 MB.

[S6](../proposals/performance.md#s6-strings-in-a-tree-are-checked-once) took the part of the gain that needs none of this: the second check of UTF-8.

## Reopen when

An explicit opt-in lifetime and workload
([X4](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)).
