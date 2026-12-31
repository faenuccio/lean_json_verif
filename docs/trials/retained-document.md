# A new representation for retained documents (O5)

**Area:** memory. **Deferred** after a baseline.

## Idea and expected gain

A compact, owned document with packed tags and payloads would come closer to yyjson's allocation model, for callers that keep a
parsed document and look up values in it many times
([O5](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

No new representation. First the existing `Doc` was measured against the tree `Json` at `bd3f15d`.

## How it was measured

Five local pairs per operation on one layout, on the pinned twitter and citm files, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). `Doc` and `Json` agreed on exact values, selected paths and
compact output.

## Result

Median `Doc` ÷ `Json` time, twitter and citm:
- parse plus one lookup: 0.396× and 0.501×;
- repeated mixed lookups on a retained result: 7.109× and 8.147×;
- the same with cached node handles: 2.918× and 1.803×;
- parse, materialise and print: 1.362× and 1.466×.

## Decision and reason

Deferred. The existing `Doc` serves selective inspection. A new representation waits for a named caller that keeps the document
and has a measurable cost that the existing handles do not address.

## Reopen when

A named caller can retain such a document and shows such a cost.
