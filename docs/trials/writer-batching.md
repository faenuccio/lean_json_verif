# Writer batching for arrays of `UInt64`

**Area:** writing. **Not adopted; parked** as [Writer batching](../../roadmap/writer-batching.md).

## Idea and expected gain

Write an array of `UInt64` in batches, aware of a shared prefix, instead of one element at a time. It is close to O1, which
proposed to batch whole writer operations, starting with arrays of short machine-word integers
([O1](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

A prototype. Its commit is not recorded.

## How it was measured

Locally only. It wrote the same bytes and the same number of characters as the present writer, with shared and with fresh
prefixes. No figures are recorded, and no benchmark exercises it: the typed `records` input and the generic `integers` input never
call the writer this way ([roadmap](../../roadmap/writer-batching.md)).

## Result

Locally faster on short arrays.

## Decision and reason

Not merged: it would add code and proof for a gain that nothing measures. Other parts of O1 were adopted: an integer below 2^63
written at once in Lean ([W6](../proposals/performance.md#w6-an-integer-below-263-written-by-pushinteger-at-once-191), #191), and
runs of scalars written by one call in the fast mode
([W7](../proposals/performance.md#w7-runs-of-scalars-written-by-one-call-in-the-fast-mode-199), #199).

## Reopen when

A representative workload writes many short arrays of `UInt64`, or a wider change to the generic writer is scoped separately.
