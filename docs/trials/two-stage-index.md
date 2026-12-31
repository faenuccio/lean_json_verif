# An index in two stages, as simdjson makes it

**Area:** reading. **Not adopted.**

## Idea and expected gain

Find all brackets, quotation marks, commas and colons first as bit masks over 64 bytes, then make the entries from the masks. The
second stage would avoid the branches the processor predicts wrongly in the one-stage loop. Before any trial, the plan put the
most it could gain at about 17 % for twitter, 21 % for records and 30 % for citm_catalog, the share of time spent finding ends
([S4](../proposals/performance.md#s4-ends-are-found-16-bytes-at-a-time)).

## What was built

Trial 6 of D5: masks of 64 bytes in C, then the tokens, on a branch against master 8d7613c. The branch is not named in the
record. Earlier, in pure Lean, one mask of 64 bytes kept in a local word was tried in S4.

## How it was measured

Rough runs with the drivers of `bench.py fuzzed`, 5 rounds, the median of each, new ÷ old time against trial 5, with generated
inputs beyond the corpus ([D5](../proposals/performance.md#d5-vector-instructions-in-the-routines-in-c-ends-of-strings-ofbytes-the-index)).
No results folder.

## Result

- Trial 6 against trial 5: twitter 0.79, citm 0.73, but canada 1.27, strings_plain 3.48, texts_french 1.76, strings of 1–4 KB 3.72.
- The one-stage index in C (trial 7) against trial 5: twitter 0.78, citm 0.76, canada 0.80, strings_plain 0.84.
- In Lean (S4), 64 bytes in one mask: 0.81 of the time of 16 for strings of a few words, 1.05 for citm_catalog.

## Decision and reason

Rejected. The masks are made for every byte of long strings and numbers, which the one stage skips 32 bytes at a time. The
one-stage index in C (trial 7) was faster on every input listed for it, and was taken in #134
([D7](../proposals/performance.md#d7-exploration-i-vector-instructions-and-the-ideas-of-yyjson),
[X1](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)).

## Reopen when

A purpose-built representation, or a cheap selector for texts dense in structure, is shown to gain there, with long strings and
numbers kept as controls (X1).
