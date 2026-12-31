# More string, name and integer operations in C

**Area:** strings. **Not adopted** for the cases below; other routines in C were adopted in D3, D4 and D5.

## Idea and expected gain

Move each small operation on strings, names or integers into a routine in C, as yyjson does, and gain wherever a loop in Lean is
slower than C.

## What was built

Trial branches against c127b42 (D3) and 8d7613c (D4, D5). The branches are not named in the record.

## How it was measured

Rough runs on one core, new ÷ old time
([D3](../proposals/performance.md#d3-routines-in-c-for-strings-and-digits),
[D4](../proposals/performance.md#d4-three-more-routines-in-c-after-yyjson),
[D5](../proposals/performance.md#d5-vector-instructions-in-the-routines-in-c-ends-of-strings-ofbytes-the-index)).

## Result

| trial | result |
|---|---|
| D3: finding a byte (`memchr`), comparing names (`memcmp`), appending a word of bytes | 0 to 4 % gained, or lost on short inputs |
| D4: names compared by `memcmp` at every length | about half the gain of the loads of 4 or 8 bytes that were kept |
| D4: the kept loads, with names of up to 3 bytes left to Lean | 1.07 to 1.12 on those names |
| D4: every string written in C | 1.2 to 1.7 times as slow on long plain and non-ASCII strings |
| D4: every string in C, with room as needed and 16 bytes at a time | still slower on short and non-ASCII strings |
| D4: integers written by one routine | integers 0.91, small_containers 1.08 |
| D5 trial 4: the first block of a string in C | 16 bytes: strings of 17–20 bytes 1.32, texts_short 1.15; 16 then 32: strings of 1–12 bytes 1.22 to 1.25, empty strings 1.24 |

## Decision and reason

Left out. A call costs more than a short loop, so short work stays in Lean or behind a threshold. Re-expressing one scalar
operation in C is not enough ([X2](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)).

Two later changes got the integer gain another way: an integer below 2^63 written at once in Lean
([W6](../proposals/performance.md#w6-an-integer-below-263-written-by-pushinteger-at-once-191), #191), without the loss on
small_containers, and runs of scalars written by one call in C in the fast mode
([W7](../proposals/performance.md#w7-runs-of-scalars-written-by-one-call-in-the-fast-mode-199), #199).

## Reopen when

One boundary per batch, or a fused operation that removes material work (X2).
