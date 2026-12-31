# A build for `x86-64-v3`

**Area:** reading and writing. **Not adopted.**

## Idea and expected gain

Build the whole library with `-march=x86-64-v3`, the level that has AVX2, so that the compiler can use instructions on 32 bytes
everywhere. The gain was expected in long strings and in the checks of the writer.

## What was built

A build flag only, no change to the code: track A of exploration I
([D6](../proposals/performance.md#d6-a-build-for-x86-64-v3-not-adopted)).

## How it was measured

The 82 tests of the charts, new ÷ old time as a geometric mean, with the routines in C and all in Lean.

## Result

- All 82 tests: 0.974 with the routines in C, 0.984 all in Lean.
- Long strings: 0.73 to 0.86, in reading and in writing.
- Every kind of number read: 2 to 10 % slower. The cause was not found.

The scanning loops stay at 16 bytes, as they are built from blocks of 16 bytes, so the flag widens little of the code.

## Decision and reason

Not adopted. Lean code has one compiled version and cannot choose an instruction set at run time; a C routine can, by testing
the processor at its first call. The AVX2 routines of [D5](../proposals/performance.md#d5-vector-instructions-in-the-routines-in-c-ends-of-strings-ofbytes-the-index) (#134) get the gain on strings without the flag, and a binary built
with the flag does not run on older processors
([D7](../proposals/performance.md#d7-exploration-i-vector-instructions-and-the-ideas-of-yyjson)).

## Reopen when

New compiler output, or a different workload with a fresh profile
([X3](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)).
