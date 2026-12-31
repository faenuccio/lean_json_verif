# Variants of the con-leche adapter

**Area:** reading. **Not adopted.**

## Idea and expected gain

The con-leche benchmark reads the lines of a `lean4export` file with JsonLib and decodes them into con-leche's records
([Con-leche benchmark](../proposals/performance-followup.md#con-leche-benchmark)). After a direct path for `app` records (the app dispatch) became the baseline,
several changes to the adapter were screened to close the gap to upstream con-leche, each with a target on `init-prelude` (Init)
and `grind-ring-5` (grind) and a budget on the `let-ladder` control.

## What was built

Branches of the benchmark fork of con-leche. Their commits are not recorded.

## How it was measured

Local exploratory screens with exact record parity, as recorded in the con-leche row of the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). None went to a controlled run.

## Result

- Two direct-document app trials missed the Init target: 1.003× and 0.994×.
- Direct paths of their own for `lam` and `forallE` records missed the let-ladder control budget: 1.041×.
- Fused dispatch improved Init (0.778×) but missed grind (0.976×).
- Newline scanning passed all 13 cases of records split across input chunks and exact declarations on five fixtures, but missed both timing targets
  (0.971× and 0.995×).
- A narrow legacy import (as #44 records it) left local peak resident memory essentially unchanged.

## Decision and reason

None was taken, since each missed a target or a budget. What was taken instead, each after a controlled run: runtime-only
imports ([results](../../bench/results/followup-con-leche-runtime/report.md)), a direct decoder
([results](../../bench/results/followup-con-leche-direct/report.md)), a first reader in key order
([results](../../bench/results/followup-con-leche-fast/report.md)), and the cursor
([T6](../proposals/performance.md#t6-a-cursor-records-of-a-known-shape-in-one-pass-internal-experimental),
[results](../../bench/results/followup-con-leche-cursor/report.md)).

## Reopen when

Not recorded. The adapter has since moved to the cursor: with the routines in C it is at parity with upstream, and all in Lean
it is +1.51 % and +0.57 % behind ([results of #239](../../bench/results/followup-con-leche-fits/report.md)). The remaining
all-Lean gap is analysed in [#256](../../bench/results/followup-con-leche-swap/report.md).
