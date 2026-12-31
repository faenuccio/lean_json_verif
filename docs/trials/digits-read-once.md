# Each digit read once (P2)

**Area:** numbers. **Rejected;** a narrower form was adopted later as O10.

## Idea and expected gain

`number` goes over the digits three times: to the point, back over zeros, and for the value. One loop for numbers of at most 19
characters was expected to gain 10 to 20 % on canada and integers.

## What was built

Two versions without proof, against fafd05a: one loop (32 lines), and one loop with eight digits at a time (67 lines). The
commits are not recorded.

## How it was measured

Rough runs of `read` and `read typed`, given as the speed against fafd05a (old ÷ new time; above 1 is faster)
([P2](../proposals/performance.md#p2-each-digit-read-once-rejected)).

## Result

| | one loop: read | read typed | eight digits: read | read typed |
|---|--:|--:|--:|--:|
| integers | 1.02-1.04 | 1.05 | 1.02-1.03 | 1.03-1.04 |
| canada | 1.03-1.05 | 1.06-1.07 | 1.00-1.02 | 1.06-1.08 |
| decimals_17 | 1.07 | 1.06-1.07 | 1.07 | 1.06 |
| exponents | 1.03-1.04 | 1.00-1.01 | 0.99 | 0.99 |

No version is more than 8 % faster, and on exponents the eight-digit one is 1 % slower. The other files did not change. [Issue #44](https://github.com/faenuccio/lean_json_verif/issues/44) records it as a gain of only
2 to 7 %.

## Decision and reason

Rejected: the gain is less than two builds of the same code can differ by, for a proof of perhaps 150 lines or more.

Later, O10 read the numbers of a tree in one pass in Lean, with the old path as the fallback (`numberScan`, #195 and #213), and
was adopted ([O10](../proposals/performance-followup.md#opportunities-worth-testing)). That is narrower than P2: only the tree's
number.

## Reopen when

New compiler output or a different workload with a fresh profile, or a fused typed operation with fewer passes
([X3](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)).
