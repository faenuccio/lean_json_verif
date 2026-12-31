# Reserving the index from a prediction (M1)

**Area:** memory. **Rejected.**

## Idea and expected gain

The index of a document grows as it is made. Reserving its size from the start, predicted from samples of the text or counted
exactly, would save the growth and the copy at the end.

## What was built

Three forms, without proof; their commits are not recorded:
- M1: the size predicted from samples of the text, and a variant that copies the finished index only if it uses less than a quarter
  of the space ([M1](../proposals/performance.md#m1-the-reservation-of-the-index-rejected));
- after S4, an exact reservation from the number of commas, colons and opening brackets
  ([S4](../proposals/performance.md#s4-ends-are-found-16-bytes-at-a-time));
- after S5, one entry for every 32 (or 16) bytes, and again a count before the index
  ([S5](../proposals/performance.md#s5-strings-begin-with-a-block-utf-8-without-a-loop)).

## How it was measured

Rough runs of `Doc.parse`, time and memory kept in bytes for each byte of text (B/B).

## Result

- M1: twitter and citm_catalog 12 to 13 % faster as documents, but twitter kept 44 % more, dense texts below 512 bytes a quarter
  more, and a text made to mislead the samples raised the peak of `Doc.parse` from 9 to 18-22 B/B. The variant with a copy gave the
  same 12 to 14 %, but twitter kept 2.2 instead of 0.8 B/B.
- The count after S4: mostly within 15 %, but 1.3 to 1.75 times too large for texts with commas in strings; twitter gained another
  5 to 7 %, many small documents lost 5 %.
- After S5: one entry per 32 bytes gave twitter and github_events 0.90 of the time, but the peak grew by 4 MB for texts of 0.5 to
  1 MB with many values. The count gave only twitter a gain (0.95), and a text with an error at its first byte would first be
  counted to the end.

## Decision and reason

Rejected: each form traded one small cost for another ([Doubts](../proposals/performance.md#doubts)). M1 and the entry for
every 32 bytes gained time and kept more memory. The count after S4 cost small documents 5 %; the count after S5 gained only on
twitter, and would count a text with an early error to its end.

## Reopen when

Not recorded. [Issue #44](https://github.com/faenuccio/lean_json_verif/issues/44) still lists reserving the index exactly as a later
option.
