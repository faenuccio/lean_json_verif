# Faster decoding of escapes (O3)

**Area:** strings. **Not adopted.**

## Idea and expected gain

Generic `strings_unicode_escapes` was read at 138 MB/s, against 469 for Jackson, 440 for yyjson and 282 for CPython. Since the end
of a string is already found fast ([D5](../proposals/performance.md#d5-vector-instructions-in-the-routines-in-c-ends-of-strings-ofbytes-the-index)), the candidate was the decoding itself: runs of Unicode escapes, and copying the ordinary
bytes around them ([O3](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

Two trials. The first looked further ahead after an escape. The second decoded the low surrogate once and assembled the scalar in a
machine word. Their commits are not recorded. An earlier form of S1, with the escape decoded in one place only, was also proved
and measured ([S1](../proposals/performance.md#s1-escapes-pieces-copied-whole)).

## How it was measured

Local pairs on the stock Unicode-escape fixture, with a plain-string control, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). No controlled run.

## Result

- The longer lookahead was rejected; its figures are not recorded.
- The second trial passed the surrogate boundary, replacement and rejection cases. In seven corrected local pairs the full-read
  ratio was 0.967 (0.896–1.167). The plain-string control also crossed parity.
- The earlier form of S1: spacings 9 to 200 as good or better, but `twitterescaped` and short strings with one escape slower by
  up to 6 % in every layout.

## Decision and reason

Keep the current decoder: the range of the ratio crossed 1, and the plain-string control crossed parity too.

## Reopen when

A new profile shows that decoding, not the end scan or the allocation of each string, limits escape-heavy strings (O3).
