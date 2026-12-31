# A tree of binary64 floats with exact machine integers (O7)

**Area:** numbers. **Not adopted; parked** as [Other representations of numbers](../../roadmap/number-representations.md).

## Idea and expected gain

Read numbers in the generic tree straight into machine values: integers exact within a stated range, other numbers rounded to the
nearest binary64 ([O7](../proposals/performance-followup.md#opportunities-worth-testing)). Numbers take 34–51 % of tree read time
and 61–91 % of write time on number-heavy files.

## What was built

A prototype tree with `Int64`, binary64 and an exact fallback, beside a copy of the direct reader and the compact writer, on branch
`trial/num64` (commit d2d9d6f, not for merging). The branches `trial/exact-int` and `trial/packed-onepass` add compact exact
number nodes and a one-pass scanner to the same harness; their results are not recorded.

## How it was measured

A local exploratory screen against the exact tree, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). No controlled run.

## Result

Every value agreed with the exact tree under its rounding policy, and it read back bit-identically.

- Integers: read −25 %, write −17 %, tree memory −33 %.
- Floats: read +11 % to +64 %, write +52 % to +120 % on canada, decimals_17 and exponents.

Correct rounding and shortest digits cost more than keeping the digits.

## Decision and reason

Closed as a generic speed mode. Typed readers (`Float`, `Int64`) already give fixed precision, and no caller of the generic tree
needs rounded values. A follow-up was adopted: exact tree numbers to `Float` by the routine in C
([O9](../proposals/performance-followup.md#opportunities-worth-testing), #188).

## Reopen when

A caller of the generic tree accepts rounded values ([roadmap](../../roadmap/number-representations.md)).
