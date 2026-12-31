# Cutting late typed fallback (O6)

**Area:** typed data. **Deferred** after a diagnostic.

## Idea and expected gain

When the typed reader from the text meets members out of order, it gives up and reads the whole text again through the index: up
to 1.7 times as slowly if that comes late
([T5](../proposals/performance.md#t5-typed-data-straight-from-the-text-a-quick-version-not-proved)). O6 proposed to measure why
and how late this happens, and only then to try a separate path for small, flat schemas
([O6](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

A diagnostic at `3a523ee` that counts retries and how far each got. No optimisation was built.

## How it was measured

All 72 stock products, orders and events arrays at 64 KB and 2 MB across 12 seeds per schema, variants with members out of order,
extra members or in canonical order, and arrays at 1 KB, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). An independent check of the raw logs reproduced the counts.

## Result

- All 72 arrays retried before the halfway point.
- At 2 MB, element failure rates were 5.10 %, 28.65 % and 7.99 % for products, orders and events.
- The order-only variants reproduced the failures; extra-only and canonical variants completed directly. All variants gave
  identical typed output.
- At 1 KB, four of 36 arrays failed at or after halfway, with little absolute work to discard.
- Stock records had zero retries across 36 arrays.

The stock generator shuffles 5 % of objects on purpose, so these rates describe the seeded fixtures.

## Decision and reason

Defer the late-retry optimisation: on these inputs the retry comes early, so a late give-up is rare.

## Reopen when

A representative workload with sparse out-of-order elements. See also [members out of order](members-out-of-order.md).
