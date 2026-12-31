# The tree's construction floor (O4)

**Area:** trees. **Not adopted.**

## Idea and expected gain

Reduce the temporary allocations of building a tree while keeping the same result. `small_containers` was read at 48.6 MB/s
against 184 for yyjson, and the direct reader keeps its suspended containers in a linked stack
([O4](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

A root-array prototype of the parser. Its commit is not recorded.

## How it was measured

Native counters, and eight local pairs per layout on three layouts, against the stock parser, with `citm_catalog` as the control
and a 3 % slowdown budget, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). No controlled run.

## Result

- It removed all 232,515 suspended frames on `small_containers`.
- Five fixtures and 83 edge inputs under eight option sets matched on six executables.
- `small_containers`: median candidate ÷ stock read ratios 0.937×, 0.925× and 0.949×. Two layouts crossed parity within their
  paired ranges.
- `citm_catalog`: 1.056×, 1.033× and 1.048×, above the 3 % budget at every layout.

## Decision and reason

Closed at the local screen; the existing parser stays. The control lost more than the budget allowed.

## Reopen when

Not recorded. A variant would have to gain on `small_containers` beyond the spread between layouts while keeping `citm_catalog`
within the 3 % budget.
