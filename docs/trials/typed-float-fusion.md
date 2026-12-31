# A typed float's scan fused with its conversion (O2)

**Area:** numbers. **Not adopted** (closed for canada).

## Idea and expected gain

The typed path for a float calls `numberEnd`, then `floatAt`, whose C body scans the digits again. A helper that returns the end of
the token and the correctly rounded float at once would remove the second scan. Typed `canada` was read at 245 MB/s against 600 for
yyjson and 648 for simdjson ([O2](../proposals/performance-followup.md#opportunities-worth-testing)).

## What was built

Two trials: a narrow one for short decimal tokens, and a wider fusion. Their commits are not recorded.

## How it was measured

Local exploratory runs: a token benchmark and the full typed read of the pinned canada fixture, as recorded in the Done section of
[issue #44](https://github.com/faenuccio/lean_json_verif/issues/44). No controlled run.

## Result

- **Short typed floats.** Short-token parity passed. The token benchmark improved for short decimals and regressed when it fell
  back. Only 2.02 % of the number tokens of the pinned canada fixture qualify.
- **Wider fusion.** Exact bits and token ends agreed on all 111,126 canada numbers. The token loop improved, but the full typed
  read was slower across five exploratory pairs.

## Decision and reason

Both closed for canada: the narrow trial applies to too few tokens, and the wider one lost on the whole read. The evidence is kept.

## Reopen when

Not recorded beyond canada. The proposal's own test applies: drop it where the second scan is too small a share of the time, or
where faster scanning is offset by boxing, extra checks or fallback (O2).
