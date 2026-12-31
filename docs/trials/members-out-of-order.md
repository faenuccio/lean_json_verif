# Typed members out of order, read from the text (T5 stage 2b)

**Area:** typed data. **Measured and left.**

## Idea and expected gain

Objects whose members are not in the order of the fields would be read from the text instead of giving up to the index. 29 % of
the orders and 5 % of the products have such an object.

## What was built

Four designs, each proved, in [PR #109](https://github.com/faenuccio/lean_json_verif/pull/109) (branch `t5-stage2b`, closed, not
merged).

## How it was measured

Against `fromBytes?` of stage 2 (#107) in the 7 layouts of `bench.py placement`, time against the old definition
([T5 stage 2b](../proposals/performance.md#t5-stage-2b-members-out-of-order-measured-and-left-109)).

## Result

| design | best | worst |
|---|---|---|
| A second pass after the reader in order gives up | orders 0.74–0.76, products 0.75–0.76 | nested leaves with two members swapped: 3 to 6.4 |
| Switch to positions at the first later field | nested cases about 1.2 | orders 0.93; many absent fields 1.5–3.5 |
| Check the rest of the object before a field is taken as absent | products 0.73–0.75 | an absent optional field at each level: 1.44–1.48 at 3 levels, 2.13–2.20 at 6 |
| Guess absent with no check, for scalar fields only | | sorted keys 1.65, nested input 1.83–1.93 |

The third design pushed the CI growth test from about 8 to 19 minutes: the generated C grew from 28 to 49 MB.

## Decision and reason

None was kept; #107's behaviour stands. Input in field order must guess an absent field with no check, as any check costs the
inputs that are in order, more with depth. A retry from the guessed field breaks tail calls, and a retry of the whole object
compounds with depth.

## Reopen when

The narrower flat-schema experiment of [O6](../proposals/performance-followup.md#opportunities-worth-testing), with a bound on rereads and no comparable cost in code size
([X5](../proposals/performance-followup.md#ideas-to-leave-closed-with-the-evidence-we-have)). See also
[the typed fallback](typed-fallback.md).
