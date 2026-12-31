# Toolchain upgrades

**Planned; ongoing.** The packages use Lean `v4.37.0` and need nothing beyond the toolchain. CI fails on warnings and checks that
the `lean-toolchain` files agree.

Upgrade early and regularly: the cost grows with the amount of proof. The points of friction are known:
- the deriving handlers use Lean's metaprogramming;
- some proofs unfold definitions of core.

Stable lemmas in core for the operations used would make upgrades cheaper.

## Done when

Never: this item stays while the library is maintained.
