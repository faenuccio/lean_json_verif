# Other representations of numbers

**Parked until a caller needs them.** Two options for numbers in the generic tree, each without a user:

* **Binary64 floats in the tree.** No caller of the generic tree needs rounded values. The one input dominated by floats,
  `canada`, already has a typed schema with `Float`. Some generated data would be changed by rounding, for example supplier
  identifiers that do not fit in binary64.
* **Fixed-point decimals.** A real user has to fix the scale and the rounding first. The generated prices and amounts use cents
  by construction, but many generated tax rates need finer precision, so a guessed scale would be wrong.

The first was measured as a prototype and closed as a generic speed mode: see
[`docs/trials/binary64-tree.md`](../docs/trials/binary64-tree.md). The second has not been tried.

## Reopen when

A generic-tree caller accepts rounded values, or a real schema fixes a scale and a rounding policy.
