# Index of `docs/findings/`

Facts established about the implementation of JSON in the Lean core library (`Lean.Data.Json`),
one file per finding, each reproduced against the toolchain's own code. The findings were observed
against toolchain v4.34.0-rc1; their status was rechecked against v4.37.0-rc1 on 1 December 2026.

They are history. `JsonLib` and `implLimits` in them are the earlier library, which derived from Lean core's, and its
verification, last at commit 2bf5f23; so are the fuzzer and the properties that they name. The present library does
not derive from it.

| File | Finding |
|---|---|
| [`compress-zero-numbers.md`](compress-zero-numbers.md) | `compress` prints a zero with more than ten decimal places as `0.e-N`, which is not JSON and which Lean's own parser rejects; fixed in JsonLib, whose printer theorems no longer need a hypothesis on numbers; fixed in Lean core by v4.37.0-rc1. Believed not previously reported. |
| [`parse-large-exponent.md`](parse-large-exponent.md) | `parse` computes the power of ten of an exponent eagerly and therefore panics or exhausts memory on an input such as `1e10000000000`; fixed in JsonLib by bounding the exponent. Reported upstream as leanprover/lean4#13987; Lean core v4.37.0-rc1 rejects exponents above 100 000 instead of panicking. |
