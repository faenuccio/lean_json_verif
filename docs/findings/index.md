# Index of `docs/findings/`

Facts established about the implementation of JSON in the Lean core library (`Lean.Data.Json`,
toolchain v4.34.0-rc1), one file per finding, each reproduced against the toolchain's own code.

| File | Finding |
|---|---|
| [`compress-zero-numbers.md`](compress-zero-numbers.md) | `compress` prints a zero with more than ten decimal places as `0.e-N`, which is not JSON and which Lean's own parser rejects; formalised in `json_lib_verif/JsonLibVerif/Printer/Number.lean`, and the reason for the hypothesis `JsonLib.Json.PrintableNumbers` of the printer theorems. Believed not previously reported. |
| [`parse-large-exponent.md`](parse-large-exponent.md) | `parse` computes the power of ten of an exponent eagerly and therefore panics or exhausts memory on an input such as `1e10000000000`; the theorems are unaffected. Reported upstream as leanprover/lean4#13987. |
