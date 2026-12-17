# `parse` diverges or panics on a large exponent

*This concerns the earlier library `JsonLib`, last at commit 2bf5f23; file and theorem names are those of that commit.*

A defect of the Lean core library (`Lean.Data.Json`, toolchain v4.34.0-rc1), observed on
17 September 2026 in the course of this verification. It is reproduced here against the
*toolchain's own* code (`Lean.Json`), not against `JsonLib`.

**Status:** already reported upstream as
[leanprover/lean4#13987](https://github.com/leanprover/lean4/issues/13987).

```lean
#eval (Lean.Json.parse "1e10000000000").map (fun _ => "parsed")
-- INTERNAL PANIC: Nat.pow exponent is too big
```

The parser bounds a non-negative exponent by `USize.size` (`2^64`) and then evaluates
`10 ^ n`, so every exponent below that bound is accepted and the power is computed eagerly.

**Effect on this verification.** None on the truth of the theorems: `Nat.pow` is a total
function in the logic, so `parse` is total as a mathematical function and the completeness
theorem holds as stated. The gap is between the logic and the compiled code, which runs out of
memory or panics. A reader should not take "the parser accepts every JSON text within
`implLimits`" to mean that the executable terminates on every such text.

**Fixed in JsonLib** (November 2026): the parser rejects a non-negative exponent above
`JsonNumber.maxExponent` (4300), and `implLimits` uses the same bound, so the theorems describe
an executable that terminates quickly. RFC 8259 §6 and §9 allow such a limit. Lean core still
had the defect (as of November 2026).

**Update (1 December 2026, toolchain v4.37.0-rc1).** Lean core no longer panics on this input.
Its parser (`Lean/Data/Json/Parser.lean`) now rejects a non-negative exponent above 100 000
with the error `exponent too large`, and arrays and objects nested deeper than
`Lean.Json.Parser.maxDepth` (10 000 levels) with `nesting deeper than 10000 levels`. The
example above now returns `Except.error "offset 13: exponent too large"` instead of
panicking. Negative exponents are still unbounded, which is harmless for parsing: they only
add to the stored exponent. The observation above, made against v4.34.0-rc1, is kept as
history. `JsonLib` keeps its own, lower bound of 4300.
