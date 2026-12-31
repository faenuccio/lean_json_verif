# Verified assembly that writes memory

**Parked until a new feature of Lean's tools.** An experiment with verified assembly through `asm_extern` worked: on long
strings it was 1.4 times as fast as the best Lean loop tried. But the tool today only reads arrays and returns one number, 16
bytes at a time.

For reading this gains little: Lean now gets the same instructions, so marks in assembly would add only 3 to 9 %. The case that
would help is writing:
- the whole index in one routine;
- digits and escaped strings written directly.

That needs an `asm_extern` that can write memory. The experiment is recorded in
[`docs/trials/assembly.md`](../docs/trials/assembly.md).

## Reopen when

A version of `asm_extern` can write memory. Looked at again on 2026-12-18: no use case with the tool of today justifies the cost.
