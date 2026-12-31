# Verified assembly for the scanning loops

**Area:** reading. **Not adopted; parked** as [Verified assembly that writes memory](../../roadmap/assembly-writes-memory.md).

## Idea and expected gain

Replace an inner loop, such as finding the end of a plain string, by an x86-64 routine proved to compute the Lean function, with
[`asm_extern`](https://github.com/kim-em/asm_extern), as an option of the same library
([stage D](../proposals/next-stage.md#stage-d-verified-assembly)).

## What was built

An experiment with Lean v4.37.0 and one string-scanning loop (`plainEnd` without the bytes from 0x80), and the flag that chooses
it. The commit is not recorded.

## How it was measured

Time for each scan at four lengths, against loops in pure Lean (table [E10](../proposals/library-design.md#33-inner-loops) in
`library-design.md`). Later, the gain of marks for 64 bytes was measured with C
in place of assembly ([Verified assembly, later](../proposals/performance.md#verified-assembly-later)).

## Result

- Assembly was about 1.4 times as fast as four words per step for long strings, 2.5 times as fast as one word per step, and
  slower for very short strings, where the call costs more than the scan.
- With the flag on, a small program grew from 7 MB to 140 MB, the build needed LLVM 15, and `#guard` on such a function failed.
- After the library came to compare 16 bytes at a time in pure Lean ([S4](../proposals/performance.md#s4-ends-are-found-16-bytes-at-a-time)), marks for 64 bytes in C took 3 % less time than S4 for
  twitter and records, 9 % for citm_catalog and strings of a few words.

## Decision and reason

Left out on 2026-12-17, until the trials in pure Lean were done. Pure Lean now gets the same instructions, so assembly would add
little to reading. `asm_extern` today only reads arrays and returns one number, 16 bytes at a time. The cases that would help
write memory: the whole index, digits and escaped strings.

## Reopen when

A version of `asm_extern` can write memory ([roadmap](../../roadmap/assembly-writes-memory.md)).
