# Typed fields found by words, keys or generated loops

**Area:** typed data. **Not adopted;** fields are found by the length of their name instead (T4, #70).

## Idea and expected gain

A derived reader looks up the field of each member's name. Comparing names many bytes at a time, or finding the field from a small
key, would make that faster, most of all for many fields in no order. The target for typed records was 10 %.

## What was built

Variants of the derived reader of T3, two of them on 9ef4678 (#63). Their commits are not recorded.

## How it was measured

Rough runs, new ÷ old time
([T3](../proposals/performance.md#t3-typed-objects-with-fewer-allocations)).

## Result

- **Fields found so far as bits of a word:** 2 to 5 % better with the fields in order, worse otherwise; a type with 100 fields
  takes 18 % longer to compile.
- **Names compared four bytes at a time:** 1 to 4 % slower.
- **Names compared eight bytes at a time, against a table made once:** records 0.97, 100 fields shuffled 0.86, names of 40 bytes
  0.58; many small objects 1.02.
- **The fields as arguments of a loop generated for each type:** records 0.91, 100 fields shuffled 0.15; but repeated names 1.16,
  names of 40 bytes 1.36, and the measuring program took 45 % longer to compile, with 33 % more C.
- **A small key for each name, with a table per type:** 100 fields in no order 0.14 and 0.13, records 0.98 to 1.01; but escaped
  names 1.04 to 1.08 and a name twice with `keepAll` 1.05.
- **Reading straight from the text without an index:** nothing for one large text, 20 % for many small ones.

## Decision and reason

Left out: below the 10 % asked for on records, or a loss elsewhere, each with bounds or generated code to prove. The key table was
kept as an option for later, if its loss can be removed. Length first was taken instead
([T4](../proposals/performance.md#t4-names-the-length-first)). Reading from the text without an index was done later, with proofs,
as [T5](../proposals/performance.md#t5-typed-data-straight-from-the-text-a-quick-version-not-proved) (#106, #107, #114).

## Reopen when

A form of the key table without the loss on escaped and repeated names, and a proof of the table that is not intricate (T3).
