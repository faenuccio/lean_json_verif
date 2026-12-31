# Arrays of the right size in the tree (M3)

**Area:** memory. **Rejected.**

## Idea and expected gain

Count the elements of an array or object first, then make its array with exactly that room. This would save the growth of each
array and lower the peak of memory.

## What was built

Five variants for the tree (M3), and the same for typed arrays in T3. Their commits are not recorded.

## How it was measured

Rough runs of reading a tree and of typed reading
([M3](../proposals/performance.md#m3-arrays-of-the-right-size-in-the-tree-rejected),
[T3](../proposals/performance.md#t3-typed-objects-with-fewer-allocations)).

## Result

- Tree, five variants: small containers 5 to 11 % slower, the peak at most 10 % lower.
- Typed arrays counted first: up to 13 % slower for arrays of numbers. Room guessed from the first element without a limit: with
  arrays in arrays the memory could grow with the square of the text.

## Decision and reason

Rejected: the count costs more time than the room saves.

## Reopen when

A new profile of tree construction shows the growth of arrays as a large share
([O4](../proposals/performance-followup.md#opportunities-worth-testing)). See also
[the tree's construction floor](tree-construction-floor.md).
