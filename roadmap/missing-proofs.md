# Proofs still missing

**Planned.** The full list, with what is proved beside it, is under "Not proved" in
[`json_lib/README.md`](../json_lib/README.md#not-proved). These are the largest items.

* **Streams of one array: errors in full.** `stream_errors` proves that an error of syntax, or one over `maxBytes`, is a refusal
  of `Doc.parseBytes` too. Still to prove: the same kind and position, and the refusals by the options inside an element. The
  rest of the planned guarantees are proved: pieces, agreement and its converse at the root and in a member, and stop.
* **The cursor inside a larger text.** `line_whole` proves the cursor on a whole text. Still to prove: `line` on a line inside
  a larger text (for a reader that ends by `stop`, the bytes after the line are read only as terminators or white space and
  can only cause a refusal), then `keyAt` and `Name.is`. Once `line` is proved, a guarantee in `ChallengeLib.lean`.
  Bounding the scan of a malformed line by its end would need the end passed to every step; leave that until a profile shows
  malformed lines matter.
* **Derived readers and writers keep to the stack.** A recursive type is read by a recursive function; today the advice is
  to give `maxDepth` for texts from others.
* **Round trips with maps or a `Json`** inside derived types (listed under "Not there yet" in the same README).
* **Errors:** that `expected` lists all that could stand at the position, and which of several errors a reader returns.

What cannot be proved inside Lean's logic, and stays trusted: that a read in `IO` returns the next bytes of the stream.

## Done when

Each item is proved, or recorded as trusted with the reason.
