# Proofs still missing

**Planned.** The full list, with what is proved beside it, is under "Not proved" in
[`json_lib/README.md`](../json_lib/README.md#not-proved). These are the largest items.

* **Streams of one array: errors in full.** `stream_errors` proves that an error of syntax, or one over `maxBytes`, is a refusal
  of `Doc.parseBytes` too. Still to prove: the same kind and position, and the refusals by the options inside an element. The
  rest of the planned guarantees are proved: pieces, agreement and its converse at the root and in a member, and stop.
* **The cursor in the public interface.** `line` on a line inside a larger text is proved (`line_inside`, `line_extract` in
  `JsonLibVerif/CursorLine.lean`), for every reader that reads in a part of a text as in the text (`Local`), and so are `keyAt`
  and `Name.is` (`JsonLibVerif/CursorKeyAt.lean`). Still to do: `Local` for the derived readers of `FromFields` (`nextMember`,
  the readers of floats, options and pairs), and, once the cursor or the derived readers in place have a public entry point, a
  guarantee in `ChallengeLib.lean`. Bounding the scan of a malformed line by its end would need the end passed to every step;
  leave that until a profile shows malformed lines matter.
* **Derived readers and writers keep to the stack.** A recursive type is read by a recursive function; today the advice is
  to give `maxDepth` for texts from others.
* **Round trips with maps or a `Json`** inside derived types (listed under "Not there yet" in the same README).
* **Errors:** that `expected` lists all that could stand at the position, and which of several errors a reader returns.

What cannot be proved inside Lean's logic, and stays trusted: that a read in `IO` returns the next bytes of the stream.

## Done when

Each item is proved, or recorded as trusted with the reason.
