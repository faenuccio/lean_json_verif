# Writer batching

**Parked until a workload needs it.**

A prototype writes an array of `UInt64` in batches, aware of a shared prefix. It wrote the same bytes and the same number of
characters as the present writer, with shared and with fresh prefixes. Locally it was faster on short arrays.

No benchmark exercises it. The typed `records` input and the generic `integers` input never call the writer this way. Merging it
would add code and proof for a gain nothing measures. The trial is recorded in
[`docs/trials/writer-batching.md`](../docs/trials/writer-batching.md).

## Reopen when

A representative workload writes many short arrays of `UInt64`, or a wider change to the generic writer is scoped separately.
