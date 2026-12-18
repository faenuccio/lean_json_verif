# The drivers

A driver is a program that measures one library. It is started once per measurement, with ten
arguments:

```
driver LIBRARY TASK FILE DOCUMENTS SCHEMA POINTER SAMPLES MICROSECONDS DIGEST OUTPUT
```

| Argument | Meaning |
|---|---|
| `LIBRARY` | the library and its mode, as `yyjson-raw` |
| `TASK` | `validate`, `read`, `read-with` (only in Lean), `read-use`, `read-typed`, `lookup`, `write`, `write-indented`, `write-typed`, `update`, and for JSON Lines (only in Lean) `line-reader`, `fold-lines`, `fold-lines-blocks` |
| `FILE` | the input |
| `DOCUMENTS` | `one`, or `lines` when each line of the file is a document |
| `SCHEMA` | `records`, `record`, `canada`, `naturals`, `floats`, `strings`, `map`, `orders`, `products`, `events` or `-`: the type for the typed tasks |
| `POINTER` | the place of a string, as a JSON Pointer (RFC 6901, a standard of the internet, "Request for Comments"; without escapes), or `-`. For `read-with` the options, such as `/names=reject/depth=10` |
| `SAMPLES`, `MICROSECONDS` | how many samples to take, and the least duration of each. `xN` in place of the microseconds makes every sample a batch of exactly N calls, whatever it takes, so that instructions can be counted from outside |
| `DIGEST` | 1 to compute the digest of the result |
| `OUTPUT` | a file for the text written by the task, or `-` |

A driver that does not know the task, the kind of documents or the schema says so on standard error and exits with 64,
which stops the suite. It never answers with something else.

It prints one line of JSON: `task` (the one it measured, which the suite compares with the one it asked for), `status` (`ok`, `rejected`, `unsupported`), `note`, `batch` (calls per
sample), `first_ns` (the first call), `samples_ns` (nanoseconds per call in each sample), `faults` (page faults per call during
the samples: how often the process needed a new page of memory from the system; the report warns if they cost much), `out_bytes`,
`rss_before_kb` and `rss_peak_kb` (resident memory before the first call, and its peak during that
call) and `digest`.

Every document in memory is followed by a zero byte, for the libraries that want one. Reading the file, making the tree or typed value that a writing task writes, and the digest are
outside the timed part. If the first call takes more than 2 seconds there are at most 3 samples; more
than 10 seconds, none, and the first call stands for them.

**Memory.** If `SAMPLES` is `memory`, the driver does the task once on the small text named by `OUTPUT`, then once on `FILE`, and keeps the result. It prints `before_kb`,
`peak_kb` and `after_kb` (resident memory) and `live_before` and `live_after` (bytes of the blocks in use). The drivers in Lean know more tasks here, see `suite/memory.py`;
for one that a driver does not know, the answer is `unsupported`.

**Threads.** If `SAMPLES` is `threads:N:own` or `threads:N:shared`, N threads do the task for at least `MICROSECONDS`: `read`, `read-use`, `write`, or `use`, which goes
through a tree read before. With `own` each has its own copy of the texts and trees. With `lines` the documents are shared out among them. Each thread pins itself to another
of the processors that the process may use; otherwise the system sometimes puts two threads on one. Each thread makes at least 5 calls, and as many before the time is taken, as the first ones may be slow. The clock stops when the last thread has made its calls, before any of them frees its texts and trees. The driver prints `calls` (of each
thread), `wall_ns` and `cpu_ns`. The drivers of yojson, Node and Jackson answer `unsupported` here.

**Node and Java** compile code while they run, so their drivers make calls for 1 to 5 seconds after the first one, before the batch and the samples are measured, unless the
environment has `BENCH_WARM_UP=0`; see [Three more drivers](../README.md#three-more-drivers).

**The digest** is four hexadecimal numbers, sums (modulo 2^64) over all values of the result, so that
the order of members does not matter:

1. a weight for each value: null 1, false 2, true 3, number 5, string 7, array 11, object 13;
2. over the names, and 3. over the strings: `hash + length`, where `hash` is the text read as a number in base
   256, modulo the prime 4294967291;
4. over the numbers: the square of (the bits of the nearest 64-bit floating-point number, modulo the same prime).

For `read-use` the digest is what the task itself computes: the number of values, the sums over names and over strings of
the length in bytes plus the last byte, and 0 in place of the numbers, as these have another type in each library.

For `lookup` only the string found counts; for `read-typed`, the fields of the typed value, without names. For `orders`, `products` and `events`
it is the digest of the text, with the names, but without members that are `null` and without those that the type does not have. The digest would not notice
two strings that stand in each other's fields, as it only adds up what is there; `write-typed` does, since its text is compared with the input.
