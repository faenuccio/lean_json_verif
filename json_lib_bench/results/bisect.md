## Nesting limits

The deepest nesting that each library and operation survives, found by bisection, each probe in a child process of its own. The first table is the primary result: the Lean runtime's default stack for `main`, a 1 GiB thread, as in a user's program (`json_bench bisect --hi 8192000`). The second gives the limits with `LEAN_STACK_SIZE_KB=8192`, an 8 MiB stack (`json_bench bisect --stack-kb 8192`). Out-of-memory failures depend on the cap: the 1 GiB stacks take about 3 GB of the 6 GB address space, so a smaller stack leaves more room for the heap.

### Nesting limits (bisection between 1000 and 8192000)

- stack of each child's main thread (LEAN_STACK_SIZE_KB): runtime default (1 GiB)
- cap on each child's address space: 6 GB (prlimit --as)

| series | lib | op | result |
|---|---|---|---|
| deep-arr | jsonlib | parse | deepest success 7456505; at depth 7456506: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-arr | jsonlib | compress | no failure up to depth 8192000 |
| deep-arr | jsonlib | pretty | no failure up to depth 8192000 |
| deep-arr | core | parse | deepest success 10000; at depth 10001: rejected (offset 10000: nesting deeper than 10000 levels) |
| deep-arr | core | compress | no failure up to depth 8192000 |
| deep-arr | core | pretty | no failure up to depth 8192000 |
| deep-obj | jsonlib | parse | deepest success 6710853; at depth 6710854: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-obj | jsonlib | compress | no failure up to depth 8192000 |
| deep-obj | jsonlib | pretty | deepest success 41174; at depth 41175: crash (out of memory, exit code 1: INTERNAL PANIC: out of memory) |
| deep-obj | core | parse | deepest success 10000; at depth 10001: rejected (offset 50000: nesting deeper than 10000 levels) |
| deep-obj | core | compress | no failure up to depth 8192000 |
| deep-obj | core | pretty | deepest success 41174; at depth 41175: crash (out of memory, exit code 1: INTERNAL PANIC: out of memory) |

### Nesting limits (bisection between 1000 and 1024000)

- stack of each child's main thread (LEAN_STACK_SIZE_KB): 8192 KiB
- cap on each child's address space: 6 GB (prlimit --as)

| series | lib | op | result |
|---|---|---|---|
| deep-arr | jsonlib | parse | deepest success 59129; at depth 59130: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-arr | jsonlib | compress | no failure up to depth 1024000 |
| deep-arr | jsonlib | pretty | deepest success 88689; at depth 88690: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-arr | core | parse | deepest success 10000; at depth 10001: rejected (offset 10000: nesting deeper than 10000 levels) |
| deep-arr | core | compress | no failure up to depth 1024000 |
| deep-arr | core | pretty | deepest success 88689; at depth 88690: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-obj | jsonlib | parse | deepest success 53215; at depth 53216: crash (stack overflow, killed by SIGABRT: Stack overflow detected. Aborting.) |
| deep-obj | jsonlib | compress | no failure up to depth 1024000 |
| deep-obj | jsonlib | pretty | deepest success 58232; at depth 58233: crash (out of memory, exit code 1: INTERNAL PANIC: out of memory) |
| deep-obj | core | parse | deepest success 10000; at depth 10001: rejected (offset 50000: nesting deeper than 10000 levels) |
| deep-obj | core | compress | no failure up to depth 1024000 |
| deep-obj | core | pretty | deepest success 58232; at depth 58233: crash (out of memory, exit code 1: INTERNAL PANIC: out of memory) |
