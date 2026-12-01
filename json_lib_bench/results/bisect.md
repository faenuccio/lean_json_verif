### Nesting limits (bisection between 1000 and 8192000)

Stack limit (soft, hard, unit): 8388608              unlimited            bytes

| series | lib | op | result |
|---|---|---|---|
| deep-arr | jsonlib | parse | deepest success 7456505; at depth 7456506: crash (stack overflow: Stack overflow detected. Aborting.) |
| deep-arr | jsonlib | compress | no failure up to depth 8192000 |
| deep-arr | jsonlib | pretty | no failure up to depth 8192000 |
| deep-arr | core | parse | deepest success 10000; at depth 10001: rejected (offset 10000: nesting deeper than 10000 levels) |
| deep-arr | core | compress | no failure up to depth 8192000 |
| deep-arr | core | pretty | no failure up to depth 8192000 |
| deep-obj | jsonlib | parse | deepest success 6710853; at depth 6710854: crash (stack overflow: Stack overflow detected. Aborting.) |
| deep-obj | jsonlib | compress | no failure up to depth 8192000 |
| deep-obj | jsonlib | pretty | deepest success 41174; at depth 41175: crash (out of memory: INTERNAL PANIC: out of memory) |
| deep-obj | core | parse | deepest success 10000; at depth 10001: rejected (offset 50000: nesting deeper than 10000 levels) |
| deep-obj | core | compress | no failure up to depth 8192000 |
| deep-obj | core | pretty | deepest success 41174; at depth 41175: crash (out of memory: INTERNAL PANIC: out of memory) |
