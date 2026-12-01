## JsonLib benchmark results

- Lean 4.37.0-rc1, compiled executable
- CPU: 12th Gen Intel(R) Core(TM) i7-12700
- stack limit (soft, hard, unit): 8388608              unlimited            bytes
- each time is the median of 7 samples after a warm-up; a sample is a batch of calls lasting at least about 10 ms, divided by the number of calls (3 samples if the warm-up took more than 2 s, the warm-up alone if more than 10 s); a doubling series stops for a library and operation once a time exceeds 10 s
- MB/s is input bytes per second for `parse` and output bytes per second for the printers; 1 MB = 10^6 bytes
- peak MB is the peak resident set size of the child process (input and value included); (+op) is its growth during the timed runs
- each child process runs with its address space capped at 6 GB (0: no cap), so that a runaway case fails alone

### files

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| canada.json | 2251 kB | parse | 50.0 | 50.9 | 1.02 | 45.0 | 44.3 | 108 (+33) | 110 (+33) |
| canada.json | 2251 kB | compress | 29.3 | 29.8 | 1.02 | 76.9 | 75.5 | 107 (+14) | 107 (+14) |
| canada.json | 2251 kB | pretty | 74.5 | 76.0 | 1.02 | 36.2 | 35.5 | 121 (+28) | 121 (+28) |
| twitter.json | 632 kB | parse | 3.39 | 3.69 | 1.09 | 186.4 | 171.4 | 74 (+0) | 73 (+0) |
| twitter.json | 632 kB | compress | 1.48 | 1.48 | 1.00 | 314.9 | 316.4 | 81 (+6) | 81 (+6) |
| twitter.json | 632 kB | pretty | 12.8 | 13.2 | 1.04 | 43.1 | 41.6 | 81 (+8) | 82 (+8) |
| citm_catalog.json | 1727 kB | parse | 5.84 | 5.07 | 0.87 | 295.9 | 340.6 | 78 (+2) | 77 (+2) |
| citm_catalog.json | 1727 kB | compress | 2.74 | 2.82 | 1.03 | 182.7 | 177.4 | 82 (+4) | 82 (+4) |
| citm_catalog.json | 1727 kB | pretty | 24.6 | 24.0 | 0.97 | 25.7 | 26.4 | 103 (+24) | 102 (+24) |

### numbers

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| int-1000 | 1000 B | parse | 0.191 | 0.190 | 0.99 | 5.2 | 5.3 | 73 (+2) | 72 (+2) |
| int-1000 | 1000 B | compress | 0.367 | 0.368 | 1.00 | 2.7 | 2.7 | 72 (+2) | 72 (+2) |
| int-1000 | 1000 B | pretty | 0.357 | 0.351 | 0.98 | 2.8 | 2.8 | 73 (+2) | 71 (+2) |
| int-2000 | 2000 B | parse | 0.470 | 0.465 | 0.99 | 4.3 | 4.3 | 72 (+2) | 72 (+2) |
| int-2000 | 2000 B | compress | 1.02 | 1.02 | 1.01 | 2.0 | 2.0 | 72 (+2) | 71 (+2) |
| int-2000 | 2000 B | pretty | 1.04 | 1.04 | 1.00 | 1.9 | 1.9 | 73 (+2) | 72 (+2) |
| int-4000 | 4000 B | parse | 1.36 | 1.34 | 0.99 | 2.9 | 3.0 | 73 (+2) | 72 (+2) |
| int-4000 | 4000 B | compress | 3.82 | 3.76 | 0.98 | 1.0 | 1.1 | 73 (+2) | 73 (+2) |
| int-4000 | 4000 B | pretty | 3.78 | 3.82 | 1.01 | 1.1 | 1.0 | 73 (+2) | 72 (+2) |
| int-8000 | 8000 B | parse | 3.80 | 3.75 | 0.99 | 2.1 | 2.1 | 74 (+2) | 74 (+2) |
| int-8000 | 8000 B | compress | 13.4 | 13.6 | 1.01 | 0.6 | 0.6 | 73 (+2) | 74 (+2) |
| int-8000 | 8000 B | pretty | 13.4 | 13.2 | 0.98 | 0.6 | 0.6 | 75 (+2) | 74 (+2) |
| int-16000 | 16 kB | parse | 11.1 | 11.5 | 1.04 | 1.4 | 1.4 | 74 (+0) | 75 (+0) |
| int-16000 | 16 kB | compress | 49.5 | 49.3 | 0.99 | 0.3 | 0.3 | 74 (+0) | 74 (+0) |
| int-16000 | 16 kB | pretty | 49.5 | 50.0 | 1.01 | 0.3 | 0.3 | 75 (+0) | 75 (+0) |
| int-32000 | 32 kB | parse | 40.1 | 39.7 | 0.99 | 0.8 | 0.8 | 74 (+0) | 73 (+0) |
| int-32000 | 32 kB | compress | 190 | 186 | 0.98 | 0.2 | 0.2 | 74 (+0) | 74 (+0) |
| int-32000 | 32 kB | pretty | 187 | 189 | 1.01 | 0.2 | 0.2 | 74 (+0) | 74 (+0) |
| int-64000 | 64 kB | parse | 149 | 150 | 1.01 | 0.4 | 0.4 | 74 (+0) | 74 (+0) |
| int-64000 | 64 kB | compress | 763 | 753 | 0.99 | 0.1 | 0.1 | 76 (+2) | 75 (+2) |
| int-64000 | 64 kB | pretty | 752 | 750 | 1.00 | 0.1 | 0.1 | 74 (+0) | 75 (+0) |
| int-128000 | 128 kB | parse | 598 | 595 | 1.00 | 0.2 | 0.2 | 76 (+0) | 76 (+0) |
| int-128000 | 128 kB | compress | 3009 | 2958 | 0.98 | 0.0 | 0.0 | 77 (+0) | 76 (+0) |
| int-128000 | 128 kB | pretty | 2985 | 2927 | 0.98 | 0.0 | 0.0 | 76 (+0) | 77 (+0) |
| int-256000 | 256 kB | parse | 2341 | 2338 | 1.00 | 0.1 | 0.1 | 79 (+0) | 79 (+0) |
| int-256000 | 256 kB | compress | 13914 (1 run) | 13683 (1 run) | 0.98 | 0.0 | 0.0 | 78 (+1) | 79 (+1) |
| int-256000 | 256 kB | pretty | 13761 (1 run) | 13692 (1 run) | 1.00 | 0.0 | 0.0 | 79 (+1) | 79 (+1) |
| int-512000 | 512 kB | parse | 9091 | 8967 | 0.99 | 0.1 | 0.1 | 81 (+1) | 80 (+1) |
| int-512000 | 512 kB | compress | skipped | skipped |  |  |  |  |  |
| int-512000 | 512 kB | pretty | skipped | skipped |  |  |  |  |  |
| int-1024000 | 1024 kB | parse | 38971 (1 run) | 39477 (1 run) | 1.01 | 0.0 | 0.0 | 83 (+1) | 83 (+1) |
| int-1024000 | 1024 kB | compress | skipped | skipped |  |  |  |  |  |
| int-1024000 | 1024 kB | pretty | skipped | skipped |  |  |  |  |  |
| frac-1000 | 1002 B | parse | 0.197 | 0.206 | 1.05 | 5.1 | 4.9 | 73 (+2) | 71 (+2) |
| frac-1000 | 1002 B | compress | 0.533 | 0.527 | 0.99 | 1.9 | 1.9 | 71 (+2) | 73 (+2) |
| frac-1000 | 1002 B | pretty | 0.578 | 0.500 | 0.87 | 1.7 | 2.0 | 72 (+2) | 71 (+2) |
| frac-2000 | 2002 B | parse | 0.480 | 0.474 | 0.99 | 4.2 | 4.2 | 72 (+2) | 72 (+2) |
| frac-2000 | 2002 B | compress | 1.47 | 1.46 | 1.00 | 1.4 | 1.4 | 72 (+2) | 72 (+2) |
| frac-2000 | 2002 B | pretty | 1.45 | 1.45 | 1.00 | 1.4 | 1.4 | 72 (+2) | 72 (+2) |
| frac-4000 | 4002 B | parse | 1.34 | 1.37 | 1.02 | 3.0 | 2.9 | 72 (+2) | 72 (+2) |
| frac-4000 | 4002 B | compress | 5.30 | 5.40 | 1.02 | 0.8 | 0.7 | 71 (+2) | 73 (+2) |
| frac-4000 | 4002 B | pretty | 5.51 | 5.42 | 0.99 | 0.7 | 0.7 | 72 (+2) | 72 (+2) |
| frac-8000 | 8002 B | parse | 3.87 | 3.92 | 1.01 | 2.1 | 2.0 | 74 (+2) | 75 (+2) |
| frac-8000 | 8002 B | compress | 19.3 | 19.2 | 1.00 | 0.4 | 0.4 | 74 (+2) | 73 (+2) |
| frac-8000 | 8002 B | pretty | 19.3 | 19.4 | 1.00 | 0.4 | 0.4 | 74 (+2) | 74 (+2) |
| frac-16000 | 16 kB | parse | 11.5 | 11.4 | 0.99 | 1.4 | 1.4 | 74 (+0) | 74 (+0) |
| frac-16000 | 16 kB | compress | 73.0 | 71.8 | 0.98 | 0.2 | 0.2 | 74 (+0) | 74 (+0) |
| frac-16000 | 16 kB | pretty | 72.3 | 72.9 | 1.01 | 0.2 | 0.2 | 74 (+0) | 74 (+0) |
| frac-32000 | 32 kB | parse | 39.0 | 39.2 | 1.00 | 0.8 | 0.8 | 74 (+0) | 75 (+0) |
| frac-32000 | 32 kB | compress | 279 | 273 | 0.98 | 0.1 | 0.1 | 74 (+0) | 74 (+0) |
| frac-32000 | 32 kB | pretty | 272 | 272 | 1.00 | 0.1 | 0.1 | 74 (+0) | 74 (+0) |
| frac-64000 | 64 kB | parse | 149 | 147 | 0.98 | 0.4 | 0.4 | 74 (+0) | 73 (+0) |
| frac-64000 | 64 kB | compress | 1080 | 1062 | 0.98 | 0.1 | 0.1 | 75 (+0) | 74 (+0) |
| frac-64000 | 64 kB | pretty | 1067 | 1062 | 1.00 | 0.1 | 0.1 | 74 (+0) | 75 (+0) |
| frac-128000 | 128 kB | parse | 580 | 586 | 1.01 | 0.2 | 0.2 | 76 (+0) | 75 (+0) |
| frac-128000 | 128 kB | compress | 4252 | 4256 | 1.00 | 0.0 | 0.0 | 76 (+0) | 76 (+0) |
| frac-128000 | 128 kB | pretty | 4286 | 4283 | 1.00 | 0.0 | 0.0 | 75 (+0) | 77 (+0) |
| frac-256000 | 256 kB | parse | 2345 | 2377 | 1.01 | 0.1 | 0.1 | 79 (+1) | 78 (+0) |
| frac-256000 | 256 kB | compress | 17978 (1 run) | 17941 (1 run) | 1.00 | 0.0 | 0.0 | 79 (+1) | 79 (+1) |
| frac-256000 | 256 kB | pretty | 17869 (1 run) | 17810 (1 run) | 1.00 | 0.0 | 0.0 | 79 (+0) | 79 (+1) |
| frac-512000 | 512 kB | parse | 8983 | 9116 | 1.01 | 0.1 | 0.1 | 82 (+0) | 82 (+0) |
| frac-512000 | 512 kB | compress | skipped | skipped |  |  |  |  |  |
| frac-512000 | 512 kB | pretty | skipped | skipped |  |  |  |  |  |
| frac-1024000 | 1024 kB | parse | 39179 (1 run) | 39033 (1 run) | 1.00 | 0.0 | 0.0 | 85 (+0) | 85 (+0) |
| frac-1024000 | 1024 kB | compress | skipped | skipped |  |  |  |  |  |
| frac-1024000 | 1024 kB | pretty | skipped | skipped |  |  |  |  |  |

### exponents

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| exp-1e4300 | 6 B | parse | 0.0042 | 0.0056 | 1.33 | 1.4 | 1.1 | 70 (+0) | 70 (+0) |
| exp-1e4300 | 6 B | compress | 4.33 | 4.26 | 0.98 | 1.0 | 1.0 | 70 (+0) | 71 (+0) |
| exp-1e4300 | 6 B | pretty | 4.27 | 4.35 | 1.02 | 1.0 | 1.0 | 70 (+0) | 70 (+0) |
| exp-neg-1.5e+4300 | 10 B | parse | 0.0029 | 0.0029 | 1.02 | 3.5 | 3.4 | 69 (+0) | 70 (+0) |
| exp-neg-1.5e+4300 | 10 B | compress | 4.54 | 4.41 | 0.97 | 0.9 | 1.0 | 70 (+0) | 71 (+0) |
| exp-neg-1.5e+4300 | 10 B | pretty | 4.36 | 4.48 | 1.03 | 1.0 | 1.0 | 71 (+0) | 69 (+0) |
| exp-1e4301 | 6 B | parse | rejected (0.0003) | 0.0046 |  |  | 1.3 | 71 (+0) | 70 (+0) |
| exp-1e4301 | 6 B | compress | n/a (parse rejected) | 4.41 |  |  | 1.0 |  | 70 (+0) |
| exp-1e4301 | 6 B | pretty | n/a (parse rejected) | 4.40 |  |  | 1.0 |  | 71 (+0) |
| exp-1e100000 | 8 B | parse | rejected (0.0003) | 0.231 |  |  | 0.0 | 70 (+0) | 70 (+0) |
| exp-1e100000 | 8 B | compress | n/a (parse rejected) | 1859 |  |  | 0.1 |  | 77 (+6) |
| exp-1e100000 | 8 B | pretty | n/a (parse rejected) | 1817 |  |  | 0.1 |  | 76 (+6) |
| exp-1e100001 | 8 B | parse | rejected (0.0004) | rejected (0.0002) |  |  |  | 71 (+0) | 70 (+0) |
| exp-1e100001 | 8 B | compress | n/a (parse rejected) | n/a (parse rejected) |  |  |  |  |  |
| exp-1e100001 | 8 B | pretty | n/a (parse rejected) | n/a (parse rejected) |  |  |  |  |  |
| exp-1e-4300 | 7 B | parse | 0.0001 | 0.0001 | 0.99 | 47.0 | 47.3 | 70 (+0) | 70 (+0) |
| exp-1e-4300 | 7 B | compress | 0.0003 | 0.0003 | 0.98 | 66.4 | 67.7 | 70 (+0) | 70 (+0) |
| exp-1e-4300 | 7 B | pretty | 0.0003 | 0.0003 | 1.00 | 59.4 | 59.4 | 69 (+0) | 69 (+0) |
| exp-1e-1000000 | 10 B | parse | 0.0001 | 0.0002 | 1.46 | 89.3 | 61.0 | 70 (+0) | 69 (+0) |
| exp-1e-1000000 | 10 B | compress | 0.0004 | 0.0003 | 0.62 | 47.5 | 76.0 | 69 (+0) | 69 (+0) |
| exp-1e-1000000 | 10 B | pretty | 0.0003 | 0.0004 | 1.47 | 66.7 | 45.2 | 71 (+0) | 70 (+0) |
| exp-1e-10^18 | 22 B | parse | 0.0001 | 0.0002 | 1.07 | 148.6 | 138.4 | 71 (+0) | 70 (+0) |
| exp-1e-10^18 | 22 B | compress | 0.0005 | 0.0005 | 0.99 | 65.6 | 66.0 | 70 (+0) | 70 (+0) |
| exp-1e-10^18 | 22 B | pretty | 0.0006 | 0.0008 | 1.40 | 57.2 | 40.9 | 70 (+0) | 70 (+0) |
| exp-1e-(10^4 digits) | 10 kB | parse | 5.44 | 5.36 | 0.98 | 1.8 | 1.9 | 70 (+0) | 70 (+0) |
| exp-1e-(10^4 digits) | 10 kB | compress | 19.5 | 20.2 | 1.04 | 0.5 | 0.5 | 74 (+4) | 75 (+4) |
| exp-1e-(10^4 digits) | 10 kB | pretty | 19.6 | 21.0 | 1.07 | 0.5 | 0.5 | 75 (+4) | 74 (+4) |
| exp-arr-1e4300x10000 | 70 kB | parse | 34.8 | 34.7 | 1.00 | 2.0 | 2.0 | 90 (+21) | 91 (+20) |
| exp-arr-1e4300x10000 | 70 kB | compress | 43420 (1 run) | 42992 (1 run) | 0.99 | 1.0 | 1.0 | 163 (+72) | 164 (+72) |
| exp-arr-1e4300x10000 | 70 kB | pretty | 42947 (1 run) | 42735 (1 run) | 1.00 | 1.0 | 1.0 | 259 (+167) | 258 (+167) |
| exp-arr-1e-1000000x10000 | 110 kB | parse | 0.984 | 0.998 | 1.01 | 111.8 | 110.2 | 73 (+4) | 74 (+4) |
| exp-arr-1e-1000000x10000 | 110 kB | compress | 2.51 | 2.51 | 1.00 | 83.6 | 83.6 | 82 (+8) | 82 (+8) |
| exp-arr-1e-1000000x10000 | 110 kB | pretty | 3.93 | 3.88 | 0.99 | 58.6 | 59.3 | 91 (+17) | 92 (+17) |

### nesting

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| deep-arr-1000 | 2000 B | parse | 0.0328 | 0.0346 | 1.06 | 61.0 | 57.7 | 73 (+2) | 72 (+2) |
| deep-arr-1000 | 2000 B | compress | 0.0452 | 0.0440 | 0.97 | 44.2 | 45.5 | 73 (+4) | 74 (+4) |
| deep-arr-1000 | 2000 B | pretty | 0.491 | 0.391 | 0.79 | 4.1 | 5.1 | 73 (+2) | 72 (+2) |
| deep-arr-2000 | 4000 B | parse | 0.0692 | 0.0706 | 1.02 | 57.8 | 56.7 | 72 (+2) | 72 (+2) |
| deep-arr-2000 | 4000 B | compress | 0.0862 | 0.0876 | 1.02 | 46.4 | 45.7 | 74 (+4) | 74 (+4) |
| deep-arr-2000 | 4000 B | pretty | 0.668 | 0.668 | 1.00 | 6.0 | 6.0 | 73 (+2) | 71 (+2) |
| deep-arr-4000 | 8000 B | parse | 0.152 | 0.148 | 0.97 | 52.6 | 54.0 | 74 (+3) | 75 (+3) |
| deep-arr-4000 | 8000 B | compress | 0.178 | 0.193 | 1.09 | 45.1 | 41.4 | 74 (+0) | 74 (+0) |
| deep-arr-4000 | 8000 B | pretty | 1.18 | 1.18 | 1.00 | 6.8 | 6.8 | 74 (+0) | 74 (+0) |
| deep-arr-8000 | 16 kB | parse | 0.325 | 0.343 | 1.05 | 49.2 | 46.7 | 75 (+1) | 75 (+1) |
| deep-arr-8000 | 16 kB | compress | 0.338 | 0.342 | 1.01 | 47.4 | 46.7 | 78 (+4) | 78 (+4) |
| deep-arr-8000 | 16 kB | pretty | 2.23 | 2.25 | 1.01 | 7.2 | 7.1 | 75 (+1) | 75 (+1) |
| deep-arr-16000 | 32 kB | parse | 0.734 | rejected (0.354) |  | 43.6 |  | 76 (+2) | 77 (+2) |
| deep-arr-16000 | 32 kB | compress | 0.751 | 0.696 | 0.93 | 42.6 | 46.0 | 79 (+6) | 80 (+6) |
| deep-arr-16000 | 32 kB | pretty | 4.45 | 4.35 | 0.98 | 7.2 | 7.3 | 77 (+3) | 78 (+3) |
| deep-arr-32000 | 64 kB | parse | 1.50 | rejected (0.429) |  | 42.6 |  | 79 (+4) | 76 (+2) |
| deep-arr-32000 | 64 kB | compress | 1.54 | 1.55 | 1.01 | 41.5 | 41.3 | 90 (+16) | 90 (+16) |
| deep-arr-32000 | 64 kB | pretty | 8.72 | 8.73 | 1.00 | 7.3 | 7.3 | 81 (+7) | 80 (+7) |
| deep-arr-64000 | 128 kB | parse | 3.04 | rejected (0.330) |  | 42.1 |  | 87 (+11) | 77 (+2) |
| deep-arr-64000 | 128 kB | compress | 3.08 | 3.00 | 0.97 | 41.5 | 42.6 | 93 (+16) | 93 (+16) |
| deep-arr-64000 | 128 kB | pretty | 17.9 | 16.9 | 0.95 | 7.2 | 7.6 | 89 (+14) | 90 (+14) |
| deep-arr-128000 | 256 kB | parse | 5.87 | rejected (0.341) |  | 43.6 |  | 100 (+22) | 80 (+2) |
| deep-arr-128000 | 256 kB | compress | 5.60 | 5.70 | 1.02 | 45.7 | 44.9 | 100 (+20) | 100 (+20) |
| deep-arr-128000 | 256 kB | pretty | 34.7 | 33.9 | 0.98 | 7.4 | 7.5 | 123 (+44) | 124 (+44) |
| deep-arr-256000 | 512 kB | parse | 13.0 | rejected (0.340) |  | 39.3 |  | 126 (+45) | 82 (+2) |
| deep-arr-256000 | 512 kB | compress | 12.2 | 12.0 | 0.98 | 42.0 | 42.8 | 98 (+12) | 98 (+12) |
| deep-arr-256000 | 512 kB | pretty | 69.5 | 67.7 | 0.97 | 7.4 | 7.6 | 149 (+63) | 149 (+63) |
| deep-arr-512000 | 1024 kB | parse | 23.3 | rejected (0.371) |  | 44.0 |  | 192 (+110) | 83 (+2) |
| deep-arr-512000 | 1024 kB | compress | 22.3 | 22.0 | 0.99 | 45.9 | 46.5 | 104 (+8) | 103 (+8) |
| deep-arr-512000 | 1024 kB | pretty | 138 | 137 | 1.00 | 7.4 | 7.5 | 206 (+109) | 205 (+109) |
| deep-arr-1024000 | 2048 kB | parse | 50.1 | rejected (0.328) |  | 40.9 |  | 297 (+213) | 86 (+2) |
| deep-arr-1024000 | 2048 kB | compress | 50.1 | 52.8 | 1.05 | 40.9 | 38.8 | 161 (+42) | 162 (+42) |
| deep-arr-1024000 | 2048 kB | pretty | 284 | 280 | 0.99 | 7.2 | 7.3 | 347 (+227) | 348 (+227) |
| deep-obj-1000 | 5996 B | parse | 0.0640 | 0.0633 | 0.99 | 93.7 | 94.7 | 72 (+2) | 72 (+2) |
| deep-obj-1000 | 5996 B | compress | 0.0624 | 0.0621 | 0.99 | 96.1 | 96.6 | 74 (+4) | 74 (+4) |
| deep-obj-1000 | 5996 B | pretty | 1.09 | 1.08 | 0.98 | 462.7 | 470.5 | 85 (+14) | 85 (+14) |
| deep-obj-2000 | 12 kB | parse | 0.129 | 0.127 | 0.98 | 92.7 | 94.5 | 74 (+2) | 74 (+2) |
| deep-obj-2000 | 12 kB | compress | 0.125 | 0.133 | 1.07 | 96.3 | 89.9 | 74 (+0) | 75 (+0) |
| deep-obj-2000 | 12 kB | pretty | 2.92 | 3.00 | 1.03 | 689.3 | 672.0 | 81 (+8) | 81 (+8) |
| deep-obj-4000 | 24 kB | parse | 0.260 | 0.265 | 1.02 | 92.2 | 90.6 | 75 (+1) | 74 (+1) |
| deep-obj-4000 | 24 kB | compress | 0.250 | 0.260 | 1.04 | 96.2 | 92.3 | 76 (+2) | 77 (+2) |
| deep-obj-4000 | 24 kB | pretty | 9.72 | 9.64 | 0.99 | 825.5 | 832.8 | 109 (+34) | 109 (+34) |
| deep-obj-8000 | 48 kB | parse | 0.550 | 0.572 | 1.04 | 87.3 | 83.9 | 76 (+1) | 75 (+1) |
| deep-obj-8000 | 48 kB | compress | 0.556 | 0.570 | 1.02 | 86.4 | 84.3 | 81 (+8) | 83 (+8) |
| deep-obj-8000 | 48 kB | pretty | 33.7 | 34.2 | 1.01 | 949.9 | 936.2 | 174 (+101) | 175 (+101) |
| deep-obj-16000 | 96 kB | parse | 1.17 | rejected (0.558) |  | 82.3 |  | 76 (+2) | 75 (+2) |
| deep-obj-16000 | 96 kB | compress | 1.25 | 1.10 | 0.88 | 77.0 | 87.3 | 99 (+26) | 99 (+26) |
| deep-obj-16000 | 96 kB | pretty | 121 | 123 | 1.01 | 1054.8 | 1040.0 | 428 (+353) | 428 (+354) |
| deep-obj-32000 | 192 kB | parse | 2.35 | rejected (0.571) |  | 81.7 |  | 83 (+7) | 78 (+2) |
| deep-obj-32000 | 192 kB | compress | 2.22 | 2.25 | 1.01 | 86.4 | 85.2 | 108 (+32) | 108 (+32) |
| deep-obj-32000 | 192 kB | pretty | 508 | 518 | 1.02 | 1007.9 | 989.2 | 1485 (+1409) | 1485 (+1409) |
| deep-obj-64000 | 384 kB | parse | 4.58 | rejected (0.560) |  | 83.9 |  | 89 (+12) | 79 (+2) |
| deep-obj-64000 | 384 kB | compress | 3.99 | 3.94 | 0.99 | 96.2 | 97.5 | 110 (+30) | 109 (+30) |
| deep-obj-64000 | 384 kB | pretty | **crash** (out of memory) | **crash** (out of memory) |  |  |  |  |  |
| deep-obj-128000 | 768 kB | parse | 9.33 | rejected (0.551) |  | 82.3 |  | 106 (+26) | 83 (+2) |
| deep-obj-128000 | 768 kB | compress | 7.89 | 8.19 | 1.04 | 97.4 | 93.8 | 113 (+28) | 102 (+18) |
| deep-obj-128000 | 768 kB | pretty | **crash** (out of memory) | **crash** (out of memory) |  |  |  |  |  |
| deep-obj-256000 | 1536 kB | parse | 19.3 | rejected (0.553) |  | 79.5 |  | 157 (+75) | 85 (+2) |
| deep-obj-256000 | 1536 kB | compress | 17.0 | 16.2 | 0.96 | 90.6 | 94.6 | 118 (+30) | 118 (+30) |
| deep-obj-256000 | 1536 kB | pretty | **crash** (out of memory) | **crash** (out of memory) |  |  |  |  |  |
| deep-obj-512000 | 3072 kB | parse | 40.8 | rejected (0.567) |  | 75.3 |  | 236 (+150) | 89 (+2) |
| deep-obj-512000 | 3072 kB | compress | 32.4 | 33.8 | 1.04 | 94.8 | 91.0 | 141 (+26) | 140 (+26) |
| deep-obj-512000 | 3072 kB | pretty | **crash** (out of memory) | **crash** (out of memory) |  |  |  |  |  |
| deep-obj-1024000 | 6144 kB | parse | 81.2 | rejected (0.579) |  | 75.6 |  | 352 (+260) | 94 (+2) |
| deep-obj-1024000 | 6144 kB | compress | 66.5 | 65.5 | 0.99 | 92.4 | 93.8 | 168 (+34) | 168 (+34) |
| deep-obj-1024000 | 6144 kB | pretty | **crash** (out of memory) | **crash** (out of memory) |  |  |  |  |  |

### strings

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| str-plain-1000000 | 1000 kB | parse | 2.31 | 2.27 | 0.98 | 433.4 | 441.2 | 84 (+4) | 83 (+4) |
| str-plain-1000000 | 1000 kB | compress | 1.03 | 0.998 | 0.97 | 969.8 | 1002.5 | 84 (+0) | 83 (+0) |
| str-plain-1000000 | 1000 kB | pretty | 1.93 | 1.95 | 1.01 | 517.3 | 513.5 | 87 (+2) | 87 (+2) |
| str-plain-2000000 | 2000 kB | parse | 4.42 | 4.37 | 0.99 | 453.0 | 457.3 | 102 (+20) | 102 (+20) |
| str-plain-2000000 | 2000 kB | compress | 2.03 | 1.97 | 0.97 | 987.5 | 1014.5 | 90 (+4) | 89 (+4) |
| str-plain-2000000 | 2000 kB | pretty | 3.74 | 3.67 | 0.98 | 534.8 | 544.5 | 94 (+8) | 93 (+8) |
| str-plain-4000000 | 4000 kB | parse | 8.90 | 8.93 | 1.00 | 449.5 | 447.9 | 119 (+34) | 120 (+34) |
| str-plain-4000000 | 4000 kB | compress | 3.98 | 4.10 | 1.03 | 1004.9 | 974.6 | 100 (+4) | 100 (+4) |
| str-plain-4000000 | 4000 kB | pretty | 7.86 | 7.94 | 1.01 | 508.8 | 503.6 | 107 (+10) | 106 (+10) |
| str-plain-8000000 | 8000 kB | parse | 28.7 | 28.4 | 0.99 | 278.9 | 281.7 | 146 (+52) | 146 (+52) |
| str-plain-8000000 | 8000 kB | compress | 7.96 | 7.89 | 0.99 | 1004.9 | 1014.4 | 122 (+0) | 123 (+0) |
| str-plain-8000000 | 8000 kB | pretty | 15.1 | 15.5 | 1.03 | 530.2 | 514.7 | 131 (+10) | 131 (+10) |
| str-plain-16000000 | 16.0 MB | parse | 36.0 | 36.6 | 1.02 | 444.3 | 437.0 | 178 (+66) | 178 (+66) |
| str-plain-16000000 | 16.0 MB | compress | 16.4 | 16.0 | 0.97 | 972.9 | 1002.4 | 150 (+0) | 151 (+0) |
| str-plain-16000000 | 16.0 MB | pretty | 30.3 | 30.6 | 1.01 | 528.1 | 523.0 | 150 (+0) | 150 (+0) |
| str-escaped-1000000 | 1000 kB | parse | 7.73 | 6.72 | 0.87 | 129.3 | 148.9 | 82 (+0) | 82 (+0) |
| str-escaped-1000000 | 1000 kB | compress | 1.50 | 1.55 | 1.04 | 456.3 | 440.1 | 84 (+2) | 84 (+2) |
| str-escaped-1000000 | 1000 kB | pretty | 2.11 | 2.17 | 1.03 | 324.9 | 315.0 | 83 (+2) | 84 (+2) |
| str-escaped-2000000 | 2000 kB | parse | 12.5 | 12.6 | 1.01 | 159.7 | 158.5 | 92 (+8) | 92 (+8) |
| str-escaped-2000000 | 2000 kB | compress | 3.11 | 3.07 | 0.99 | 440.4 | 445.7 | 95 (+4) | 95 (+4) |
| str-escaped-2000000 | 2000 kB | pretty | 4.35 | 4.30 | 0.99 | 314.4 | 318.5 | 97 (+4) | 96 (+4) |
| str-escaped-4000000 | 4000 kB | parse | 25.2 | 25.4 | 1.01 | 159.0 | 157.3 | 96 (+6) | 96 (+6) |
| str-escaped-4000000 | 4000 kB | compress | 6.31 | 6.03 | 0.96 | 433.5 | 453.7 | 99 (+4) | 100 (+4) |
| str-escaped-4000000 | 4000 kB | pretty | 8.52 | 8.41 | 0.99 | 321.4 | 325.6 | 104 (+8) | 105 (+8) |
| str-escaped-8000000 | 8000 kB | parse | 51.1 | 49.8 | 0.97 | 156.5 | 160.8 | 104 (+2) | 104 (+2) |
| str-escaped-8000000 | 8000 kB | compress | 13.3 | 12.8 | 0.96 | 411.1 | 428.1 | 111 (+8) | 112 (+8) |
| str-escaped-8000000 | 8000 kB | pretty | 18.0 | 17.1 | 0.95 | 303.8 | 320.7 | 114 (+10) | 114 (+10) |
| str-escaped-16000000 | 16.0 MB | parse | 101 | 99.2 | 0.99 | 158.9 | 161.2 | 123 (+0) | 124 (+0) |
| str-escaped-16000000 | 16.0 MB | compress | 24.8 | 24.0 | 0.97 | 442.1 | 455.3 | 129 (+6) | 129 (+6) |
| str-escaped-16000000 | 16.0 MB | pretty | 35.2 | 34.3 | 0.97 | 310.6 | 318.9 | 142 (+18) | 142 (+18) |
| str-unicode-1000000 | 2500 kB | parse | 6.55 | 6.42 | 0.98 | 381.5 | 389.7 | 101 (+16) | 100 (+16) |
| str-unicode-1000000 | 2500 kB | compress | 5.86 | 2.53 | 0.43 | 426.7 | 986.7 | 102 (+12) | 93 (+2) |
| str-unicode-1000000 | 2500 kB | pretty | 8.32 | 5.56 | 0.67 | 300.3 | 449.3 | 106 (+16) | 97 (+6) |
| str-unicode-2000000 | 5000 kB | parse | 11.4 | 11.0 | 0.96 | 437.0 | 453.0 | 113 (+20) | 112 (+20) |
| str-unicode-2000000 | 5000 kB | compress | 12.1 | 5.32 | 0.44 | 413.2 | 940.5 | 117 (+6) | 113 (+0) |
| str-unicode-2000000 | 5000 kB | pretty | 16.7 | 10.7 | 0.64 | 300.2 | 468.0 | 121 (+10) | 113 (+2) |
| str-unicode-4000000 | 10.0 MB | parse | 21.8 | 21.6 | 0.99 | 458.9 | 462.1 | 139 (+34) | 141 (+34) |
| str-unicode-4000000 | 10.0 MB | compress | 23.4 | 10.3 | 0.44 | 428.3 | 969.3 | 138 (+16) | 122 (+0) |
| str-unicode-4000000 | 10.0 MB | pretty | 34.4 | 20.7 | 0.60 | 291.0 | 482.4 | 128 (+6) | 132 (+10) |
| str-unicode-8000000 | 20.0 MB | parse | 58.7 | 57.9 | 0.99 | 340.5 | 345.5 | 181 (+48) | 179 (+48) |
| str-unicode-8000000 | 20.0 MB | compress | 54.0 | 20.8 | 0.39 | 370.1 | 960.0 | 180 (+20) | 161 (+0) |
| str-unicode-8000000 | 20.0 MB | pretty | 75.2 | 43.0 | 0.57 | 266.1 | 465.6 | 180 (+20) | 182 (+20) |
| str-unicode-16000000 | 40.0 MB | parse | 128 | 125 | 0.98 | 313.2 | 320.5 | 262 (+76) | 261 (+76) |
| str-unicode-16000000 | 40.0 MB | compress | 110 | 41.0 | 0.37 | 364.6 | 975.9 | 288 (+26) | 268 (+6) |
| str-unicode-16000000 | 40.0 MB | pretty | 153 | 85.7 | 0.56 | 261.0 | 466.6 | 325 (+62) | 300 (+38) |

### collections

| case | input | op | JsonLib ms | core ms | core ÷ JsonLib | JsonLib MB/s | core MB/s | JsonLib peak MB (+op) | core peak MB (+op) |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| obj-members-100000 | 1763 kB | parse | 37.9 | 51.2 | 1.35 | 46.5 | 34.4 | 87 (+6) | 89 (+6) |
| obj-members-100000 | 1763 kB | compress | 13.6 | 13.7 | 1.01 | 129.8 | 128.5 | 118 (+30) | 118 (+30) |
| obj-members-100000 | 1763 kB | pretty | 73.6 | 74.4 | 1.01 | 28.0 | 27.7 | 138 (+50) | 138 (+50) |
| obj-members-200000 | 3526 kB | parse | 91.9 | 117 | 1.27 | 38.4 | 30.2 | 120 (+36) | 120 (+36) |
| obj-members-200000 | 3526 kB | compress | 37.3 | 33.7 | 0.91 | 94.7 | 104.5 | 136 (+30) | 136 (+30) |
| obj-members-200000 | 3526 kB | pretty | 155 | 160 | 1.03 | 26.6 | 25.8 | 198 (+92) | 199 (+92) |
| obj-members-400000 | 7053 kB | parse | 230 | 288 | 1.25 | 30.6 | 24.5 | 148 (+62) | 147 (+62) |
| obj-members-400000 | 7053 kB | compress | 113 | 108 | 0.96 | 62.7 | 65.3 | 186 (+46) | 186 (+46) |
| obj-members-400000 | 7053 kB | pretty | 331 | 338 | 1.02 | 24.9 | 24.4 | 320 (+180) | 322 (+181) |
| obj-members-800000 | 14.1 MB | parse | 551 | 667 | 1.21 | 25.6 | 21.2 | 207 (+108) | 202 (+102) |
| obj-members-800000 | 14.1 MB | compress | 244 | 242 | 0.99 | 57.8 | 58.2 | 273 (+70) | 271 (+70) |
| obj-members-800000 | 14.1 MB | pretty | 669 | 676 | 1.01 | 24.7 | 24.4 | 546 (+344) | 546 (+344) |
| obj-members-1600000 | 28.2 MB | parse | 1246 | 1504 | 1.21 | 22.6 | 18.8 | 332 (+198) | 333 (+198) |
| obj-members-1600000 | 28.2 MB | compress | 575 | 573 | 1.00 | 49.1 | 49.2 | 434 (+101) | 431 (+100) |
| obj-members-1600000 | 28.2 MB | pretty | 1364 | 1365 | 1.00 | 24.2 | 24.2 | 1017 (+685) | 1017 (+685) |
| arr-numbers-100000 | 545 kB | parse | 7.69 | 7.81 | 1.02 | 70.8 | 69.7 | 81 (+4) | 81 (+4) |
| arr-numbers-100000 | 545 kB | compress | 11.6 | 11.7 | 1.01 | 47.1 | 46.6 | 103 (+24) | 105 (+24) |
| arr-numbers-100000 | 545 kB | pretty | 26.9 | 26.5 | 0.99 | 27.7 | 28.1 | 125 (+44) | 124 (+44) |
| arr-numbers-200000 | 1089 kB | parse | 16.0 | 16.1 | 1.01 | 67.9 | 67.4 | 87 (+6) | 85 (+6) |
| arr-numbers-200000 | 1089 kB | compress | 22.7 | 22.3 | 0.98 | 47.9 | 48.7 | 121 (+34) | 120 (+34) |
| arr-numbers-200000 | 1089 kB | pretty | 51.9 | 52.2 | 1.01 | 28.7 | 28.5 | 153 (+66) | 153 (+66) |
| arr-numbers-400000 | 2178 kB | parse | 32.1 | 31.2 | 0.97 | 67.8 | 69.8 | 113 (+30) | 112 (+30) |
| arr-numbers-400000 | 2178 kB | compress | 47.1 | 45.3 | 0.96 | 46.2 | 48.0 | 126 (+28) | 125 (+28) |
| arr-numbers-400000 | 2178 kB | pretty | 105 | 105 | 1.00 | 28.3 | 28.4 | 214 (+117) | 214 (+117) |
| arr-numbers-800000 | 4356 kB | parse | 64.1 | 65.3 | 1.02 | 68.0 | 66.7 | 134 (+48) | 133 (+48) |
| arr-numbers-800000 | 4356 kB | compress | 91.5 | 89.1 | 0.97 | 47.6 | 48.9 | 174 (+50) | 174 (+50) |
| arr-numbers-800000 | 4356 kB | pretty | 212 | 214 | 1.01 | 28.1 | 27.9 | 364 (+240) | 363 (+239) |
| arr-numbers-1600000 | 8712 kB | parse | 129 | 133 | 1.03 | 67.7 | 65.6 | 187 (+98) | 187 (+98) |
| arr-numbers-1600000 | 8712 kB | compress | 209 | 209 | 1.00 | 41.6 | 41.7 | 224 (+54) | 223 (+54) |
| arr-numbers-1600000 | 8712 kB | pretty | 428 | 437 | 1.02 | 27.9 | 27.3 | 619 (+449) | 619 (+449) |

### Growth exponents

The slope of log(time) against log(size) over each doubling series (points of at least 1 ms that succeeded): 1 means linear, 2 quadratic.

| series | op | JsonLib | core |
|---|---|--:|--:|
| int | parse | 1.87 (9 pts) | 1.87 (9 pts) |
| int | compress | 1.95 (8 pts) | 1.94 (8 pts) |
| int | pretty | 1.94 (8 pts) | 1.94 (8 pts) |
| frac | parse | 1.87 (9 pts) | 1.87 (9 pts) |
| frac | compress | 1.94 (8 pts) | 1.93 (8 pts) |
| frac | pretty | 1.93 (8 pts) | 1.93 (8 pts) |
| deep-arr | parse | 1.01 (6 pts) |  |
| deep-arr | compress | 0.99 (6 pts) | 1.00 (6 pts) |
| deep-arr | pretty | 0.99 (9 pts) | 0.99 (9 pts) |
| deep-obj | parse | 1.02 (7 pts) |  |
| deep-obj | compress | 0.97 (7 pts) | 0.98 (7 pts) |
| deep-obj | pretty | 1.78 (6 pts) | 1.78 (6 pts) |
| str-plain | parse | 1.06 (5 pts) | 1.07 (5 pts) |
| str-plain | compress | 1.00 (5 pts) | 1.00 (4 pts) |
| str-plain | pretty | 1.00 (5 pts) | 1.00 (5 pts) |
| str-escaped | parse | 0.94 (5 pts) | 0.97 (5 pts) |
| str-escaped | compress | 1.02 (5 pts) | 1.00 (5 pts) |
| str-escaped | pretty | 1.02 (5 pts) | 1.00 (5 pts) |
| str-unicode | parse | 1.09 (5 pts) | 1.10 (5 pts) |
| str-unicode | compress | 1.06 (5 pts) | 1.00 (5 pts) |
| str-unicode | pretty | 1.06 (5 pts) | 0.99 (5 pts) |
| obj-members | parse | 1.27 (5 pts) | 1.23 (5 pts) |
| obj-members | compress | 1.35 (5 pts) | 1.36 (5 pts) |
| obj-members | pretty | 1.05 (5 pts) | 1.05 (5 pts) |
| arr-numbers | parse | 1.01 (5 pts) | 1.02 (5 pts) |
| arr-numbers | compress | 1.04 (5 pts) | 1.03 (5 pts) |
| arr-numbers | pretty | 1.00 (5 pts) | 1.01 (5 pts) |

### Nesting limits (doubling series)

| series | lib | op | deepest success | first failure |
|---|---|---|--:|---|
| deep-arr | jsonlib | parse | 1024000 | none |
| deep-arr | jsonlib | compress | 1024000 | none |
| deep-arr | jsonlib | pretty | 1024000 | none |
| deep-arr | core | parse | 8000 | 16000: rejected (offset 10000: nesting deeper than 10000 levels) |
| deep-arr | core | compress | 1024000 | none |
| deep-arr | core | pretty | 1024000 | none |
| deep-obj | jsonlib | parse | 1024000 | none |
| deep-obj | jsonlib | compress | 1024000 | none |
| deep-obj | jsonlib | pretty | 32000 | 64000: crash (out of memory: INTERNAL PANIC: out of memory) |
| deep-obj | core | parse | 8000 | 16000: rejected (offset 50000: nesting deeper than 10000 levels) |
| deep-obj | core | compress | 1024000 | none |
| deep-obj | core | pretty | 32000 | 64000: crash (out of memory: INTERNAL PANIC: out of memory) |
