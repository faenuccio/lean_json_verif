# Several cores: cores-2026-12-17

Measured by:

```
bench/bench.py cores --name cores-2026-12-17 --ways own --tasks read read-use
bench/bench.py cores --name cores-2026-12-17 --add --ways own --tasks use write
bench/bench.py cores --name cores-2026-12-17 --add --ways shared --tasks read
bench/bench.py cores --name cores-2026-12-17 --add --ways shared --tasks use write
bench/bench.py cores --name cores-2026-12-17 --add --ways lines
```


* own: each thread reads its own copy of the text, or writes its own tree. This is the best case for any library.
* shared: all threads read the same text, or use and write the same tree. In Lean this makes the reference counts of
  the tree atomic, which costs time even with one thread.
* lines: one large file with a document on each line, shared out among the threads.

Each thread is pinned to its core. A process is disturbed if a core was throttled or slower than usual, if other programs were busy, or
if the wall time is more than 15 % above the processor time of a thread, because threads waited for a processor or for each other.

The text is small enough for the cache of a core only where its size says so; the memory and the last cache are shared by all.

12th Gen Intel(R) Core(TM) i7-12700, turbo on; the median of 3 processes. 
Each cell: **MB each second with one core**; with 2, 4 and 8 cores, the factor against it, and in brackets the processor time for each byte with 8 cores, against one core. `!`: for a number of cores every process was disturbed; otherwise disturbed ones are left out.

| library | commit or version |
| --- | --- |
| ours:baseline | d037843eb6c4d749f054fbd90a6b894c65d4a065 |
| ours:new-tree | 2bf5f23bb487a344b09d00ccbed84f0cb8021565 |
| ours:new-document | 2bf5f23bb487a344b09d00ccbed84f0cb8021565 |
| lean-core | leanprover/lean4:v4.37.0 |
| yyjson | 6447536015f3d600f3d65323b10976103b337ca7 |
| simdjson | e1aec421bdbb6c0c177ba2c7c8ebb353faa11f5b |
| serde | 1.0.157 |

## own, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **100**; 2.0 / 3.8 / 7.0 (1.10) | **160**; 2.0 / 3.9 / 7.4 (1.07) | **442**; 2.0 / 3.9 / 7.5 (1.06) | **95**; 2.0 / 3.9 / 7.4 (1.08) | **2,050**; 2.0 / 3.9 / 7.5 (1.07) | **1,934**; 2.0 / 3.9 / 7.4 (1.07) | **177**; 2.0 / 3.9 / 7.5 (1.07) |
| twitter | **165**; 2.0 / 3.8 / 7.3 (1.09) | **276**; 2.1 / 4.2 / 8.0 (0.99) | **878**; 2.0 / 3.5 / 6.8 (1.11) | **154**; 2.0 / 3.9 / 7.1 (1.09) | **3,700**; 2.0 / 3.9 / 7.4 (1.06) | **5,311**; 2.0 / 3.9 / 7.4 (1.07) | **310**; 2.0 / 3.9 / 7.4 (1.08) |
| canada | **44**; 2.0 / 3.8 / 7.1 (1.12) | **275**; 1.9 / 3.6 / 6.5 (1.22) | **716**; 2.0 / 3.8 / 7.2 (1.10) | **44**; 2.0 / 3.8 / 7.1 (1.12) | **1,471**; 2.0 / 3.6 / 6.3 (1.24) | **1,587**; 2.0 / 3.8 / 6.9 (1.16) | **421**; 2.0 / 3.8 / 6.7 (1.18) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 706 (8) | 1,194 (8) | 3,297 (8) | 705 (8) | 15,294 (8) | 14,226 (8) | 1,320 (8) |
| twitter | 1,212 (8) | 2,215 (8) | 5,965 (8) | 1,094 (8) | 27,477 (8) | 39,091 (8) | 2,285 (8) |
| canada | 315 (8) | 1,796 (8) | 5,128 (8) | 313 (8) | 9,235 (8) | 10,898 (8) | 2,817 (8) |

## own, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **94**; 2.0 / 3.8 / 7.3 (1.08) | **151**; 2.0 / 3.9 / 7.4 (1.07) | **130**; 2.0 / 3.9 / 7.4 (1.07) | **90**; 2.0 / 3.8 / 7.4 (1.08) | **1,197**; 2.0 / 3.9 / 7.4 (1.08) | **1,146**; 2.0 / 3.9 / 7.5 (1.07) | **168**; 2.0 / 3.9 / 7.5 (1.07) |
| twitter | **159**; 2.0 / 3.8 / 7.3 (1.09) | **269**; 2.1 / 4.2 / 7.8 (1.00) | **264**; 2.2 / 4.2 / 7.8 (1.01) | **148**; 2.0 / 3.8 / 7.3 (1.08) | **3,030**; 2.0 / 3.9 / 7.5 (1.07) | **3,945**; 2.0 / 3.9 / 7.5 (1.07) | **301**; 2.0 / 3.9 / 7.1 (1.10) |
| canada | **41**; 1.9 / 3.8 / 7.0 (1.13) | **261**; 1.9 / 3.6 / 6.3 (1.23) | **301**; 2.0 / 3.9 / 7.3 (1.09) | **41**; 2.0 / 3.8 / 7.0 (1.13) | **1,272**; 2.0 / 3.6 / 6.4 (1.24) | **1,252**; 2.0 / 3.8 / 6.7 (1.16) | **402**; 1.9 / 3.5 / 5.9 (1.35) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 685 (8) | 1,117 (8) | 960 (8) | 666 (8) | 8,836 (8) | 8,543 (8) | 1,256 (8) |
| twitter | 1,162 (8) | 2,112 (8) | 2,064 (8) | 1,086 (8) | 22,627 (8) | 29,419 (8) | 2,139 (8) |
| canada | 290 (8) | 1,653 (8) | 2,184 (8) | 289 (8) | 8,126 (8) | 8,331 (8) | 2,369 (8) |

## own, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **1,683**; 1.9 / 3.9 / 7.3 (1.08) | **2,884**; 2.0 / 3.9 / 7.5 (1.07) | **183**; 2.0 / 3.9 / 7.2 (1.08) | **1,558**; 2.0 / 3.8 / 7.4 (1.06) | **3,523**; 2.0 / 3.9 / 7.5 (1.07) | **3,530**; 2.0 / 3.9 / 7.5 (1.07) | **3,675**; 2.0 / 3.9 / 7.4 (1.07) |
| twitter | **3,843**; 2.1 / 3.9 / 7.3 (1.07) | **12,965**; 2.0 / 3.9 / 7.3 (1.08) | **433**; 2.0 / 3.9 / 7.3 (1.08) | **3,849**; 2.0 / 3.9 / 7.3 (1.06) | **16,998**; 2.0 / 3.9 / 7.4 (1.07) | **16,091**; 2.0 / 3.9 / 7.3 (1.07) | **11,910**; 2.0 / 3.8 / 5.2 (1.48) |
| canada | **597**; 2.0 / 3.8 / 7.1 (1.11) | **4,516**; 2.0 / 3.4 / 4.8 (1.63) | **515**; 2.0 / 3.8 / 7.2 (1.09) | **596**; 2.0 / 3.8 / 6.9 (1.12) | **9,230**; 2.0 / 3.9 / 7.2 (1.10) | **6,223**; 2.0 / 3.9 / 6.9 (1.15) | **9,663**; 1.4 / 1.6 / 1.8 (4.44) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 12,270 (8) | 21,488 (8) | 1,315 (8) | 11,594 (8) | 26,351 (8) | 26,310 (8) | 27,138 (8) |
| twitter | 27,963 (8) | 94,431 (8) | 3,152 (8) | 27,977 (8) | 125,909 (8) | 118,228 (8) | 62,397 (8) |
| canada | 4,268 (8) | 21,638 (8) | 3,708 (8) | 4,125 (8) | 66,442 (8) | 42,864 (8) | 17,069 (8) |

## own, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **133**; 2.0 / 3.9 / 7.4 (1.07) | **275**; 2.0 / 3.8 / 7.2 (1.08) |  | **132**; 2.0 / 3.9 / 7.4 (1.07) | **2,074**; 2.0 / 3.7 / 7.4 (1.07) | **1,260**; 2.0 / 3.8 / 7.4 (1.07) | **982**; 2.0 / 3.9 / 7.3 (1.07) |
| twitter | **456**; 2.0 / 3.9 / 7.3 (1.08) | **767**; 2.0 / 3.9 / 7.4 (1.08) |  | **452**; 2.0 / 3.9 / 7.3 (1.08) | **7,762**; 2.0 / 3.9 / 7.4 (1.07) | **4,652**; 2.0 / 3.9 / 7.4 (1.07) | **2,836**; 2.0 / 3.9 / 6.3 (1.24) |
| canada | **76**; 2.0 / 3.8 / 7.4 (1.08) | **112**; 2.0 / 3.8 / 7.1 (1.09) |  | **75**; 2.0 / 3.9 / 7.4 (1.08) | **1,329**; 2.0 / 3.9 / 7.3 (1.09) | **1,158**; 2.0 / 3.8 / 6.8 (1.17) | **1,097**; 1.9 / 3.6 / 6.5 (1.20) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 983 (8) | 1,972 (8) |  | 977 (8) | 15,378 (8) | 9,323 (8) | 7,123 (8) |
| twitter | 3,322 (8) | 5,662 (8) |  | 3,321 (8) | 57,753 (8) | 34,440 (8) | 17,948 (8) |
| canada | 559 (8) | 791 (8) |  | 552 (8) | 9,689 (8) | 7,841 (8) | 7,180 (8) |

## shared, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **100**; 2.0 / 3.9 / 7.2 (1.09) | **161**; 2.0 / 3.8 / 7.3 (1.08) | **444**; 2.0 / 3.9 / 7.4 (1.08) | **96**; 2.0 / 3.9 / 7.4 (1.08) | **2,064**; 2.0 / 3.9 / 7.4 (1.08) | **1,901**; 2.0 / 3.9 / 7.5 (1.07) | **176**; 2.0 / 3.9 / 7.5 (1.06) |
| twitter | **165**; 2.0 / 3.9 / 7.4 (1.08) | **276**; 2.2 / 4.2 / 8.0 (0.99) | **879**; 2.0 / 3.7 / 6.9 (1.10) | **154**; 2.0 / 3.8 / 7.1 (1.10) | **3,734**; 2.0 / 3.9 / 7.5 (1.05) | **5,250**; 2.0 / 3.9 / 7.2 (1.07) | **311**; 2.0 / 3.9 / 7.4 (1.08) |
| canada | **44**; 1.9 / 3.8 / 7.0 (1.12) | **277**; 1.9 / 3.6 / 6.6 (1.21) | **718**; 2.0 / 3.8 / 7.2 (1.09) | **44**; 2.0 / 3.7 / 7.0 (1.12) | **1,455**; 2.0 / 3.8 / 6.3 (1.27) | **1,579**; 2.0 / 3.9 / 7.1 (1.10) | **421**; 2.0 / 3.7 / 6.7 (1.18) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 717 (8) | 1,171 (8) | 3,267 (8) | 709 (8) | 15,287 (8) | 14,183 (8) | 1,325 (8) |
| twitter | 1,217 (8) | 2,198 (8) | 6,108 (8) | 1,089 (8) | 28,128 (8) | 37,834 (8) | 2,294 (8) |
| canada | 310 (8) | 1,813 (8) | 5,178 (8) | 310 (8) | 9,199 (8) | 11,143 (8) | 2,814 (8) |

## shared, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **420**; 1.2 / 0.9 / 1.8 (4.10) | **2,872**; 2.0 / 3.9 / 7.5 (1.07) | **183**; 2.0 / 3.8 / 7.3 (1.08) | **427**; 0.8 / 1.1 / 1.7 (4.25) | **3,517**; 2.0 / 3.9 / 7.5 (1.06) | **3,554**; 2.0 / 3.9 / 7.4 (1.07) | **3,706**; 2.0 / 3.8 / 7.4 (1.08) |
| twitter | **1,384**; 2.0 / 3.9 / 7.3 (1.09) | **12,661**; 1.9 / 3.9 / 7.4 (1.06) | **432**; 2.0 / 3.8 / 7.1 (1.09) | **1,399**; 2.0 / 3.9 / 7.1 (1.11) | **16,988**; 2.0 / 3.9 / 7.2 (1.07) | **16,248**; 2.0 / 3.9 / 7.1 (1.08) | **11,802**; 2.0 / 3.8 / 7.1 (1.05) |
| canada | **352**; 1.2 / 2.8 / 5.9 (1.22) | **4,540**; 2.0 / 3.9 / 7.4 (1.07) | **514**; 2.0 / 3.9 / 7.4 (1.07) | **353**; 1.2 / 2.9 / 5.2 (1.49) | **9,189**; 2.0 / 3.9 / 7.5 (1.07) | **6,238**; 2.0 / 3.9 / 7.4 (1.07) | **9,724**; 2.0 / 3.9 / 7.3 (1.04) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 754 (8) | 21,421 (8) | 1,336 (8) | 737 (8) | 26,385 (8) | 26,287 (8) | 27,301 (8) |
| twitter | 10,149 (8) | 94,318 (8) | 3,080 (8) | 9,999 (8) | 121,641 (8) | 114,663 (8) | 84,048 (8) |
| canada | 2,070 (8) | 33,637 (8) | 3,786 (8) | 1,824 (8) | 68,636 (8) | 46,207 (8) | 71,377 (8) |

## shared, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **102**; 1.9 / 3.7 / 6.7 (1.16) | **249**; 1.2 / 1.4 / 1.5 (5.02) |  | **101**; 2.0 / 3.7 / 7.0 (1.12) | **2,062**; 2.0 / 3.9 / 7.4 (1.07) | **1,258**; 2.0 / 3.9 / 7.4 (1.07) | **985**; 2.0 / 3.9 / 7.4 (1.07) |
| twitter | **360**; 2.0 / 3.9 / 7.3 (1.09) | **686**; 1.8 / 3.1 / 5.4 (1.46) |  | **361**; 2.0 / 3.9 / 7.4 (1.08) | **7,778**; 2.0 / 3.9 / 7.3 (1.07) | **4,690**; 2.0 / 3.9 / 7.4 (1.07) | **2,838**; 2.0 / 3.9 / 7.4 (1.07) |
| canada | **67**; 2.0 / 3.8 / 7.3 (1.08) | **110**; 1.9 / 3.7 / 6.9 (1.14) |  | **67**; 1.9 / 3.8 / 7.2 (1.10) | **1,320**; 2.0 / 3.9 / 7.5 (1.07) | **1,160**; 2.0 / 3.8 / 6.9 (1.15) | **1,096**; 2.0 / 3.9 / 7.4 (1.08) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 688 (8) | 380 (8) |  | 708 (8) | 15,322 (8) | 9,313 (8) | 7,335 (8) |
| twitter | 2,627 (8) | 3,728 (8) |  | 2,653 (8) | 56,715 (8) | 34,626 (8) | 21,112 (8) |
| canada | 489 (8) | 761 (8) |  | 479 (8) | 9,868 (8) | 8,015 (8) | 8,121 (8) |

## lines, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **94**; 2.0 / 3.9 / 7.2 (1.08) | **107**; 2.0 / 3.9 / 7.4 (1.07) | **359**; 2.0 / 3.9 / 7.4 (1.07) | **90**; 2.0 / 3.9 / 7.2 (1.07) | **1,162**; 2.0 / 3.9 / 7.4 (1.06) | **1,436**; 2.0 / 3.7 / 7.2 (1.08) | **245**; 2.0 / 3.8 / 7.2 (1.06) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 675 (8) | 791 (8) | 2,666 (8) | 647 (8) | 8,630 (8) | 10,346 (8) | 1,777 (8) |

## lines, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **82**; 2.0 / 3.7 / 7.4 (1.07) | **95**; 2.0 / 3.9 / 7.3 (1.07) | **108**; 2.0 / 3.9 / 7.5 (1.06) | **80**; 2.0 / 3.9 / 7.5 (1.06) | **882**; 2.0 / 3.9 / 7.4 (1.06) | **1,052**; 2.0 / 3.9 / 7.3 (1.07) | **234**; 2.0 / 3.8 / 7.3 (1.06) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 609 (8) | 695 (8) | 807 (8) | 594 (8) | 6,506 (8) | 7,688 (8) | 1,698 (8) |

## lines, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **114**; 2.0 / 3.9 / 5.6 (1.12) ! | **249**; 2.0 / 3.7 / 7.1 (1.08) |  | **113**; 2.0 / 3.9 / 5.5 (1.13) ! | **1,315**; 2.0 / 3.8 / 7.2 (1.11) | **651**; 1.9 / 3.5 / 6.0 (1.31) | **793**; 2.0 / 3.7 / 6.2 (1.29) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 634 (8) | 1,762 (8) |  | 624 (8) | 9,447 (8) | 3,894 (8) | 4,888 (8) |

## The machine

The frequency falls with the number of cores, which explains a part of every factor below the number of cores. The figure is that of the slowest core, while all work.

| cores | processes with a figure | median MHz | lowest median of a process |
| --- | --: | --: | --: |
| 1 | 483 | 4,800 | 4,770 |
| 2 | 483 | 4,792 | 4,699 |
| 4 | 483 | 4,695 | 4,553 |
| 8 | 483 | 4,499 | 4,430 |

6 of 1932 processes were disturbed even in the last of 4 attempts.

* waited: 6
