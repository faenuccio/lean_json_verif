# Several cores: cores-2026-12-17

Measured by:

```
bench/bench.py cores --name cores-2026-12-17 --ways own
bench/bench.py cores --name cores-2026-12-17 --add --ways shared lines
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
| size_100KB | **100**; 2.0 / 3.8 / 7.2 (1.09) | **167**; 2.0 / 3.9 / 7.1 (1.09) | **455**; 2.0 / 4.0 / 7.4 (1.05) | **95**; 2.0 / 3.8 / 7.3 (1.10) | **2,057**; 2.0 / 3.9 / 7.5 (1.06) | **1,908**; 2.0 / 3.9 / 7.5 (1.06) | **177**; 2.0 / 3.9 / 7.5 (1.07) |
| twitter | **167**; 2.0 / 3.8 / 7.1 (1.11) | **280**; 2.1 / 4.2 / 7.6 (1.00) | **921**; 2.0 / 3.9 / 7.2 (1.07) | **154**; 2.0 / 3.8 / 6.9 (1.11) | **3,695**; 2.0 / 3.9 / 7.4 (1.06) | **5,295**; 2.0 / 3.9 / 7.4 (1.07) | **316**; 2.0 / 3.9 / 7.3 (1.10) |
| canada | **44**; 1.9 / 3.7 / 6.9 (1.15) | **292**; 1.9 / 3.4 / 6.3 (1.25) | **816**; 2.0 / 3.8 / 7.0 (1.14) | **44**; 2.0 / 3.7 / 6.9 (1.14) | **1,471**; 2.0 / 3.7 / 6.1 (1.26) | **1,583**; 2.0 / 3.8 / 6.8 (1.17) | **421**; 1.9 / 3.6 / 6.4 (1.21) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 722 (8) | 1,182 (8) | 3,350 (8) | 693 (8) | 15,334 (8) | 14,332 (8) | 1,319 (8) |
| twitter | 1,193 (8) | 2,132 (8) | 6,615 (8) | 1,057 (8) | 27,483 (8) | 39,422 (8) | 2,291 (8) |
| canada | 300 (8) | 1,838 (8) | 5,700 (8) | 303 (8) | 9,015 (8) | 10,708 (8) | 2,696 (8) |

## own, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **95**; 2.0 / 3.8 / 7.2 (1.10) | **155**; 2.0 / 3.9 / 7.3 (1.08) | **132**; 2.0 / 3.9 / 7.4 (1.07) | **90**; 2.0 / 3.8 / 7.3 (1.09) | **1,183**; 2.0 / 3.9 / 7.4 (1.08) | **1,148**; 2.0 / 3.9 / 7.5 (1.06) | **168**; 2.0 / 3.9 / 7.1 (1.08) |
| twitter | **160**; 2.0 / 3.8 / 6.9 (1.11) | **273**; 2.1 / 4.2 / 7.9 (1.00) | **268**; 2.0 / 4.2 / 8.0 (0.99) | **148**; 2.0 / 3.8 / 7.2 (1.10) | **3,061**; 2.0 / 3.8 / 7.3 (1.08) | **3,973**; 2.0 / 3.9 / 7.3 (1.07) | **307**; 2.0 / 3.9 / 7.2 (1.10) |
| canada | **41**; 1.9 / 3.7 / 6.7 (1.16) | **276**; 1.9 / 3.4 / 6.0 (1.30) | **315**; 2.0 / 3.8 / 7.2 (1.11) | **41**; 2.0 / 3.7 / 6.8 (1.15) | **1,268**; 2.0 / 3.7 / 6.2 (1.24) | **1,239**; 2.0 / 3.7 / 6.8 (1.16) | **404**; 1.9 / 3.4 / 5.7 (1.39) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 682 (8) | 1,140 (8) | 973 (8) | 652 (8) | 8,792 (8) | 8,653 (8) | 1,201 (8) |
| twitter | 1,108 (8) | 2,158 (8) | 2,132 (8) | 1,062 (8) | 22,410 (8) | 28,994 (8) | 2,214 (8) |
| canada | 275 (8) | 1,662 (8) | 2,254 (8) | 276 (8) | 7,860 (8) | 8,466 (8) | 2,314 (8) |

## own, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **1,667**; 1.9 / 3.9 / 7.2 (1.09) | **2,771**; 2.0 / 3.9 / 7.5 (1.07) | **183**; 2.0 / 3.9 / 7.2 (1.07) | **1,556**; 1.9 / 3.9 / 7.4 (1.07) | **3,481**; 2.0 / 3.9 / 7.5 (1.06) | **3,610**; 2.0 / 3.9 / 7.4 (1.07) | **3,572**; 2.0 / 3.9 / 7.4 (1.07) |
| twitter | **3,826**; 2.0 / 3.9 / 7.2 (1.08) | **12,177**; 2.0 / 3.9 / 7.4 (1.07) | **432**; 2.0 / 3.9 / 7.3 (1.08) | **3,841**; 2.1 / 3.9 / 7.2 (1.08) | **17,187**; 1.9 / 3.8 / 7.4 (1.07) | **16,450**; 2.0 / 3.8 / 7.3 (1.07) | **11,648**; 2.0 / 3.8 / 5.9 (1.29) |
| canada | **597**; 2.0 / 3.8 / 7.1 (1.13) | **4,939**; 2.0 / 3.2 / 4.3 (1.82) | **511**; 2.0 / 3.8 / 7.1 (1.09) | **582**; 1.9 / 3.8 / 7.0 (1.14) | **9,158**; 2.0 / 3.9 / 6.9 (1.11) | **5,713**; 2.0 / 3.8 / 7.3 (1.09) | **9,728**; 1.4 / 1.5 / 1.8 (4.52) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 11,953 (8) | 20,702 (8) | 1,324 (8) | 11,478 (8) | 26,211 (8) | 26,883 (8) | 26,493 (8) |
| twitter | 27,515 (8) | 89,868 (8) | 3,170 (8) | 27,759 (8) | 126,375 (8) | 120,620 (8) | 68,463 (8) |
| canada | 4,229 (8) | 21,428 (8) | 3,639 (8) | 4,069 (8) | 63,312 (8) | 41,675 (8) | 17,141 (8) |

## own, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **132**; 2.0 / 3.9 / 7.2 (1.09) | **268**; 2.0 / 3.9 / 7.4 (1.07) |  | **133**; 2.0 / 3.9 / 7.4 (1.08) | **2,073**; 2.0 / 3.9 / 7.4 (1.07) | **1,284**; 2.0 / 3.9 / 7.4 (1.06) | **920**; 2.0 / 3.9 / 7.4 (1.06) |
| twitter | **451**; 2.0 / 3.8 / 7.2 (1.10) | **721**; 2.0 / 3.9 / 7.3 (1.09) |  | **454**; 2.0 / 3.8 / 7.3 (1.10) | **7,794**; 2.0 / 3.9 / 7.4 (1.07) | **4,689**; 2.0 / 3.8 / 7.1 (1.07) | **2,185**; 2.0 / 3.9 / 6.6 (1.17) |
| canada | **74**; 2.0 / 3.8 / 7.0 (1.10) | **114**; 2.0 / 3.8 / 7.2 (1.10) |  | **72**; 2.0 / 3.9 / 7.1 (1.09) | **1,323**; 2.0 / 3.9 / 7.2 (1.10) | **1,159**; 2.0 / 3.8 / 6.7 (1.17) | **1,086**; 1.9 / 3.6 / 6.5 (1.20) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 952 (8) | 1,984 (8) |  | 981 (8) | 15,368 (8) | 9,544 (8) | 6,850 (8) |
| twitter | 3,262 (8) | 5,266 (8) |  | 3,292 (8) | 57,553 (8) | 33,293 (8) | 14,471 (8) |
| canada | 519 (8) | 823 (8) |  | 513 (8) | 9,551 (8) | 7,719 (8) | 7,086 (8) |

## shared, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **101**; 2.0 / 3.8 / 7.2 (1.10) | **166**; 2.0 / 3.8 / 7.2 (1.09) | **463**; 2.0 / 3.8 / 7.2 (1.08) | **95**; 2.0 / 3.8 / 7.3 (1.09) | **2,042**; 2.0 / 3.9 / 7.5 (1.07) | **1,917**; 2.0 / 3.9 / 7.4 (1.07) | **177**; 2.0 / 3.8 / 7.5 (1.06) |
| twitter | **167**; 2.0 / 3.8 / 7.2 (1.10) | **280**; 2.1 / 4.2 / 7.8 (1.01) | **922**; 2.0 / 3.7 / 7.0 (1.11) | **154**; 2.0 / 3.7 / 7.2 (1.10) | **3,744**; 2.0 / 3.9 / 7.2 (1.06) | **5,231**; 2.0 / 3.8 / 7.5 (1.07) | **315**; 2.0 / 3.9 / 7.4 (1.07) |
| canada | **44**; 2.0 / 3.7 / 6.9 (1.15) | **291**; 1.9 / 3.5 / 6.3 (1.25) | **814**; 2.0 / 3.9 / 7.1 (1.11) | **44**; 2.0 / 3.7 / 6.9 (1.15) | **1,468**; 2.0 / 3.8 / 6.3 (1.27) | **1,581**; 2.0 / 3.8 / 7.2 (1.11) | **422**; 1.9 / 3.7 / 6.5 (1.21) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 721 (8) | 1,204 (8) | 3,351 (8) | 694 (8) | 15,266 (8) | 14,165 (8) | 1,321 (8) |
| twitter | 1,204 (8) | 2,178 (8) | 6,481 (8) | 1,107 (8) | 27,007 (8) | 39,038 (8) | 2,333 (8) |
| canada | 303 (8) | 1,842 (8) | 5,804 (8) | 303 (8) | 9,186 (8) | 11,342 (8) | 2,747 (8) |

## shared, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **420**; 0.9 / 1.1 / 1.7 (4.41) | **2,783**; 2.0 / 3.9 / 7.4 (1.07) | **184**; 2.0 / 3.8 / 7.3 (1.08) | **426**; 0.5 / 1.2 / 1.5 (4.53) | **3,519**; 2.0 / 3.9 / 7.5 (1.07) | **3,615**; 2.0 / 3.8 / 7.4 (1.07) | **3,576**; 2.0 / 3.9 / 7.3 (1.07) |
| twitter | **1,384**; 2.0 / 3.9 / 6.9 (1.13) | **12,113**; 2.0 / 3.9 / 7.4 (1.06) | **433**; 1.9 / 3.8 / 7.2 (1.09) | **1,392**; 2.0 / 3.8 / 6.7 (1.16) | **16,859**; 2.0 / 3.9 / 7.3 (1.06) | **16,339**; 2.0 / 3.9 / 7.2 (1.06) | **11,712**; 2.0 / 3.9 / 7.1 (1.06) |
| canada | **336**; 1.2 / 2.5 / 6.2 (1.18) | **4,784**; 2.0 / 3.9 / 7.5 (1.02) | **512**; 2.0 / 3.9 / 7.4 (1.07) | **335**; 2.0 / 3.7 / 6.7 (1.09) | **9,214**; 2.0 / 3.9 / 7.4 (1.07) | **5,705**; 2.0 / 3.9 / 7.5 (1.06) | **9,764**; 1.9 / 3.8 / 7.2 (1.06) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 706 (8) | 20,675 (8) | 1,342 (8) | 659 (8) | 26,222 (8) | 26,894 (8) | 25,937 (8) |
| twitter | 9,563 (8) | 90,140 (8) | 3,136 (8) | 9,315 (8) | 122,963 (8) | 117,432 (8) | 82,696 (8) |
| canada | 2,084 (8) | 35,953 (8) | 3,788 (8) | 2,235 (8) | 68,598 (8) | 42,891 (8) | 70,626 (8) |

## shared, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **102**; 2.0 / 3.8 / 6.8 (1.13) | **241**; 1.3 / 1.5 / 1.6 (4.85) |  | **103**; 2.0 / 3.6 / 6.6 (1.17) | **2,071**; 2.0 / 3.9 / 7.4 (1.07) | **1,300**; 2.0 / 3.7 / 7.4 (1.08) | **935**; 2.0 / 3.8 / 7.4 (1.08) |
| twitter | **361**; 2.0 / 3.8 / 7.2 (1.09) | **651**; 1.8 / 3.2 / 5.5 (1.44) |  | **366**; 1.9 / 3.8 / 6.8 (1.12) | **7,832**; 2.0 / 3.9 / 7.4 (1.07) | **4,669**; 2.0 / 3.9 / 7.4 (1.06) | **2,191**; 2.0 / 3.9 / 7.5 (1.06) |
| canada | **63**; 2.0 / 3.8 / 7.3 (1.04) | **105**; 1.9 / 3.7 / 6.9 (1.10) |  | **63**; 2.0 / 3.8 / 7.3 (1.05) | **1,331**; 2.0 / 3.9 / 7.4 (1.08) | **1,156**; 2.0 / 3.8 / 6.9 (1.16) | **1,094**; 2.0 / 3.9 / 7.4 (1.08) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 696 (8) | 379 (8) |  | 680 (8) | 15,345 (8) | 9,591 (8) | 6,882 (8) |
| twitter | 2,603 (8) | 3,588 (8) |  | 2,500 (8) | 58,137 (8) | 34,715 (8) | 16,328 (8) |
| canada | 461 (8) | 727 (8) |  | 455 (8) | 9,828 (8) | 7,998 (8) | 8,075 (8) |

## lines, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **92**; 2.0 / 3.9 / 7.3 (1.07) | **108**; 2.0 / 3.8 / 7.3 (1.07) | **361**; 2.0 / 3.9 / 7.4 (1.06) | **89**; 2.0 / 3.9 / 7.5 (1.06) | **1,145**; 2.0 / 3.9 / 7.5 (1.05) | **1,459**; 2.0 / 3.9 / 7.3 (1.06) | **234**; 2.0 / 3.8 / 7.4 (1.03) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 678 (8) | 794 (8) | 2,685 (8) | 666 (8) | 8,612 (8) | 10,705 (8) | 1,742 (8) |

## lines, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **75**; 2.1 / 4.1 / 8.0 (0.99) | **92**; 2.0 / 4.0 / 7.7 (1.03) | **103**; 2.0 / 4.0 / 7.7 (1.03) | **73**; 2.1 / 4.1 / 7.9 (1.00) | **862**; 2.0 / 4.0 / 7.5 (1.05) | **1,068**; 2.0 / 3.9 / 7.4 (1.06) | **227**; 2.0 / 3.8 / 7.3 (1.05) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 599 (8) | 708 (8) | 797 (8) | 580 (8) | 6,480 (8) | 7,898 (8) | 1,666 (8) |

## lines, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **102**; 2.0 / 4.1 / 6.2 (1.04) ! | **213**; 2.1 / 4.2 / 8.1 (0.97) |  | **102**; 2.0 / 4.1 / 6.1 (1.04) ! | **1,212**; 2.1 / 4.1 / 7.7 (1.04) | **395**; 2.4 / 5.0 / 9.2 (0.85) | **610**; 2.2 / 4.4 / 7.8 (1.03) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 633 (8) | 1,721 (8) |  | 626 (8) | 9,285 (8) | 3,644 (8) | 4,740 (8) |

## The machine

The frequency falls with the number of cores, which explains a part of every factor below the number of cores. The figure is that of the slowest core, while all work.

| cores | processes with a figure | median MHz | lowest median of a process |
| --- | --: | --: | --: |
| 1 | 483 | 4,800 | 4,695 |
| 2 | 483 | 4,795 | 4,695 |
| 4 | 483 | 4,695 | 4,500 |
| 8 | 483 | 4,499 | 4,418 |

7 of 1932 processes were disturbed even in the last of 4 attempts.

* others busy: 1

* sibling busy: 1

* waited: 7
