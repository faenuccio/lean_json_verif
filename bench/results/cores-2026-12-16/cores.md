# Several cores: ref-cores

* own: each thread reads its own copy of the text, or writes its own tree. This is the best case for any library.
* shared: all threads read the same text, or use and write the same tree. In Lean this makes the reference counts of
  the tree atomic, which costs time even with one thread.
* lines: one large file with a document on each line, shared out among the threads.

The text is small enough for the cache of a core only where its size says so; the memory and the last cache are shared by all.

12th Gen Intel(R) Core(TM) i7-12700, turbo on; the median of 2 processes. 
Each cell: **MB each second with one core**; with 2, 4 and 8 cores, the factor against it, and in brackets the processor time for each byte with 8 cores, against one core.

| library | commit or version |
| --- | --- |
| ours:baseline | d037843eb6c4d749f054fbd90a6b894c65d4a065 |
| ours:new-document | f3e78d5f54d90f1c2458e8ced2f0dc69bade5fde |
| lean-core | leanprover/lean4:v4.37.0 |
| simdjson | e1aec421bdbb6c0c177ba2c7c8ebb353faa11f5b |
| serde | 1.0.157 |
| ours:new-tree | f3e78d5f54d90f1c2458e8ced2f0dc69bade5fde |
| yyjson | 6447536015f3d600f3d65323b10976103b337ca7 |

## own, `read`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **100**; 1.5 / 3.8 / 7.2 (1.10) | **448**; 2.0 / 3.9 / 7.5 (1.06) | **95**; 1.6 / 3.8 / 7.3 (1.09) | **1,920**; 1.9 / 3.9 / 6.3 (1.06) | **174**; 2.0 / 2.7 / 5.5 (1.05) | **162**; 1.9 / 3.9 / 7.3 (1.08) | **2,048**; 2.0 / 3.9 / 7.4 (1.07) |
| twitter | **165**; 1.5 / 3.8 / 7.2 (1.10) | **1,003**; 1.5 / 3.9 / 7.4 (1.07) | **152**; 2.0 / 3.8 / 7.1 (1.11) | **5,330**; 1.9 / 3.9 / 7.2 (1.09) | **310**; 1.5 / 3.2 / 6.1 (1.09) | **312**; 1.5 / 3.8 / 7.2 (1.09) | **3,711**; 2.0 / 3.8 / 7.3 (1.07) |
| canada | **45**; 1.9 / 3.7 / 6.9 (1.15) | **720**; 2.0 / 3.8 / 6.2 (1.10) | **43**; 1.9 / 3.7 / 6.5 (1.15) | **1,585**; 2.0 / 3.8 / 6.7 (1.18) | **307**; 1.9 / 3.5 / 6.4 (1.22) | **271**; 1.9 / 3.5 / 6.3 (1.26) | **1,470**; 1.9 / 3.7 / 6.2 (1.26) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 716 (8) | 3,348 (8) | 687 (8) | 12,032 (8) | 948 (8) | 1,186 (8) | 15,229 (8) |
| twitter | 1,188 (8) | 7,421 (8) | 1,085 (8) | 38,614 (8) | 1,903 (8) | 2,239 (8) | 27,149 (8) |
| canada | 306 (8) | 4,455 (8) | 279 (8) | 10,658 (8) | 1,970 (8) | 1,706 (8) | 9,040 (8) |

## own, `read-use`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **93**; 2.0 / 3.8 / 7.2 (1.09) | **132**; 1.9 / 3.9 / 7.4 (1.08) | **89**; 2.0 / 3.8 / 7.2 (1.10) | **1,157**; 1.5 / 3.9 / 6.2 (1.06) | **166**; 1.9 / 2.7 / 7.0 (1.07) | **151**; 2.0 / 3.8 / 7.2 (1.08) | **1,178**; 2.0 / 4.0 / 7.5 (1.06) |
| twitter | **158**; 2.0 / 3.8 / 7.2 (1.11) | **300**; 2.0 / 3.9 / 7.3 (1.08) | **146**; 2.0 / 3.8 / 7.2 (1.10) | **3,982**; 2.0 / 3.8 / 7.3 (1.07) | **302**; 1.7 / 3.4 / 6.2 (1.09) | **304**; 1.8 / 3.8 / 7.2 (1.09) | **3,053**; 2.0 / 3.8 / 6.8 (1.08) |
| canada | **41**; 1.9 / 3.7 / 6.9 (1.16) | **300**; 2.0 / 3.8 / 7.2 (1.10) | **40**; 1.9 / 3.1 / 6.9 (1.14) | **1,239**; 2.0 / 3.8 / 6.8 (1.17) | **297**; 1.9 / 3.2 / 5.4 (1.37) | **252**; 1.9 / 3.5 / 6.2 (1.26) | **1,265**; 2.0 / 3.6 / 6.3 (1.25) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 674 (8) | 972 (8) | 645 (8) | 7,226 (8) | 1,166 (8) | 1,087 (8) | 8,864 (8) |
| twitter | 1,133 (8) | 2,180 (8) | 1,050 (8) | 28,980 (8) | 1,874 (8) | 2,178 (8) | 20,871 (8) |
| canada | 284 (8) | 2,161 (8) | 278 (8) | 8,431 (8) | 1,603 (8) | 1,567 (8) | 7,981 (8) |

## own, `use`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **1,654**; 1.9 / 3.8 / 7.3 (1.08) | **184**; 2.0 / 3.9 / 7.4 (1.07) | **1,561**; 2.0 / 3.9 / 6.2 (1.08) | **3,608**; 2.0 / 3.3 / 7.4 (1.06) | **3,793**; 1.0 / 3.2 / 6.0 (1.07) | **2,858**; 2.0 / 3.9 / 7.5 (1.07) | **3,510**; 2.0 / 3.9 / 7.5 (1.06) |
| twitter | **3,822**; 2.0 / 3.9 / 7.2 (1.07) | **436**; 2.0 / 3.9 / 7.4 (1.08) | **3,819**; 2.1 / 3.7 / 7.3 (1.06) | **16,335**; 2.0 / 3.9 / 7.4 (1.07) | **11,698**; 2.0 / 3.3 / 5.3 (1.23) | **12,848**; 1.7 / 3.7 / 7.0 (1.13) | **17,047**; 2.0 / 3.9 / 7.4 (1.07) |
| canada | **589**; 2.0 / 3.8 / 7.0 (1.14) | **517**; 2.0 / 3.8 / 7.2 (1.09) | **582**; 1.9 / 3.8 / 7.0 (1.14) | **5,716**; 2.0 / 3.9 / 7.2 (1.11) | **9,529**; 1.5 / 1.5 / 1.7 (4.15) | **4,445**; 1.9 / 3.4 / 4.8 (1.64) | **9,130**; 2.0 / 3.9 / 7.3 (1.10) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 12,005 (8) | 1,361 (8) | 9,601 (8) | 26,738 (8) | 22,746 (8) | 21,364 (8) | 26,440 (8) |
| twitter | 27,683 (8) | 3,204 (8) | 27,877 (8) | 120,977 (8) | 61,613 (8) | 90,258 (8) | 125,981 (8) |
| canada | 4,150 (8) | 3,743 (8) | 4,056 (8) | 41,131 (8) | 16,545 (8) | 21,392 (8) | 66,395 (8) |

## own, `write`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **132**; 2.0 / 3.9 / 7.4 (1.08) |  | **133**; 2.0 / 3.9 / 7.4 (1.08) | **1,290**; 2.0 / 3.9 / 7.5 (1.06) | **829**; 1.8 / 3.9 / 7.4 (1.03) | **274**; 2.0 / 3.9 / 7.2 (1.08) | **2,079**; 2.0 / 3.9 / 7.4 (1.07) |
| twitter | **458**; 2.0 / 3.9 / 7.1 (1.10) |  | **457**; 2.0 / 3.8 / 7.2 (1.10) | **4,700**; 2.0 / 3.9 / 7.2 (1.08) | **2,827**; 2.0 / 3.2 / 5.0 (1.18) | **752**; 2.0 / 4.0 / 7.5 (1.06) | **7,769**; 2.0 / 3.9 / 7.4 (1.07) |
| canada | **73**; 2.0 / 3.8 / 7.3 (1.09) |  | **74**; 2.0 / 3.9 / 6.0 (1.09) | **1,148**; 2.0 / 3.8 / 6.9 (1.16) | **1,088**; 1.9 / 3.6 / 5.6 (1.19) | **116**; 2.0 / 3.8 / 6.0 (1.09) | **1,318**; 2.0 / 3.9 / 6.0 (1.09) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 975 (8) |  | 982 (8) | 9,620 (8) | 6,148 (8) | 1,988 (8) | 15,373 (8) |
| twitter | 3,245 (8) |  | 3,291 (8) | 34,036 (8) | 14,107 (8) | 5,653 (8) | 57,528 (8) |
| canada | 531 (8) |  | 443 (8) | 7,869 (8) | 6,104 (8) | 698 (8) | 7,955 (8) |

## shared, `read`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **99**; 1.9 / 3.8 / 7.1 (1.10) | **450**; 1.9 / 3.8 / 7.4 (1.08) | **95**; 2.0 / 3.8 / 7.1 (1.10) | **1,898**; 2.0 / 3.9 / 4.8 (1.08) | **174**; 1.5 / 2.9 / 7.5 (1.06) | **161**; 1.9 / 3.8 / 7.3 (1.09) | **2,044**; 2.0 / 3.9 / 7.5 (1.07) |
| twitter | **165**; 1.7 / 3.8 / 6.1 (1.10) | **894**; 1.2 / 4.3 / 8.1 (1.06) | **152**; 1.3 / 3.8 / 7.1 (1.11) | **5,214**; 2.0 / 3.9 / 7.5 (1.06) | **311**; 2.0 / 3.1 / 6.3 (1.08) | **313**; 2.0 / 3.1 / 7.1 (1.10) | **3,667**; 2.0 / 3.4 / 7.7 (1.04) |
| canada | **44**; 2.0 / 3.7 / 6.8 (1.15) | **719**; 1.6 / 3.9 / 7.3 (1.09) | **43**; 2.0 / 3.7 / 7.0 (1.15) | **1,575**; 2.0 / 3.9 / 7.1 (1.11) | **307**; 1.9 / 3.4 / 6.4 (1.23) | **273**; 1.6 / 3.0 / 6.3 (1.23) | **1,463**; 1.9 / 3.8 / 6.4 (1.24) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 707 (8) | 3,315 (8) | 670 (8) | 9,138 (8) | 1,305 (8) | 1,179 (8) | 15,308 (8) |
| twitter | 1,001 (8) | 7,255 (8) | 1,085 (8) | 38,932 (8) | 1,970 (8) | 2,228 (8) | 28,104 (8) |
| canada | 302 (8) | 5,240 (8) | 299 (8) | 11,165 (8) | 1,963 (8) | 1,726 (8) | 9,369 (8) |

## shared, `use`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **418**; 1.6 / 1.2 / 1.8 (4.14) | **185**; 1.7 / 3.2 / 7.3 (1.08) | **388**; 1.9 / 1.2 / 2.1 (3.51) | **3,607**; 2.0 / 3.9 / 7.4 (1.06) | **3,785**; 2.0 / 2.5 / 6.1 (1.06) | **2,870**; 2.0 / 3.9 / 7.3 (1.07) | **3,505**; 1.6 / 3.6 / 7.5 (1.07) |
| twitter | **1,382**; 2.0 / 3.5 / 6.7 (1.15) | **436**; 1.8 / 3.2 / 7.0 (1.11) | **1,389**; 2.0 / 3.9 / 6.9 (1.13) | **16,304**; 1.8 / 3.9 / 7.4 (1.07) | **11,625**; 2.0 / 2.6 / 6.1 (1.03) | **12,917**; 2.0 / 3.9 / 7.3 (1.07) | **16,923**; 2.0 / 3.9 / 7.4 (1.06) |
| canada | **335**; 2.0 / 3.1 / 5.7 (1.08) | **516**; 1.9 / 3.2 / 7.4 (1.07) | **335**; 1.5 / 3.4 / 6.5 (1.11) | **5,762**; 2.0 / 3.7 / 7.4 (1.07) | **9,771**; 1.9 / 3.2 / 6.3 (1.06) | **4,315**; 2.0 / 3.9 / 6.9 (1.03) | **9,170**; 2.0 / 3.2 / 7.3 (1.07) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 732 (8) | 1,348 (8) | 798 (8) | 26,816 (8) | 23,153 (8) | 20,943 (8) | 26,211 (8) |
| twitter | 9,223 (8) | 3,055 (8) | 9,558 (8) | 121,076 (8) | 70,398 (8) | 94,041 (8) | 125,133 (8) |
| canada | 1,924 (8) | 3,802 (8) | 2,193 (8) | 42,470 (8) | 62,011 (8) | 29,694 (8) | 67,034 (8) |

## shared, `write`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **102**; 1.9 / 3.8 / 6.9 (1.14) |  | **103**; 2.0 / 3.7 / 6.5 (1.19) | **1,284**; 2.0 / 3.9 / 7.5 (1.07) | **984**; 1.6 / 3.9 / 6.8 (1.07) | **247**; 1.2 / 1.4 / 1.5 (5.08) | **2,062**; 2.0 / 3.2 / 7.5 (1.06) |
| twitter | **363**; 1.9 / 3.7 / 6.0 (1.09) |  | **306**; 2.0 / 4.1 / 8.4 (1.06) | **4,654**; 2.0 / 3.7 / 7.4 (1.07) | **2,846**; 2.0 / 3.1 / 5.6 (1.06) | **699**; 1.6 / 3.0 / 4.5 (1.45) | **7,814**; 2.0 / 3.9 / 7.3 (1.07) |
| canada | **62**; 2.0 / 3.8 / 7.2 (1.05) |  | **63**; 1.8 / 3.8 / 7.1 (1.06) | **1,168**; 2.0 / 3.8 / 6.8 (1.16) | **1,095**; 2.0 / 3.5 / 4.9 (1.06) | **107**; 1.9 / 3.6 / 6.8 (1.13) | **1,327**; 2.0 / 3.9 / 7.4 (1.08) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 701 (8) |  | 669 (8) | 9,572 (8) | 6,725 (8) | 381 (8) | 15,463 (8) |
| twitter | 2,169 (8) |  | 2,580 (8) | 34,303 (8) | 15,832 (8) | 3,181 (8) | 56,890 (8) |
| canada | 451 (8) |  | 447 (8) | 7,993 (8) | 5,317 (8) | 725 (8) | 9,799 (8) |

## lines, `read`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **93**; 2.0 / 3.9 / 7.4 (1.07) | **357**; 2.0 / 3.9 / 7.4 (1.07) | **88**; 2.0 / 3.9 / 7.3 (1.07) | **1,460**; 1.6 / 3.9 / 7.2 (1.09) | **242**; 2.0 / 2.4 / 5.4 (1.04) | **108**; 2.0 / 3.9 / 7.5 (1.06) | **1,139**; 2.0 / 4.0 / 7.5 (1.04) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 691 (8) | 2,660 (8) | 642 (8) | 10,538 (8) | 1,316 (8) | 812 (8) | 8,587 (8) |

## lines, `read-use`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **75**; 2.1 / 4.2 / 8.0 (0.99) | **104**; 2.0 / 4.0 / 6.5 (1.02) | **72**; 2.1 / 4.1 / 7.9 (1.00) | **1,065**; 2.0 / 3.9 / 6.0 (1.06) | **230**; 2.0 / 3.8 / 7.4 (1.04) | **92**; 2.0 / 4.0 / 7.7 (1.03) | **863**; 1.5 / 4.0 / 7.5 (1.05) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 599 (8) | 677 (8) | 574 (8) | 6,440 (8) | 1,706 (8) | 710 (8) | 6,426 (8) |

## lines, `write`

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **102**; 2.0 / 4.1 / 6.3 (1.02) |  | **103**; 2.0 / 4.1 / 6.2 (1.03) | **380**; 2.4 / 5.0 / 9.1 (0.84) | **608**; 2.2 / 3.9 / 7.8 (1.01) | **218**; 2.1 / 4.2 / 7.9 (0.98) | **1,186**; 2.1 / 4.1 / 7.9 (1.01) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-document | lean-core | simdjson | serde | ours:new-tree | yyjson |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 640 (8) |  | 642 (8) | 3,441 (8) | 4,751 (8) | 1,725 (8) | 9,348 (8) |

## The machine

The frequency falls with the number of cores, which explains a part of every factor below the number of cores. The figure is that of the slowest core, while all work.

| cores | processes with a figure | median MHz | lowest median of a process |
| --- | --: | --: | --: |
| 1 | 48 | 4,799 | 4,763 |
| 2 | 47 | 4,791 | 4,596 |
| 4 | 48 | 4,695 | 4,595 |
| 8 | 48 | 4,499 | 2,954 |

0 of 1288 processes were disturbed even in the last of 3 attempts.
