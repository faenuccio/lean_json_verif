# Several cores: cores-2026-12-17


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
| ours:new-tree | 2bf5f23bb487a344b09d00ccbed84f0cb8021565 |
| ours:new-document | 2bf5f23bb487a344b09d00ccbed84f0cb8021565 |
| lean-core | leanprover/lean4:v4.37.0 |
| yyjson | 6447536015f3d600f3d65323b10976103b337ca7 |
| simdjson | e1aec421bdbb6c0c177ba2c7c8ebb353faa11f5b |
| serde | 1.0.157 |

## own, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **98**; 1.4 / 3.8 / 7.2 (1.10) | **164**; 2.0 / 3.9 / 7.3 (1.08) | **445**; 2.0 / 3.9 / 7.6 (1.04) | **96**; 2.0 / 3.1 / 7.3 (1.09) | **2,046**; 1.5 / 3.4 / 7.4 (1.08) | **1,919**; 2.0 / 3.8 / 7.1 (1.07) | **175**; 2.0 / 2.9 / 6.0 (1.06) |
| twitter | **164**; 1.5 / 3.8 / 7.2 (1.10) | **277**; 1.7 / 4.2 / 7.9 (1.00) | **892**; 1.9 / 2.6 / 6.8 (1.10) | **155**; 1.5 / 3.8 / 7.2 (1.10) | **3,736**; 2.0 / 3.9 / 7.2 (1.08) | **5,317**; 2.0 / 3.9 / 7.4 (1.07) | **311**; 2.0 / 3.1 / 7.3 (1.09) |
| canada | **44**; 1.9 / 3.7 / 6.9 (1.15) | **278**; 1.9 / 3.4 / 6.3 (1.26) | **762**; 2.0 / 3.9 / 7.4 (1.07) | **44**; 1.9 / 3.7 / 6.9 (1.15) | **1,468**; 2.0 / 3.7 / 6.1 (1.26) | **1,586**; 2.0 / 3.8 / 6.8 (1.17) | **306**; 1.9 / 3.5 / 6.2 (1.24) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 704 (8) | 1,206 (8) | 3,390 (8) | 699 (8) | 15,110 (8) | 13,566 (8) | 1,044 (8) |
| twitter | 1,179 (8) | 2,202 (8) | 6,097 (8) | 1,112 (8) | 26,886 (8) | 39,376 (8) | 2,271 (8) |
| canada | 302 (8) | 1,741 (8) | 5,635 (8) | 301 (8) | 8,918 (8) | 10,728 (8) | 1,903 (8) |

## own, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **92**; 1.5 / 3.8 / 6.8 (1.09) | **152**; 2.0 / 3.9 / 7.4 (1.07) | **132**; 2.0 / 3.9 / 7.4 (1.07) | **90**; 2.0 / 3.8 / 7.3 (1.09) | **1,197**; 2.0 / 3.9 / 7.5 (1.06) | **1,154**; 1.5 / 3.8 / 7.5 (1.06) | **165**; 1.9 / 3.3 / 7.5 (1.07) |
| twitter | **157**; 1.4 / 3.8 / 7.2 (1.10) | **270**; 2.1 / 4.2 / 8.0 (1.00) | **268**; 1.5 / 4.0 / 7.6 (1.02) | **148**; 1.8 / 3.8 / 7.0 (1.10) | **3,041**; 2.0 / 3.9 / 7.4 (1.07) | **3,984**; 1.9 / 3.9 / 7.2 (1.08) | **302**; 1.9 / 3.9 / 7.2 (1.10) |
| canada | **41**; 1.9 / 3.7 / 6.9 (1.15) | **261**; 1.9 / 3.4 / 6.0 (1.29) | **307**; 2.0 / 3.8 / 7.3 (1.08) | **41**; 1.9 / 3.7 / 6.8 (1.16) | **1,269**; 2.0 / 3.3 / 6.3 (1.25) | **1,241**; 1.9 / 3.8 / 6.8 (1.16) | **296**; 1.9 / 3.3 / 5.8 (1.33) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 628 (8) | 1,125 (8) | 979 (8) | 656 (8) | 8,965 (8) | 8,622 (8) | 1,236 (8) |
| twitter | 1,131 (8) | 2,148 (8) | 2,039 (8) | 1,045 (8) | 22,562 (8) | 28,847 (8) | 2,189 (8) |
| canada | 281 (8) | 1,562 (8) | 2,244 (8) | 278 (8) | 8,008 (8) | 8,444 (8) | 1,726 (8) |

## own, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **1,692**; 2.0 / 3.7 / 6.5 (1.12) | **2,693**; 2.0 / 3.9 / 7.4 (1.07) | **184**; 2.0 / 3.9 / 7.3 (1.07) | **1,592**; 2.0 / 3.7 / 7.4 (1.08) | **3,516**; 2.0 / 3.9 / 7.4 (1.07) | **3,587**; 2.0 / 3.8 / 7.5 (1.06) | **3,759**; 1.0 / 3.8 / 6.3 (1.05) |
| twitter | **3,797**; 2.0 / 3.9 / 7.3 (1.07) | **12,118**; 2.0 / 3.9 / 7.5 (1.07) | **430**; 2.0 / 3.9 / 7.5 (1.06) | **3,828**; 2.0 / 3.9 / 6.2 (1.07) | **17,004**; 2.0 / 3.9 / 6.9 (1.06) | **16,219**; 1.9 / 3.9 / 7.5 (1.06) | **11,685**; 2.0 / 3.7 / 4.5 (1.18) |
| canada | **594**; 1.9 / 3.8 / 7.1 (1.13) | **4,562**; 2.0 / 3.4 / 4.7 (1.69) | **500**; 2.0 / 3.9 / 7.5 (1.06) | **574**; 2.0 / 3.7 / 7.0 (1.13) | **9,176**; 2.0 / 3.9 / 7.2 (1.11) | **5,729**; 2.0 / 3.9 / 7.3 (1.09) | **9,664**; 1.4 / 1.5 / 1.7 (4.16) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 10,946 (8) | 19,837 (8) | 1,339 (8) | 11,702 (8) | 25,959 (8) | 26,923 (8) | 23,802 (8) |
| twitter | 27,668 (8) | 90,681 (8) | 3,212 (8) | 23,611 (8) | 116,574 (8) | 121,109 (8) | 52,569 (8) |
| canada | 4,196 (8) | 21,517 (8) | 3,736 (8) | 4,038 (8) | 65,686 (8) | 41,696 (8) | 16,484 (8) |

## own, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **134**; 2.0 / 3.9 / 7.4 (1.08) | **272**; 2.0 / 3.9 / 6.2 (1.07) |  | **130**; 2.0 / 3.9 / 7.4 (1.08) | **2,067**; 2.0 / 3.9 / 7.5 (1.06) | **1,290**; 2.0 / 3.9 / 7.4 (1.07) | **981**; 1.4 / 2.5 / 6.3 (1.06) |
| twitter | **462**; 2.0 / 3.8 / 7.2 (1.11) | **752**; 2.0 / 3.9 / 7.3 (1.09) |  | **450**; 2.0 / 3.9 / 7.3 (1.09) | **7,769**; 2.0 / 3.9 / 7.2 (1.07) | **4,659**; 2.0 / 3.9 / 7.2 (1.09) | **2,822**; 2.0 / 3.6 / 5.6 (1.19) |
| canada | **75**; 1.9 / 3.8 / 7.2 (1.10) | **117**; 2.0 / 3.8 / 7.2 (1.09) |  | **73**; 2.0 / 3.6 / 6.1 (1.09) | **1,324**; 2.0 / 3.8 / 7.2 (1.10) | **1,151**; 2.0 / 3.8 / 6.9 (1.16) | **1,088**; 1.9 / 3.0 / 6.3 (1.20) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 988 (8) | 1,683 (8) |  | 960 (8) | 15,487 (8) | 9,610 (8) | 6,157 (8) |
| twitter | 3,328 (8) | 5,520 (8) |  | 3,302 (8) | 55,935 (8) | 33,764 (8) | 15,745 (8) |
| canada | 539 (8) | 843 (8) |  | 445 (8) | 9,552 (8) | 7,901 (8) | 6,860 (8) |

## shared, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **98**; 2.0 / 3.0 / 7.2 (1.10) | **164**; 2.0 / 3.4 / 7.3 (1.10) | **456**; 2.0 / 3.9 / 7.3 (1.08) | **96**; 2.0 / 3.8 / 6.2 (1.08) | **2,067**; 2.0 / 3.8 / 7.3 (1.08) | **1,897**; 2.0 / 3.9 / 6.3 (1.07) | **175**; 2.0 / 2.4 / 6.3 (1.06) |
| twitter | **164**; 1.5 / 3.8 / 7.0 (1.10) | **277**; 2.0 / 4.0 / 7.7 (1.00) | **895**; 1.8 / 3.8 / 6.9 (1.10) | **155**; 1.8 / 3.8 / 6.2 (1.10) | **3,731**; 2.0 / 3.9 / 7.1 (1.05) | **5,202**; 2.0 / 3.8 / 7.3 (1.07) | **311**; 2.0 / 2.7 / 5.0 (1.07) |
| canada | **44**; 2.0 / 3.7 / 6.9 (1.15) | **277**; 1.9 / 2.2 / 6.4 (1.23) | **764**; 2.0 / 3.9 / 6.2 (1.06) | **44**; 2.0 / 3.7 / 6.9 (1.14) | **1,462**; 2.0 / 3.8 / 6.6 (1.21) | **1,500**; 1.7 / 3.8 / 7.6 (1.09) | **260**; 2.3 / 3.4 / 7.5 (1.19) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 702 (8) | 1,192 (8) | 3,316 (8) | 592 (8) | 15,162 (8) | 11,906 (8) | 1,100 (8) |
| twitter | 1,156 (8) | 2,142 (8) | 6,129 (8) | 960 (8) | 26,563 (8) | 38,054 (8) | 1,548 (8) |
| canada | 302 (8) | 1,766 (8) | 4,731 (8) | 302 (8) | 9,626 (8) | 11,343 (8) | 1,956 (8) |

## shared, `use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **418**; 1.4 / 1.3 / 1.6 (4.44) | **2,700**; 2.0 / 3.9 / 7.3 (1.07) | **184**; 1.5 / 3.8 / 7.4 (1.07) | **426**; 1.3 / 1.1 / 1.7 (4.30) | **3,511**; 2.0 / 3.9 / 7.5 (1.06) | **3,599**; 2.0 / 3.6 / 6.8 (1.10) | **3,744**; 2.0 / 3.0 / 6.8 (1.05) |
| twitter | **1,378**; 1.6 / 3.8 / 7.1 (1.11) | **12,110**; 1.5 / 3.9 / 6.2 (1.07) | **435**; 1.9 / 3.8 / 6.1 (1.08) | **1,391**; 2.0 / 3.1 / 6.7 (1.15) | **17,033**; 2.0 / 3.8 / 7.5 (1.07) | **16,299**; 2.0 / 3.5 / 7.3 (1.07) | **10,880**; 2.1 / 2.8 / 7.7 (0.96) |
| canada | **335**; 1.8 / 3.1 / 6.4 (1.13) | **4,457**; 2.0 / 3.9 / 7.4 (1.03) | **515**; 1.7 / 3.4 / 7.4 (1.07) | **334**; 1.2 / 2.6 / 6.4 (1.13) | **9,209**; 2.0 / 3.9 / 6.9 (1.07) | **5,764**; 2.0 / 3.9 / 7.4 (1.07) | **9,606**; 2.0 / 2.7 / 5.9 (1.04) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 649 (8) | 19,734 (8) | 1,366 (8) | 704 (8) | 26,299 (8) | 24,294 (8) | 25,362 (8) |
| twitter | 9,735 (8) | 75,218 (8) | 2,639 (8) | 9,350 (8) | 127,681 (8) | 119,343 (8) | 83,993 (8) |
| canada | 2,160 (8) | 33,036 (8) | 3,792 (8) | 2,133 (8) | 63,168 (8) | 42,736 (8) | 56,254 (8) |

## shared, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | **103**; 1.9 / 3.5 / 6.4 (1.20) | **246**; 1.3 / 1.4 / 1.6 (4.92) |  | **101**; 2.0 / 3.7 / 6.7 (1.16) | **2,080**; 2.0 / 3.9 / 7.4 (1.07) | **1,290**; 2.0 / 3.9 / 6.3 (1.07) | **982**; 2.0 / 2.7 / 7.5 (1.06) |
| twitter | **367**; 1.8 / 3.1 / 6.8 (1.13) | **692**; 1.7 / 3.0 / 5.4 (1.47) |  | **353**; 1.8 / 3.9 / 7.2 (1.07) | **7,787**; 2.0 / 3.9 / 7.4 (1.07) | **4,635**; 1.9 / 3.9 / 6.3 (1.05) | **2,770**; 1.5 / 2.5 / 7.6 (1.04) |
| canada | **64**; 1.3 / 3.8 / 7.2 (1.06) | **106**; 1.9 / 3.7 / 6.9 (1.11) |  | **63**; 1.3 / 3.1 / 7.1 (1.06) | **1,330**; 2.0 / 3.9 / 7.4 (1.07) | **1,158**; 2.0 / 3.8 / 6.9 (1.16) | **1,100**; 2.0 / 3.2 / 7.4 (1.08) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| size_100KB | 666 (8) | 384 (8) |  | 682 (8) | 15,400 (8) | 8,083 (8) | 7,344 (8) |
| twitter | 2,511 (8) | 3,704 (8) |  | 2,556 (8) | 57,926 (8) | 29,248 (8) | 21,075 (8) |
| canada | 461 (8) | 727 (8) |  | 447 (8) | 9,824 (8) | 7,991 (8) | 8,136 (8) |

## lines, `read`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **91**; 2.0 / 3.9 / 6.3 (1.06) | **110**; 2.0 / 3.9 / 7.4 (1.07) | **355**; 2.0 / 3.9 / 7.5 (1.06) | **89**; 2.0 / 3.9 / 7.5 (1.06) | **1,134**; 2.0 / 4.0 / 7.6 (1.04) | **1,451**; 2.0 / 3.9 / 7.4 (1.06) | **241**; 2.0 / 3.0 / 5.9 (1.03) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 573 (8) | 809 (8) | 2,657 (8) | 667 (8) | 8,592 (8) | 10,720 (8) | 1,410 (8) |

## lines, `read-use`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **74**; 2.1 / 4.1 / 8.0 (0.99) | **93**; 2.0 / 3.4 / 7.7 (1.03) | **104**; 2.0 / 4.0 / 7.6 (1.04) | **73**; 2.1 / 4.2 / 8.0 (0.99) | **866**; 2.0 / 3.9 / 7.4 (1.05) | **1,065**; 2.0 / 3.8 / 7.4 (1.06) | **230**; 2.0 / 3.2 / 6.6 (1.04) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 591 (8) | 717 (8) | 789 (8) | 586 (8) | 6,389 (8) | 7,846 (8) | 1,522 (8) |

## lines, `write`

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | **104**; 2.0 / 4.0 / 6.1 (1.03) | **219**; 2.1 / 4.2 / 8.0 (0.98) |  | **101**; 2.0 / 4.1 / 5.3 (1.03) | **1,194**; 2.1 / 4.1 / 7.7 (1.01) | **330**; 2.8 / 5.8 / 10.0 (0.73) | **620**; 1.7 / 3.8 / 7.3 (1.01) |

With unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):

|  | ours:baseline | ours:new-tree | ours:new-document | lean-core | yyjson | simdjson | serde |
| --- | --: | --: | --: | --: | --: | --: | --: |
| documents_100k | 641 (8) | 1,763 (8) |  | 535 (8) | 9,242 (8) | 3,284 (8) | 4,553 (8) |

## The machine

The frequency falls with the number of cores, which explains a part of every factor below the number of cores. The figure is that of the slowest core, while all work.

| cores | processes with a figure | median MHz | lowest median of a process |
| --- | --: | --: | --: |
| 1 | 322 | 4,800 | 4,578 |
| 2 | 318 | 4,795 | 1,528 |
| 4 | 312 | 4,695 | 1,553 |
| 8 | 315 | 4,499 | 1,546 |

0 of 1288 processes were disturbed even in the last of 3 attempts.
