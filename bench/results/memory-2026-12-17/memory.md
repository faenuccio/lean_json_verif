# Memory: memory-2026-12-17

**Remark.** The new library was built from commit 64c42d4ef4, a state of the branch of pull request 28. For commit 2bf5f23 of the branch master, the compiler gives the same C code for every part of the library that runs here, and for the driver: only `Deriving.c` differs, which runs while a program is compiled. So this can be repeated with `steps.toml` as it is.

Bytes for each byte of the text: **peak / kept / allocated**, at the largest of the sizes 1, 4, 16 MB, beyond what was there before the operation.

A process of its own does each operation once and keeps the result. Before, it does the same on a small text, so that the
program and its libraries are in memory. Three figures, each less that before the operation:

* peak: the highest resident memory (VmHWM) during the operation. What was freed but not yet given back counts too;
* kept: the resident memory afterwards, when all free memory was given back to the system;
* allocated: the bytes of all blocks in use, as the allocator counts them: mimalloc for Lean, the C library for the others
  and for large integers. This includes room that was reserved and never touched, which costs addresses and not memory.

Pages are 4 KB here: with the pages of 2 MB that Linux takes by default, small inputs seem to need up to twice as much.

The text itself is not counted when it is read, and the tree or data not when they are written; a result below 0 means that the operation freed what it was given. `read-use` of `nested` includes the stack of the driver, which visits values recursively. A document keeps the text alive, so add 1 to what it keeps. 
The text written is part of what is kept. `~`: the peak or what is kept differs by more than 15 % and 0.1 between the two larger sizes.

| library | commit or version |
| --- | --- |
| ours:baseline | d037843eb6c4d749f054fbd90a6b894c65d4a065 |
| ours:new-tree | 64c42d4ef4651723581b7c2f8e96fe7d788ee4f8 |
| ours:new-document | 64c42d4ef4651723581b7c2f8e96fe7d788ee4f8 |
| yyjson | 6447536015f3d600f3d65323b10976103b337ca7 |
| simdjson | e1aec421bdbb6c0c177ba2c7c8ebb353faa11f5b |
| serde | 1.0.157 |
| lean-core | leanprover/lean4:v4.37.0 |

| text | |
| --- | --- |
| naturals | numbers of 6 digits |
| floats | numbers of 17 digits |
| short_strings | strings of 8 letters |
| long_strings | strings of 2000 letters |
| escaped_strings | strings of 1000 letters and 500 escapes |
| one_string | a single string |
| objects | objects with 2 members |
| records | records with 6 members |
| map | one object with many names |
| nested | arrays in each other |

## `read`: read into a tree or document, which is kept

|  | ours:baseline | ours:new-tree | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| naturals | 8.66 / 6.87 / 7.35 | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 | 3.29 / 3.29 / 3.67 | 3.43 / 3.43 / 13.7 | 4.58 / 4.57 / 8.39 | 8.66 / 6.87 / 7.35 |
| floats | 6.78 / 5.38 / 5.80 | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 | 1.83 / 1.83 / 3.67 | 1.24 / 1.24 / 13.7 | 1.66 / 1.65 / 2.10 | 6.78 / 5.38 / 5.80 |
| short_strings | 7.73 / 6.56 / 6.67 | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 | 2.45 / 2.45 / 3.67 | 2.64 / 2.64 / 13.7 | 5.82 / 5.82 / 7.10 | 7.73 / 6.56 / 6.67 |
| long_strings | 3.07 / 2.06 / 2.06 | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 | 1.01 / 1.01 / 3.67 | 1.01 / 1.01 / 13.7 | 1.02 / 1.02 / 1.02 | 3.07 / 2.06 / 2.06 |
| escaped_strings | 2.04 / 1.04 / 1.04 | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 | 1.01 / 1.01 / 3.67 | 0.76 / 0.76 / 13.7 | 0.78 / 0.78 / 0.78 | 2.04 / 1.04 / 1.04 |
| one_string | 3.85 / 1.00 / 1.90 | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 | 1.00 / 1.00 / 1.00 | 1.00 / 1.00 / 13.7 | 1.00 / 1.00 / 1.00 | 3.84 / 1.00 / 1.90 |
| objects | 14.0 / 13.0 / 13.0 | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 | 4.83 / 4.83 / 5.00 | 5.27 / 5.27 / 13.7 | 35.2 / 35.2 / 35.8 | 13.3 / 12.3 / 12.3 |
| records | 10.3 / 9.33 / 9.34 | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 | 3.24 / 3.24 / 3.67 | 3.50 / 3.50 / 13.7 | 10.3 / 10.3 / 10.5 | 10.3 / 9.26 / 9.26 |
| map | 10.5 / 9.52 / 9.50 | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 | 3.00 / 3.00 / 3.67 | 3.50 / 3.50 / 13.7 | 8.81 / 8.81 / 8.81 | 10.5 / 9.52 / 9.50 |
| nested | crash | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 | 9.00 / 9.00 / 10.0 | 3.99 / 0.01 / 0 (rejected) | 0 / 0 / 0 (rejected) | 1.15 / 0.11 / 0 ~ (rejected) |

## `read-use`: read, then use every value

|  | ours:baseline | ours:new-tree | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| naturals | 8.66 / 6.87 / 7.35 | 10.8 / 8.03 / 9.22 | 2.29 / 2.29 / 8.13 | 3.29 / 3.29 / 3.67 | 3.43 / 3.43 / 13.7 | 4.58 / 4.57 / 8.39 | 8.66 / 6.87 / 7.35 |
| floats | 6.78 / 5.38 / 5.80 | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 | 1.83 / 1.83 / 3.67 | 1.24 / 1.24 / 13.7 | 1.66 / 1.65 / 2.10 | 6.78 / 5.38 / 5.80 |
| short_strings | 7.73 / 6.56 / 6.67 | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 | 2.45 / 2.45 / 3.67 | 2.64 / 2.64 / 13.7 | 5.82 / 5.82 / 7.10 | 7.73 / 6.56 / 6.67 |
| long_strings | 3.07 / 2.06 / 2.06 | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 | 1.01 / 1.01 / 3.67 | 1.01 / 1.01 / 13.7 | 1.02 / 1.02 / 1.02 | 3.07 / 2.06 / 2.06 |
| escaped_strings | 2.04 / 1.04 / 1.04 | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 | 1.01 / 1.01 / 3.67 | 0.76 / 0.76 / 13.7 | 0.78 / 0.78 / 0.78 | 2.04 / 1.04 / 1.04 |
| one_string | 3.84 / 1.00 / 1.90 | 2.00 / 1.00 / 1.05 | 2.00 / 0 / 0 | 1.00 / 1.00 / 1.00 | 1.00 / 1.00 / 13.7 | 1.00 / 1.00 / 1.00 | 3.85 / 1.00 / 1.90 |
| objects | 14.0 / 13.0 / 13.0 | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 | 4.83 / 4.83 / 5.00 | 5.27 / 5.27 / 13.7 | 35.2 / 35.2 / 35.8 | 13.3 / 12.3 / 12.3 |
| records | 10.3 / 9.33 / 9.34 | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 | 3.24 / 3.24 / 3.67 | 3.50 / 3.50 / 13.7 | 10.3 / 10.3 / 10.5 | 10.3 / 9.26 / 9.26 |
| map | 10.5 / 9.52 / 9.50 | 12.7 / 7.03 / 7.95 | 2.00 / 2.00 / 8.03 | 3.00 / 3.00 / 3.67 | 3.50 / 3.50 / 13.7 | 8.81 / 8.81 / 8.81 | 10.5 / 9.52 / 9.50 |
| nested | crash | 84.6 / 76.1 / 28.0 | 60.0 / 48.0 / 8.13 | crash | 3.99 / 0.01 / 0 (rejected) | 0 / 0 / 0 (rejected) | 1.15 / 0.11 / 0 ~ (rejected) |

## `read-typed`: read into a given type

|  | ours:baseline | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| naturals | 8.66 / 1.16 / 1.64 | 4.53 / 1.15 / 2.36 ~ | 4.41 / 1.14 / 1.14 | 3.22 / 2.29 / 7.77 | 1.15 / 1.14 / 2.10 | 8.66 / 1.16 / 1.64 |
| floats | 6.75 / 1.25 / 1.68 | 2.07 / 1.24 / 1.41 | 2.21 / 0.41 / 0.41 | 0.94 / 0.83 / 6.19 | 0.42 / 0.41 / 0.52 | 6.75 / 1.25 / 1.68 |
| short_strings | 7.73 / 5.11 / 5.22 | 6.56 / 5.10 / 5.48 | 5.33 / 2.91 / 2.91 | 5.44 / 4.36 / 9.86 | 5.09 / 5.09 / 6.06 | 7.73 / 5.11 / 5.22 |
| long_strings | 3.07 / 2.06 / 2.05 | 1.04 / 1.03 / 1.03 | 2.01 / 1.02 / 1.02 | 2.03 / 2.03 / 6.69 | 1.02 / 1.02 / 1.02 | 3.07 / 2.06 / 2.05 |
| escaped_strings | 2.04 / 1.03 / 1.03 | 0.80 / 0.78 / 0.77 | 1.78 / 0.77 / 0.77 | 1.53 / 1.53 / 6.44 | 0.77 / 0.77 / 0.77 | 2.04 / 1.03 / 1.03 |
| records | 10.4 / 8.30 / 2.74 | 4.73 / 2.46 / 2.52 | 5.12 / 1.89 / 1.89 | 3.99 / 3.35 / 8.44 | 2.66 / 2.66 / 3.31 | 10.3 / 8.30 / 2.74 |
| map | 10.5 / 7.03 / 7.00 | 8.01 / 6.01 / 6.00 | 7.98 / 5.00 / 5.00 | 6.69 / 6.69 / 10.7 | 6.14 / 6.14 / 6.14 | 10.5 / 7.03 / 7.00 |

## `read-pieces`: `Reader`, from pieces of 64 KB

|  | ours:new-document |
| --- | --: |
| naturals | 8.34 / 3.29 / 5.51 |
| floats | 3.91 / 2.12 / 2.16 ~ |
| short_strings | 5.43 / 2.51 / 3.41 |
| long_strings | 3.06 / 1.25 / 1.06 |
| escaped_strings | 3.06 / 1.25 / 1.06 |
| one_string | 3.05 / 1.00 / 1.05 |
| objects | 10.0 / 4.84 / 5.51 |
| records | 8.42 / 3.24 / 5.50 |
| map | 8.23 / 3.01 / 5.73 |
| nested | 22.7 / 9.03 / 9.70 |

## `read-stream`: `Doc.parseStream`

|  | ours:new-document |
| --- | --: |
| naturals | 6.99 / 2.34 / 4.46 |
| floats | 3.77 / 0.83 / 1.11 |
| short_strings | 4.83 / 1.46 / 2.36 |
| long_strings | 1.97 / 0.25 / 0.01 ~ |
| escaped_strings | 1.97 / 0.25 / 0.01 ~ |
| one_string | 1.96 / 0 / 0 |
| objects | 8.01 / 3.88 / 4.46 |
| records | 6.67 / 2.29 / 4.46 |
| map | 7.96 / 2.00 / 4.70 |
| nested | 22.7 / 8.03 / 8.65 |

## `elements`: `elems?` of the root: an array of all its elements

|  | ours:new-document |
| --- | --: |
| naturals | 3.25 / 1.15 / 2.36 |
| floats | 0.94 / 0.41 / 0.59 |
| short_strings | 1.78 / 0.73 / 1.11 |
| long_strings | 0.01 / 0 / 0.01 |
| escaped_strings | 0.01 / 0 / 0.01 |
| one_string | 0 / 0 / 0 (rejected) |
| objects | 0.91 / 0.38 / 0.59 |
| records | 0.21 / 0.08 / 0.15 |
| map | 0 / -2.00 / -8.03 (rejected) |
| nested | 0 / 0 / 0 |

## `members`: `members?` of the root

|  | ours:new-document |
| --- | --: |
| map | 8.02 / 8.02 / 5.47 |

## `write`: write a tree compactly

|  | ours:baseline | ours:new-tree | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| naturals | 6.29 / 1.00 / 1.90 ~ | 2.42 / 1.00 / 1.90 ~ | 1.00 / 1.00 / 2.57 | 1.99 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 6.29 / 1.00 / 1.90 ~ |
| floats | 3.24 / 1.00 / 1.31 | 1.96 / 1.00 / 1.31 | 0.96 / 0.96 / 1.39 | 1.92 / 0.96 / 0.96 | 0.97 / 0.96 / 1.05 | 3.24 / 1.00 / 1.31 |
| short_strings | 3.75 / 1.00 / 1.51 | 2.09 / 1.00 / 1.11 | 1.00 / 1.00 / 1.64 | 2.00 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 3.75 / 1.00 / 1.51 |
| long_strings | 2.05 / 1.01 / 1.05 | 2.03 / 1.00 / 1.05 | 1.00 / 1.00 / 1.17 | 2.00 / 1.00 / 1.00 | 1.01 / 1.00 / 1.03 | 2.05 / 1.01 / 1.05 |
| escaped_strings | 2.07 / 1.01 / 1.05 | 2.05 / 1.00 / 1.05 | 1.00 / 1.00 / 1.17 | 2.00 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 2.07 / 1.01 / 1.05 |
| one_string | 1.00 / 1.00 / 1.05 | 1.00 / 1.00 / 1.05 | 1.00 / 1.00 / 6.00 | 1.99 / 1.00 / 1.00 | 1.00 / 1.00 / 2.00 | 1.00 / 1.00 / 1.05 |
| objects | 3.41 / 1.00 / 1.51 | 1.82 / 1.00 / 1.05 | 1.00 / 1.00 / 4.31 | 1.99 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 3.41 / 1.00 / 1.51 |
| records | 2.45 / 1.00 / 1.31 | 2.84 / 1.00 / 1.90 | 1.00 / 1.00 / 2.52 | 1.99 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 2.13 / 1.00 / 1.31 |
| map | 4.38 / 1.33 / 1.32 ~ | 2.78 / 1.00 / 1.78 | 1.00 / 1.00 / 2.25 | 1.98 / 1.00 / 1.00 | 1.01 / 1.00 / 1.84 | 4.38 / 1.33 / 1.32 ~ |
| nested | crash | 37.0 / 1.97 / 1.90 | 5.00 / 5.00 / 9.00 | 0 / 0 / 0 (rejected) | input rejected | input rejected |

## `write-indented`: write a tree with indentation

|  | ours:baseline | ours:new-tree | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| naturals | 42.4 / 20.7 / 2.36 | 3.32 / 1.43 / 2.03 | 1.71 / 1.71 / 4.57 | 3.42 / 1.71 / 1.71 | 1.44 / 1.43 / 2.10 | 42.4 / 20.7 / 2.36 |
| floats | 16.6 / 8.00 / 1.38 | 2.44 / 1.16 / 1.51 | 1.22 / 1.22 / 1.65 | 2.43 / 1.22 / 1.22 | 1.12 / 1.12 / 2.10 | 16.6 / 8.00 / 1.38 |
| short_strings | 28.4 / 13.3 / 1.64 | 3.00 / 1.27 / 1.90 | 1.45 / 1.45 / 2.91 | 2.90 / 1.45 / 1.45 | 1.28 / 1.27 / 2.10 | 28.4 / 13.3 / 1.64 |
| long_strings | 5.04 / 1.08 / 1.97 | 2.03 / 1.00 / 1.05 | 1.00 / 1.00 / 1.38 | 1.98 / 1.00 / 1.00 | 1.01 / 1.00 / 1.03 | 5.04 / 1.08 / 1.97 |
| escaped_strings | 4.36 / 1.08 / 1.97 | 2.98 / 1.00 / 2.03 | 1.00 / 1.00 / 1.38 | 2.00 / 1.00 / 1.00 | 1.01 / 1.00 / 1.05 | 4.36 / 1.08 / 1.97 |
| one_string | 2.00 / 1.00 / 2.03 | 1.00 / 1.00 / 1.05 | 1.00 / 1.00 / 6.00 | 1.99 / 1.00 / 1.00 | 1.00 / 1.00 / 2.00 | 2.00 / 1.00 / 2.03 |
| objects | 35.4 / 7.90 / 1.70 | 3.72 / 1.86 / 2.10 | 2.44 / 2.44 / 7.66 | 4.87 / 2.44 / 2.44 | 1.87 / 1.86 / 2.10 | 35.4 / 7.90 / 1.70 |
| records | 19.3 / 3.25 / 1.97 | 3.49 / 1.54 / 2.03 | 1.93 / 1.93 / 4.48 | 3.84 / 1.93 / 1.93 | 1.55 / 1.54 / 2.10 | 19.3 / 3.25 / 1.97 |
| map | 27.1 / 9.42 / 1.38 | 3.24 / 1.25 / 2.06 | 1.38 / 1.38 / 4.00 | 2.74 / 1.38 / 1.38 | 1.26 / 1.25 / 1.84 | 27.1 / 9.42 / 1.38 |

## `write-bytes`: `writeBytes`

|  | ours:new-tree |
| --- | --: |
| naturals | 2.48 / 1.00 / 1.05 ~ |
| floats | 2.00 / 1.00 / 1.05 ~ |
| short_strings | 3.09 / 1.00 / 1.05 ~ |
| long_strings | 3.03 / 1.00 / 1.05 |
| escaped_strings | 3.05 / 1.00 / 1.05 |
| one_string | 2.00 / 1.00 / 1.05 |
| objects | 2.31 / 1.00 / 1.05 ~ |
| records | 2.86 / 1.05 / 1.05 |
| map | 2.78 / 1.03 / 1.03 |
| nested | 37.0 / 1.12 / 1.05 |

## `write-stream`: `writeTo`, to a stream that keeps nothing

|  | ours:new-tree |
| --- | --: |
| naturals | 0.02 / 0 / 0 |
| floats | 0.04 / 0 / 0 |
| short_strings | 0.01 / 0 / 0 |
| long_strings | 0.01 / 0 / 0 |
| escaped_strings | 0.02 / 0 / 0 |
| one_string | 1.00 / 0 / 0 |
| objects | 0.04 / 0 / 0 |
| records | 0.06 / 0 / 0 ~ |
| map | 0.01 / 0 / 0 |
| nested | 36.1 / 0.07 / 0 |

## `write-canonical`: `writeCanonical`

|  | ours:new-tree |
| --- | --: |
| naturals | 3.95 / 1.05 / 1.90 |
| floats | 0 / -2.88 / -3.07 (rejected) |
| short_strings | 3.07 / 1.00 / 1.11 |
| long_strings | 2.04 / 1.01 / 1.05 |
| escaped_strings | 2.06 / 1.01 / 1.05 |
| one_string | 1.00 / 1.00 / 1.05 |
| objects | 7.33 / 1.02 / 1.05 |
| records | 5.14 / 1.02 / 1.97 |
| map | 6.15 / 1.79 / 1.78 ~ |
| nested | 65.1 / 2.04 / 1.90 |

## `edit-own`: change one value and add one, nothing else refers to the tree

|  | ours:baseline | ours:new-tree | lean-core |
| --- | --: | --: | --: |
| naturals | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| floats | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| short_strings | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| long_strings | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| escaped_strings | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| one_string | 0 / -1.00 / -1.90 (rejected) | 0 / -1.00 / -1.05 (rejected) | 0 / -1.00 / -1.90 (rejected) |
| objects | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| records | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| map | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| nested | crash | 0 / -28.0 / -28.0 | input rejected |

## `edit-shared`: the same, and the old tree stays

|  | ours:baseline | ours:new-tree | lean-core |
| --- | --: | --: | --: |
| naturals | 1.15 / 1.14 / 1.64 | 1.14 / 1.14 / 2.36 | 1.15 / 1.14 / 1.64 |
| floats | 0.41 / 0.41 / 0.85 | 0.41 / 0.41 / 0.59 | 0.41 / 0.41 / 0.85 |
| short_strings | 0.73 / 0.73 / 0.85 | 0.73 / 0.73 / 1.11 | 0.73 / 0.73 / 0.85 |
| long_strings | 0.01 / 0 / 0.01 | 0.01 / 0 / 0.01 | 0.01 / 0 / 0.01 |
| escaped_strings | 0.01 / 0 / 0.01 | 0.01 / 0 / 0.01 | 0.01 / 0 / 0.01 |
| one_string | 0 / -1.00 / -1.90 (rejected) | 0 / -1.00 / -1.05 (rejected) | 0 / -1.00 / -1.90 (rejected) |
| objects | 0.38 / 0.38 / 0.41 | 0.38 / 0.38 / 0.59 | 0.38 / 0.38 / 0.41 |
| records | 0.08 / 0.08 / 0.10 | 0.08 / 0.08 / 0.15 | 0.08 / 0.08 / 0.10 |
| map | 0 / 0 / 0 | 1.00 / 1.00 / 4.13 | 0 / 0 / 0 |
| nested | crash | 0 / 0 / 0 | input rejected |

## `compare`: `==` of two equal trees

|  | ours:new-tree |
| --- | --: |
| naturals | 0 / -8.00 / -9.22 |
| floats | 0 / -2.89 / -3.07 |
| short_strings | 0 / -6.54 / -6.93 |
| long_strings | 0 / -1.02 / -1.04 |
| escaped_strings | 0 / -0.78 / -0.78 |
| one_string | 0 / -1.00 / -1.05 |
| objects | 0 / -6.48 / -6.72 |
| records | 0 / -4.44 / -4.55 |
| map | 0 / -7.00 / -7.95 |
| nested | 20.0 / -28.0 / -28.0 |

## `from-tree`: `fromJson?`: typed data from a tree

|  | ours:baseline | ours:new-tree | lean-core |
| --- | --: | --: | --: |
| naturals | 1.15 / 1.14 / 1.64 | 6.78 / 1.14 / 2.36 | 1.15 / 1.14 / 1.64 |
| floats | 1.24 / 1.23 / 1.68 | 4.74 / 1.42 / 1.41 | 1.24 / 1.23 / 1.68 |
| short_strings | 0.73 / 0.73 / 0.85 | 8.09 / 5.10 / 5.48 | 0.73 / 0.73 / 0.85 |
| long_strings | 0.01 / 0 / 0.01 | 3.71 / 1.03 / 1.03 | 0.01 / 0 / 0.01 |
| escaped_strings | 0.01 / 0 / 0.01 | 3.70 / 0.79 / 0.77 | 0.01 / 0 / 0.01 |
| records | 1.10 / 1.10 / 1.13 | 6.56 / 2.46 / 2.52 | 1.10 / 1.10 / 1.13 |
| map | 3.01 / 3.01 / 3.00 | 9.66 / 6.01 / 6.00 | 3.01 / 3.01 / 3.00 |

## `write-typed`: write typed data

|  | ours:baseline | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: |
| naturals | 11.6 / 1.17 / 1.90 ~ | 2.11 / 1.00 / 1.31 |  |  | 1.01 / 1.00 / 1.05 | 11.6 / 1.17 / 1.90 ~ |
| floats | 5.26 / 0.59 / 0.79 | 1.58 / 0.96 / 1.25 ~ |  |  | 0.97 / 0.96 / 1.05 | 5.26 / 0.59 / 0.79 |
| short_strings | 5.49 / 1.04 / 1.51 | 2.09 / 1.00 / 1.11 |  |  | 1.01 / 1.00 / 1.05 | 5.49 / 1.04 / 1.51 |
| long_strings | 2.06 / 1.01 / 1.05 | 2.03 / 1.00 / 1.05 |  |  | 1.01 / 1.00 / 1.03 | 2.06 / 1.01 / 1.05 |
| escaped_strings | 2.08 / 1.01 / 1.05 | 2.06 / 1.01 / 1.11 |  |  | 1.01 / 1.00 / 1.05 | 2.08 / 1.01 / 1.05 |
| records | 4.33 / 1.01 / 1.31 ~ | 2.04 / 1.00 / 1.11 | 4.82 / 1.00 / 2.87 | 2.10 / 1.05 / 1.05 | 1.01 / 1.00 / 1.05 | 4.33 / 1.01 / 1.31 ~ |
| map | 9.90 / 1.01 / 1.32 | 4.35 / 1.01 / 1.03 |  |  | 1.01 / 1.00 / 1.84 | 9.90 / 1.01 / 1.32 |

## `to-tree`: `toJson`: a tree from typed data

|  | ours:new-tree |
| --- | --: |
| naturals | 8.01 / 8.01 / 9.22 |
| floats | 2.89 / 2.89 / 3.07 |
| short_strings | 2.18 / 2.18 / 2.57 |
| long_strings | 0.01 / 0.01 / 0.01 |
| escaped_strings | 0.01 / 0.01 / 0.01 |
| records | 3.94 / 3.94 / 4.01 |
| map | 4.14 / 4.01 / 4.95 |

## `reject`: read a text that lacks its last byte

|  | ours:baseline | ours:new-tree | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| naturals | 8.66 / 0.02 / 0 | 6.48 / 0.01 / 0 | 6.48 / 0.01 / 0 | 3.26 / 0 / 0 | 1.13 / 0 / 0 | 4.57 / 0 / 0 | 8.66 / 0.02 / 0 |
| floats | 6.78 / 0.02 / 0 | 1.81 / 0.01 / 0 | 1.81 / 0.01 / 0 | 1.82 / 0 / 0 | 0.39 / 0 / 0 | 1.64 / 0 / 0 | 6.78 / 0.02 / 0 |
| short_strings | 7.73 / 0.02 / 0 | 3.96 / 0.01 / 0 | 3.96 / 0.01 / 0 | 2.44 / 0 / 0 | 0.72 / 0 / 0 | 5.81 / 0 / 0 | 7.73 / 0.02 / 0 |
| long_strings | 3.07 / 0.01 / 0 | 0.03 / 0 / 0 | 0.02 / 0 / 0 | 0.98 / 0 / 0 | 0 / 0 / 0 | 1.01 / 0 / 0 | 3.07 / 0.01 / 0 |
| escaped_strings | 2.04 / 0.01 / 0 | 0.03 / 0 / 0 | 0.02 / 0 / 0 | 0.99 / 0 / 0 | 0 / 0 / 0 | 0.75 / 0 / 0 | 2.04 / 0.01 / 0 |
| one_string | 3.84 / 0.01 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0.99 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 3.84 / 0.01 / 0 |
| objects | 14.0 / 0.04 / 0 | 8.03 / 0.01 / 0 | 8.03 / 0.01 / 0 | 4.80 / 0 / 0 | 1.89 / 0 / 0 | 35.2 / 0 / 0 | 13.3 / 0.03 / 0 |
| records | 10.3 / 0.03 / 0 | 7.49 / 0.01 / 0 ~ | 7.49 / 0.01 / 0 ~ | 3.23 / 0 / 0 | 1.12 / 0 / 0 | 10.3 / 0 / 0 | 10.3 / 0.03 / 0 |
| map | 10.5 / 0.03 / 0 | 6.59 / 0.01 / 0 ~ | 6.59 / 0.01 / 0 ~ | 2.97 / 0 / 0 | 0.98 / 0 / 0 | 8.81 / 0 / 0 | 10.5 / 0.03 / 0 |
| nested | crash | 29.6 / 0.05 / 0 | 29.6 / 0.05 / 0 | 8.99 / 0 / 0 | 3.98 / 0 / 0 | 0 / 0 / 0 | 1.15 / 0.11 / 0 ~ |

## `read, names`: read with the option `names=reject`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.0 / 7.03 / 7.95 | 8.01 / 2.02 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 |

## `read, surrogates`: read with the option `surrogates=reject`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 |

## `read, depth`: read with the option `depth=100000000`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 21.1 / 8.03 / 8.13 |

## `read, digits`: read with the option `digits=1000`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 |

## `read, length`: read with the option `length=100000000`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.45 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 2.00 / 1.00 / 1.05 | 0 / 0 / 0 |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 |

## `read, short-length`: read with the option `length=5000`, which the text respects

|  | ours:new-tree | ours:new-document |
| --- | --: | --: |
| naturals | 10.8 / 8.02 / 9.22 | 2.29 / 2.29 / 8.13 |
| floats | 3.73 / 2.90 / 3.07 | 1.65 / 0.83 / 0.85 |
| short_strings | 8.54 / 6.56 / 6.93 | 1.46 / 1.46 / 8.13 |
| long_strings | 1.05 / 1.04 / 1.04 | 0.02 / 0.01 / 0.01 |
| escaped_strings | 0.81 / 0.80 / 0.78 | 0.02 / 0.01 / 0.01 |
| one_string | 0 / 0 / 0 (rejected) | 0 / 0 / 0 (rejected) |
| objects | 10.6 / 6.52 / 6.72 | 3.83 / 3.83 / 8.13 |
| records | 6.79 / 4.49 / 4.55 | 2.24 / 2.24 / 8.13 |
| map | 12.7 / 7.02 / 7.95 | 2.00 / 2.00 / 8.03 |
| nested | 36.6 / 28.1 / 28.0 | 20.0 / 8.03 / 8.13 |

## Small texts

Many small texts are read and all results kept. Bytes **kept (allocated)** for one text; for `fold-lines`, which keeps nothing, the peak of the whole run.

|  | ours:baseline | ours:new-tree | ours:new-document | yyjson | simdjson | serde | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: |
| `read`, about 100 bytes | 953 (968) | 769 (787) | 465 (474) | 535 (539) | 7,342 (11,417) | 1,068 (1,070) | 946 (960) |
| `read-typed`, about 100 bytes | 270 (284) |  | 237 (257) | 195 (196) | 204 (204) | 276 (281) | 270 (284) |
| `read-lines`, about 100 bytes |  |  | 789 (794) |  |  |  |  |
| `fold-lines`, about 100 bytes |  |  | 80 kB |  |  |  |  |
| `read`, about 1,000 bytes | 9,643 (9,690) | 5,032 (5,114) | 5,156 (5,178) | 3,890 (3,894) | 17,010 (23,686) | 10,715 (10,736) | 9,593 (9,626) |
| `read-typed`, about 1,000 bytes | 2,823 (2,858) |  | 2,645 (2,746) | 2,015 (2,024) | 2,864 (2,875) | 3,240 (3,249) | 2,823 (2,858) |
| `read-lines`, about 1,000 bytes |  |  | 7,806 (7,803) |  |  |  |  |
| `fold-lines`, about 1,000 bytes |  |  | 48 kB |  |  |  |  |
| `read`, about 10,000 bytes | 96,471 (96,780) | 46,172 (46,716) | 24,658 (41,020) | 36,884 (36,888) | 53,780 (146,932) | 106,332 (106,603) | 95,816 (96,076) |
| `read-typed`, about 10,000 bytes | 28,723 (28,652) |  | 25,016 (25,756) | 19,231 (19,284) | 23,265 (23,582) | 29,327 (29,469) | 28,723 (28,652) |
| `read-lines`, about 10,000 bytes |  |  | 44,820 (61,271) |  |  |  |  |
| `fold-lines`, about 10,000 bytes |  |  | 128 kB |  |  |  |  |
