#!/usr/bin/env python3
"""Check that the examples in README.md are those that Lean checks.

Every block of Lean code in the README has to stand, line for line, in JsonLibNewVerif/Guide.lean, which is compiled with
the proofs. The only exception is a block that begins with `import`, which a file can have at its head only. It does not
check that the guide is compiled; `lake build` in json_lib_new_verif does that.

Usage, from anywhere: python3 json_lib_new/scripts/check_guide.py
"""
import re
import sys
from pathlib import Path

library = Path(__file__).resolve().parent.parent
readme = (library / "README.md").read_text()
guide = (library.parent / "json_lib_new_verif/JsonLibNewVerif/Guide.lean").read_text()

failed = 0
blocks = list(re.finditer(r"^```lean\n(.*?)^```$", readme, re.M | re.S))
for block in blocks:
    code = block[1]
    if code.startswith("import ") or "\n" + code in guide:
        continue
    failed += 1
    line = readme.count("\n", 0, block.start(1)) + 1
    # The first line after which the block is no longer in the guide.
    lines = code.splitlines(keepends=True)
    good = max(n for n in range(len(lines)) if "\n" + "".join(lines[:n]) in guide)
    print(f"README.md, line {line + good}: not in Guide.lean: {lines[good].rstrip()}")

if not blocks:
    sys.exit("README.md: no Lean code found")
if failed:
    sys.exit(f"{failed} of {len(blocks)} blocks of code differ from Guide.lean")
print(f"README.md: all {len(blocks)} blocks of code are in Guide.lean")
