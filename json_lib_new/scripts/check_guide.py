#!/usr/bin/env python3
"""Check that the examples in README.md are those that Lean checks.

Every block of Lean code in the README has to stand, line for line, in JsonLibNewVerif/Guide.lean, which is compiled with
the proofs, and there as code: not inside a comment or a string. The only exception is a block that begins with `import`,
which a file can have at its head only. It does not check that the guide is compiled; `lake build` in json_lib_new_verif
does that.

Usage, from anywhere: python3 json_lib_new/scripts/check_guide.py
"""
import re
import sys
from pathlib import Path

library = Path(__file__).resolve().parent.parent
readme = (library / "README.md").read_text()
guide = (library.parent / "json_lib_new_verif/JsonLibNewVerif/Guide.lean").read_text()

# As in json_spec/scripts/check_listed.py: a character or a string may contain the signs of a comment.
TOKEN = re.compile(r'''
    (?P<char> (?<![\w'!?]) ' (?: \\[^\n]+? | [^\\\n] ) ' )
  | (?P<raw> (?<!\w) r (?P<h>\#*) " .*? " (?P=h) )
  | (?P<string> " (?: \\. | [^"\\] )* " )
  | (?P<line> --[^\n]* )
  | (?P<block> /- )
''', re.X | re.S)


def not_code(text):
    """The comments, strings and characters of a Lean file, each as (start, end)."""
    spans, at = [], 0
    while token := TOKEN.search(text, at):
        at = token.end()
        if token["block"]:
            depth = 1
            while depth:
                bracket = re.compile(r"/-|-/").search(text, at)
                if bracket is None:
                    sys.exit("Guide.lean: a comment does not end")
                depth += 1 if bracket[0] == "/-" else -1
                at = bracket.end()
        spans.append((token.start(), at))
    return spans


spans = not_code(guide)


def stands(code):
    """Whether `code` stands in the guide from the beginning of a line on, where neither end is inside a comment. (A block
    may begin or end with a whole comment.)"""
    at = guide.find("\n" + code)
    while at >= 0:
        start, end = at + 1, at + 1 + len(code)
        if not any(s < start < e or s < end < e for s, e in spans):
            return True
        at = guide.find("\n" + code, at + 1)
    return False


failed = 0
blocks = list(re.finditer(r"^```lean\n(.*?)^```$", readme, re.M | re.S))
for block in blocks:
    code = block[1]
    if code.startswith("import ") or stands(code):
        continue
    failed += 1
    line = readme.count("\n", 0, block.start(1)) + 1
    if "\n" + code in guide:
        print(f"README.md, line {line}: this block stands in Guide.lean only inside a comment or a string")
        continue
    # The first line after which the block is no longer in the guide.
    lines = code.splitlines(keepends=True)
    good = max(n for n in range(len(lines)) if "\n" + "".join(lines[:n]) in guide)
    print(f"README.md, line {line + good}: not in Guide.lean: {lines[good].rstrip()}")

if not blocks:
    sys.exit("README.md: no Lean code found")
if failed:
    sys.exit(f"{failed} of {len(blocks)} blocks of code differ from Guide.lean")
print(f"README.md: all {len(blocks)} blocks of code are in Guide.lean")
