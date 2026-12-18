#!/usr/bin/env python3
"""Remove the `:= sorry` of each statement, and the warning about it, from the page that Verso makes of ChallengeLib.lean.

In `ChallengeLib.lean` every theorem ends in `:= sorry` on purpose: the file states the theorems, and `lake comparator`
checks that `JsonLibVerif/Guarantees.lean` proves exactly these statements. On the page the proofs would only distract,
and Lean's warning "declaration uses `sorry`" would underline every name. This script removes both, and nothing else.

It fails if the page does not show exactly the theorems that `comparator.json` lists, with as many `:= sorry` and as many
such warnings, or if any other warning or error is on the page. So a change in how Verso writes the page stops the
build instead of leaving `sorry` in view.

Usage: python3 strip_sorry.py COMPARATOR.json PAGE.html...
"""
import json
import re
import sys
from pathlib import Path

THEOREM = re.compile(r'data-binding="kw-occ-Lean\.Parser\.Command\.theorem-\d+"[^>]*>theorem</span>.*?'
                     r'<span class="const token" data-binding="const-([^"]+)"', re.S)
# `:=`, the whitespace after it, and `sorry`.
PROOF = re.compile(
    r'<span class="inter-text">\s*</span>'
    r'<span class="built-in delim token" data-binding="kw-occ-Lean\.Parser\.Command\.declValSimple-\d+"[^>]*>:=</span>'
    r'<span class="inter-text">\s*</span>'
    r'<span class="keyword token" data-binding="kw-occ-Lean\.Parser\.Term\.sorry-\d+"[^>]*>sorry</span>'
)
# The warning and its hover. It wraps the name of the theorem, sometimes also the line break and the word `theorem`
# before it; the line break is removed too, as it would open the box with an empty line.
WARNING = re.compile(
    r'<span class="has-info warning"[^>]*><span class="hover-container"><span class="hover-info messages">'
    r'<code class="verso-message warning"><span class="text"></span><span class="text">declaration uses `</span>'
    r'<span class="highlighted"><span class="inter-text"></span><span class="unknown token" data-binding>sorry</span>'
    r'<span class="inter-text"></span></span><span class="text">`</span></code></span></span>'
    r'(?:<span class="inter-text">\s*</span>(?=<span class="keyword token"[^>]*>theorem</span>))?'
    r'((?:<span class="keyword token"[^>]*>theorem</span><span class="inter-text"> </span>)?'
    r'<span class="const token"[^>]*>[^<]*</span>)</span>'
)
OTHER = re.compile(r'class="has-info (warning|error)"|class="verso-message (warning|error)"')

listed = sorted(json.loads(Path(sys.argv[1]).read_text())["theorem_names"])
failed = False
for name in sys.argv[2:]:
    page = Path(name)
    html = page.read_text()
    shown = sorted(THEOREM.findall(html))
    theorems = len(shown)
    if shown != listed:
        print(f"{name}: shows {theorems} theorems; comparator.json lists {len(listed)}, and the names differ: "
              f"{sorted(set(shown) ^ set(listed))}", file=sys.stderr)
        failed = True
        continue
    html, proofs = PROOF.subn("", html)
    html, warnings = WARNING.subn(r"\1", html)
    others = len(OTHER.findall(html))
    if theorems == 0 or proofs != theorems or warnings != theorems or others:
        print(f"{name}: {theorems} theorems, {proofs} `:= sorry` and {warnings} warnings about it removed, "
              f"{others} other warnings or errors", file=sys.stderr)
        failed = True
        continue
    page.write_text(html)
    print(f"{name}: {theorems} statements")
sys.exit(1 if failed else 0)
