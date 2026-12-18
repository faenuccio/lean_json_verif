#!/usr/bin/env python3
"""Finish the page that Verso makes of ChallengeLib.lean: the page of the guarantees.

1. In `ChallengeLib.lean` every theorem ends in `:= sorry` on purpose: the file states the theorems, and `lake comparator`
   checks that `JsonLibVerif/Guarantees.lean` proves exactly these statements. On the page the proofs would only
   distract, and Lean's warning "declaration uses `sorry`" would underline every name. Both are removed.
2. Each name in a statement becomes a link to its entry in the API reference that doc-gen4 makes (`../api/`); the name
   of each theorem leads to its proof, in `JsonLibVerif.Guarantees`. The hover stays.
3. The name of each theorem is shown without `JsonLib.Guarantee.`, which all share. Only the text shown changes.
4. Links to the published API reference become relative, so that they also work in the artifact of a pull request, and
   the remark that the site may not be published yet is dropped.
5. Verso makes the same page twice, also as `ChallengeLib/index.html`; that one becomes a redirection to the first.

It fails if the page does not show exactly the theorems that `comparator.json` lists, with as many `:= sorry` and as
many such warnings, if any other warning or error is on the page, or if a name has no entry in the API reference. So a
change in how Verso writes the page stops the build instead of leaving `sorry` in view or the names without links.

Usage: python3 guarantees_page.py COMPARATOR.json DECLARATION-DATA GUARANTEES-DIRECTORY
"""
import html
import json
import re
import sys
from pathlib import Path

PREFIX = "JsonLib.Guarantee."
SITE = "https://faenuccio.github.io/lean_json_verif/api/"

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
# A name in the code; the name of a theorem where it is stated carries an `id`.
CONST = re.compile(r'(<span class="const token" data-binding="const-([^"]+)"([^>]*)>)([^<]*)</span>')

comparator, declarations, directory = sys.argv[1:]
listed = sorted(json.loads(Path(comparator).read_text())["theorem_names"])
docs = json.loads(Path(declarations).read_text())["declarations"]
page = Path(directory, "index.html")
text = page.read_text()


def fail(message):
    sys.exit(f"{page}: {message}")


shown = sorted(THEOREM.findall(text))
if shown != listed:
    fail(f"shows {len(shown)} theorems; comparator.json lists {len(listed)}; differing: {sorted(set(shown) ^ set(listed))}")
text, proofs = PROOF.subn("", text)
text, warnings = WARNING.subn(r"\1", text)
others = len(OTHER.findall(text))
if proofs != len(listed) or warnings != len(listed) or others:
    fail(f"{proofs} `:= sorry` and {warnings} warnings about it removed for {len(listed)} theorems, "
         f"{others} other warnings or errors")

missing = set()
statements = 0


def link(m):
    global statements
    opening, name, attributes, shown_text = m.groups()
    entry = docs.get(html.unescape(name))
    if entry is None:
        missing.add(name)
        return m.group(0)
    if 'id="' in attributes and name.startswith(PREFIX) and shown_text == name:
        statements += 1
        shown_text = name[len(PREFIX):]
    href = "../api/" + entry["docLink"].removeprefix("./")
    return f'{opening}<a class="api-link" href="{html.escape(href)}">{shown_text}</a></span>'


text, names = CONST.subn(link, text)
if missing or names == 0 or statements != len(listed):
    fail(f"{names} names, {statements} of {len(listed)} theorem names shortened; without an entry in the API reference: "
         f"{sorted(missing)}")
# On the site itself the link works, so the remark "(once it is published)" of the file is dropped.
text = re.sub(r"\s*\(once it is\s+published\)", "", text.replace(SITE, "../api/"))
page.write_text(text)

# The second copy: the address stays valid, for the search too, which links there.
Path(directory, "ChallengeLib", "index.html").write_text(
    '<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><title>Guarantees</title>\n'
    '<meta http-equiv="refresh" content="0; url=../">\n'
    '<script>location.replace("../" + location.hash)</script></head>\n'
    '<body><a href="../">The guarantees</a></body></html>\n')
print(f"{page}: {len(listed)} statements, {names} names linked to the API reference")
