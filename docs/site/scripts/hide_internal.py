#!/usr/bin/env python3
"""Leave the names marked `@[json_internal]` out of the API reference that doc-gen4 makes.

Some names of `JsonLib` are public only because public definitions, derived code or the proofs need them, and cannot move
into `JsonLib.Internal`: `json_lib/JsonLib/Internal/Tag.lean` says which, and `json_lib/scripts/api_dump.lean --marked`
lists them with the names below them. doc-gen4 has no option to leave names out, so its pages are changed here:

1. The entry of each marked name is removed from the page of its module: the declaration (`<div class="decl">`), a field
   of a structure or a constructor (`<li>`), and its line in the list of the module's names. The constructor of a
   structure is the `id` of the list of its fields; only the `id` is removed.
2. A link to a removed entry, from any page of `JsonLib`, `JsonLibVerif` or `JsonSpec`, becomes its text, without the link.
3. The name is removed from `declarations/declaration-data.bmp`, which the search reads.

A marked name that the page of the guarantees links to stays, with its entry, so that no link of that page breaks: the
guarantees state what they state in these names. They are printed.

It fails if a marked name in the search data has no entry that can be removed, if a removed name is still found afterwards,
or if no name is removed: so a change in how doc-gen4 writes its pages stops the build instead of showing the names.

Usage: python3 hide_internal.py MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE
"""
import html
import json
import re
import sys
from pathlib import Path

marked_file, api, guarantees = sys.argv[1:]
api = Path(api)
marked = {line.strip() for line in Path(marked_file).read_text().splitlines() if line.strip()}
data_path = api / "declarations" / "declaration-data.bmp"
data = json.loads(data_path.read_text())
declarations = data["declarations"]


def fail(message):
    sys.exit(f"hide_internal.py: {message}")


if not marked:
    fail("no marked names were given")
linked = {html.unescape(n) for n in re.findall(r'data-binding="const-([^"]+)"[^>]*><a class="api-link"',
                                              Path(guarantees).read_text())}
present = marked & declarations.keys()
kept = sorted(present & linked)
removed = sorted(present - linked)
if not removed:
    fail(f"none of the {len(marked)} marked names is in the search data")

TAG = re.compile(r"<(/?)([a-z]+)\b[^>]*>")


def element_at(text, start):
    """The end of the element whose start tag begins at `start`, counting the tags of its name."""
    name = TAG.match(text, start).group(2)
    depth = 0
    for m in TAG.finditer(text, start):
        if m.group(2) != name:
            continue
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return m.end()
    fail(f"an element <{name}> at {start} is not closed")


def remove_element(text, marker):
    """Remove the element whose start tag contains `marker`; the number removed, 0 or 1. The constructor of a structure
    is the `id` of the list of its fields, of which only the `id` goes."""
    i = text.find(marker)
    if i < 0:
        return text, 0
    start = text.rfind("<", 0, i)
    if text.startswith('<ul class="structure_fields"', start):
        return text[:i] + text[i + len(marker):], 1
    return text[:start] + text[element_at(text, start):], 1


by_page = {}
for name in removed:
    page = declarations[name]["docLink"].removeprefix("./").split("#")[0]
    by_page.setdefault(page, []).append(name)
for page, names in by_page.items():
    path = api / page
    text = path.read_text()
    for name in names:
        anchor = html.escape(name, quote=True)
        text, n = remove_element(text, f'id="{anchor}"')
        if n != 1:
            fail(f"{name}: no element with its id in {page}")
        # Its line in the list of names of the module, if it has one there.
        i = text.find(f'href="#{anchor}"')
        if i >= 0:
            start = text.rfind('<div class="nav_link">', 0, i)
            if start < 0:
                fail(f"{name}: a link to it in {page} that is not in the list of names")
            text = text[:start] + text[element_at(text, start):]
    path.write_text(text)

pages = [p for pattern in ("JsonLib*.html", "JsonLib/**/*.html", "JsonLibVerif/**/*.html", "JsonSpec*.html",
                           "JsonSpec/**/*.html") for p in api.glob(pattern)]
names = "|".join(re.escape(html.escape(n, quote=True)) for n in removed)
LINK = re.compile(r'<a href="[^"#]*#(?:' + names + r')">(.*?)</a>', re.S)
STILL = re.compile(r'(?:id="|#)(?:' + names + r')"')
unlinked = 0
for path in pages:
    text = path.read_text()
    text, n = LINK.subn(r"\1", text)
    if n:
        unlinked += n
        path.write_text(text)
    m = STILL.search(text)
    if m:
        fail(f"{path.relative_to(api)} still shows {m.group(0)}")

for name in removed:
    del declarations[name]
data_path.write_text(json.dumps(data, separators=(",", ":")))
print(f"{api}: {len(removed)} marked names removed, {unlinked} links to them turned into text; "
      f"kept, as the guarantees link to them: {', '.join(kept) if kept else 'none'}")
