#!/usr/bin/env python3
"""Check a file of statements without proofs against the `comparator.json` beside it.

`lake comparator` passes over a theorem that its configuration does not list, so a reader could take for proved what
nobody has compared. This script refuses a file in which anything stands that is not listed. Comments are removed
first. Then every line has to be indented, or to begin in one of these ways and no other:

    module
    public import M             the modules M have to be those given on the command line
    public section
    open JsonSpec
    theorem N                   the names N have to be those in `comparator.json`
    def N

and there have to be as many words `sorry` as names. It does not compare statements; `lake comparator` does.

Usage: python3 check_listed.py DIRECTORY CHALLENGE SOLUTION IMPORT...
"""
import json
import re
import sys
from pathlib import Path

directory, challenge, solution, *allowed_imports = sys.argv[1:]
failures = []

# A character or a string may contain the signs of a comment, so these are recognised too. A quote after a letter, a
# digit or another quote belongs to a name, as in `c'`.
TOKEN = re.compile(r'''
    (?P<char> (?<![\w'!?]) ' (?: \\[^\n]+? | [^\\\n] ) ' )
  | (?P<raw> (?<!\w) r (?P<h>\#*) " .*? " (?P=h) )
  | (?P<string> " (?: \\. | [^"\\] )* " )
  | (?P<line> --[^\n]* )
  | (?P<block> /- )
''', re.X | re.S)


def without_comments(text):
    code, at = [], 0
    while token := TOKEN.search(text, at):
        code.append(text[at:token.start()])
        at = token.end()
        if token["block"]:
            depth = 1
            while depth:
                bracket = re.compile(r"/-|-/").search(text, at)
                if bracket is None:
                    sys.exit(f"{challenge}.lean: a comment does not end")
                depth += 1 if bracket[0] == "/-" else -1
                at = bracket.end()
            code.append(" ")
        elif not token["line"]:
            code.append("_")  # what the literal says does not matter here
    return "".join(code) + text[at:]


code = without_comments(Path(directory, challenge + ".lean").read_text())
declared = {"theorem": [], "def": []}
imports = []
for line in code.splitlines():
    if not line.strip() or line[0] == " ":
        continue
    if found := re.match(r"(theorem|def) ([^\s:({\[]+)(?=\s|$)", line):
        declared[found[1]].append(found[2])
    elif found := re.fullmatch(r"public import (\S+)\s*", line):
        imports.append(found[1])
    elif line.rstrip() not in ("module", "public section", "open JsonSpec"):
        failures.append(f"a line that begins in no permitted way: {line}")

words = re.findall(r"[^\s:;,(){}\[\]⟨⟩]+", code)
count = {word: words.count(word) for word in ("theorem", "def", "sorry", "import")}
names = declared["theorem"] + declared["def"]
for kind in ("theorem", "def"):
    if count[kind] != len(declared[kind]):
        failures.append(f"{count[kind]} times the word '{kind}', but {len(declared[kind])} names after it")
if count["import"] != len(imports):
    failures.append(f"{count['import']} times the word 'import', but {len(imports)} imports")
if count["sorry"] != len(names) or not names:
    failures.append(f"{len(names)} names, but {count['sorry']} times 'sorry'")
for word in ("axiom", "lemma", "example", "instance", "abbrev", "opaque", "sorryAx", "admit", "native_decide"):
    if word in words:
        failures.append(f"the word '{word}'")
if sorted(imports) != sorted(allowed_imports):
    failures.append(f"the imports are {' '.join(imports)}, and not {' '.join(allowed_imports)}")

config = json.loads(Path(directory, "comparator.json").read_text())
expected = {
    "challenge_module": challenge,
    "solution_module": solution,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}
for key, value in expected.items():
    if config.get(key) != value:
        failures.append(f"comparator.json: {key} is {config.get(key)}, and not {value}")
for kind, key in (("theorem", "theorem_names"), ("def", "definition_names")):
    listed = config.get(key, [])
    for name in sorted(set(declared[kind]) - set(listed)):
        failures.append(f"not listed in comparator.json: {name}")
    for name in sorted(set(listed) - set(declared[kind])):
        failures.append(f"listed in comparator.json, but not in the file: {name}")
    if len(set(listed)) != len(listed) or len(set(declared[kind])) != len(declared[kind]):
        failures.append(f"a name occurs twice ({kind})")

for failure in failures:
    print(f"{challenge}.lean: {failure}")
if failures:
    sys.exit(1)
print(f"{challenge}.lean: {len(declared['theorem'])} theorems and {len(declared['def'])} definitions, "
      "all listed in comparator.json")
