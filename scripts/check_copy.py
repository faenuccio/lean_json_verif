#!/usr/bin/env python3
"""Check that the files of `JsonImpl/` agree with the toolchain sources of `Lean.Data.Json`.

The permitted differences are: the leading block comment, `import`/`open`/`namespace`/`end`/
`section` lines, the modifiers `private` and `partial`, and the termination annotations
`partial_fixpoint`, `termination_by …`, `decreasing_by …` (a `decreasing_by` block extends over
the following lines that are indented more deeply than the keyword). Declarations of the
toolchain file may be omitted from the copy, and a copy may contain a few additional lines
listed as allowed extras, and the body of `render` may differ by the substitution recorded in
`DEVIATIONS`. Nothing else may be added or altered; in particular every copied declaration must
occur in the copy with exactly the toolchain's text (after that substitution).

Usage: python3 scripts/check_copy.py   (from the repository root; exit status 0 if the check passes)
"""
import difflib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
TC_DIR = pathlib.Path.home() / ".elan" / "toolchains" / TOOLCHAIN.replace("/", "--").replace(":", "---") / "src" / "lean"

# The single permitted deviation in a declaration body: in `render`, the `let`-bound function
# `renderKV` of the toolchain is inlined into the fold (see the header of JsonImpl/Printer.lean).
# Each entry maps a declaration name to a list of (toolchain lines, copy lines) substitutions,
# applied to the toolchain block before the comparison.
DEVIATIONS = {
    "render": [(
        ["    let renderKV : String → Json → Format := fun k v =>",
         "      Format.group (renderString k ++ \":\" ++ Format.line ++ render v);",
         "    let kvs := Format.joinSep (kvs.foldl (fun acc k j => renderKV k j :: acc) []) (\",\" ++ Format.line);"],
        ["    let kvs := Format.joinSep (kvs.foldl (fun acc k j => Format.group (renderString k ++ \":\" ++ Format.line ++ render j) :: acc) []) (\",\" ++ Format.line);"],
    )],
}

# (copy, original, required declarations, allowed extra normalised lines)
FILES = [
    ("JsonImpl/Parser.lean", "Lean/Data/Json/Parser.lean",
     ["strCore", "str", "natCore", "natCoreNumDigits", "natNonZero", "natNumDigits",
      "natMaybeZero", "nat", "numWithDecimals", "exponent", "num", "arrayCore", "objectCore",
      "anyCore", "any", "parse"],
     []),
    ("JsonImpl/Printer.lean", "Lean/Data/Json/Printer.lean",
     ["escapeTable", "escapeAux", "needEscape", "escape", "renderString", "render", "pretty",
      "CompressWorkItemKind", "CompressWorkItemQueue", "CompressWorkItemQueue.pushKind",
      "CompressWorkItemQueue.pushValue", "CompressWorkItemQueue.pushObjectFieldKey",
      "CompressWorkItemQueue.popKind", "CompressWorkItemQueue.popValue!",
      "CompressWorkItemQueue.popObjectFieldKey!", "compress"],
     ["let kvs := Format.joinSep (kvs.foldl (fun acc k j => Format.group (renderString k ++ \":\" ++ Format.line ++ render j) :: acc) []) (\",\" ++ Format.line);",
      "@[match_pattern] abbrev null := @Lean.Json.null",
      "@[match_pattern] abbrev bool := @Lean.Json.bool",
      "@[match_pattern] abbrev num := @Lean.Json.num",
      "@[match_pattern] abbrev str := @Lean.Json.str",
      "@[match_pattern] abbrev arr := @Lean.Json.arr",
      "@[match_pattern] abbrev obj := @Lean.Json.obj"]),
    ("JsonImpl/Number.lean", "Lean/Data/Json/Basic.lean",
     ["countDigits", "toString"],
     ["instance (priority := high) : ToString JsonNumber := ⟨JsonImpl.JsonNumber.toString⟩"]),
]

DROP = re.compile(
    r"^\s*(import |public import |prelude\b|module\b|public section\b|namespace |end\b|open |"
    r"section\b|partial_fixpoint\b|termination_by\b|decreasing_by\b)")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:def|instance|inductive|structure|theorem|abbrev)\b\s*([^\s(:]*)")


def normalise(text: str):
    """Return the list of normalised lines of a Lean file. Comments and doc-comments are dropped
    on both sides, so that only code is compared."""
    lines = text.split("\n")
    # drop a leading block comment
    if lines and lines[0].startswith("/-"):
        k = 0
        while k < len(lines) and "-/" not in lines[k]:
            k += 1
        lines = lines[k + 1:]
    out = []
    skip_indent = None
    in_doc = False
    for raw in lines:
        line = raw.rstrip()
        if in_doc:
            if "-/" in line:
                in_doc = False
            continue
        if line.lstrip().startswith("/--") or line.lstrip().startswith("/-!"):
            if "-/" not in line:
                in_doc = True
            continue
        if line.lstrip().startswith("--"):
            continue
        if skip_indent is not None:
            if line.strip() == "" or (len(line) - len(line.lstrip()) > skip_indent):
                continue
            skip_indent = None
        if line.strip() == "":
            continue
        if DROP.match(line):
            if line.strip().startswith("decreasing_by") or line.strip().startswith("termination_by"):
                skip_indent = len(line) - len(line.lstrip())
            continue
        line = re.sub(r"\bprivate ", "", line)
        line = re.sub(r"\bpartial def\b", "def", line)
        line = re.sub(r"\bpartial let rec\b", "let rec", line)
        out.append(line)
    return out


def blocks(lines):
    """Split normalised lines into declaration blocks, keyed by declaration name."""
    result = {}
    current, name, attrs = [], None, []
    for line in lines:
        m = DECL.match(line)
        if line.lstrip().startswith("@[") and not m:
            attrs.append(line)
            continue
        if m or line.lstrip().startswith("set_option"):
            if name is not None:
                result.setdefault(name, []).append(current)
            current = attrs + [line]
            attrs = []
            name = (m.group(1) or "instance") if m else "set_option"
        else:
            current.append(line)
    if name is not None:
        result.setdefault(name, []).append(current)
    return result


def apply_deviations(decl, block):
    """Apply the permitted substitutions of `DEVIATIONS` to a toolchain block."""
    for old, new in DEVIATIONS.get(decl, []):
        for i in range(len(block) - len(old) + 1):
            if block[i:i + len(old)] == old:
                block = block[:i] + new + block[i + len(old):]
                break
    return block


def main() -> int:
    status = 0
    for copy, orig, required, extra in FILES:
        ours = normalise((ROOT / copy).read_text())
        theirs = normalise((TC_DIR / orig).read_text())
        # 1. nothing added or altered (only deletions relative to the toolchain)
        sm = difflib.SequenceMatcher(a=theirs, b=ours, autojunk=False)
        for op, i1, i2, j1, j2 in sm.get_opcodes():
            if op in ("insert", "replace"):
                for line in ours[j1:j2]:
                    if line.strip() not in extra:
                        print(f"{copy}: line not in toolchain text: {line}")
                        status = 1
        # 2. every required declaration present verbatim
        ob, tb = blocks(ours), blocks(theirs)
        for decl in required:
            if decl not in tb:
                print(f"{orig}: declaration {decl} not found in toolchain file (script error)")
                status = 1
                continue
            if decl not in ob:
                print(f"{copy}: required declaration {decl} missing")
                status = 1
                continue
            expected = [apply_deviations(decl, b) for b in tb[decl]]
            if not any(b in expected for b in ob[decl]):
                print(f"{copy}: declaration {decl} differs from the toolchain text")
                for b in ob[decl]:
                    for t in tb[decl]:
                        sys.stdout.writelines(difflib.unified_diff(t, b, "toolchain", "copy", lineterm=""))
                        print()
                status = 1
        print(f"{copy}: checked against {orig} ({len(required)} declarations)")
    print("check_copy: " + ("OK" if status == 0 else "FAILED"))
    return status


if __name__ == "__main__":
    sys.exit(main())
