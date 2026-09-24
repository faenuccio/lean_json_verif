#!/usr/bin/env bash
# Differential test of the patched toolchain against the released one.
#
# `Main.lean` imports nothing but `Lean.Data.Json` and prints, for every text of a corpus, whether
# the parser accepts it and what the compressed printer writes. This script executes it under the
# released toolchain and under the patched one and compares the two outputs, which must be
# identical: the patch changes how the definitions are declared, not what they compute.
#
# Usage (from the repository root):
#   bash scripts/compare_toolchains.sh [directory ...]     (default: tests/corpus JsonSpecTests/corpus)
#
# Environment (optional):
#   RELEASED   the released toolchain (default: leanprover/lean4:v4.34.0-rc1)
#   PATCHED    the patched toolchain  (default: the content of lean-toolchain)
# Both must be installed or linked in elan.
set -euo pipefail

cd "$(dirname "$0")/.."

RELEASED=${RELEASED:-leanprover/lean4:v4.34.0-rc1}
PATCHED=${PATCHED:-$(tr -d '[:space:]' < lean-toolchain)}

dirs=("$@")
if [ ${#dirs[@]} -eq 0 ]; then
  dirs=(tests/corpus JsonSpecTests/corpus)
fi

status=0
for d in "${dirs[@]}"; do
  a=$(mktemp)
  b=$(mktemp)
  lean +"$RELEASED" --run Main.lean "$d" > "$a"
  lean +"$PATCHED" --run Main.lean "$d" > "$b"
  if cmp -s "$a" "$b"; then
    echo "compare_toolchains: $d: identical under $RELEASED and $PATCHED ($(tail -1 "$a"))"
  else
    echo "compare_toolchains: $d: the two toolchains DIFFER" >&2
    diff "$a" "$b" | head -20 >&2
    status=1
  fi
  rm -f "$a" "$b"
done
exit $status
