#!/bin/sh
# The lines and branches of the routines in C (`c/routines.c`) that the checks of `Routines.lean` run: a summary, then each line
# that no check runs, and each branch that goes only one way. The figures, and why those lines do not run, are in `docs/documentation/routines.md`.
#
#   json_lib/scripts/routines_coverage.sh
#
# It needs a clang with its runtime for profiles (`CLANG`, default `clang`; the C compiler of the Lean toolchain has none), which
# compiles all the C of this build (`LEAN_CC`), and the `llvm-profdata` and `llvm-cov` of the same version (`LLVM_PROFDATA`,
# `LLVM_COV`; on macOS `xcrun` finds them). The build is in `.lake/coverage`, apart from the usual one; afterwards `lake -R build`
# (or `lake -R -K cRoutines=true build`) configures the usual build again. On x86-64 the routines with AVX2 run only if the processor
# has it; elsewhere the code for x86-64 is not compiled, and not counted.
set -eu
cd "$(dirname "$0")/.."
export LEAN_CC="${CLANG:-clang}"
if [ "$(uname)" = Darwin ]; then
  profdata=${LLVM_PROFDATA:-xcrun llvm-profdata}
  cov=${LLVM_COV:-xcrun llvm-cov}
else
  profdata=${LLVM_PROFDATA:-llvm-profdata}
  cov=${LLVM_COV:-llvm-cov}
fi
lake -R -K cRoutines=true -K coverage=true -K leanlib="$(lean --print-prefix)/lib" build growth
bin=.lake/coverage/bin/growth
dir=.lake/coverage/profile
rm -rf "$dir"
mkdir -p "$dir"
LLVM_PROFILE_FILE="$dir/routines-%p.profraw" "$bin" routines </dev/null
$profdata merge -sparse "$dir"/*.profraw -o "$dir/routines.profdata"
$cov report "$bin" -instr-profile="$dir/routines.profdata" -show-branch-summary -show-region-summary=false c/routines.c
echo "Lines that no check runs (line number, then the line):"
$cov show "$bin" -instr-profile="$dir/routines.profdata" -show-line-counts c/routines.c |
  awk -F'|' '$2 ~ /^ *0$/ { sub(/^ */, "", $1); print $1 ":" $3 }'
echo "Branches that go only one way (line:column of the condition, then the counts):"
$cov show "$bin" -instr-profile="$dir/routines.profdata" -show-branches=count c/routines.c |
  grep -E "Branch \([0-9]+:[0-9]+\): \[True: 0,|, False: 0\]" | sed 's/^ *| *//' | sort -u
