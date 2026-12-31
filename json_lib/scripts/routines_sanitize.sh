#!/bin/sh
# The routines in C (`c/routines.c`) under AddressSanitizer and UndefinedBehaviorSanitizer, with the assertions of `lean.h`: the
# checks of `Routines.lean`, then the fuzzer for SECONDS (default 60). Any report stops the program, and the script fails.
#
#   json_lib/scripts/routines_sanitize.sh [SECONDS] [SEED]
#
# It needs a clang with the runtimes of the sanitizers (`CLANG`, default `clang`; the C compiler of the Lean toolchain has none),
# which compiles all the C of this build (`LEAN_CC`). The build is in `.lake/sanitize`, apart from the usual one; afterwards
# `lake -R build` (or `lake -R -K cRoutines=true build`) configures the usual build again.
set -eu
cd "$(dirname "$0")/.."
seconds=${1:-60}
seed=${2:-1}
case $seconds in ''|*[!0-9]*|0) echo "SECONDS must be a whole number from 1 on" >&2; exit 2 ;; esac
case $seed in ''|*[!0-9]*) echo "SEED must be a whole number" >&2; exit 2 ;; esac
export LEAN_CC="${CLANG:-clang}"
lake -R -K cRoutines=true -K sanitize=true -K leanlib="$(lean --print-prefix)/lib" build growth
# A leak report is not a fault of the routines: the runtime of Lean does not free what lives to the end of the program.
export ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:halt_on_error=1:detect_stack_use_after_return=1:strict_string_checks=1"
export UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1"
bin=.lake/sanitize/bin/growth
# The routines are in, and instrumented.
nm "$bin" | grep -q json_lib_index_text || { echo "the routines in C are not linked" >&2; exit 1; }
nm "$bin" | grep -q __asan_init || { echo "the program is not linked with AddressSanitizer" >&2; exit 1; }
# `run PATTERN ARGS...`: runs the program with these arguments; fails on a report, if the program fails, or if no line of its
# results matches PATTERN (an extended regular expression), the line when all is right.
run() {
  ok=$1
  shift
  set +e
  out=$("$bin" "$@" </dev/null 2>&1)
  code=$?
  set -e
  printf '%s\n' "$out"
  if printf '%s\n' "$out" | grep -q -e "ERROR: AddressSanitizer:" -e "runtime error:" -e "LEAN ASSERTION VIOLATION" -e "^guard.c:"
  then
    echo "a sanitizer, an assertion of lean.h or guard.c reported a fault" >&2
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -q -E "$ok"; then
    echo "no line of the results says that all is right" >&2
    exit 1
  fi
  if [ "$code" -ne 0 ]; then
    # On macOS, AddressSanitizer fails to give back some memory of the runtime of Lean as the program exits ("failed to
    # deallocate", "unable to unmmap"), after all has run and been printed: not a report about the routines.
    if [ "$(uname)" = Darwin ] && printf '%s\n' "$out" | grep -q -e "failed to deallocate" -e "unable to unmmap"; then
      return 0
    fi
    echo "exit code $code" >&2
    exit 1
  fi
}
run "^routines in C: on; .*: [1-9][0-9]* comparisons, 0 failures$" routines
run "^fuzz \(routines in C: on, .*\): [1-9][0-9]* inputs .*, [1-9][0-9]* comparisons, 0 failures$" fuzz "$seconds" "$seed"
