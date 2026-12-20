#!/usr/bin/env bash
# Check that the examples in README.md are those that Lean checks: every block of Lean code in the README has to stand
# in json_lib_verif/JsonLibVerif/Guide.lean (`check_guide.lean` says how).
#
# Usage, from anywhere: bash json_lib/scripts/check_guide.sh
set -euo pipefail

cd "$(dirname "$0")/.."

lean --run scripts/check_guide.lean README.md ../json_lib_verif/JsonLibVerif/Guide.lean
