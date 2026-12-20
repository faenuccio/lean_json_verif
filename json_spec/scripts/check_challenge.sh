#!/usr/bin/env bash
# Check that `ChallengeSpec.lean`, `comparator.json` and `JsonSpec/Theorems.lean` go together:
# * the challenge imports only the definitions, `JsonSpec.Spec` and `JsonSpec.Related`, and states nothing that
#   `comparator.json` does not list (`check_listed.lean`);
# * every theorem of the challenge is named in Theorems.lean, between backquotes and without `JsonSpec.`.
# It does not compare statements; that is done by `lake comparator`.
#
# Usage, from anywhere: bash json_spec/scripts/check_challenge.sh
set -euo pipefail

cd "$(dirname "$0")/.."

lean --run scripts/check_listed.lean . ChallengeSpec JsonSpec JsonSpec.Spec JsonSpec.Related

failed=0
# The script has found that the names after `theorem` are those of the file, and all of them.
for name in $(sed -n 's/^theorem \([^ ]*\).*/\1/p' ChallengeSpec.lean); do
  if ! grep -qF "\`${name#JsonSpec.}\`" JsonSpec/Theorems.lean; then
    echo "not named in JsonSpec/Theorems.lean: $name"
    failed=1
  fi
done
[ "$failed" -eq 0 ] && echo "All theorems are named in JsonSpec/Theorems.lean"
exit "$failed"
