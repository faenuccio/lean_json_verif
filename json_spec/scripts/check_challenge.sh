#!/usr/bin/env bash
# Check that `ChallengeSpec.lean` and `JsonSpec/Theorems.lean` go together:
# * every theorem of the challenge is named in Theorems.lean, between backquotes and without `JsonSpec.`;
# * `comparator.json` lists every theorem and every definition of the challenge, since `lake comparator` passes over
#   those that are not listed;
# * the challenge imports only the definitions, `JsonSpec.Spec` and `JsonSpec.Related`.
# It does not compare statements; that is done by `lake comparator`.
#
# Usage, from anywhere: bash json_spec/scripts/check_challenge.sh
set -euo pipefail

cd "$(dirname "$0")/.."

failed=0

names=$(sed -n 's/^theorem JsonSpec\.\([^ ]*\).*/\1/p' ChallengeSpec.lean)
for name in $names; do
  if ! grep -qF "\`$name\`" JsonSpec/Theorems.lean; then
    echo "not named in JsonSpec/Theorems.lean: $name"
    failed=1
  fi
done

listed=$(grep -o '"JsonSpec\.[^"]*"' comparator.json | tr -d '"' | sort)
declared=$(sed -n 's/^\(theorem\|def\) \(JsonSpec\.[^ ]*\).*/\2/p' ChallengeSpec.lean | sort)
if [ "$listed" != "$declared" ]; then
  echo "comparator.json and ChallengeSpec.lean differ:"
  diff <(echo "$listed") <(echo "$declared") || true
  failed=1
fi

# Every `sorry` outside the text at the head belongs to a theorem that was found, or to a definition.
found=$(echo "$names" | wc -w)
definitions=$(grep -c '^def JsonSpec\.' ChallengeSpec.lean)
holes=$(grep -c ':= sorry$' ChallengeSpec.lean)
if [ "$found" -eq 0 ] || [ $((found + definitions)) -ne "$holes" ]; then
  echo "$found theorems and $definitions definitions found, but $holes times 'sorry'"
  failed=1
fi

imports=$(sed -n 's/^\(public \)\{0,1\}import //p' ChallengeSpec.lean | sort | xargs)
if [ "$imports" != "JsonSpec.Related JsonSpec.Spec" ]; then
  echo "the challenge imports: $imports"
  failed=1
fi

[ "$failed" -eq 0 ] && echo "$found theorems, all named in JsonSpec/Theorems.lean and listed in comparator.json"
exit "$failed"
