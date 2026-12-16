#!/usr/bin/env bash
# Check that `ChallengeSpec.lean` and `JsonSpec/Theorems.lean` go together:
# * every theorem of the challenge is named in Theorems.lean, between backquotes and without `JsonSpec.`;
# * the challenge imports only the definitions, `JsonSpec.Spec` and `JsonSpec.Related`.
# It does not compare statements.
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

[ "$failed" -eq 0 ] && echo "$found theorems, all named in JsonSpec/Theorems.lean"
exit "$failed"
