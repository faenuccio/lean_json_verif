#!/bin/sh
# run.sh [--update]: build the examples, run each on the files in data/, and compare what it prints, errors included, with
# expected/. With --update, expected/ is written anew instead.
set -e
# The order of the files that a pattern gives.
export LC_ALL=C
cd "$(dirname "$0")"
lake build
out=$(mktemp -d)
# Print the command, what it prints on the standard output, then on the standard error (marked), and its exit code.
run() {
  echo "\$ $*${input:+ < $input}"
  set +e
  ".lake/build/bin/$@" > "$out/stdout" 2> "$out/stderr" < "${input:-/dev/null}"
  code=$?
  set -e
  cat "$out/stdout"
  sed 's/^/stderr: /' "$out/stderr"
  echo "(exit $code)"
}
{
  for f in config config-port config-typo config-nested-typo config-repeated config-level config-user; do run config data/$f.json; done
  run config data/config.json data/config-local.json
  run config data/config.json data/config-bad-override.json
} > "$out/config.txt"
{
  run logs data/app.jsonl
  input=data/app.jsonl
  run logs
  input=
} > "$out/logs.txt"
run orders data/orders/*.json > "$out/orders.txt"
if [ "$1" = "--update" ]; then
  cp "$out/config.txt" "$out/logs.txt" "$out/orders.txt" expected/
else
  for f in config logs orders; do diff "expected/$f.txt" "$out/$f.txt"; done
  echo "The examples print what expected/ says."
fi
rm -r "$out"
