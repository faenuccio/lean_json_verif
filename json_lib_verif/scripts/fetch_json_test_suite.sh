#!/usr/bin/env bash
# Fetch the parsing corpus of the JSONTestSuite (https://github.com/nst/JSONTestSuite, MIT
# licence) into `JsonLibVerif/SpecTests/corpus/`.
#
# Usage (from the package directory `json_lib_verif`, or from anywhere by its path):
#   bash json_lib_verif/scripts/fetch_json_test_suite.sh            # fetch the default branch
#   bash json_lib_verif/scripts/fetch_json_test_suite.sh <commit>   # fetch a specific commit
#
# The script shallow-clones the repository into a temporary directory, copies
# `test_parsing/*.json` and the repository `LICENSE` into `JsonLibVerif/SpecTests/corpus/`, records the
# commit hash in `JsonLibVerif/SpecTests/corpus/SOURCE.txt`, and removes the clone. Existing `.json`
# files in the corpus directory are removed first, so that the corpus mirrors the upstream
# directory exactly.
set -euo pipefail

cd "$(dirname "$0")/.."

repo=https://github.com/nst/JSONTestSuite
dest=JsonLibVerif/SpecTests/corpus
commit=${1:-}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [ -z "$commit" ]; then
  git clone --depth 1 --quiet "$repo" "$tmp/JSONTestSuite"
else
  git clone --quiet --filter=blob:none "$repo" "$tmp/JSONTestSuite"
  git -C "$tmp/JSONTestSuite" checkout --quiet "$commit"
fi
hash=$(git -C "$tmp/JSONTestSuite" rev-parse HEAD)

mkdir -p "$dest"
find "$dest" -maxdepth 1 -name '*.json' -type f -delete
cp "$tmp/JSONTestSuite"/test_parsing/*.json "$dest/"
cp "$tmp/JSONTestSuite/LICENSE" "$dest/LICENSE"

{
  echo "Source: $repo"
  echo "Directory: test_parsing"
  echo "Commit: $hash"
  echo "Fetched by: json_lib_verif/scripts/fetch_json_test_suite.sh"
} > "$dest/SOURCE.txt"

count=$(find "$dest" -maxdepth 1 -name '*.json' -type f | wc -l)
echo "fetch_json_test_suite: copied $count files from $repo@$hash into $dest"
