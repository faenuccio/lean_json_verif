#!/usr/bin/env bash
# Fetch the three standard benchmark files of nativejson-benchmark
# (https://github.com/miloyip/nativejson-benchmark, directory `data/`) into `data/` of this
# package:
#
#   canada.json        the contour of Canada in GeoJSON (mostly floating-point numbers)
#   twitter.json       a page of Twitter search results (strings, much non-ASCII text)
#   citm_catalog.json  a ticketing catalogue (many objects and short keys)
#
# The repository's code is under the MIT licence, but the data files come from third parties
# and carry no licence of their own, so they are not committed: `data/` is ignored by git.
#
# Usage (from anywhere, by the script's path):
#   bash json_lib_bench/scripts/fetch_data.sh            # the pinned commit below
#   bash json_lib_bench/scripts/fetch_data.sh <commit>   # another commit (checksums not verified)
#
# The files are pinned to a commit and, for that commit, checked against SHA-256 checksums.
set -euo pipefail

cd "$(dirname "$0")/.."

repo=miloyip/nativejson-benchmark
pinned=478d5727c2a4048e835a29c65adecc7d795360d5
commit=${1:-$pinned}
dest=data

declare -A sha256=(
  [canada.json]=f83b3b354030d5dd58740c68ac4fecef64cb730a0d12a90362a7f23077f50d78
  [twitter.json]=a08b769f32b95f426cbc3abafcec65c1a19d3eb544d4ddf320eae142c99efc5d
  [citm_catalog.json]=a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059
)

mkdir -p "$dest"
for f in canada.json twitter.json citm_catalog.json; do
  url="https://raw.githubusercontent.com/$repo/$commit/data/$f"
  curl --fail --silent --show-error --location --output "$dest/$f.part" "$url"
  if [ "$commit" = "$pinned" ]; then
    actual=$(sha256sum "$dest/$f.part" | cut -d' ' -f1)
    if [ "$actual" != "${sha256[$f]}" ]; then
      echo "fetch_data: checksum mismatch for $f (expected ${sha256[$f]}, got $actual)" >&2
      rm -f "$dest/$f.part"
      exit 1
    fi
  fi
  mv "$dest/$f.part" "$dest/$f"
done

{
  echo "Source: https://github.com/$repo"
  echo "Directory: data"
  echo "Commit: $commit"
  echo "Fetched by: json_lib_bench/scripts/fetch_data.sh"
} > "$dest/SOURCE.txt"

echo "fetch_data: fetched canada.json, twitter.json and citm_catalog.json from $repo@$commit into $dest"
