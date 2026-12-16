#!/usr/bin/env bash
# Check with `lake comparator` that this package proves the theorems that `ChallengeLib.lean` states.
#
# Usage, from anywhere; further arguments are passed on to `lake comparator`:
#   bash json_lib_verif/scripts/check_library.sh [--paranoid]
#
# Why a script: the comparator builds in a sandbox in which only the `.lake` of one package can be written, and in which
# the rest of the home directory is hidden. This package needs its neighbours `json_spec` and `json_lib`. So the
# sources of the three are copied to a temporary directory, as three libraries of one package, and compared there.
# The copy is made of the files as they are in the working tree, without anything that has been built. It needs
# `bubblewrap` (Linux only) and Python.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

# The comparator passes over a theorem that its configuration does not list.
python3 "$root/json_spec/scripts/check_listed.py" \
  "$root/json_lib_verif" ChallengeLib JsonLibVerif JsonLibVerif.Definitions

copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT

for package in json_spec json_lib json_lib_verif; do
  tar -C "$root" --exclude=.lake --exclude=corpus -cf - "$package" | tar -C "$copy" -xf -
done
cp "$root"/json_lib_verif/{ChallengeLib.lean,comparator.json,lean-toolchain} "$copy"

cat > "$copy/lakefile.toml" <<END
name = "CheckLibrary"
# As in the lakefiles of json_spec and json_lib_verif.
weakLeanArgs = ["-M2048"]
leanOptions = { autoImplicit = false, experimental.vcgen = true }

[[lean_lib]]
name = "ChallengeLib"

[[lean_lib]]
name = "JsonSpec"
srcDir = "json_spec"

[[lean_lib]]
name = "JsonLib"
srcDir = "json_lib"

[[lean_lib]]
name = "JsonLibVerif"
srcDir = "json_lib_verif"
END

# The comparator wants a manifest. There are no dependencies, so that of `json_spec`, which has none either, will do.
sed 's/"JsonSpec"/"CheckLibrary"/' "$root/json_spec/lake-manifest.json" > "$copy/lake-manifest.json"

cd "$copy"
lake comparator "$@"
