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
# `bubblewrap` (Linux only), Python, and the network for Batteries.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

# The comparator passes over a theorem that its configuration does not list.
declared=$(sed -n 's/^theorem \([^ ]*\).*/\1/p' "$root/json_lib_verif/ChallengeLib.lean" | sort)
listed=$(grep -oE '"(Verif|JsonLib)\.[^"]*"' "$root/json_lib_verif/comparator.json" | tr -d '"' | sort)
if [ "$declared" != "$listed" ]; then
  echo "comparator.json and ChallengeLib.lean differ:"
  diff <(echo "$listed") <(echo "$declared") || true
  exit 1
fi

copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT

for package in json_spec json_lib json_lib_verif; do
  tar -C "$root" --exclude=.lake --exclude=corpus -cf - "$package" | tar -C "$copy" -xf -
done
cp "$root"/json_lib_verif/{ChallengeLib.lean,comparator.json,lean-toolchain} "$copy"

cat > "$copy/lakefile.toml" <<END
name = "CheckLibrary"
leanOptions = { autoImplicit = false, experimental.vcgen = true }

[[require]]
name = "batteries"
git = "https://github.com/leanprover-community/batteries"
rev = "$(sed -n 's/^rev = "\(.*\)"$/\1/p' "$root/json_lib_verif/lakefile.toml")"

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

# The manifest of this package without the two neighbours, so that Batteries has the same commit.
python3 - "$root/json_lib_verif/lake-manifest.json" "$copy/lake-manifest.json" <<'END'
import json, sys
manifest = json.load(open(sys.argv[1]))
manifest["name"] = "CheckLibrary"
manifest["packages"] = [p for p in manifest["packages"] if p["type"] == "git"]
json.dump(manifest, open(sys.argv[2], "w"))
END

cd "$copy"
lake comparator "$@"
