#!/usr/bin/env bash
# Check with `lake comparator` that this package proves the theorems that `ChallengeNew.lean` states.
#
# Usage, from anywhere; further arguments are passed on to `lake comparator`:
#   bash json_lib_new_verif/scripts/check_library.sh [--paranoid]
#
# The sources of this package and of its neighbours `json_spec` and `json_lib_new` are copied to a temporary directory,
# as three libraries of one package, and compared there; `json_lib_verif/scripts/check_library.sh` says why. Nothing
# that has been built is copied. It needs `bubblewrap` (Linux only) and Python, and no network.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

# The comparator passes over a theorem that its configuration does not list.
python3 "$root/json_spec/scripts/check_listed.py" "$root/json_lib_new_verif" ChallengeNew JsonLibNewVerif \
  JsonLibNewVerif.{First,Members,Found,WriteAscii,CanonicalError,Lines,ExampleTypes}

copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT

for package in json_spec json_lib_new json_lib_new_verif; do
  tar -C "$root" --exclude=.lake --exclude=corpus -cf - "$package" | tar -C "$copy" -xf -
done
cp "$root"/json_lib_new_verif/{ChallengeNew.lean,comparator.json,lean-toolchain} "$copy"

cat > "$copy/lakefile.toml" <<END
name = "CheckLibraryNew"
leanOptions = { autoImplicit = false }

[[lean_lib]]
name = "ChallengeNew"

[[lean_lib]]
name = "JsonSpec"
srcDir = "json_spec"

[[lean_lib]]
name = "JsonLibNew"
srcDir = "json_lib_new"

[[lean_lib]]
name = "JsonLibNewVerif"
srcDir = "json_lib_new_verif"
END

# There are no dependencies, but the comparator wants a manifest.
sed 's/"name": "JsonLibNew"/"name": "CheckLibraryNew"/' "$root/json_lib_new/lake-manifest.json" > "$copy/lake-manifest.json"

cd "$copy"
lake comparator "$@"

# The definitions that the statements rest on have to be named in the head of the file.
lake env lean json_lib_new_verif/scripts/check_trusted.lean
