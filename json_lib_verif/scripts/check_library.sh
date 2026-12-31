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
# `bubblewrap` (Linux only), and no network.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)

# The comparator passes over a theorem that its configuration does not list.
(cd "$root/json_spec" && lean --run scripts/check_listed.lean "$root/json_lib_verif" ChallengeLib JsonLibVerif \
  JsonLibVerif.{First,IndexSize,Members,Found,WriteAscii,WriteLayout,CanonicalError,Forced,Lines,ExampleTypes,Lookup} \
  JsonLibVerif.{Pointer,PointerSpec,TreeAccess,Budget} JsonLib.Stream JsonSpec.Spec.Rfc8785 \
  JsonSpec.Spec.Rfc7396)

copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT

for package in json_spec json_lib json_lib_verif; do
  tar -C "$root" --exclude=.lake --exclude=corpus -cf - "$package" | tar -C "$copy" -xf -
done
cp "$root"/json_lib_verif/{ChallengeLib.lean,comparator.json,lean-toolchain} "$copy"

cat > "$copy/lakefile.toml" <<END
name = "CheckLibrary"
leanOptions = { autoImplicit = false }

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

# There are no dependencies, but the comparator wants a manifest.
sed 's/"name": "JsonLib"/"name": "CheckLibrary"/' "$root/json_lib/lake-manifest.json" > "$copy/lake-manifest.json"

cd "$copy"
lake comparator "$@"

# The definitions that the statements rest on have to be named in its section "What has to be trusted".
lake env lean json_lib_verif/scripts/check_trusted.lean
