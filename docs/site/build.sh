#!/usr/bin/env bash
# Build the documentation site into docs/site/.lake/build/site, and print that path.
#
# Usage, from anywhere: bash docs/site/build.sh
#
#   index.html     the landing page (docs/site/index.html)
#   guarantees/    json_lib_verif/ChallengeLib.lean, rendered by Verso (literate.toml)
#   api/           the API reference of JsonLib, JsonSpec and JsonLibVerif, made by doc-gen4
#
# The first build takes long: it compiles Verso and doc-gen4, and doc-gen4 reads Lean's own modules. After that only
# what changed is built again.
set -euo pipefail
cd "$(dirname "$0")"
build=.lake/build
site=$build/site

# The libraries first, alone. Asked for together with the facets below, Lake can build the same module twice at once, and
# one of the two then fails to write its file (seen in CI for `JsonSpec.Proofs.Weakening`).
lake build JsonSpec JsonLib +JsonLib.Interop JsonLibVerif ChallengeLib

# The data of each module for doc-gen4, and the page of the guarantees. For JsonSpec only its root module and what it
# imports: the corpus theorems (`JsonSpec.Tests`) are left out.
lake build :literateHtml +JsonLib:docInfo +JsonLib.Interop:docInfo +JsonSpec:docInfo +JsonLibVerif:docInfo

# The pages of these modules and of all that they import, in one run, so that the navigation and the search cover all.
# This is what `lake build JsonLib:docs` does for one library. Lean's own modules have to be named, as there.
lake exe doc-gen4 fromDb --build "$build" --manifest "$build/doc-manifest.json" "$build/api-docs.db" \
  JsonLib JsonLib.Interop JsonSpec JsonLibVerif Init Std Lake Lean

rm -rf "$site"
mkdir -p "$site"
cp index.html "$site/"
cp -r "$build/literate-html" "$site/guarantees"
# Verso copies the file of `extra_css` only when the page is made again, not when the file changes.
cp guarantees.css "$site/guarantees/"
cp -r "$build/doc" "$site/api"
# Without `:= sorry`, with links to the API reference (scripts/pages.lean says what it does).
lean --run scripts/pages.lean guarantees ../../json_lib_verif/comparator.json "$site/api/declarations/declaration-data.bmp" \
  "$site/guarantees"
# Without the names marked `@[json_internal]`, which are not part of the interface (scripts/pages.lean says how).
lake env lean --run ../../json_lib/scripts/api_dump.lean --marked > "$build/marked-names.txt"
lean --run scripts/pages.lean hide-internal "$build/marked-names.txt" "$site/api" "$site/guarantees/index.html"
# GitHub Pages would otherwise pass the files through Jekyll, which leaves out those whose names begin with `-` or `_`.
touch "$site/.nojekyll"
echo "$PWD/$site"
