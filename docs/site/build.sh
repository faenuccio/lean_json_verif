#!/usr/bin/env bash
# Build the documentation site into docs/site/.lake/build/site, and print that path.
#
# Usage, from anywhere: bash docs/site/build.sh
#
#   index.html     the landing page (docs/site/index.html)
#   usage/        the task-oriented user guide (UsageGuide.lean)
#   guarantees/    the theorems of json_lib_verif/ChallengeLib.lean, in a document of Verso (GuaranteesPage.lean)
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
lake build JsonSpec JsonLib +JsonLib.Interop JsonLibVerif ChallengeLib guarantees-page usage-guide

# The data of each module for doc-gen4. For JsonSpec only its root module and what it imports: the corpus theorems
# (`JsonSpec.Tests`) are left out.
lake build +JsonLib:docInfo +JsonLib.Interop:docInfo +JsonSpec:docInfo +JsonLibVerif:docInfo

# The pages of these modules and of all that they import, in one run, so that the navigation and the search cover all.
# This is what `lake build JsonLib:docs` does for one library. Lean's own modules have to be named, as there.
lake exe doc-gen4 fromDb --build "$build" --manifest "$build/doc-manifest.json" "$build/api-docs.db" \
  JsonLib JsonLib.Interop JsonSpec JsonLibVerif Init Std Lake Lean

rm -rf "$site"
mkdir -p "$site"
cp index.html "$site/"
cp -r "$build/doc" "$site/api"
# The usage guide renders the signatures and docstrings directly from Lean declarations.
rm -rf "$build/usage"
lake exe usage-guide --output "$build/usage"
cp -r "$build/usage/html-multi" "$site/usage"
# The page of the guarantees, with links to the API reference; it fails unless the page shows exactly the theorems of
# comparator.json (GuaranteesMain.lean says what it does).
rm -rf "$build/guarantees"
lake exe guarantees-page ../../json_lib_verif/comparator.json "$site/api/declarations/declaration-data.bmp" guarantees.css \
  --output "$build/guarantees"
cp -r "$build/guarantees/html-multi" "$site/guarantees"
# Without the names marked `@[json_internal]`, which are not part of the interface (scripts/pages.lean says how).
lake env lean --run ../../json_lib/scripts/api_dump.lean --marked > "$build/marked-names.txt"
lake exe pages hide-internal "$build/marked-names.txt" "$site/api" "$site/guarantees/index.html"
# GitHub Pages would otherwise pass the files through Jekyll, which leaves out those whose names begin with `-` or `_`.
touch "$site/.nojekyll"
echo "$PWD/$site"
