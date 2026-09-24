#!/usr/bin/env bash
# Build the toolchain that this project uses from the sources, and register it with elan.
#
# The toolchain is Lean at the tag `v4.34.0-rc1` with the patch `toolchain/lean-BAIF-json-verif.patch`
# applied, which gives the parser and the printers of `Lean.Data.Json` defining equations (`partial`
# becomes `partial_fixpoint`). The patch is the export of the branch `json-partial-fixpoint` of a
# clone of lean4; that clone is the place where the patch is edited, and this script keeps the two
# in step. The same toolchain is published for x86_64 Linux as the release `v4.34.0-rc1-baif1` of
# github.com/faenuccio/BAIF_lean4_json_verif, which `lean-toolchain` names and elan installs
# directly; this script serves other platforms and work on the patch itself.
#
# Usage (from the repository root):
#   bash scripts/build_toolchain.sh            # clone the tag if absent, apply the patch, build, link
#   bash scripts/build_toolchain.sh --export   # regenerate the patch from the clone's branch
#   bash scripts/build_toolchain.sh --check    # exit 1 if the committed patch differs from the clone's branch
#
# Environment (all optional):
#   LEAN4_DIR       the clone of lean4            (default: ~/Desktop/Lean/BAIF/lean4)
#   BASE_TAG        the tag the patch applies to  (default: v4.34.0-rc1)
#   BRANCH          the branch carrying the patch (default: json-partial-fixpoint)
#   TOOLCHAIN_NAME  the elan name of the result   (default: lean-BAIF-json-verif)
#   VERSION_DESC    the version suffix reported   (default: rc1-baif1, so `lean --version` says 4.34.0-rc1-baif1)
#   INSTALL_PREFIX  where `make install` would put a distributable copy (default: ~/Desktop/Lean/BAIF/lean4-dist)
#   JOBS            parallelism of make           (default: nproc)
#
# Prerequisites (Ubuntu): sudo apt-get install git libgmp-dev libuv1-dev libssl-dev cmake ccache clang pkgconf
# The first build takes between half an hour and an hour on sixteen cores.
set -euo pipefail

cd "$(dirname "$0")/.."

LEAN4_DIR=${LEAN4_DIR:-$HOME/Desktop/Lean/BAIF/lean4}
BASE_TAG=${BASE_TAG:-v4.34.0-rc1}
BRANCH=${BRANCH:-json-partial-fixpoint}
TOOLCHAIN_NAME=${TOOLCHAIN_NAME:-lean-BAIF-json-verif}
VERSION_DESC=${VERSION_DESC:-rc1-baif1}
INSTALL_PREFIX=${INSTALL_PREFIX:-$HOME/Desktop/Lean/BAIF/lean4-dist}
JOBS=${JOBS:-$(nproc)}
PATCH=toolchain/$TOOLCHAIN_NAME.patch

# The commits of the branch beyond the base tag, as one mbox-format patch.
export_patch() {
  git -C "$LEAN4_DIR" format-patch "$BASE_TAG" --stdout
}

case "${1:-}" in
  --export)
    export_patch > "$PATCH"
    echo "build_toolchain: wrote $PATCH"
    exit 0
    ;;
  --check)
    tmp=$(mktemp)
    trap 'rm -f "$tmp"' EXIT
    export_patch > "$tmp"
    if cmp -s "$tmp" "$PATCH"; then
      echo "build_toolchain: $PATCH is up to date"
    else
      echo "build_toolchain: $PATCH is out of date; run 'bash scripts/build_toolchain.sh --export'" >&2
      exit 1
    fi
    exit 0
    ;;
  "")
    ;;
  *)
    echo "usage: bash scripts/build_toolchain.sh [--export | --check]" >&2
    exit 2
    ;;
esac

if [ ! -d "$LEAN4_DIR/.git" ]; then
  echo "build_toolchain: cloning lean4 at $BASE_TAG into $LEAN4_DIR"
  git clone --depth 1 --branch "$BASE_TAG" https://github.com/leanprover/lean4 "$LEAN4_DIR"
  git -C "$LEAN4_DIR" switch -c "$BRANCH"
  echo "build_toolchain: applying $PATCH"
  git -C "$LEAN4_DIR" am "$PWD/$PATCH"
else
  current=$(git -C "$LEAN4_DIR" branch --show-current)
  if [ "$current" != "$BRANCH" ]; then
    echo "build_toolchain: $LEAN4_DIR is on branch '$current', not '$BRANCH'" >&2
    exit 1
  fi
  if ! git -C "$LEAN4_DIR" diff --quiet; then
    echo "build_toolchain: $LEAN4_DIR has uncommitted changes; commit them first" >&2
    exit 1
  fi
fi

echo "build_toolchain: configuring"
( cd "$LEAN4_DIR" && cmake --preset release \
    -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ \
    -DLEAN_SPECIAL_VERSION_DESC="$VERSION_DESC" \
    -DLEAN_INSTALL_PREFIX="$INSTALL_PREFIX" )

echo "build_toolchain: building with $JOBS jobs"
make -C "$LEAN4_DIR/build/release" -j"$JOBS"

echo "build_toolchain: linking as $TOOLCHAIN_NAME"
elan toolchain link "$TOOLCHAIN_NAME" "$LEAN4_DIR/build/release/stage1"
lean +"$TOOLCHAIN_NAME" --version
