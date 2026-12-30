#!/bin/sh
# run.sh [DATA] [SAMPLES]: build the floor programs and measure each operation of the library against its floor, on one fast core.
# DATA is the directory of the test files (by default ../cache/data, which `bench.py` fills).
set -e
if [ "$(uname -s)" != Linux ]; then echo "needs Linux: the floors are measured on one core, pinned with taskset" >&2; exit 1; fi
here=$(dirname "$0")
data=${1:-$here/../cache/data}
samples=${2:-15}
# -R: Lake reads the options of the requirement again (the library in its fast mode, lakefile.toml), which it otherwise keeps.
(cd "$here" && lake -R build floors)
files="twitter citm_catalog canada records github_events size_10MB texts_short orders products events"
paths=""
for f in $files; do paths="$paths $data/$f.json"; done
# CPU 2 is one of the fast cores of the i7-12700; see docs/proposals/performance.md.
taskset -c 2 "$here/.lake/build/bin/floors" "$samples" $paths
