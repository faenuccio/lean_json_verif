#!/bin/sh
# Full check of the typed-direct clone (run through heavy).
set -e
cd /home/oliver/.cache/lean-json-verif-scratch/typed-direct/repo
for p in json_spec json_lib_verif json_lib_fuzz; do cmp json_lib/lean-toolchain $p/lean-toolchain; done
cd json_lib
lake build --wfail
lake test
lake exe arithmetic
lake env leanchecker JsonLib JsonLib.Interop
printf 'import JsonLib\n#print axioms JsonLib.Doc.Node.str?_checked\n#print axioms JsonLib.Internal.index_strings\n' > /home/oliver/.cache/lean-json-verif-scratch/typed-direct/Ax.lean
lake env lean /home/oliver/.cache/lean-json-verif-scratch/typed-direct/Ax.lean
cd ../json_lib_verif
lake build --wfail
cd ../json_spec
lake comparator --paranoid
cd ..
bash json_lib_verif/scripts/check_library.sh --paranoid
cd json_lib_fuzz
lake build
env -u CI -u GITHUB_ACTIONS uv run --locked pytest --examples 1000 --hypothesis-seed=0 -q
echo ALL-CHECKS-PASSED
