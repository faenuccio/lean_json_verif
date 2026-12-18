# usage: cmp.sh OUT files...  (base = b_quick, new = b_new; typed column)
O=$1; shift
: > $O
for r in 1 2 3; do
  for f in "$@"; do
    echo "base $(taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_quick/.lake/build/bin/b time 3 $f)" >> $O
    echo "new $(taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_new/.lake/build/bin/b time 3 $f)" >> $O
  done
done
