B=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_quick/.lake/build/bin/b
P=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/prof
taskset -c 2 $B skip 5 records orders products texts_short canada
for f in records orders texts_short; do
  taskset -c 2 env PROF_OUT=$P/t_$f.txt LD_PRELOAD=$P/prof.so $B typed 100 $f > /dev/null
  python3 $P/sym.py $B $P/t_$f.txt | head -30
done
