B=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_new/.lake/build/bin/b
P=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/prof
for f in texts_short records; do
  taskset -c 2 env PROF_OUT=$P/n_$f.txt LD_PRELOAD=$P/prof.so $B typed 300 $f > /dev/null
  python3 $P/sym.py $B $P/n_$f.txt | head -25
done
