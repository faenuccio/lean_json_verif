for f in records orders products events canada texts_short; do
  taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_master/.lake/build/bin/b time 9 $f
  PROF_OUT=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/prof_$f.txt LD_PRELOAD=/home/oliver/.cache/lean-json-verif-scratch/lazy-strings/prof.so taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_master/.lake/build/bin/b time 41 $f > /dev/null
  python3 /home/oliver/.cache/lean-json-verif-scratch/lazy-strings/sym.py /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_master/.lake/build/bin/b /home/oliver/.cache/lean-json-verif-scratch/typed-direct/prof_$f.txt | head -18
done
