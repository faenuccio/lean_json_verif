for f in products canada; do
  PROF_OUT=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/profq_$f.txt LD_PRELOAD=/home/oliver/.cache/lean-json-verif-scratch/lazy-strings/prof.so taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_quick/.lake/build/bin/b quick 100 $f > /dev/null
  python3 /home/oliver/.cache/lean-json-verif-scratch/lazy-strings/sym.py /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_quick/.lake/build/bin/b /home/oliver/.cache/lean-json-verif-scratch/typed-direct/profq_$f.txt | head -16
done
