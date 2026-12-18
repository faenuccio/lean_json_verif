for f in records orders; do
  PROF_OUT=/home/oliver/.cache/lean-json-verif-scratch/typed-direct/proft_$f.txt LD_PRELOAD=/home/oliver/.cache/lean-json-verif-scratch/lazy-strings/prof.so taskset -c 2 /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_master/.lake/build/bin/b typed 150 $f > /dev/null
  python3 /home/oliver/.cache/lean-json-verif-scratch/lazy-strings/sym.py /home/oliver/.cache/lean-json-verif-scratch/typed-direct/b_master/.lake/build/bin/b /home/oliver/.cache/lean-json-verif-scratch/typed-direct/proft_$f.txt | head -25
done
