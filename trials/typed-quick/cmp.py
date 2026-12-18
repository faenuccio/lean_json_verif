import sys, collections
d = collections.defaultdict(lambda: collections.defaultdict(list))
for l in open(sys.argv[1]):
    p = l.split()
    if len(p) < 6: continue
    d[p[1]][p[0]].append(int(p[5]))
for f, v in d.items():
    b, n = min(v["base"]), min(v["new"])
    print(f"{f:28} base {b/1e3:10.1f} us  new {n/1e3:10.1f} us  ratio {n/b:.3f}")
