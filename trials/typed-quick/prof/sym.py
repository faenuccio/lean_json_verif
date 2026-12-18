"""Map samples of prof.so to symbols of the binary: python3 sym.py BINARY PROF_OUT"""
import bisect, collections, subprocess, sys
binary, prof = sys.argv[1], sys.argv[2]
base, pcs = None, []
for l in open(prof):
    if l.startswith("M "):
        parts = l.split()
        if base is None and parts[-1] == binary and parts[3 - 1 + 1 - 1] is not None:
            lo = int(parts[1].split("-")[0], 16); off = int(parts[3], 16)
            base = lo - off
    else:
        pcs.append(int(l, 16))
syms = []
for l in subprocess.run(["nm", "-C", "--defined-only", binary], capture_output=True, text=True).stdout.splitlines():
    p = l.split(" ", 2)
    if len(p) == 3 and p[1] in "tTwW":
        syms.append((int(p[0], 16), p[2]))
syms.sort(); addrs = [a for a, _ in syms]
c = collections.Counter()
for pc in pcs:
    a = pc - base
    k = bisect.bisect_right(addrs, a) - 1
    c[syms[k][1] if 0 <= k and a - addrs[k] < 1 << 20 else "outside"] += 1
print(prof, len(pcs))
for s, k in c.most_common(40):
    print(f"{100 * k / len(pcs):6.1f}% {s[:110]}")
