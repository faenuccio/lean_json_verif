"""Arrays of strings of about 2 MB, for typed reading of Array String. Writes data/NAME@strings.json."""
import json, random
OUT = "/home/oliver/.cache/lean-json-verif-scratch/typed-direct/data/"
rng = random.Random(4242)
def arr(make, name):
    parts, total = [], 0
    while total < 2_000_000:
        p = json.dumps(make(), ensure_ascii=False)
        parts.append(p); total += len(p.encode()) + 1
    open(f"{OUT}{name}@strings.json", "w").write("[" + ",".join(parts) + "]")
letters = "abcdefghijklmnopqrstuvwxyz"
for n in [1, 7, 16, 33, 200]:
    arr(lambda: "".join(rng.choice(letters) for _ in range(n)), f"ascii{n}")
arr(lambda: "".join(rng.choice(letters) for _ in range(20)) + "é", "accent21")
arr(lambda: "".join(rng.choice("日本語の文字列です") for _ in range(10)), "japanese10")
arr(lambda: "".join(rng.choice(letters) for _ in range(20)) + "\n" + "abc", "escape24")
print("ok")
