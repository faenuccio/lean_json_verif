"""Inputs outside the corpus for the typed trial. Writes data/NAME@SCHEMA.json."""
import json
import random
import sys

sys.path.insert(0, "/home/oliver/.cache/lean-json-verif-scratch/typed-direct/repo/bench/suite")
import generate  # noqa: E402

OUT = "/home/oliver/.cache/lean-json-verif-scratch/typed-direct/data/"
SEED = 9171


def write(name, schema, data):
    if isinstance(data, str):
        data = data.encode()
    with open(f"{OUT}{name}@{schema}.json", "wb") as f:
        f.write(data)


def compact(v):
    return json.dumps(v, ensure_ascii=False, separators=(",", ":"))


def walk(v, rng, shuffle, unknown, drop):
    """Members in another order, unknown members, optional members left out (those in `drop`)."""
    if isinstance(v, dict):
        items = [(k, walk(x, rng, shuffle, unknown, drop)) for k, x in v.items() if not (k in drop and rng.random() < 0.5)]
        if rng.random() < shuffle:
            rng.shuffle(items)
        if len(items) > 1 and rng.random() < unknown:
            items.insert(rng.randrange(len(items) + 1), ("legacy", rng.choice(["A-17", 1234, None, ["old", 2], {"row": 12}])))
        return dict(items)
    if isinstance(v, list):
        return [walk(x, rng, shuffle, unknown, drop) for x in v]
    return v


rng = random.Random(SEED)
# a new seed
for s in ["records", "orders", "products", "events"]:
    write(f"{s}_seed", s, getattr(generate, s)(random.Random(SEED + 1)))
write("texts_seed", "strings", generate.texts_short(random.Random(SEED + 2)))
# members shuffled, unknown, optional ones absent
recs = json.loads(generate.records(random.Random(SEED + 3)))
ords = json.loads(generate.orders(random.Random(SEED + 4)))
write("records_shuffled", "records", compact(walk(recs, rng, 1.0, 0.0, set())))
write("records_unknown", "records", compact(walk(recs, rng, 0.0, 0.5, set())))
write("records_missing", "records", compact(walk(recs, rng, 0.0, 0.0, {"email"})))
write("orders_shuffled", "orders", compact(walk(ords, rng, 1.0, 0.3, set())))
write("orders_missing", "orders", compact(walk(ords, rng, 0.0, 0.0, {"email", "note", "coupon"})))
write("records_pretty", "records", json.dumps(recs, ensure_ascii=False, indent=2))
# wide records of 100 fields: Nat, String, Float, Bool, Option String in turn


def wide(k):
    v = {}
    for f in range(100):
        t = f % 5
        v[f"f{f}"] = [rng.randrange(10**6), rng.choice(generate.WORDS), rng.randrange(10**5) / 100, rng.random() < 0.5,
                      rng.choice([None, rng.choice(generate.WORDS)])][t]
    return v


write("wide", "wide", generate.array(lambda: compact(wide(0))))
# numbers: a matrix of decimals, an array of naturals
write("matrix", "matrix", generate.array(lambda: compact([rng.randrange(10**7) / 1000 for _ in range(rng.randint(2, 30))])))
write("nats", "nats", "[" + ",".join(str(rng.randrange(10**9)) for _ in range(200_000)) + "]")
# very small documents
write("small_record", "record", compact(recs[0]))
write("small_order", "order", compact(ords[0]))
write("small_records3", "records", compact(recs[:3]))
write("small_nats", "nats", "[1,2,3]")
write("small_wide", "wide", "[" + compact(wide(0)) + "]")
print("ok")
