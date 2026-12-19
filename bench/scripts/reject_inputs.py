"""The inputs of the measurements of `.reject` in `docs/proposals/performance.md` (N2): objects whose names are compared in pairs.

    python3 bench/scripts/reject_inputs.py DIRECTORY

writes each input as a file of about 2 MB (an array of objects of the same shape), with a fixed seed. Measure with, for example,

    bench/bench.py placement OLD NEW --files DIRECTORY/m8_mid16.json --tasks read-with --pointer /names=reject

The first group is a family of objects of 2 to 100,000 names; the second, named for the shapes of names that make a scan of pairs
slow (a few names of equal length that agree except in the middle; late give-ups); the third was written for the review of the
first version, and is kept as it was.
"""
import random
import sys

out = sys.argv[1]
random.seed(7)
TARGET = 2_000_000


def obj(names):
    return "{" + ",".join('"%s":%d' % (n, random.randint(0, 999)) for n in names) + "}"


def write(name, make):
    parts, size = [], 2
    while size < TARGET:
        s = make()
        parts.append(s)
        size += len(s) + 1
    open(f"{out}/{name}.json", "w").write("[" + ",".join(parts) + "]")


# objects of n names, all alike; with one name repeated at the end of the last object
for n in (2, 5, 8, 16, 20, 100):
    write(f"obj{n}", lambda n=n: obj(["field%d" % i for i in range(n)]))
for n in (10000, 100000):
    names = ["name%d" % i for i in range(n)]
    open(f"{out}/obj{n}.json", "w").write("[" + ",".join(obj(names) for _ in range(max(1, 15 if n == 10000 else 1))) + "]")
for n in (2, 5, 20, 100):
    names = ["field%d" % i for i in range(n)]
    cnt = max(1, 2000000 // (n * 14))
    for tag, extra in (("far", names[0]), ("near", names[-1])):
        objs = [obj(names) for _ in range(cnt - 1)] + [obj(names + [extra])]
        open(f"{out}/rep{n}_{tag}.json", "w").write("[" + ",".join(objs) + "]")
write("rep_early", lambda: obj(["field%d" % i for i in range(5)] + ["field0"]))
write("esc5", lambda: obj(["f\\u0041%d" % i for i in range(5)]))
write("samepre20", lambda: obj(["aaaaaaaaaaaaaaa%05d" % i for i in range(20)]))
write("rec12", lambda: obj(["customer_id", "first_name", "last_name", "email_address", "created_at", "updated_at", "postal_code", "country_code"]))
pool = ["key%d_%s" % (i, "x" * (i % 7)) for i in range(200)]
write("mixed8", lambda: obj(random.sample(pool, 8)))
pool = ["user_%s_id" % w for w in "alpha beta gamma delta eps zeta eta theta iota kappa lambda mu".split()]
write("mixed_user8", lambda: obj(random.sample(pool, 8)))
pool = ["name_%d_en" % i for i in range(30)]
write("mixed_num8", lambda: obj(random.sample(pool, 8)))

# eight names of 7, 16 and 28 bytes that differ at the start, in the middle, at the end; and with the last the same as one before
write("m8_mid7", lambda: obj(["b" + "c" * 2 + "%d" % i + "d" * 2 + "b" for i in range(8)]))
write("m8_dup7", lambda: obj(["b" + "c" * 2 + "%d" % i + "d" * 2 + "b" for i in range(7)] + ["bcc6ddb"]))
write("m8_start16", lambda: obj(["0%d" % i + "c" * 14 for i in range(8)]))
write("m8_mid16", lambda: obj(["b" * 7 + "%d" % i + "c" * 8 for i in range(8)]))
write("m8_end16", lambda: obj(["b" * 15 + "%d" % i for i in range(8)]))
write("m8_dup16", lambda: obj(["b" * 7 + "%d" % i + "c" * 8 for i in range(7)] + ["b" * 7 + "6" + "c" * 8]))
write("m8_start28", lambda: obj(["%d" % i + "c" * 27 for i in range(8)]))
write("m8_mid28", lambda: obj(["b" * 13 + "%d" % i + "c" * 14 for i in range(8)]))
write("m8_end28", lambda: obj(["b" * 27 + "%d" % i for i in range(8)]))
write("m8_dup28", lambda: obj(["b" * 13 + "%d" % i + "c" * 14 for i in range(7)] + ["b" * 13 + "6" + "c" * 14]))
write("m8_st6", lambda: obj(["0%d" % i + "cccc" for i in range(8)]))
write("m8_dup6", lambda: obj(["0%d" % i + "cccc" for i in range(7)] + ["06cccc"]))

# from the review of the first version


def obj(names):
    return "{" + ",".join('"%s":%d' % (n, random.randint(0, 999)) for n in names) + "}"


def write(name, make):
    parts, size = [], 2
    while size < TARGET:
        s = make()
        parts.append(s)
        size += len(s) + 1
    open(f"{out}/{name}.json", "w").write("[" + ",".join(parts) + "]")


# 7 names decided at the ends (distinct first bytes), the 8th agrees at both ends with the 7th: the scan gives up last
late15 = ["%sxx_middle_suf" % c for c in "ABCDEFG"]
write("late_bail_samelen", lambda: obj(late15 + ["Gxx_middLe_suf"]))
# same, realistic: short distinct names, then two that share both ends
write("late_bail_real", lambda: obj(["id", "name", "email", "status", "country", "created", "item_1_price", "item_2_price"]))
# the last name with an escape, after 7 plain names
write("esc_last8", lambda: obj(["id", "name", "email", "status", "country", "created", "updated", "caf\\u00e9_name"]))
write("esc_first8", lambda: obj(["caf\\u00e9_name", "id", "name", "email", "status", "country", "created", "updated"]))
# 9-byte names that differ only at byte 4 (the one not compared): give up at the second name
write("nine_mid", lambda: obj(["abcd%dwxyz" % i for i in range(8)]))
# 8-byte names that differ only at byte 4: compared in full
write("eight_mid", lambda: obj(["abcd%dxyz" % i for i in range(8)]))
# common schema: field_01_x .. field_08_x (differ at the end)
write("field_0X_x", lambda: obj(["field_%02d_x" % i for i in range(1, 9)]))
# common schema sharing both ends: item_1_price .. item_8_price
write("item_X_price", lambda: obj(["item_%d_price" % i for i in range(1, 9)]))
# names of 1 to 4 bytes
write("short14", lambda: obj(["a", "bb", "ccc", "dddd", "e", "ff", "ggg", "hhhh"]))
# many tiny objects
write("tiny1", lambda: obj(["a"]))
write("tiny3", lambda: obj(["a", "b", "c"]))
# 9 names: the scan is not tried
write("nine_names", lambda: obj(["field%d" % i for i in range(9)]))


# deep nesting of small objects
def deep(d):
    s = str(random.randint(0, 9))
    for i in range(d):
        s = '{"k%d":%s,"x":1}' % (i % 3, s)
    return s


write("deep20", lambda: deep(20))


# mixed sizes: an outer object of 4 names with small objects inside (outer has more than 16 entries)
def mixed():
    return "{" + ",".join('"%s":%s' % (n, obj(["lat", "lon", "alt"])) for n in ["home", "work", "school", "other"]) + "}"


write("mixed_nested", mixed)
# a repetition at the second name (rejected at once)
write("rep_second8", lambda: obj(["id", "id", "email", "status", "country", "created", "updated", "deleted"]))
# 8 long names (64 bytes) that all agree at both ends
write("long64_ends", lambda: obj(["prefix" + "_" * 25 + str(i) + "_" * 26 + "suffix" for i in range(8)]))
