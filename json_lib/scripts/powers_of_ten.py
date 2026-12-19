"""Print the tables `powersOfTenHigh` and `powersOfTenLow` of `JsonLib/OfFloat.lean`: the upper and lower 64 bits of
`powerOfTen128 K` for K = 0 to 616, computed as that definition says. The library checks them against the definition with
`decide`, in `json_lib_verif/JsonLibVerif/OfFloat.lean` (`powersOfTen_eq`), so a table printed wrongly does not build.

    python3 json_lib/scripts/powers_of_ten.py
"""


def power_of_ten_128(k):
    if k <= 324:
        return (10 ** (324 - k) << 127) >> (((324 - k) * 1741647) >> 19)
    return (1 << (128 + (((k - 324) * 1741647) >> 19))) // 10 ** (k - 324)


def table(name, doc, words):
    # Lists of 32 words, joined by `++`: a longer literal is elaborated with nested `have`s, and arrays joined by `++`, which
    # the kernel cannot check in reasonable memory.
    print(f"/-- {doc} -/")
    print(f"def Internal.{name} : Array UInt64 := List.toArray (")
    pieces = []
    for p in range(0, len(words), 32):
        piece = words[p : p + 32]
        lines = [", ".join(f"0x{w:016X}" for w in piece[i : i + 4]) for i in range(0, len(piece), 4)]
        pieces.append("  [" + ",\n   ".join(lines) + "]")
    print(" ++\n".join(pieces) + ")")


values = [power_of_ten_128(k) for k in range(617)]
assert all(2**127 <= v < 2**128 for v in values)
table("powersOfTenHigh", "The upper words of `powerOfTen128 0`, …, `powerOfTen128 616`; printed by `scripts/powers_of_ten.py`.", [v >> 64 for v in values])
table("powersOfTenLow", "The lower words.", [v % 2**64 for v in values])
