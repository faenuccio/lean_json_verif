"""The generated inputs. Every generator is deterministic: its random numbers have a fixed seed."""

import json
import math
import random

MEGABYTE = 1_000_000
WORDS = (
    "time person year way day thing man world life hand part child eye woman place work week case "
    "point government company number group problem fact light water stone river garden"
).split()
SCRIPTS = [
    "Быстрая коричневая лиса прыгает через ленивую собаку ",
    "Η γρήγορη καφέ αλεπού πηδάει πάνω από το σκυλί ",
    "素早い茶色の狐がのろまな犬を飛び越える",
    "敏捷的棕色狐狸跳过了懒狗",
    "तेज़ भूरी लोमड़ी आलसी कुत्ते के ऊपर कूदती है ",
    "الثعلب البني السريع يقفز فوق الكلب الكسول ",
    "😀🎉🚀🌍🎵🐍",
]


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def array(element, size=2 * MEGABYTE):
    """A JSON array of the texts `element()`, of about `size` bytes."""
    parts, total = [], 0
    while total < size:
        part = element().encode()
        parts.append(part)
        total += len(part) + 1
    return b"[" + b",".join(parts) + b"]"


# Scanning


def strings_plain(rng):
    """Strings of 2000 characters that need no escape."""

    def element():
        text = ""
        while len(text) < 2000:
            text += rng.choice(WORDS) + " "
        return '"' + text[:2000] + '"'

    return array(element)


def strings_escapes(rng):
    """Strings in which about one character in four is a two-character escape."""
    escapes = ['\\"', "\\\\", "\\n", "\\t", "\\r", "\\b", "\\f", "\\/"]

    def element():
        return (
            '"'
            + "".join(rng.choice(escapes) if rng.random() < 0.25 else rng.choice("abcdefgh ") for _ in range(400))
            + '"'
        )

    return array(element)


def strings_unicode_escapes(rng):
    """Strings written with \\u escapes only; one in four is a surrogate pair."""

    def escape():
        if rng.random() < 0.25:
            return f"\\ud83d\\ude{rng.randrange(64):02x}"
        return f"\\u{rng.randrange(0x400, 0x1000):04x}"

    return array(lambda: '"' + "".join(escape() for _ in range(100)) + '"')


def strings_non_ascii(rng):
    """Strings in several scripts, written without escapes."""
    return array(lambda: '"' + "".join(rng.choice(SCRIPTS) for _ in range(8)) + '"')


FRENCH = "été où déjà élève français là même forêt à côté très après première maison jour avec pour dans".split()


def texts_lines(rng):
    """Messages as people write them: lines of about 40 to 85 characters, some blank lines, quotation marks now and then."""

    def element():
        lines, count = [], rng.randint(1, 30)
        while len(lines) < count:
            line, width = rng.choice(WORDS).capitalize(), rng.randint(40, 75)
            while len(line) < width:
                word = rng.choice(WORDS)
                line += f' "{word}"' if rng.random() < 0.03 else " " + word
            lines.append(line + ("\n" if rng.random() < 0.15 else ""))
        return compact("\n".join(lines))

    return array(element)


def texts_french(rng):
    """Paragraphs of 100 to 1000 characters in which many words have an accent."""

    def element():
        text, size = "", rng.randint(100, 1000)
        while len(text) < size:
            text += rng.choice(FRENCH if rng.random() < 0.4 else WORDS) + " "
        return compact(text)

    return array(element)


def texts_short(rng):
    """Typical short strings in data: names, e-mail addresses, dates, links and identifiers, most of them shorter than 60 bytes."""

    def element():
        word = lambda: rng.choice(WORDS)  # noqa: E731
        kind = rng.randrange(6)
        if kind == 0:
            return compact(word().capitalize() + " " + word().capitalize())
        if kind == 1:
            return compact(f"{word()}.{word()}@{word()}.example")
        if kind == 2:
            return compact(f"2026-{rng.randint(1, 12):02}-{rng.randint(1, 28):02}T{rng.randint(0, 23):02}:{rng.randint(0, 59):02}:00Z")
        if kind == 3:
            return compact("https://example.org/" + "/".join(word() for _ in range(rng.randint(1, 6))))
        if kind == 4:
            return compact(f"{rng.getrandbits(128):032x}")
        return compact(word())

    return array(element)


def whitespace(rng):
    """Small values separated by long runs of white space, as in deeply indented text."""
    return array(lambda: "\n" + " " * rng.randrange(20, 60) + rng.choice(["true", "null", "1"]))


# Structure


def small_containers(rng):
    """Arrays and objects with at most two members."""
    return array(lambda: rng.choice(["[]", "{}", "[1]", "[1,2]", '{"a":1}', '{"a":1,"b":2}', "[[]]"]))


def array_flat(rng):
    """One array of literals: the growth of an array, with the cheapest values."""
    return array(lambda: rng.choice(["true", "false", "null"]))


def object_flat(rng, members=100_000):
    """One object with many different names, in an order without pattern."""
    names = rng.sample(range(10**9), members)
    return compact({f"name{name}": "x" for name in names}).encode()


def object_flat_pointer():
    return "/" + list(json.loads(object_flat(random.Random("object_flat"))))[50_000]


def record(rng, number):
    return {
        "id": number,
        "name": f"{rng.choice(WORDS)} {rng.choice(WORDS)}",
        "email": rng.choice([None, f"{rng.choice(WORDS)}@example.org"]),
        "active": rng.random() < 0.5,
        "score": rng.randrange(10_000) / 100,
        "tags": rng.sample(WORDS, rng.randrange(4)),
    }


def records(rng, size=2 * MEGABYTE):
    """Records with the same names in each."""
    number = iter(range(10**12))
    return array(lambda: compact(record(rng, next(number))), size)


def nested(rng, depth=100):
    """Arrays and objects nested 100 deep, below the default limit of every library."""
    half = depth // 2 - 1
    return array(lambda: '[{"a":' * half + str(rng.randrange(10)) + "}]" * half)


# Numbers


def integers(rng):
    return array(lambda: str(rng.randrange(-9999, 10_000)))


def decimals(rng):
    """Numbers with 17 significant digits, as printed from the results of computations."""
    return array(lambda: f"{rng.uniform(-1000, 1000):.17g}")


def digits(rng, count):
    """A numeral of `count` digits."""
    return str(rng.randrange(1, 10)) + "".join(rng.choices("0123456789", k=count - 1))


def integers_long(rng):
    """Integers of 20 to 40 digits: too large for 64 bits."""
    return array(lambda: digits(rng, rng.randrange(20, 41)))


def decimals_long(rng):
    """Decimals of 1000 digits."""
    return array(lambda: "0." + digits(rng, 1000))


def exponents(rng):
    """Numbers over the whole range of 64-bit floating point."""
    return array(lambda: f"{rng.randrange(1, 10)}.{rng.randrange(1000):03d}e{rng.randrange(-300, 301)}")


def prices(rng, count=250_000):
    """Prices with two decimals, as in `12.50`, from 0.00 to 9999.99: the fraction of half of them ends in 0."""

    def price():
        cents = 10 * rng.randrange(10) + (0 if rng.random() < 0.5 else rng.randrange(1, 10))
        return f"{rng.randrange(10_000)}.{cents:02d}"

    return ("[" + ",".join(price() for _ in range(count)) + "]").encode()


# Size


def documents(rng, count):
    """Separate documents of about 100 bytes, one per line."""
    return b"".join(compact(record(rng, number)).encode() + b"\n" for number in range(count))


def lines(rng, count=4_000, size=1_000):
    """Separate arrays of records, one per line."""
    return b"".join(records(rng, size) + b"\n" for _ in range(count))


def sized(size):
    """An array of about `size` bytes, made of as many copies of the same megabyte of records as needed."""

    def write(file):
        block = records(random.Random("sized"), min(size, MEGABYTE))[1:-1]
        file.write(b"[" + block)
        for _ in range(size // MEGABYTE - 1):
            file.write(b"," + block)
        file.write(b"]")

    return write


# Typed data

IGNORED = "legacyCode"  # the name of a member that the types do not have
FIRST = "Anna Björn Chloé David Elif François Grace Hugo Inês Jürgen Karin Luca Małgorzata Noah Zoë".split()
LAST = "Andersson Brown Costa Dupré Evans Fischer García Hansen Ivanova Jones Kowalska Lefèvre Müller Nguyen Smith".split()
PLACES = [("Lyon", "France"), ("Zürich", "Switzerland"), ("London", "United Kingdom"), ("Málaga", "Spain"), ("Toronto", "Canada"), ("Warszawa", "Poland")]


def unusual(rng, members):
    """One object in ten has its members in another order, or one that the type does not have."""
    chance, items = rng.random(), list(members.items())
    if chance < 0.05:
        rng.shuffle(items)
    elif chance < 0.1:
        value = rng.choice(["A-17", 1234, None, ["old", 2], {"source": "import", "row": 12}])
        items.insert(rng.randrange(len(items) + 1), (IGNORED, value))
    return dict(items)


def phrase(rng, low, high):
    """Words, the last added when at least 9 characters are missing to a length drawn from `low` to `high`, so the phrase may be a little shorter
    or longer. A few words have an accent, and one phrase in ten ends with a piece that has escapes, which is not counted."""
    text, size = rng.choice(WORDS).capitalize(), rng.randint(low, high)
    while len(text) + 8 < size:
        text += " " + rng.choice(FRENCH if rng.random() < 0.1 else WORDS)
    return text + rng.choice(['\n"ok"', ' 3\\4"', "\tend"]) if rng.random() < 0.1 else text


def moment(rng):
    return f"2026-{rng.randint(1, 12):02}-{rng.randint(1, 28):02}T{rng.randint(0, 23):02}:{rng.randint(0, 59):02}:{rng.randint(0, 59):02}Z"


def maybe(rng, share, value):
    """`value()`, or with the rest of the probability `None`."""
    return value() if rng.random() < share else None


def present(members, *names):
    """The members, without those of these names that are `None`."""
    return {name: value for name, value in members.items() if value is not None or name not in names}


def address(rng):
    city, country = rng.choice(PLACES)
    return unusual(rng, present({
        "street": f"{rng.randint(1, 300)} {phrase(rng, 8, 30)}",
        "city": city,
        "postcode": str(rng.randrange(10_000, 100_000)),
        "region": maybe(rng, 0.3, lambda: phrase(rng, 5, 15)),
        "country": country,
    }, "region"))  # fmt: skip


def customer(rng):
    first, last = rng.choice(FIRST), rng.choice(LAST)
    return unusual(rng, present({
        "id": rng.randrange(10**7),
        "name": f"{first} {last}",
        "email": maybe(rng, 0.8, lambda: f"{rng.choice(WORDS)}.{rng.choice(WORDS)}@{rng.choice(WORDS)}.example"),
        "phone": maybe(rng, 0.5, lambda: f"+{rng.randrange(10**10, 10**11)}"),
        "address": address(rng),
    }, "phone"))  # fmt: skip


def item(rng):
    return unusual(rng, present({
        "sku": f"{rng.choice(WORDS).upper()}-{rng.randrange(10_000)}",
        "title": phrase(rng, 10, 60),
        "quantity": rng.randint(1, 12),
        "unitPrice": rng.randrange(100, 50_000) / 100,
        "discount": maybe(rng, 0.2, lambda: rng.randrange(1, 10) / 20),
        "note": maybe(rng, 0.2, lambda: phrase(rng, 5, 50)),
    }, "discount"))  # fmt: skip


def orders(rng, size=2 * MEGABYTE):
    """Orders with a customer, addresses and items. What is not known is left out in some fields, and `null` in others."""
    number = iter(range(48_000_000, 10**12))
    return array(lambda: compact(unusual(rng, present({
        "id": next(number),
        "createdAt": moment(rng),
        "status": rng.choice(["open", "paid", "shipped", "cancelled"]),
        "customer": customer(rng),
        "shippingAddress": maybe(rng, 0.2, lambda: address(rng)),
        "items": [item(rng) for _ in range(rng.randint(1, 6))],
        "total": rng.randrange(100, 500_000) / 100,
        "coupon": maybe(rng, 0.2, lambda: rng.choice(WORDS).upper()),
        "gift": rng.random() < 0.1,
    }, "shippingAddress"))), size)  # fmt: skip


def products(rng, size=2 * MEGABYTE):
    """Records of 25 fields of mixed kinds."""
    number = iter(range(1, 10**12))
    return array(lambda: compact(unusual(rng, {
        "id": next(number),
        "sku": f"{rng.choice(WORDS).upper()}-{rng.randrange(10_000)}",
        "title": phrase(rng, 10, 60),
        "subtitle": phrase(rng, 10, 40),
        "description": phrase(rng, 30, 60),
        "brand": rng.choice(LAST),
        "category": f"{rng.choice(WORDS)}/{rng.choice(WORDS)}",
        "barcode": str(rng.randrange(10**12, 10**13)),
        "color": rng.choice(["black", "white", "red", "blue"]),
        "price": rng.randrange(100, 100_000) / 100,
        "cost": rng.randrange(100, 100_000) / 100,
        "taxRate": rng.choice([0.0, 0.055, 0.1, 0.2]),
        "weight": rng.uniform(0.1, 50),
        "width": rng.uniform(1, 200),
        "height": rng.randrange(10, 2_000) / 10,
        "rating": rng.randrange(10, 51) / 10,
        "reviewCount": rng.randrange(5_000),
        "stock": rng.randrange(-20, 1_000),
        "reserved": rng.randrange(10),
        "supplierId": rng.randrange(10**15, 10**16),
        "active": rng.random() < 0.9,
        "featured": rng.random() < 0.1,
        "tags": rng.sample(WORDS, rng.randrange(5)),
        "createdAt": moment(rng),
        "updatedAt": moment(rng),
    })), size)  # fmt: skip


def action(rng):
    """A value of a type with five alternatives: the name alone, or an object with the name and the content."""
    kind = rng.choices(["view", "login", "logout", "purchase", "comment"], [50, 15, 10, 10, 15])[0]
    if kind == "view":
        content = {
            "page": "/" + "/".join(rng.choice(WORDS) for _ in range(rng.randint(1, 6))),
            "referrer": maybe(rng, 0.5, lambda: f"https://{rng.choice(WORDS)}.example/{rng.choice(WORDS)}"),
            "seconds": rng.uniform(0, 600),
            "offset": rng.randrange(-100, 5_000),
        }
    elif kind == "login":
        content = {"method": rng.choice(["password", "passkey", "token"]), "remember": rng.random() < 0.5}
    elif kind == "logout":
        return kind
    elif kind == "purchase":
        content = {
            "orderId": rng.randrange(48_000_000, 50_000_000),
            "amount": rng.randrange(100, 500_000) / 100,
            "skus": [f"{rng.choice(WORDS).upper()}-{rng.randrange(10_000)}" for _ in range(rng.randint(1, 5))],
        }
    else:
        return {kind: phrase(rng, 5, 60)}
    return {kind: unusual(rng, content)}


def events(rng, size=2 * MEGABYTE):
    """Events of five kinds."""
    return array(lambda: compact(unusual(rng, {
        "id": rng.randrange(10**15, 2**53),
        "time": moment(rng),
        "user": f"{rng.choice(FIRST)} {rng.choice(LAST)}",
        "session": f"{rng.getrandbits(128):032x}",
        "action": action(rng),
    })), size)  # fmt: skip


# Adversarial inputs, each with a size


def same_name(count):
    return b"{" + b",".join([b'"a":1'] * count) + b"}"


def colliding_names(count):
    """Names with the same value of Lean's `String.hash`, which is MurmurHash64A with the seed 11.

    The hash takes 8 bytes at a time: h := (h xor mix(k)) * m, and `mix` can be inverted. So from any
    state h, after any first block, a second block can be computed that leads to a state chosen in
    advance. Two such pairs of blocks at each stage double the number of colliding names.
    """
    modulus, m = 1 << 64, 0xC6A4A7935BD1E995
    inverse = pow(m, -1, modulus)

    def mix(k):
        k = k * m % modulus
        return (k ^ (k >> 47)) * m % modulus

    def unmix(k):
        k = k * inverse % modulus
        return (k ^ (k >> 47)) * inverse % modulus

    rng = random.Random("colliding_names")
    plain = bytes(set(range(32, 127)) - set(b'"\\'))  # what a string may contain without an escape

    def piece(state, target):
        """16 plain characters that take the hash from `state` to `target`."""
        while True:
            first = bytes(rng.choices(plain, k=8))
            middle = (state ^ mix(int.from_bytes(first, "little"))) * m % modulus
            second = unmix(middle ^ target * inverse % modulus).to_bytes(8, "little")
            if all(byte in plain for byte in second):
                return first + second

    stages = math.ceil(math.log2(count))
    state = 11 ^ (16 * stages * m % modulus)
    names = [b""]
    for _ in range(stages):
        target = rng.getrandbits(64)
        pieces = {piece(state, target), piece(state, target)}
        names = [name + piece for name in names for piece in sorted(pieces)]
        state = target
    rng.shuffle(names)
    return b"{" + b",".join(b'"' + name + b'":1' for name in names[:count]) + b"}"


def integer_digits(count):
    return digits(random.Random(count), count).encode()


def fraction_digits(count):
    return b"0." + integer_digits(count)


def unusual_names(count):
    """Different names, each with a surrogate that stands alone."""
    return [b"\\ud800%d" % number for number in range(count)]


def plain_names(count):
    return [b"name%d" % number for number in range(count)]


def members(names):
    return b"{" + b",".join(b'"' + name + b'":1' for name in names) + b"}"


def repeated_at_end(names):
    """One object with these names, and at its end the first once more."""
    return members([*names, names[0]])


def colliding_repeated(count):
    """The same for names with the same hash."""
    text = colliding_names(count)
    return text[:-1] + b"," + text[1 : text.index(b'":1') + 1] + b":2}"


def elements(element):
    """An array of N times the same element."""
    return lambda count: b"[" + b",".join([element] * count) + b"]"


def ending(element, last):
    """An array of N times the same element, and then another one."""
    return lambda count: b"[" + (element + b",") * count + last + b"]"


def many_records(count, last_id=None):
    """N records; the id of the last may be replaced by another text."""
    rng = random.Random("many_records")
    text = b"[" + b",".join(compact(record(rng, number)).encode() for number in range(count)) + b"]"
    if last_id is not None:
        start = text.rindex(b'{"id":') + len(b'{"id":')
        text = text[:start] + last_id + text[text.index(b",", start) :]
    return text


# Every kind of text, correct. Each is also given without its last byte, and with a wrong one.
WHOLE = {
    "strings": ("N strings", elements(b'"sixteen letters."')),
    "strings_escapes": ("N strings with escapes", elements(b'"a\\nb\\"c\\u00e9\\ud83d\\ude00"')),
    "strings_non_ascii": ("N strings that are not ASCII", elements("\"être Ω 犬 😀\"".encode())),
    "numbers": ("N decimals", elements(b"-123.4567e-8")),
    "literals": ("N times null", elements(b"null")),
    "small_arrays": ("N arrays side by side", elements(b"[[1],[]]")),
    "small_objects": ("N objects side by side", elements(b'{"a":{},"b":1}')),
    "flat_object": ("one object with N names", lambda count: members(plain_names(count))),
    "nested_arrays": ("N arrays in each other", lambda count: b"[" * count + b"]" * count),
    "nested_objects": ("N objects in each other", lambda count: b'{"a":' * count + b"1" + b"}" * count),
    "records": ("N records", many_records),
    "whitespace": ("N numbers with white space around them", elements(b"\n        1 \t ")),
}
