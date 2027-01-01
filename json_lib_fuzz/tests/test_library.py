"""`JsonLib` against an implementation in Python alone (`model.py`), and against `JsonSpec.evaluateBytes`.

After `lake -R build` in `json_lib_fuzz/`, which builds the server with the library all in Lean (or `lake -R -K cRoutines=true build`,
with the library in its fast mode, its routines in C), run there:

    uv run pytest                   # 100 random examples for each test
    uv run pytest --examples 20000  # a long run

The texts are JSON, JSON after one mutation, arbitrary bytes, and the fixed ones
with the JSON Test Suite. The options, and the places where a text is cut into pieces, are random. Each test compares whole
answers: verdict, kind and place of an error, all values, positions, order of members, and the bytes that are written.

The tests of one array read element by element compare the reader with itself (whole, in pieces, from a stream) and
with a reference built on `Doc.parseBytes`. Against the reference they compare whole answers where it accepts the text,
and only the verdict where it refuses it, since the reader may report a refusal that stands earlier.
"""

import select
import struct
import subprocess
from dataclasses import replace
from pathlib import Path
from random import Random

import pytest
from hypothesis import given
from hypothesis import strategies as st

import model
from jsonfuzz.cases import FIXED
from jsonfuzz.client import LeanServer, ServerDied
from jsonfuzz.generate import Style, any_input, docs, json_texts, near_json, render, styles
from jsonfuzz.limits import SERVER, limit_memory
from jsonfuzz.tuning import Chance, Layout, Strings, Structure, Tuning
from model import KEEP_ALL, KEEP_FIRST, KEEP_LAST, LONE_REJECT, ON_ACCESS, REJECT, REPLACE, Options

server = LeanServer(Path(__file__).resolve().parents[1] / ".lake" / "build" / "bin" / "json_server", timeout=20)


def ask(*words: object) -> str:
    """The reply to a request."""
    line = " ".join(str(w) for w in words)
    try:
        reply = server.ask(line)
    except ServerDied as died:
        raise AssertionError(f"{words[0]}: {died.kind}: {died.detail}") from None  # without the request, which can be long
    assert reply != "protocol", line
    return reply


@st.composite
def options(draw, limits: bool = True) -> Options:
    def limit(most: int):
        return draw(st.one_of(st.none(), st.integers(0, most))) if limits else None
    return Options(draw(st.sampled_from([KEEP_LAST, KEEP_FIRST, REJECT, KEEP_ALL])), draw(st.sampled_from([ON_ACCESS, LONE_REJECT, REPLACE])),
                   limit(120), limit(6), limit(12), limit(6), draw(st.booleans()), limit(20))


def few(strategy):
    """Half of the options have no limit, so that texts are not always refused for one."""
    return st.one_of(options(limits=False), strategy)


cuts = st.lists(st.floats(0, 1), max_size=6)


def places(a: bytes, where: list[float]) -> str:
    return ",".join(str(p) for p in sorted(round(w * len(a)) for w in where)) or "-"


def check_read(a: bytes, o: Options, where: list[float]) -> None:
    document, pieces, stream, tree = ask("read", o, a.hex(), places(a, where)).split("|")
    expected = model.show_doc(model.read(a, o), o, short=len(a) <= 2000)
    same(document, expected, "a document")
    if model.too_long(a, o):
        # The pieces are read before the length is known, so an error of syntax may come first.
        assert pieces.startswith("E") and stream.startswith("E"), "a text that is too long, in pieces"
    else:
        same(pieces, expected, "in pieces")
        same(stream, expected, "from a stream")
    same(tree, model.show_tree(model.tree(a, o)), "as a tree")


def check_value(a: bytes, repeated: int, lone: int) -> None:
    """The model, the library and the specification agree on the value."""
    o = Options(repeated, lone)
    t = model.tree(a, o)
    said = ask("check", a.hex(), f"{repeated},{lone}")
    if isinstance(t, model.NotJson):
        assert said == "-", "the checker accepts what the model refuses"
    else:
        # The order of members has no meaning in the specification.
        same(sorted_members(said), model.show_tree(t, model.plain_order), "the value by the checker")


def same(got: str, expected: str, what: str) -> None:
    """Fail with the surroundings of the first difference. (pytest would compute the difference of the whole answers, which can be
    megabytes long.)"""
    if got != expected:
        i = next((k for k, (a, b) in enumerate(zip(got, expected)) if a != b), min(len(got), len(expected)))
        raise AssertionError(f"{what}: at {i}, got …{got[max(i - 60, 0):i + 60]}…, expected …{expected[max(i - 60, 0):i + 60]}…")


def sorted_members(shown: str) -> str:
    """A shown tree with the members of each object sorted by their names."""
    return model.show_tree(model.read_shown(shown), model.plain_order)


def check_write(a: bytes, o: Options, width: int | None, ascii_only: bool) -> None:
    t = model.tree(a, o)
    reply = ask("write", o, a.hex(), "-" if width is None else width, int(ascii_only))
    if isinstance(t, model.NotJson):
        assert reply == "-"
        return
    written, canonical, rest = reply.split("|")
    same(bytes.fromhex(written).decode(), model.write(t, width, ascii_only), "written")
    path = model.not_canonical(t)
    if path is None:
        same(bytes.fromhex(canonical).decode(), model.canonical(t), "the canonical form")
    else:
        same(canonical, path, "why there is no canonical form")
    assert rest == "1", "the other ways to write, and reading back"


# ---------------------------------------------------------------------------------------------
# Random texts

PLAIN = Tuning()
SMALL = replace(PLAIN, structure=replace(Structure(), deep_wrap=Chance(0)))


@st.composite
def edge_numbers(draw) -> str:
    """Numbers near the limits of the two layouts, 10^21 and 10^-6, and with a few more or less zeros than `max_zeros` and
    `plainZeros` (both 5000)."""
    whole = draw(st.one_of(st.sampled_from(["0", "1", "10", "12", "100"]), st.sampled_from([19, 20, 21, 22]).map(lambda k: "1" + "0" * k),
                           st.integers(10**19, 10**23).map(str)))
    part = draw(st.sampled_from(["", "", "", ".0", ".5", ".000001", ".0000001", ".00000012"]))
    exp = draw(st.one_of(st.just(""), st.integers(-9, 24).map(lambda e: f"e{e}"), st.integers(4990, 5010).map(lambda e: f"e{e}")))
    return draw(st.sampled_from(["", "-"])) + whole + part + exp


edge_strings = st.lists(st.sampled_from(["a", "\\ud800", "\\udc00", "\\udfff", "\\ud83d\\ude00", "😀", "é", "\x7f", "\\u007f", "\\u0080", "\\u001f",
                                         "\\n", "\\\"", "\\/", "\uffff"]), max_size=5).map(lambda parts: '"' + "".join(parts) + '"')
edge_texts = st.recursive(st.one_of(edge_numbers(), edge_strings), lambda inner: st.one_of(
    st.lists(inner, max_size=4).map(lambda xs: "[" + ",".join(xs) + "]"),
    st.lists(st.tuples(st.one_of(st.sampled_from(['""', '"a"', '"\\u0061"', '"b"']), edge_strings), inner), max_size=4).map(
        lambda ms: "{" + ",".join(f"{k}:{v}" for k, v in ms) + "}")), max_leaves=8).map(str.encode)


@given(edge_texts, few(options()), st.one_of(st.none(), st.integers(0, 24)), cuts)
def test_read_edges(a, o, zeros, where):
    check_read(a, replace(o, max_zeros=zeros), where)


@given(edge_texts, options(limits=False), st.one_of(st.none(), st.integers(0, 5)), st.booleans())
def test_write_edges(a, o, width, ascii_only):
    check_write(a, o, width, ascii_only)


@given(any_input(PLAIN), few(options()), cuts)
def test_read(a, o, where):
    check_read(a, o, where)


@given(st.one_of(json_texts(SMALL), near_json(SMALL)), options(limits=False), cuts)
def test_byte_order_mark(a, o, where):
    check_read(model.BOM + a, o, where)


@given(any_input(SMALL), st.sampled_from([REJECT, KEEP_FIRST, KEEP_LAST]), st.sampled_from([LONE_REJECT, REPLACE]))
def test_value(a, repeated, lone):
    check_value(a, repeated, lone)


@given(json_texts(PLAIN), options(limits=False), st.one_of(st.none(), st.integers(0, 5)), st.booleans())
def test_write(a, o, width, ascii_only):
    check_write(a, o, width, ascii_only)


floats = st.one_of(st.floats(allow_nan=False, allow_infinity=False), st.integers(0, 2**64 - 1).map(
    lambda n: struct.unpack("<d", struct.pack("<Q", n))[0]))


@given(floats)
def test_float(x):
    reply = ask("float", model.bits(x))
    if x != x or x in (float("inf"), float("-inf")):
        assert reply == "-"
    else:
        sign, digits, exp = model.shortest(x)
        assert reply == f"n{'-' if sign else ''}{digits}e{exp};{model.bits(x if x else 0.0)}"


@st.composite
def hard_numbers(draw):
    """Numbers half-way between two floats, exactly or cut after some digits, their neighbours, and the limits of the fast ways."""
    if draw(st.booleans()):
        # below 2^64, so exactly half-way, or next to it
        c, x = draw(st.integers(2**52, 2**53 - 1)) * 2 + 1, 0
        if draw(st.booleans()):
            c, x = c * 2**draw(st.integers(0, 9)), 0
        else:
            j = draw(st.integers(0, 4))
            c, x = c * 5**j, -j
    else:
        c, x = draw(st.integers(2**52, 2**53 - 1)) * 2 + 1, draw(st.integers(-1076, 970))
        c, x = (c * 2**x, 0) if x >= 0 else (c * 5**-x, x)
        cut = max(0, len(str(c)) - draw(st.integers(17, 25)))
        c, x = c // 10**cut, x + cut
    if draw(st.integers(0, 3)) == 0:
        c, x = draw(st.sampled_from([1, 2**53 - 1, 2**53, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 10**19])), draw(
            st.sampled_from([-343, -324, -308, -251, -250, -249, -23, -22, 22, 23, 249, 250, 251, 290, 308]))
    return f"{draw(st.sampled_from(['', '-']))}{c + draw(st.integers(-1, 1))}e{x}"


@given(st.lists(hard_numbers(), min_size=1, max_size=20))
def test_rounding(numbers):
    check_read(("[" + ",".join(numbers) + "]").encode(), Options(), [])


@given(st.lists(floats.filter(lambda x: x == x and abs(x) != float("inf")), max_size=5))
def test_canonical_floats(xs):
    """Numbers that have a canonical form; most numbers of the other texts have none."""
    check_write(("[" + ",".join(map(repr, xs)) + "]").encode(), Options(), None, False)


@given(st.lists(st.one_of(json_texts(SMALL), near_json(SMALL), st.sampled_from([b"", b" \t", b"\r", model.BOM, model.BOM + b"1"])), max_size=5),
       few(options()), cuts)
def test_lines(texts, o, where):
    a = b"\n".join(texts)
    one, folded, blocks, file = ask("lines", o, a.hex(), places(a, where)).split("|")
    expected = model.lines(a, o)
    same(one, expected, "LineReader")
    same(folded, expected, "Doc.foldLines")
    same(blocks, expected, "Doc.foldLines, in blocks")
    same(file, expected, "Doc.foldLinesOfFile")


@st.composite
def values(draw, most: int) -> list[bytes]:
    """Up to `most` JSON texts, one of them sometimes mutated, so that most arrays and objects made of them are accepted
    and their answers compared in full."""
    xs = draw(st.lists(json_texts(SMALL), max_size=most))
    if xs and draw(st.integers(0, 2)) == 0:
        xs[draw(st.integers(0, len(xs) - 1))] = draw(near_json(SMALL))
    return xs


spaces = st.sampled_from([b"", b"", b" ", b"\n\t", b"\r\n "])


@st.composite
def framed(draw, inner: bytes) -> bytes:
    """`inner`, sometimes with its frame broken: an end cut off, junk after it, a trailing comma, or a BOM before it."""
    match draw(st.integers(0, 15)):
        case 0: return inner[:-1]
        case 1: return inner + draw(st.sampled_from([b"x", b",", b"]", b"}", b" 1", b"{}"]))
        case 2: return inner[:-1] + b"," + inner[-1:]
        case 3: return model.BOM + inner
        case _: return inner


@st.composite
def arrays(draw) -> bytes:
    """An array of a few values, mostly JSON, with spaces around them."""
    return b"[" + b",".join(draw(spaces) + x + draw(spaces) for x in draw(values(4))) + draw(spaces) + b"]"


@st.composite
def wrappers(draw) -> bytes:
    """An object with the member `features`, a few others around it, and sometimes a second `features` or a mutation."""
    names = st.sampled_from([b'"type"', b'"a"', b'"\\u0061"', b'"feat\\u0075res"', b'"x"'])
    members = [draw(names) + draw(spaces) + b":" + draw(spaces) + v for v in draw(values(3))]
    members.insert(draw(st.integers(0, len(members))), b'"features"' + draw(spaces) + b":" + draw(spaces) + draw(arrays()))
    return b"{" + b",".join(draw(spaces) + m + draw(spaces) for m in members) + b"}"


def check_array(a: bytes, o: Options, target: str | None, element: int | None, other: int | None, where: list[float]) -> None:
    t = "-" if target is None else target.encode().hex()
    whole, pieces, stream, expected, stop = ask("array", o, t, "-" if element is None else element,
                                                "-" if other is None else other, a.hex(), places(a, where)).split("|")
    assert pieces == whole, f"in pieces: {pieces} against {whole}"
    assert stream == whole, f"from a stream: {stream} against {whole}"
    assert stop in ("same", "-"), f"stopping after the first element: {stop}"
    # The reference reads no size limit. Where it refuses the text, the reader refuses it too, perhaps with a refusal that
    # stands earlier in the text (see docs/proposals/streaming.md, "Precedence"). Where it accepts the text, the reader
    # gives the same elements and members, or, under a size limit, refuses an element or a member that is too large.
    if expected.startswith("E"):
        assert whole.startswith("E"), f"{whole} against {expected}"
    elif element is None and other is None:
        assert whole == expected, f"{whole} against {expected}"
    else:
        assert whole == expected or "TooLarge" in whole, f"{whole} against {expected}"


sizes = st.one_of(st.none(), st.integers(0, 40))


@given(st.one_of(arrays().flatmap(framed), arrays().flatmap(framed), any_input(SMALL)), few(options()), sizes, cuts)
def test_array(a, o, element, where):
    check_array(a, o, None, element, None, where)


# A string limit below 8 always refuses the name `features`; half of such limits are raised by 8.
member_options = few(options()).flatmap(lambda o: st.just(o) if o.max_string is None or o.max_string >= 8
                                        else st.sampled_from([o, replace(o, max_string=o.max_string + 8)]))


@given(st.one_of(wrappers().flatmap(framed), wrappers().flatmap(framed), any_input(SMALL)), member_options, sizes, sizes, cuts)
def test_array_member(a, o, element, other, where):
    check_array(a, o, "features", element, other, where)


def test_open_pipe():
    """Each line is answered as soon as it is complete, though the pipe stays open."""
    with subprocess.Popen([server.exe, "lines"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0,
                          preexec_fn=lambda: limit_memory(SERVER)) as p:
        def answer(line: bytes, number: int, before: bytes = b"") -> None:
            p.stdin.write(line)
            assert select.select([p.stdout], [], [], 10)[0], "no answer while the pipe is open"
            same(p.stdout.readline().decode(), model.lines(b"\n" * (number - 1) + before + line, Options())[1:] + "\n", "a line")
        try:
            answer(b"1\n", 1)
            answer(b"[1, 2]\r\n", 2)
            before = b'{"a": '
            p.stdin.write(before)
            assert not select.select([p.stdout], [], [], 0.2)[0], "an answer before the line is complete"
            answer(b"\xff}\n", 3, before)
            answer(b"[" + b"1," * 50000 + b"1]\n", 4)
        finally:
            p.kill()


SHUFFLED = replace(SMALL, layout=Layout(whitespace=Chance(0.5), reorder=Chance(0.9)))


@given(docs(SHUFFLED), docs(SHUFFLED), styles(SHUFFLED), styles(SHUFFLED))
def test_equal(x, y, s, t):
    """Trees are equal whatever the order of members, and different if the values are; equal ones have the same hash."""
    o = Options(lone=REPLACE)
    a, b, c = render(x, s), render(x, t), render(y, s)
    assert ask("equal", o, a.hex(), b.hex()) == "11"
    equal = model.show_tree(model.tree(a, o), model.plain_order) == model.show_tree(model.tree(c, o), model.plain_order)
    reply = ask("equal", o, a.hex(), c.hex())
    assert reply == "11" if equal else reply[0] == "0"


# ---------------------------------------------------------------------------------------------
# Fixed texts

SETTINGS = [Options(), Options(REJECT, LONE_REJECT), Options(KEEP_FIRST, REPLACE, skip_bom=True, max_zeros=2),
            Options(KEEP_ALL, ON_ACCESS, 40, 3, 5, 4), Options(REJECT, REPLACE, max_depth=2, max_digits=8)]


@pytest.mark.parametrize("case", FIXED, ids=lambda c: c.source)
def test_fixed(case):
    random = Random(0)
    for o in SETTINGS:
        check_read(case.data, o, [random.random() for _ in range(5)])
        check_write(case.data, o, None, False)
    check_write(case.data, Options(lone=REPLACE), 2, True) if len(case.data) < 2000 else None
    check_value(case.data, KEEP_LAST, REPLACE)
    if case.expect != "implementation-defined":
        assert (not isinstance(model.read(case.data, Options())[0], str)) == (case.expect == "accept"), case.spec_rule


def test_every_cut():
    """Some texts, cut in two at every place."""
    for a in ['{"é😀":[1.5e-3,"\\ud83d\\ude00",null],"a":true}'.encode(), model.BOM + b"[1, 2]", b'["\xe2\x82\xac", tru]', b"\xef\xbb", b""]:
        for o in (Options(), Options(skip_bom=True)):
            for i in range(len(a) + 1):
                document, pieces, stream, _ = ask("read", o, a.hex(), i).split("|")
                expected = model.show_doc(model.read(a, o), o, short=True)
                assert document == pieces == stream == expected
