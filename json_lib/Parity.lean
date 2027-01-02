import JsonLib
import Routines

/-!
# Parity of the two builds on vectors whose expected values were found outside the library

Each vector below has its expected value written down: the 64 bits of a float, or a text. None was computed by the library. They
were computed with Python 3 (`float()`, which rounds correctly as IEEE 754 asks, `float.hex` and `struct` for the bits, `repr`
for the shortest digits, `json.dumps` for the layouts) or by exact arithmetic on integers, as the comment of each table says. The
same vectors run in both builds (`lake test` all in Lean and with `-K cRoutines=true`), so a change in either build, in the routines
in C or in the code in Lean, cannot pass behind an unchanged theorem: both must give these values. They reach the routines for
floats (`floatAt` through `Doc.Node.float?`, `floatOf` through `JsonNumber.toFloat`), for the digits of numbers (`pushRun`,
`pushInteger`, `pushPoint`, `pushParts`), for strings (`pushString`, `slice`, `ofBytes`), for runs of scalars (`scalarEnd`,
`pushRun`) and for the index (`indexText`, with the stack it hands to Lean where a text is not JSON).
-/

open JsonLib

namespace Parity

open Routines (Tally same)

/-- Reading a number: the text, and the 64 bits of the float nearest to it (Python 3: `struct.pack('<d', float(text))`). One
difference from Python, by the design of `JsonNumber`, which has no negative zero: a number whose value is 0, also written `-0`
or `-0.0`, is +0.0. A number that is not 0 but rounds to 0 keeps its sign (`-1e-400` is -0.0). The cases: zeros, values that
underflow to ±0, the smallest subnormal and the halves around it (`2.4703282292062327e-324` is just below 2^-1075 and rounds to 0,
`...28e-324` just above it and rounds to 2^-1074), the largest subnormal and the smallest normal (with `2.2250738585072011e-308`,
which once hung other readers), the largest float and the boundary of overflow (`...58e308` is below 2^1024 - 2^970 and rounds to
the largest, `...59e308` beyond it and rounds to infinity), ties to even at 2^53, ties to even after `1.` with 54 and more digits,
the exact value of `0.1` in 55 digits, more than 19 digits, and exponents in every form. -/
def reads : List (String × UInt64) := [
  ("0", 0x0000000000000000),
  ("-0", 0x0000000000000000),
  ("-0.0", 0x0000000000000000),
  ("0e5", 0x0000000000000000),
  ("-0e-5", 0x0000000000000000),
  ("0.000", 0x0000000000000000),
  ("1e-400", 0x0000000000000000),
  ("-1e-400", 0x8000000000000000),
  ("5e-324", 0x0000000000000001),
  ("-5e-324", 0x8000000000000001),
  ("4.9406564584124654e-324", 0x0000000000000001),
  ("2.4703282292062327e-324", 0x0000000000000000),
  ("2.4703282292062328e-324", 0x0000000000000001),
  ("-2.4703282292062327e-324", 0x8000000000000000),
  ("2.2250738585072009e-308", 0x000FFFFFFFFFFFFF),
  ("2.2250738585072011e-308", 0x000FFFFFFFFFFFFF),
  ("2.2250738585072012e-308", 0x0010000000000000),
  ("2.2250738585072014e-308", 0x0010000000000000),
  ("1.7976931348623157e308", 0x7FEFFFFFFFFFFFFF),
  ("1.7976931348623158e308", 0x7FEFFFFFFFFFFFFF),
  ("1.7976931348623159e308", 0x7FF0000000000000),
  ("-1.7976931348623159e308", 0xFFF0000000000000),
  ("1e309", 0x7FF0000000000000),
  ("-1e309", 0xFFF0000000000000),
  ("9007199254740992", 0x4340000000000000),
  ("9007199254740993", 0x4340000000000000),
  ("9007199254740994", 0x4340000000000001),
  ("9007199254740995", 0x4340000000000002),
  ("9007199254740996", 0x4340000000000002),
  ("1.00000000000000011102230246251565404236316680908203125", 0x3FF0000000000000),
  ("1.00000000000000011102230246251565404236316680908203126", 0x3FF0000000000001),
  ("1.00000000000000033306690738754696212708950042724609375", 0x3FF0000000000002),
  ("0.1000000000000000055511151231257827021181583404541015625", 0x3FB999999999999A),
  ("0.1", 0x3FB999999999999A),
  ("0.3", 0x3FD3333333333333),
  ("2.5", 0x4004000000000000),
  ("-2.5e-3", 0xBF647AE147AE147B),
  ("123456789012345678901234567890", 0x45F8EE90FF6C373E),
  ("1e22", 0x4480F0CF064DD592),
  ("1e23", 0x44B52D02C7E14AF6),
  ("1e-22", 0x3B5E392010175EE6),
  ("8.98846567431158e307", 0x7FE0000000000000),
  ("7.2057594037927933e16", 0x4370000000000000),
  ("9223372036854775807", 0x43E0000000000000),
  ("9223372036854775808", 0x43E0000000000000),
  ("18446744073709551615", 0x43F0000000000000),
  ("18446744073709551616", 0x43F0000000000000),
  ("1E+2", 0x4059000000000000),
  ("12.50e-1", 0x3FF4000000000000),
  ("-0.000000000000000000000000000001", 0xB9B4484BFEEBC2A0)]

/-- `0.` and the 1075 digits of 2^-1075 = 5^1075 · 10^-1075, exactly half-way between 0 and the smallest subnormal: ties to
even give +0.0 (bits 0); one more digit 1 after them, just above half-way: the smallest subnormal (bits 1). Python 3 gives
the same for the same texts. -/
def halfTiny : String := "0." ++ String.ofList (List.replicate (1075 - (toString (5 ^ 1075)).length) '0') ++ toString (5 ^ 1075)

/-- 2^1024 - 2^970, exactly half-way between the largest float and 2^1024: ties to even give infinity (bits `0x7FF0000000000000`);
one less: the largest float (`0x7FEFFFFFFFFFFFFF`); one more: infinity. Python 3 gives the same for the same texts. -/
def halfHuge : Nat := 2 ^ 1024 - 2 ^ 970

/-- Writing a float: its 64 bits, and the text of `JsonNumber.ofFloat?` written by `write`. The digits are those of Python 3's
`repr` (the fewest that read back to the float, and of these the nearest), put in the form of `pushParts` by a separate
program from the decimal value: the digits and up to 5000 zeros (the default of `WriteOptions.maxZeros`), else `d.ddde+x`; below 10^-6 with more than six
places, `d.ddde-x`, else the places after `0.` or the point. Both zeros give `0`. -/
def floats : List (UInt64 × String) := [
  (0x3FB999999999999A, "0.1"), -- 0.1
  (0x3FD3333333333333, "0.3"), -- 0.3
  (0x444B1AE4D6E2EF50, "1000000000000000000000"), -- 1e+21
  (0x4415AF1D78B58C40, "100000000000000000000"), -- 1e+20
  (0x441AC53A7E04BCDA, "123456789012345680000"), -- 1.2345678901234568e+20
  (0x3EB0C6F7A0B5ED8D, "0.000001"), -- 1e-06
  (0x3E7AD7F29ABCAF48, "1e-7"), -- 1e-07
  (0x3E8421F5F40D8376, "1.5e-7"), -- 1.5e-07
  (0x3EB421F5F40D8376, "0.0000012"), -- 1.2e-06
  (0x0000000000000001, "5e-324"), -- 5e-324
  (0x0010000000000000, "2.2250738585072014e-308"), -- 2.2250738585072014e-308
  (0x000FFFFFFFFFFFFF, "2.225073858507201e-308"), -- 2.225073858507201e-308
  (0x7FEFFFFFFFFFFFFF, "17976931348623157".pushn '0' 292), -- 1.7976931348623157e+308
  (0x4340000000000000, "9007199254740992"), -- 9007199254740992.0
  (0x43E0000000000000, "9223372036854776000"), -- 9.223372036854776e+18
  (0x8000000000000000, "0"), -- -0.0
  (0x4059000000000000, "100"), -- 100.0
  (0x3FF8000000000000, "1.5"), -- 1.5
  (0xBF647AE147AE147B, "-0.0025"), -- -0.0025
  (0x4480F0CF064DD592, "10000000000000000000000"), -- 1e+22
  (0x44B52D02C7E14AF6, "100000000000000000000000"), -- 1e+23
  (0x4011666666666666, "4.35"), -- 4.35
  (0x3EB4B3FD5942CD96, "0.000001234"), -- 1.234e-06
  (0x4132D68700000000, "1234567"), -- 1234567.0
  (0x0000000000000003, "1.5e-323"), -- 1.5e-323
  (0x40FE240C9FBE76C9, "123456.789"), -- 123456.789
  (0x3FD5555555555555, "0.3333333333333333") -- 0.3333333333333333
  ]

/-- Writing a number read from a text, in an array with a second number so that the writer has a run of scalars (`pushRun` in
the fast mode). The expected text is the exact decimal value of the text in the form of `pushParts`, from the same separate
program as above (Python 3 `decimal`). The cases: the thresholds 10^-6 and of 20 zeros (the most that the routine for runs writes
in place, leaving more to Lean) and 5000 zeros (the default of `WriteOptions.maxZeros`), trailing zeros, every form of zero, a
coefficient at 2^63 - 1 and 2^63 (the routine for runs takes it as a word below 2^63 and leaves larger ones to Lean), exponents at
2^31 - 1 and -2^31 (the bounds of a scalar `Int`, which the routine takes as a word) and one beyond each (left to Lean), and the
longest number the routine writes in place: `-` with 19 digits and 20 zeros, 40 bytes. -/
def texts : List (String × String) := [
  ("1e20", "100000000000000000000"),
  ("1e21", "1000000000000000000000"),
  ("123e18", "123000000000000000000"),
  ("123e19", "1230000000000000000000"),
  ("1e-6", "0.000001"),
  ("1e-7", "1e-7"),
  ("12e-8", "1.2e-7"),
  ("0.0000012", "0.0000012"),
  ("1.5e-7", "1.5e-7"),
  ("100", "100"),
  ("1.50", "1.5"),
  ("-0", "0"),
  ("-0.0", "0"),
  ("0.000", "0"),
  ("1E+2", "100"),
  ("-1e-400", "-1e-400"),
  ("12345678901234567890123", "12345678901234567890123"),
  ("9223372036854775807", "9223372036854775807"),
  ("9223372036854775808", "9223372036854775808"),
  ("9223372036854775807e2147483647", "9.223372036854775807e+2147483665"),
  ("9223372036854775807e-2147483648", "9.223372036854775807e-2147483630"),
  ("9223372036854775807e2147483648", "9.223372036854775807e+2147483666"),
  ("9223372036854775807e-2147483649", "9.223372036854775807e-2147483631"),
  ("-9223372036854775807e20", "-922337203685477580700000000000000000000"),
  ("-9223372036854775807e21", "-9223372036854775807000000000000000000000"),
  ("-9223372036854775807e-19", "-0.9223372036854775807"),
  ("-9223372036854775807e-24", "-0.000009223372036854775807"),
  ("-9223372036854775807e-25", "-9.223372036854775807e-7"),
  ("1e2147483647", "1e+2147483647"),
  ("1e5000", "1".pushn '0' 5000),
  ("7e5001", "7e+5001"),
  ("1e-2147483648", "1e-2147483648"),
  ("5e-1", "0.5"),
  ("0.5e1", "5"),
  ("25e-1", "2.5")]

/-- Layouts: a text, the layout (`none` compact, `some w` with an indent of `w`), `asciiOnly`, and the text written. Expected:
Python 3 `json.dumps(value, ensure_ascii=asciiOnly, separators=(',', ':'))`, or with `indent=w, separators=(',', ': ')`. The
values hold every escape of two characters and `\u` below U+0020, `"` and `\` in names, characters of 2, 3 and 4 bytes (a
surrogate pair with `asciiOnly`), strings longer than 32 bytes with one escape, integers up to 2^63 and beyond, and runs of
scalars between arrays and objects. (Not DEL, U+007F: Python escapes it with `ensure_ascii`, and `asciiOnly` escapes only from
U+0080 on; both are JSON.) -/
def layouts : List (String × Option Nat × Bool × String) := [
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", none, false,
    "{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 0, false,
    "{\n\"a\": [\n1,\n\"x\\u0001y\",\nnull,\ntrue,\nfalse,\n{\n\"b\\n\": \"é😀\",\n\"c\": -7\n}\n],\n\"d\\\
    \"\": \"\\\\/\",\n\"e\": [\n[\n2,\n3\n],\n{\n\"f\": [\n4\n]\n}\n]\n}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 2, false,
    "{\n  \"a\": [\n    1,\n    \"x\\u0001y\",\n    null,\n    true,\n    false,\n    {\n      \"b\\n\": \
    \"é😀\",\n      \"c\": -7\n    }\n  ],\n  \"d\\\"\": \"\\\\/\",\n  \"e\": [\n    [\n      2,\n      3\
    \n    ],\n    {\n      \"f\": [\n        4\n      ]\n    }\n  ]\n}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 4, false,
    "{\n    \"a\": [\n        1,\n        \"x\\u0001y\",\n        null,\n        true,\n        false,\n        \
    {\n            \"b\\n\": \"é😀\",\n            \"c\": -7\n        }\n    ],\n    \"d\\\"\": \"\\\\/\"\
    ,\n    \"e\": [\n        [\n            2,\n            3\n        ],\n        {\n            \"f\": \
    [\n                4\n            ]\n        }\n    ]\n}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", none, true,
    "{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"\\u00e9\\ud83d\\ude00\",\"c\":-7}],\"d\\\"\":\"\
    \\\\/\",\"e\":[[2,3],{\"f\":[4]}]}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 0, true,
    "{\n\"a\": [\n1,\n\"x\\u0001y\",\nnull,\ntrue,\nfalse,\n{\n\"b\\n\": \"\\u00e9\\ud83d\\ude00\",\n\"c\
    \": -7\n}\n],\n\"d\\\"\": \"\\\\/\",\n\"e\": [\n[\n2,\n3\n],\n{\n\"f\": [\n4\n]\n}\n]\n}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 2, true,
    "{\n  \"a\": [\n    1,\n    \"x\\u0001y\",\n    null,\n    true,\n    false,\n    {\n      \"b\\n\": \
    \"\\u00e9\\ud83d\\ude00\",\n      \"c\": -7\n    }\n  ],\n  \"d\\\"\": \"\\\\/\",\n  \"e\": [\n    [\
    \n      2,\n      3\n    ],\n    {\n      \"f\": [\n        4\n      ]\n    }\n  ]\n}"),
  ("{\"a\":[1,\"x\\u0001y\",null,true,false,{\"b\\n\":\"é😀\",\"c\":-7}],\"d\\\"\":\"\\\\/\",\"e\":[[2,3]\
    ,{\"f\":[4]}]}", some 4, true,
    "{\n    \"a\": [\n        1,\n        \"x\\u0001y\",\n        null,\n        true,\n        false,\n        \
    {\n            \"b\\n\": \"\\u00e9\\ud83d\\ude00\",\n            \"c\": -7\n        }\n    ],\n    \
    \"d\\\"\": \"\\\\/\",\n    \"e\": [\n        [\n            2,\n            3\n        ],\n        {\
    \n            \"f\": [\n                4\n            ]\n        }\n    ]\n}"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", none, false,
    "[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 0, false,
    "[\n1,\n2,\n\"three\",\nnull,\n[\ntrue,\n{\n\"k\": \"v\"\n},\nfalse\n],\n9223372036854775807,\n-92233\
    72036854775808,\n\"߿ࠀ￿~\"\n]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 2, false,
    "[\n  1,\n  2,\n  \"three\",\n  null,\n  [\n    true,\n    {\n      \"k\": \"v\"\n    },\n    false\n  \
    ],\n  9223372036854775807,\n  -9223372036854775808,\n  \"߿ࠀ￿~\"\n]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 4, false,
    "[\n    1,\n    2,\n    \"three\",\n    null,\n    [\n        true,\n        {\n            \"k\": \"\
    v\"\n        },\n        false\n    ],\n    9223372036854775807,\n    -9223372036854775808,\n    \"\
    ߿ࠀ￿~\"\n]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", none, true,
    "[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"\\u0080\\u\
    07ff\\u0800\\uffff~\"]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 0, true,
    "[\n1,\n2,\n\"three\",\nnull,\n[\ntrue,\n{\n\"k\": \"v\"\n},\nfalse\n],\n9223372036854775807,\n-92233\
    72036854775808,\n\"\\u0080\\u07ff\\u0800\\uffff~\"\n]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 2, true,
    "[\n  1,\n  2,\n  \"three\",\n  null,\n  [\n    true,\n    {\n      \"k\": \"v\"\n    },\n    false\n  \
    ],\n  9223372036854775807,\n  -9223372036854775808,\n  \"\\u0080\\u07ff\\u0800\\uffff~\"\n]"),
  ("[1,2,\"three\",null,[true,{\"k\":\"v\"},false],9223372036854775807,-9223372036854775808,\"߿ࠀ￿~\"]", some 4, true,
    "[\n    1,\n    2,\n    \"three\",\n    null,\n    [\n        true,\n        {\n            \"k\": \"\
    v\"\n        },\n        false\n    ],\n    9223372036854775807,\n    -9223372036854775808,\n    \"\
    \\u0080\\u07ff\\u0800\\uffff~\"\n]"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", none, false,
    "{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 0, false,
    "{\n\"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"\
    ,\n\"esc\": \"\\u0000\\u001f\\\"\\\\\",\n\"n\": [\n0,\n-1,\n10,\n100000000000000000000\n]\n}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 2, false,
    "{\n  \"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\
    \",\n  \"esc\": \"\\u0000\\u001f\\\"\\\\\",\n  \"n\": [\n    0,\n    -1,\n    10,\n    1000000000000\
    00000000\n  ]\n}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 4, false,
    "{\n    \"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\
    bb\",\n    \"esc\": \"\\u0000\\u001f\\\"\\\\\",\n    \"n\": [\n        0,\n        -1,\n        10,\
    \n        100000000000000000000\n    ]\n}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", none, true,
    "{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 0, true,
    "{\n\"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"\
    ,\n\"esc\": \"\\u0000\\u001f\\\"\\\\\",\n\"n\": [\n0,\n-1,\n10,\n100000000000000000000\n]\n}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 2, true,
    "{\n  \"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\
    \",\n  \"esc\": \"\\u0000\\u001f\\\"\\\\\",\n  \"n\": [\n    0,\n    -1,\n    10,\n    1000000000000\
    00000000\n  ]\n}"),
  ("{\"long\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"\
    esc\":\"\\u0000\\u001f\\\"\\\\\",\"n\":[0,-1,10,100000000000000000000]}", some 4, true,
    "{\n    \"long\": \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\tbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\
    bb\",\n    \"esc\": \"\\u0000\\u001f\\\"\\\\\",\n    \"n\": [\n        0,\n        -1,\n        10,\
    \n        100000000000000000000\n    ]\n}")
]

/-- Texts that are not JSON, and where the reader stops: the offset in bytes, the line, the column in characters, and the byte
found there (`none` at the end). Found by hand from the grammar of RFC 8259: the first byte after which no JSON text can follow.
In the fast mode the routine for the index stops there and hands the open arrays and objects to Lean (`Stack`), so these check
the layout of that stack too. -/
def errors : List (String × Nat × Nat × Nat × Option UInt8) := [
  ("[1,2", 4, 1, 5, none),
  ("{\"a\":[1,{\"b\":[2,", 16, 1, 17, none),
  ("{\"a\":[1,{\"b\":[2,]}]}", 16, 1, 17, some 0x5D),
  ("[1,{\"a\":1 \"b\":2}]", 10, 1, 11, some 0x22),
  ("[[[[[[", 6, 1, 7, none),
  ("[\n1,\n{\"a\":\n2\n", 13, 5, 1, none),
  ("[\"é\",1", 7, 1, 7, none),
  ("{\"k\":[1,2,1]] ", 12, 1, 13, some 0x5D),
  ("[1,2]x", 5, 1, 6, some 0x78),
  ("{\"a\" 1}", 5, 1, 6, some 0x31),
  ("{,}", 1, 1, 2, some 0x2C),
  ("[1,,2]", 3, 1, 4, some 0x2C),
  (String.ofList (List.replicate 100 '[') ++ "1" ++ String.ofList (List.replicate 99 ']'), 200, 1, 201, none)]

/-- Texts that are JSON, read as a document (the index) and written compact: the text expected, by hand. -/
def trees : List (String × String) := [
  (" { \"a\" : [ 1 , 2 , { \"b\" : null } ] , \"c\" : \"d\" } ", "{\"a\":[1,2,{\"b\":null}],\"c\":\"d\"}"),
  ("\t[\r\n1e5 ,\"x\\u00e9\",-0.0,{},[]]\n", "[100000,\"xé\",0,{},[]]"),
  (String.ofList (List.replicate 64 '[') ++ "[]" ++ String.ofList (List.replicate 64 ']'),
    String.ofList (List.replicate 64 '[') ++ "[]" ++ String.ofList (List.replicate 64 ']')),
  ("[" ++ ",".intercalate ((List.range 1000).map toString) ++ "]",
    "[" ++ ",".intercalate ((List.range 1000).map toString) ++ "]"),
  ("{\"x\":[" ++ ", ".intercalate ((List.range 300).map fun k => s!"\"s{k}\"") ++ "], \"y\" : true}",
    "{\"x\":[" ++ ",".intercalate ((List.range 300).map fun k => s!"\"s{k}\"") ++ "],\"y\":true}")]

/-! ## Edges of the routines

The vectors below are at the edges of the routines in C, where they hand over to Lean or change the way they work. -/

/-- The numbers of ECMAScript, which `Json.writeCanonical` writes (RFC 8785, §3.2.2.3): the 64 bits of a float and its text. The
first 24 rows are the finite rows of the table of RFC 8785, Appendix B, as printed there. The others are put in the form of
ECMA-262 `Number::toString` (radix 10) from the shortest digits of Python 3's `repr`: around 10^21, where the form changes to
an exponent, and around 10^-6, where it changes from `0.000…` to an exponent. The script checked that this form gives the 24
rows of Appendix B too. -/
def canonical : List (UInt64 × String) := [
  (0x0000000000000000, "0"),
  (0x8000000000000000, "0"),
  (0x0000000000000001, "5e-324"),
  (0x8000000000000001, "-5e-324"),
  (0x7FEFFFFFFFFFFFFF, "1.7976931348623157e+308"),
  (0xFFEFFFFFFFFFFFFF, "-1.7976931348623157e+308"),
  (0x4340000000000000, "9007199254740992"),
  (0xC340000000000000, "-9007199254740992"),
  (0x4430000000000000, "295147905179352830000"),
  (0x44B52D02C7E14AF5, "9.999999999999997e+22"),
  (0x44B52D02C7E14AF6, "1e+23"),
  (0x44B52D02C7E14AF7, "1.0000000000000001e+23"),
  (0x444B1AE4D6E2EF4E, "999999999999999700000"),
  (0x444B1AE4D6E2EF4F, "999999999999999900000"),
  (0x444B1AE4D6E2EF50, "1e+21"),
  (0x3EB0C6F7A0B5ED8C, "9.999999999999997e-7"),
  (0x3EB0C6F7A0B5ED8D, "0.000001"),
  (0x41B3DE4355555553, "333333333.3333332"),
  (0x41B3DE4355555554, "333333333.33333325"),
  (0x41B3DE4355555555, "333333333.3333333"),
  (0x41B3DE4355555556, "333333333.3333334"),
  (0x41B3DE4355555557, "333333333.33333343"),
  (0xBECBF647612F3696, "-0.0000033333333333333333"),
  (0x43143FF3C1CB0959, "1424953923781206.2"),
  (0x445043561A882930, "1.2e+21"),
  (0x4415AF1D78B58C40, "100000000000000000000"),
  (0x441AC53A7E04BCDA, "123456789012345680000"),
  (0x3E7AD7F29ABCAF48, "1e-7"),
  (0x3E8421F5F40D8376, "1.5e-7"),
  (0x3EB92A737110E454, "0.0000015")]

/-- Numbers read from a text and written by `Json.writeCanonical` in the form of ECMAScript (in Lean, `pushParts` with `js`;
the routine for runs in C writes only the usual form): the form of ECMA-262 `Number::toString` applied to the digits and the
exponent (the script, by Python's `decimal`), or `none` where the number is not the shortest form of a float, which
`writeCanonical` refuses (`README.md`). With an exponent `e` from 0 to 20 the digits and `e` zeros are written if they make at
most 21 digits, as ECMAScript does below 10^21; otherwise an exponent. So each pair is on either side of that edge: 17 digits
with `e = 4` (21 digits) and `e = 5` (22), 15 digits with `e = 6` and `e = 7`, one digit with `e = 20` and `e = 21`. -/
def jsNumbers : List (String × Option String) := [
  ("12345678901234568e4", some "123456789012345680000"),
  ("12345678901234568e5", some "1.2345678901234568e+21"),
  ("123456789012345e6", some "123456789012345000000"),
  ("123456789012345e7", some "1.23456789012345e+21"),
  ("1e20", some "100000000000000000000"),
  ("1e21", some "1e+21"),
  ("-1e21", some "-1e+21"),
  ("12e19", some "120000000000000000000"),
  ("12e20", some "1.2e+21"),
  ("1234e17", some "123400000000000000000"),
  ("1234e18", some "1.234e+21"),
  ("1e-6", some "0.000001"),
  ("1e-7", some "1e-7"),
  ("-15e-7", some "-0.0000015"),
  ("5e0", some "5"),
  ("9223372036854775807e2", none),
  ("1000000000000000001e3", none)]

/-- Numbers whose value is 0, with an exponent, written in the usual form: `0` (a `JsonNumber` of value 0 has the exponent 0,
by design; RFC 8259 §6 gives them all the value zero). And 1.2 · 10^21 as a float, written in the usual form, which has no
exponent up to 5000 zeros (the default of `WriteOptions.maxZeros`): the digits `12` and 20 zeros. Both rules are those of `write` in `README.md` ("Numbers"). -/
def zeros : List (String × String) := [
  ("[0e5,0e30,-0e30,0.0e-30,0E+5]", "[0,0,0,0,0]"),
  ("[1.2e21,1.2e21]", "[1200000000000000000000,1200000000000000000000]")]

/-- Reading a float at the limits of `floatAt` (the routine for a number in a text) and `floatOf` (for the parts of a number
read into a tree): the text and the 64 bits of Python 3's `float(text)`, which rounds correctly. The limits: 19 digits, which
the routine reads in one word, and 20, which it leaves to Lean; 26 bytes, the most it reads, and 27; an exponent of six digits
and of seven (`1e-1000000`); the ends of the table of powers, `q = -292` (`1e-292`, and `1e-293` past it) and `q = 324`
(`1e324` and `0.1e325`, and `1e325` past it; `0.000001e324` is `q = 318`, inside, and beyond the largest float); and the
exponents of a tree at the limits of a scalar `Int`, ±2^31 (`1e2147483647`, `1e-2147483648`, and one beyond, which is no
scalar). A number that is not 0 but rounds to 0 keeps its sign, as in `reads`. -/
def limits : List (String × UInt64) := [
  ("1234567890123456789", 0x43B12210F47DE981),
  ("12345678901234567890", 0x43E56A95319D63E1),
  ("9999999999999999999", 0x43E158E460913D00),
  ("99999999999999999999", 0x4415AF1D78B58C40),
  ("0.1234567890123456789", 0x3FBF9ADD3746F65F),
  ("0.12345678901234567891", 0x3FBF9ADD3746F65F),
  ("1.234567890123456789e-300", 0x01AA74FE1C1E8908),
  ("-1.234567890123456789e+300", 0xFE3D7EE8BCBBD352),
  ("-1.234567890123456789e+0300", 0xFE3D7EE8BCBBD352),
  ("-1.23456789012345678e+00300", 0xFE3D7EE8BCBBD352),
  ("0.0000000000000000001234567890123456789", 0x3C023810CC7ADFFC),
  ("1e999999", 0x7FF0000000000000),
  ("1e-999999", 0x0000000000000000),
  ("1e1000000", 0x7FF0000000000000),
  ("1e-1000000", 0x0000000000000000),
  ("1e000001", 0x4024000000000000),
  ("1e0000001", 0x4024000000000000),
  ("1e-0000001", 0x3FB999999999999A),
  ("1e-292", 0x034FEEF63F97D79C),
  ("1e-293", 0x03198BF832DFDFB0),
  ("9007199254740993e-308", 0x034CC359E067A34A),
  ("123e-294", 0x0353A39A00B5B3F5),
  ("17976931348623157e292", 0x7FEFFFFFFFFFFFFF),
  ("1e308", 0x7FE1CCF385EBC8A0),
  ("1e324", 0x7FF0000000000000),
  ("1e325", 0x7FF0000000000000),
  ("0.1e325", 0x7FF0000000000000),
  ("0.000001e324", 0x7FF0000000000000),
  ("4.9e-324", 0x0000000000000001),
  ("1e-325", 0x0000000000000000),
  ("9007199254740993e22", 0x47D0F0CF064DD593),
  ("1e2147483647", 0x7FF0000000000000),
  ("1e-2147483648", 0x0000000000000000),
  ("1e2147483648", 0x7FF0000000000000),
  ("-1e-2147483649", 0x8000000000000000),
  ("-1e2147483647", 0xFFF0000000000000),
  ("1e-2147483647", 0x0000000000000000),
  ("0.5e-2147483647", 0x0000000000000000)]

/-- What a text is refused for, in a form that can be compared: `unexpected b` with the byte found (`none` at the end),
`control b`, `utf8`, `lone u` with the code unit. -/
def kindText : ParseError.Kind → String
  | .unexpected _ f => s!"unexpected {f}"
  | .controlCharacter b => s!"control {b}"
  | .invalidUtf8 => "utf8"
  | .loneSurrogate u => s!"lone {u}"
  | k => s!"{repr k}"

/-- Texts that are not JSON inside a string, a number or a literal, as bytes (which need not be UTF-8): the offset, line and
column of the error, and what it is, found by hand. The offset is that of the first byte after which no JSON text can
follow (RFC 8259 §7 for strings, §6 for numbers, §3 for literals; RFC 3629 §4 for UTF-8, where after `E0` only `A0` to `BF`
may follow, after `ED` only `80` to `9F`, after `F4` only `80` to `8F`, and `C0`, `C1`, `F5` to `FF` never stand). The column
is 1 and the number of bytes before the offset that start a character, that is, are not `80` to `BF`: so `E2 82` cut short
counts as one, as `Position.column` says. -/
def badBytes : List (List UInt8 × Nat × Nat × Nat × String) := [
  -- strings: a control byte, a bad escape, a bad hex digit
  ("[\"a\x01\"]".toUTF8.toList, 3, 1, 4, "control 1"),
  ("[\"a\nb\"]".toUTF8.toList, 3, 1, 4, "control 10"),
  ("[\"\x1f\"]".toUTF8.toList, 2, 1, 3, "control 31"),
  ("[\"\\x\"]".toUTF8.toList, 3, 1, 4, "unexpected (some 120)"),
  ("[\"\\u12G4\"]".toUTF8.toList, 6, 1, 7, "unexpected (some 71)"),
  ("[\"\\u12\"]".toUTF8.toList, 6, 1, 7, "unexpected (some 34)"),
  ("[\"ab".toUTF8.toList, 4, 1, 5, "unexpected none"),
  -- strings: bytes that are no UTF-8
  ([0x5B, 0x22, 0xC0, 0xAF, 0x22, 0x5D], 2, 1, 3, "utf8"),
  ([0x5B, 0x22, 0xC1, 0xBF, 0x22, 0x5D], 2, 1, 3, "utf8"),
  ([0x5B, 0x22, 0xE0, 0x80, 0x80, 0x22, 0x5D], 3, 1, 4, "utf8"),
  ([0x5B, 0x22, 0xED, 0xA0, 0x80, 0x22, 0x5D], 3, 1, 4, "utf8"),
  ([0x5B, 0x22, 0xF0, 0x80, 0x80, 0x80, 0x22, 0x5D], 3, 1, 4, "utf8"),
  ([0x5B, 0x22, 0xF4, 0x90, 0x80, 0x80, 0x22, 0x5D], 3, 1, 4, "utf8"),
  ([0x5B, 0x22, 0xF5, 0x80, 0x80, 0x80, 0x22, 0x5D], 2, 1, 3, "utf8"),
  ([0x5B, 0x22, 0xFF, 0x22, 0x5D], 2, 1, 3, "utf8"),
  ([0x5B, 0x22, 0x80, 0x22, 0x5D], 2, 1, 3, "utf8"),
  ([0x5B, 0x22, 0xE2, 0x82, 0x22, 0x5D], 4, 1, 4, "utf8"),
  -- numbers
  ("[01]".toUTF8.toList, 2, 1, 3, "unexpected (some 49)"),
  ("[1.]".toUTF8.toList, 3, 1, 4, "unexpected (some 93)"),
  ("[-]".toUTF8.toList, 2, 1, 3, "unexpected (some 93)"),
  ("[1e]".toUTF8.toList, 3, 1, 4, "unexpected (some 93)"),
  ("[1e+]".toUTF8.toList, 4, 1, 5, "unexpected (some 93)"),
  ("[-01]".toUTF8.toList, 3, 1, 4, "unexpected (some 49)"),
  ("[.5]".toUTF8.toList, 1, 1, 2, "unexpected (some 46)"),
  ("[+1]".toUTF8.toList, 1, 1, 2, "unexpected (some 43)"),
  ("01".toUTF8.toList, 1, 1, 2, "unexpected (some 49)"),
  ("1.".toUTF8.toList, 2, 1, 3, "unexpected none"),
  ("-".toUTF8.toList, 1, 1, 2, "unexpected none"),
  -- literals
  ("[tru]".toUTF8.toList, 4, 1, 5, "unexpected (some 93)"),
  ("[nul]".toUTF8.toList, 4, 1, 5, "unexpected (some 93)"),
  ("[fals,1]".toUTF8.toList, 5, 1, 6, "unexpected (some 44)"),
  ("tru".toUTF8.toList, 3, 1, 4, "unexpected none"),
  ("[truex]".toUTF8.toList, 5, 1, 6, "unexpected (some 120)"),
  ("[nulL]".toUTF8.toList, 4, 1, 5, "unexpected (some 76)")]

/-- Surrogates that stand alone, under each mode of `loneSurrogates`: the text, the error with `.reject` (offset, line, column,
code unit), and the text written after reading with `.replace` (U+FFFD for each). With `.onAccess` a document is read and a tree
is not, as with `.reject` (`ReadOptions` says so). RFC 8259 §8.2 allows these texts; the library's options decide. The position
is that of the `\` of the escape, as `ParseError.Kind.loneSurrogate` says. -/
def lone : List (String × (Nat × Nat × Nat × String) × String) := [
  ("[\"\\ud800\"]", (2, 1, 3, "lone 55296"), "[\"\uFFFD\"]"),
  ("[\"\\udc00\"]", (2, 1, 3, "lone 56320"), "[\"\uFFFD\"]"),
  ("[\"ab\\ud800\\u0041\"]", (4, 1, 5, "lone 55296"), "[\"ab\uFFFDA\"]"),
  ("[\"\\ud800\\ud800\\udc00\"]", (2, 1, 3, "lone 55296"), "[\"\uFFFD𐀀\"]"),
  ("{\"\\udfff\":1}", (2, 1, 3, "lone 57343"), "{\"\uFFFD\":1}")]

/-- A number in hexadecimal, for the messages. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The float of a number as `Doc.Node.float?` reads it from the text (`floatAt`), and as `JsonNumber.toFloat` makes it from the
number read into a tree (`floatOf`); `none` if the text is not one number. -/
def readBoth (s : String) : Option Float × Option Float :=
  let a := match Doc.parse s with
    | .ok d => match d.root.float? with | .ok x => some x | .error _ => none
    | .error _ => none
  let b := match Json.parse s with
    | .ok j => j.num?.map (·.toFloat)
    | .error _ => none
  (a, b)

/-- The bits of both readings against `e`. -/
def checkRead (t : Tally) (s : String) (e : UInt64) : IO Tally := do
  let (a, b) := readBoth s
  let t ← t.check "parity: float read from the text" (a.map (·.toBits) == some e)
    fun _ => s!"{s}: {a.map (hex ·.toBits.toNat)} for {hex e.toNat}"
  t.check "parity: float of the number" (b.map (·.toBits) == some e)
    fun _ => s!"{s}: {b.map (hex ·.toBits.toNat)} for {hex e.toNat}"

/-- The text written for `j`. -/
def written (j : Json) (layout : Option Nat) (ascii : Bool) : String :=
  j.write { layout := match layout with | none => .compact | some w => .indent w, asciiOnly := ascii }

/-- All the vectors, in both builds. -/
def run (t : Tally) : IO Tally := do
  let t0 := t
  let mut t := t
  for (s, e) in reads do
    t ← checkRead t s e
  t ← checkRead t halfTiny 0
  t ← checkRead t (halfTiny ++ "1") 1
  t ← checkRead t (toString halfHuge) 0x7FF0000000000000
  t ← checkRead t (toString (halfHuge - 1)) 0x7FEFFFFFFFFFFFFF
  t ← checkRead t (toString (halfHuge + 1)) 0x7FF0000000000000
  for (b, e) in floats do
    let got := (JsonNumber.ofFloat? (Float.ofBits b)).map fun n => written (.arr #[Json.num n, Json.num n]) none false
    t ← t.check "parity: float written" (got == some s!"[{e},{e}]") fun _ => s!"{b}: {got} for {e}"
  for (s, e) in texts do
    let got := (Json.parse s!"[{s}, 1]").toOption.map (written · none false)
    t ← t.check "parity: number written" (got == some s!"[{e},1]") fun _ => s!"{s}: {got} for {e}"
    let got := (Json.parse ("{\"k\":" ++ s ++ ",\"l\":" ++ s ++ "}")).toOption.map (written · none false)
    t ← t.check "parity: number written" (got == some ("{\"k\":" ++ e ++ ",\"l\":" ++ e ++ "}")) fun _ => s!"{s}: {got} for {e}"
  for (s, layout, ascii, e) in layouts do
    let got := (Json.parse s).toOption.map (written · layout ascii)
    t ← t.check "parity: layout" (got.map (same · e) == some true) fun _ => s!"{layout} {ascii}: {got} for {e}"
  for (s, offset, line, column, found) in errors do
    let got := match Doc.parse s with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, match e.kind with | .unexpected _ f => f | _ => some 0)
    t ← t.check "parity: error" (got == some (offset, line, column, found)) fun _ => s!"{repr s}: {got}"
    let got := match Json.parse s with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, match e.kind with | .unexpected _ f => f | _ => some 0)
    t ← t.check "parity: error" (got == some (offset, line, column, found)) fun _ => s!"{repr s}: {got}"
  for (s, e) in trees do
    let got := match Doc.parse s with
      | .ok d => d.root.toJson.toOption.map (written · none false)
      | .error _ => none
    t ← t.check "parity: tree" (got.map (same · e) == some true) fun _ => s!"{repr s}: {got} for {e}"
  -- the edges
  for (b, e) in canonical do
    let got := (JsonNumber.ofFloat? (Float.ofBits b)).map fun n => (Json.num n).writeCanonical.toOption
    t ← t.check "parity: canonical number alone" (got == some (some e)) fun _ => s!"{hex b.toNat} alone: {got} for {e}"
    let got := (JsonNumber.ofFloat? (Float.ofBits b)).map fun n => (Json.arr #[Json.num n, Json.num n]).writeCanonical.toOption
    t ← t.check "parity: canonical number in an array" (got == some (some s!"[{e},{e}]"))
      fun _ => s!"{hex b.toNat} in [x,x]: {got} for [{e},{e}]"
  for (s, e) in jsNumbers do
    -- the text written, or `notCanonical` for the error that `writeCanonical` must give where `e` is `none`
    let got := (Json.parse s!"[{s},{s}]").toOption.map fun j => match j.writeCanonical with
      | .ok w => w
      | .error err => match err.kind with | .notCanonical => "notCanonical" | k => s!"another error: {k.describe}"
    let want := some ((e.map fun e => s!"[{e},{e}]").getD "notCanonical")
    t ← t.check "parity: canonical number read" (got == want) fun _ => s!"{s} in [x,x]: {got} for {want}"
  for (s, e) in zeros do
    let got := (Json.parse s).toOption.map (written · none false)
    t ← t.check "parity: number written" (got == some e) fun _ => s!"{s}: {got} for {e}"
  for (s, e) in limits do
    t ← checkRead t s e
  for (b, offset, line, column, k) in badBytes do
    let a := ByteArray.mk b.toArray
    let got := match Doc.parseBytes a with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, kindText e.kind)
    t ← t.check "parity: error in a string, number or literal" (got == some (offset, line, column, k))
      fun _ => s!"{b.map (hex ·.toNat)}: {got} for {(offset, line, column, k)}"
    let got := match Json.parseBytes a with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, kindText e.kind)
    t ← t.check "parity: error in a string, number or literal" (got == some (offset, line, column, k))
      fun _ => s!"{b.map (hex ·.toNat)}: {got} for {(offset, line, column, k)}"
  for (s, e, r) in lone do
    let got := match Doc.parse s { loneSurrogates := .reject } with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, kindText e.kind)
    t ← t.check "parity: lone surrogate" (got == some e) fun _ => s!"{repr s} reject: {got} for {e}"
    let got := match Json.parse s { loneSurrogates := .reject } with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, kindText e.kind)
    t ← t.check "parity: lone surrogate" (got == some e) fun _ => s!"{repr s} reject, tree: {got} for {e}"
    let got := match Json.parse s with
      | .ok _ => none
      | .error e => some (e.pos.offset, e.pos.line, e.pos.column, kindText e.kind)
    t ← t.check "parity: lone surrogate" (got == some e) fun _ => s!"{repr s} on access, tree: {got} for {e}"
    t ← t.check "parity: lone surrogate" (Doc.parse s).toBool fun _ => s!"{repr s} on access, document: refused"
    let got := (Json.parse s { loneSurrogates := .replace }).toOption.map (written · none false)
    t ← t.check "parity: lone surrogate" (got == some r) fun _ => s!"{repr s} replace: {got} for {r}"
    let got := match Doc.parse s { loneSurrogates := .replace } with
      | .ok d => d.root.toJson.toOption.map (written · none false)
      | .error _ => none
    t ← t.check "parity: lone surrogate" (got == some r) fun _ => s!"{repr s} replace, document: {got} for {r}"
  IO.println s!"parity of the builds on vectors found outside the library: {t.count - t0.count} comparisons, \
    {t.failures - t0.failures} failures"
  return t

end Parity
