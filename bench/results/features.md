# What each library does and does not do

Written by `./bench.py features`, which tests every library on small inputs; nothing here is from
memory. The libraries are used as their drivers use them, in their default modes unless the name says
otherwise, with a stack of 8 MiB and 4 GB of memory.

|  | ours:before-utf8-fix | ours:baseline | ours:new-tree | ours:new-document | simdjson | simdjson-bigint | yyjson | yyjson-raw | rapidjson | rapidjson-length | rapidjson-strict | nlohmann | serde | serde-roundtrip | serde-exact | python | python-exact | lean-core |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| integer of 30 digits | exact | exact | exact | cannot write | rejected | exact | rounded | exact | rounded | rounded | rounded | rounded | rounded | rounded | exact | exact | cannot write | exact |
| decimal of 30 digits | exact | exact | exact | cannot write | rounded | rounded | rounded | exact | rounded | rounded | rounded | rounded | rounded | rounded | exact | rounded | cannot write | exact |
| integer of 5000 digits | exact | exact | exact | cannot write | rejected | exact | rejected | exact | rejected | rejected | rejected | rejected | rejected | rejected | exact | rejected | rejected | exact |
| decimals to 64-bit floats | nearest | nearest | nearest | cannot write | nearest | nearest | nearest | nearest | 24.8% off | 24.8% off | nearest | nearest | 23.2% off | nearest | nearest | nearest | cannot write | nearest |
| 64-bit floats, `write-typed` | 0.1234567890123 becomes 0.123457, 1e-10 becomes 0 | 0.1234567890123 becomes 0.123457, 1e-10 becomes 0 | no such function | exact | exact | exact | exact | no such function | exact | exact | exact | exact | exact | exact | exact | exact | no such function | 0.1234567890123 becomes 0.123457, 1e-10 becomes 0 |
| large exponents | to 4,300 | to 4,300 | any | any | to 308 | to 308 | to 308 | any | to 308 | to 308 | to 308 | to 308 | to 308 | to 308 | any | 1e400 becomes Infinity | to 1,000,000 | to 100,000 |
| small exponents | any | any | any | any | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | any | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | 1e-400 becomes 0.0 | any | 1e-400 becomes 0.0 | any | any |
| `-0.0` | 0 | 0 | 0 | cannot write | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | -0.0 | cannot write | 0 |
| depth of arrays | 59,127, then crash | 59,127, then crash | over 10,000,000 | over 10,000,000 | 1,024, then rejects | 1,024, then rejects | over 10,000,000 | over 10,000,000 | 174,606, then crash | 104,728, then crash | 174,634, then crash | over 10,000,000 | 127, then rejects | 127, then rejects | 127, then rejects | 65,206, then rejects | 65,227, then rejects | 10,000, then rejects |
| UTF-8, `read` | checked | checked | checked | checked | checked | checked | checked | checked | NOT checked | NOT checked | checked | checked | checked | checked | checked | misses surrogate | misses surrogate | checked |
| UTF-8, `validate` | no such function | no such function | no such function | no such function | no such function | no such function | no such function | no such function | NOT checked | NOT checked | checked | checked | NOT checked | NOT checked | NOT checked | no such function | no such function | no such function |
| lone surrogate `\ud800` | becomes U+FFFD | becomes U+FFFD | rejected | read; cannot be written | rejected | rejected | rejected | rejected | rejected | rejected | rejected | rejected | rejected | rejected | rejected | read; cannot be written | read; cannot be written | becomes U+FFFD |
| repeated names | last kept | last kept | last kept | cannot write | all kept | all kept | all kept | all kept | all kept | all kept | all kept | last kept | last kept | last kept | last kept | last kept | cannot write | rejected |
| order of members | sorted | sorted | kept |  | kept | kept | kept | kept | kept | kept | kept | sorted | sorted | sorted | sorted | kept |  | sorted |
| accepts, against the RFC | nothing | nothing | nothing | nothing | byte order mark | byte order mark | nothing | nothing | text after a zero byte | byte order mark, text after a zero byte | text after a zero byte | byte order mark, text after a zero byte | nothing | nothing | nothing | NaN, byte order mark | NaN, byte order mark | nothing |
| `lookup` checks the rest | yes | yes | yes | yes | NO | NO | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes |

* *Decimals to 64-bit floats*: 4000 numerals of 17 digits, half of them over the whole range of
  exponents; the share that does not come back as the nearest number.
* *Accepts, against the RFC*: texts that RFC 8259 does not allow.
* *`lookup` checks the rest*: whether a mistake after the member that is looked up is noticed.

Versions: simdjson 5.4.1, simdjson-bigint 5.4.1, yyjson 0.13.0, yyjson-raw 0.13.0, rapidjson master, rapidjson-length master, rapidjson-strict master, nlohmann 3.12.0, serde 1.0.157, serde-roundtrip 1.0.157, serde-exact 1.0.157, python 3.14.8, python-exact 3.14.8, lean-core leanprover/lean4:v4.37.0.
