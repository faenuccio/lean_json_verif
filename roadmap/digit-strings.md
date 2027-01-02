# Writing 64-bit integers as strings

**Parked until it becomes important.** It is to be built only if a real use needs it; a conversion to a string done by the
user may well be the more convenient way in every case.

JavaScript keeps every number as a 64-bit float, so it cannot represent every integer above 2^53 exactly. Some formats therefore
write 64-bit integers as strings: the JSON form of Protocol Buffers requires it for `int64` and `uint64`, and some web APIs send
identifiers both ways. Reading such data is already covered: `ReadOptions.digitStrings` reads `"123"` as a `UInt64` or an
`Int64`. What is missing is a way to write them so.

It cannot be a setting of `WriteOptions`. `toJsonString x o` writes the same text as the tree `toJson x`, and a tree keeps only
the number, not the type it came from, so the writer cannot tell which numbers to quote. The possible designs:

- **A.** An attribute on a derived type, say `@[json_digit_strings]`: its `UInt64` and `Int64` fields are written as strings and
  read from them, reader and writer paired like the other attributes. This is what Go's `,string` tag and the JSON form of
  Protocol Buffers do.
- **B.** A wrapper type for a field, such as `DigitString UInt64`.
- **C.** A writer rule by value (every integer above 2^53 as a string). Rejected: it silently turns numbers into strings and
  matches neither Protocol Buffers nor the strict defaults.

Other libraries are split. Go, .NET `System.Text.Json` and Jackson have it built in; serde leaves it to the `serde_with` crate,
and aeson and kotlinx.serialization to a hand-written instance. Without library support a user can already do it in a few
lines: a field of type `String`, or a small type whose `ToJson` writes a string, read back with `digitStrings` or its own
`FromJson`. Design A would add convenience and a guarantee that reader and writer agree, not a missing capability.

## Reopen when

A user or a format needs it often enough that the conversion by hand becomes a burden, for example a library that produces the
JSON form of Protocol Buffers.
