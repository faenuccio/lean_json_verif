/-
# A decision procedure for JSON texts in bytes

The checker of `JsonSpec.Checker.Decide` works on characters. Here it is preceded by a decoder for UTF-8 (the
8-bit Unicode Transformation Format), so that a sequence of bytes can be certified, or refuted, by
`decide`.

Nothing here has to be read in order to trust the specification: `checkBytes_iff`,
`evaluateBytes_iff` and `checkBytesIgnoringMark_iff` (`JsonSpec.Proofs.Bytes`) say that these
functions compute the relations of `JsonSpec.Spec.Bytes`.

**The decoder.** Lean core has two decoders that a program would use, `ByteArray.utf8Decode?` and
`String.fromUTF8?`. Both go through an array by well-founded recursion, which the kernel evaluates badly
or not at all. Core has a third, `String.Internal.utf8DecodeList`, for evaluation in the kernel: it is
structurally recursive on a list of bytes. It does not report an error, but stops at the first
invalid sequence and returns what precedes it. `decodeUtf8` therefore encodes the result again and compares
it with the input: they agree exactly when nothing was left out. This makes the proof that the decoder is
right a short one, and the cost is proportional to the number of bytes.
-/
module

public import JsonSpec.Spec.Bytes
public import JsonSpec.Checker.Decide

@[expose] public section

namespace JsonSpec

/-- The characters that a sequence of bytes encodes in UTF-8, or `none` if it encodes none. -/
def decodeUtf8 (bs : List UInt8) : Option (List Char) :=
  let cs := String.Internal.utf8DecodeList bs
  if utf8String cs = bs then some cs else none

/-- What a sequence of bytes says, or `none` if it is not a JSON text in UTF-8 within the limits. -/
def checkBytes (L : Limits) (bs : List UInt8) : Option Content := (decodeUtf8 bs).bind (check L)

/-- The value of a sequence of bytes under a policy, or `none` if it has none. -/
def evaluateBytes (p : Policy) (L : Limits) (bs : List UInt8) : Option Value :=
  (checkBytes L bs).bind (·.value? p)

/-- The bytes after a byte order mark, if there is one at the beginning, and otherwise all of them. -/
def dropMark : List UInt8 → List UInt8
  | 0xEF :: 0xBB :: 0xBF :: bs => bs
  | bs => bs

/-- What a sequence of bytes says to a parser that ignores a byte order mark. -/
def checkBytesIgnoringMark (L : Limits) (bs : List UInt8) : Option Content := checkBytes L (dropMark bs)

end JsonSpec
