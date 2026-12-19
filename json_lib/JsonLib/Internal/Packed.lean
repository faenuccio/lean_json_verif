/-
# The index with one number for each entry

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

A document keeps its index with one number for each entry, where the machine (`JsonLib.Internal.Machine`) writes two. `first` is the
first of the two, `8 * start + kind`. `rest` says how far the entry goes: for a number or a literal its length in bytes; for a
string or a name twice its length, plus 1 if it contains an escape; for an array or an object the number of entries from its own
to the last one inside it, or 0 while it is still open. That a container says how far it goes, so that it can be skipped, is taken
from the tape of simdjson (https://github.com/simdjson/simdjson/blob/master/doc/tape.md); see `CREDITS.md`.

If `first` has at most 41 bits and `rest` at most 22, the number is `first + rest * 2^41`. It is then less than 2^63, so that Lean
keeps it in the array itself and not in a place of its own. Otherwise, for a value that starts behind the first 256 GB of a text, or
for one that goes very far, the number is `first + (rest + 1) * 2^128`, which is larger than 2^63 and needs such a place. A text of ordinary
size has many such entries only if it is nested millions of levels deep: every array or object that has 2^22 or more entries, its own
included, needs one. So `[[[…]]]` takes more memory than two numbers for each entry would, and only the limit `maxBytes` bounds this,
since the depth is checked when the index is complete. On a platform of 32 bits all entries that the indexer makes have the second form:
its bound for the start, 2^38, is 0 there as a `USize`.

`unpack` gives the index of the machine.
-/
module

public import JsonLib.Internal.Machine

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Entries -/

/-- An entry that does not fit into 63 bits. -/
@[noinline] def packLarge (first rest : Nat) : Nat := first + 2 ^ 128 * (rest + 1)

@[inline] def pack (first rest : Nat) : Nat :=
  if first < 0x20000000000 ∧ rest < 0x400000 then first + (rest <<< 41) else packLarge first rest

@[noinline] def firstLarge (x : Nat) : Nat := x % 2 ^ 128
@[noinline] def restLarge (x : Nat) : Nat := x / 2 ^ 128 - 1

@[inline] def firstOf (x : Nat) : Nat := if x ≤ 0x7FFFFFFFFFFFFFFF then x &&& 0x1FFFFFFFFFF else firstLarge x
@[inline] def restOf (x : Nat) : Nat := if x ≤ 0x7FFFFFFFFFFFFFFF then x >>> 41 else restLarge x

/-! ## The index -/

/-- The number at `p`, 0 after the end: an entry, or one of the two numbers in an index of the machine. -/
@[inline] def entryAt (t : @& Array Nat) (p : Nat) : Nat := if h : p < t.size then t[p] else 0

/-- What kind of value the entry `p` is of. The last three bits are the same in both forms. -/
@[inline] def kindAt (t : @& Array Nat) (p : Nat) : Nat := entryAt t p &&& 7
/-- The position of the first byte. -/
@[inline] def startAt (t : @& Array Nat) (p : Nat) : Nat := firstOf (entryAt t p) >>> 3
/-- The position after a number or a literal. -/
@[inline] def endAt (t : @& Array Nat) (p : Nat) : Nat := let x := entryAt t p; (firstOf x >>> 3) + restOf x
/-- For a string or a name twice the position after it, plus 1 if it contains an escape. -/
@[inline] def stringAt (t : @& Array Nat) (p : Nat) : Nat := let x := entryAt t p; 2 * (firstOf x >>> 3) + restOf x
/-- The entry after the last one in an array or object. -/
@[inline] def stopAt (t : @& Array Nat) (p : Nat) : Nat := p + restOf (entryAt t p)

/-- How many entries the value at `p` has, its own included. -/
@[inline] def sizeAt (t : @& Array Nat) (p : Nat) : Nat :=
  let x := entryAt t p
  let k := x &&& 7
  if k = kArray ∨ k = kObject then restOf x else 1

/-- The entry that follows the value at `p` and all that is in it. -/
@[inline] def after (t : @& Array Nat) (p : Nat) : Nat := p + sizeAt t p

/-- The array or object with the entry `p` ends, and has `rest` entries. -/
@[inline] def setRest (t : Array Nat) (p rest : Nat) : Array Nat :=
  if h : p < t.size then let f := firstOf t[p]; t.set p (pack f rest) else t

/-- The second number that the machine writes for the entry `p`. -/
def secondAt (t : Array Nat) (p : Nat) : Nat :=
  let k := kindAt t p
  if k = kArray ∨ k = kObject then if restOf (entryAt t p) = 0 then 0 else 2 * stopAt t p
  else if k = kString then stringAt t p
  else endAt t p

/-- The index as the machine writes it, with two numbers for each entry. Only the proofs use it. -/
def unpack (t : Array Nat) : Array Nat :=
  Array.ofFn fun i : Fin (2 * t.size) => if i.val % 2 = 0 then firstOf (entryAt t (i.val / 2)) else secondAt t (i.val / 2)

end JsonLib.Internal
