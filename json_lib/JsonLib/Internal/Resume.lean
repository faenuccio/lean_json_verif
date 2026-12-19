/-
# The reason why a text is refused

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Where the indexer stops, the machine goes on (`runFrom`), which says what is wrong. It jumps over what it would read without a change
of its state: whitespace, digits, and the characters of a string. So an error costs about as much as reading the token in which it
is. That this gives the error of the machine from the beginning of the text is proved in `JsonLibVerif.Resume`.
-/
module

public import JsonLib.Internal.Index

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- Inside a string, between two characters: the position before the first character that is wrong, or of the closing quotation
mark or the end of the text, and whether there has been an escape. -/
def stringSkip (a : @& ByteArray) (i : USize) (esc : Bool) : USize × Bool :=
  let j := plainEnd a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x5C then
      let k := escapeEnd a (j + 1)
      if i < k then stringSkip a k true else (j, esc)
    else if b < 0x80 then (j, esc)
    else
      let k := utf8End a (j + 1) b
      if i < k then stringSkip a k esc else (j, esc)
  else (j, esc)
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have : i.toNat ≤ j.toNat := le_plainEnd a i
    have := lt_size h
    exact Nat.sub_lt_sub_left (by omega) (USize.lt_iff_toNat_lt.1 (by assumption : i < k))

/-- The machine jumps from `i` to a position where it has more to do than to go on. -/
def skip (a : @& ByteArray) (i : USize) : State → USize × State
  | ⟨.string nm esc .plain, t, st⟩ =>
    let (j, esc) := stringSkip a i esc
    (j, ⟨.string nm esc .plain, t, st⟩)
  | ⟨.number .int, t, st⟩ => (digitsEnd a i, ⟨.number .int, t, st⟩)
  | ⟨.number .frac, t, st⟩ => (digitsEnd a i, ⟨.number .frac, t, st⟩)
  | ⟨.number .exp, t, st⟩ => (digitsEnd a i, ⟨.number .exp, t, st⟩)
  | ⟨.string nm esc s, t, st⟩ => (i, ⟨.string nm esc s, t, st⟩)
  | ⟨.number s, t, st⟩ => (i, ⟨.number s, t, st⟩)
  | ⟨.literal r, t, st⟩ => (i, ⟨.literal r, t, st⟩)
  | ⟨c, t, st⟩ => (skipWs a i, ⟨c, t, st⟩)

theorem le_stringSkip (a : ByteArray) (i : USize) (esc : Bool) : i.toNat ≤ (stringSkip a i esc).1.toNat := by
  fun_induction stringSkip a i esc with
  | case1 i esc j h b hb k hk ih => have := USize.lt_iff_toNat_lt.1 hk; omega
  | case4 i esc j h b hb hb' k hk ih => have := USize.lt_iff_toNat_lt.1 hk; omega
  | _ => exact le_plainEnd a _

theorem le_skip (a : ByteArray) (i : USize) (s : State) : i.toNat ≤ (skip a i s).1.toNat := by
  unfold skip
  split <;> first | exact le_stringSkip .. | exact le_digitsEnd .. | exact Nat.le_refl _ | exact le_skipWs ..

/-- The machine reads `a` from position `i`, as `run` does, with jumps. -/
def runFrom (a : @& ByteArray) (i : USize) (s : State) : Except (Nat × Kind) (Array Nat) :=
  let p := skip a i s
  if h : p.1 < a.usize then
    match step p.1.toNat (a.uget p.1 (lt_size h)) p.2 with
    | .ok s' => runFrom a (p.1 + 1) s'
    | .error k => .error (p.1.toNat, k)
  else
    match finish p.1.toNat p.2 with
    | .ok t => .ok t
    | .error k => .error (p.1.toNat, k)
termination_by a.size - i.toNat
decreasing_by
  have : i.toNat ≤ p.1.toNat := le_skip a i s
  have := lt_size h
  have := toNat_succ h
  show a.size - (p.1 + 1).toNat < a.size - i.toNat
  omega

/-- What the machine expects where the indexer has stopped. Directly after `[` and `{` the array or object may also end: its entry
is then the last of the index. -/
def Mode.resume : Mode → Array Nat → Stack → Control
  | .value, t, .array o _ => if o + 1 = t.size then .valueOrClose else .value
  | .value, _, _ => .value
  | .name, t, .object o _ => if o + 1 = t.size then .nameOrClose else .name
  | .name, _, _ => .name
  | .after, _, _ => .after

end JsonLib.Internal
