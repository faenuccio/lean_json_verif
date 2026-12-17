/-
# Writing a tree

Everything is appended to one string. `writeFrom` goes through the tree with a stack of the open arrays and
objects, so nesting is limited by memory only. The whitespace between the parts is a parameter (`Space`).
-/
module

public import JsonLib.Internal.Digits
public import JsonLib.Types

@[expose] public section

namespace JsonLib.Internal

/-! ## Strings -/

/-- A byte of a string that is copied. From 0x80 on it belongs to a longer character. -/
@[inline] def isCopied (ascii : Bool) (b : UInt8) : Bool :=
  0x20 ≤ b && b != 0x22 && b != 0x5C && (!ascii || b < 0x80)

/-- All bytes from `i` on are copied. -/
def allCopied (ascii : Bool) (s : @& String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then isCopied ascii (s.getUTF8Byte ⟨i⟩ h) && allCopied ascii s (i + 1) else true
termination_by s.utf8ByteSize - i

/-- The escape `\uXXXX` of a code unit. -/
def pushUnit (out : String) (n : Nat) : String :=
  ((((out ++ "\\u").push (Nat.digitChar (n / 4096))).push (Nat.digitChar (n / 256 % 16))).push
    (Nat.digitChar (n / 16 % 16))).push (Nat.digitChar (n % 16))

/-- One character of a string. -/
def pushEscaped (ascii : Bool) (out : String) (c : Char) : String :=
  let n := c.toNat
  if c = '"' then out ++ "\\\""
  else if c = '\\' then out ++ "\\\\"
  else if 0x20 ≤ n then
    if ascii && 0x80 ≤ n then
      if n < 0x10000 then pushUnit out n
      else pushUnit (pushUnit out (0xD800 + (n - 0x10000) / 0x400)) (0xDC00 + (n - 0x10000) % 0x400)
    else out.push c
  else if c = '\n' then out ++ "\\n"
  else if c = '\t' then out ++ "\\t"
  else if c = '\r' then out ++ "\\r"
  else if c = '\x08' then out ++ "\\b"
  else if c = '\x0c' then out ++ "\\f"
  else pushUnit out n

/-- A string with its quotation marks; it is copied as a whole if nothing in it needs an escape. -/
def pushString (ascii : Bool) (out : String) (s : @& String) : String :=
  let out := out.push '"'
  let out := if allCopied ascii s 0 then out ++ s else s.foldl (pushEscaped ascii) out
  out.push '"'

/-! ## Numbers -/

/-- Append `n` times `c`. -/
def pushMany (c : Char) : (n : Nat) → (out : String) → String
  | 0, out => out
  | n + 1, out => pushMany c n (out.push c)

/-- `n` with exactly `w` digits, where `n < 10^w`, and `ps` are the powers `10^(w/2)`, …, `10^18`. -/
def pushPadded (out : String) (n : Nat) : List Nat → String
  | [] => let s := n.repr; pushMany '0' (18 - s.utf8ByteSize) out ++ s
  | p :: ps => pushPadded (pushPadded out (n / p) ps) (n % p) ps

/-- `n` without leading zeros; `ps` as in `pushPadded`. -/
def pushHalves (out : String) (n : Nat) : List Nat → String
  | [] => out ++ n.repr
  | p :: ps => if n < p then pushHalves out n ps else pushPadded (pushHalves out (n / p) ps) (n % p) ps

/-- The decimal digits of `n`, by halves from 2^64 on. `n` has at most `n.log2 / 3 + 1`. -/
def decimalDigits (n : Nat) : String :=
  if isWord n then n.repr
  else pushHalves "" n (powers (log2 n / 3 + 1) 18 (10 ^ 18) [] (log2 n)).1

/-- `c · 10^(-f)`, with exactly `f` digits after the point; `c` alone if `f` is 0. -/
def pushFixed (out : String) (c f : Nat) : String :=
  if f = 0 then out ++ decimalDigits c
  else
    let p := pow10 f
    let s := decimalDigits (c % p)
    pushMany '0' (f - s.utf8ByteSize) ((out ++ decimalDigits (c / p)).push '.') ++ s

/-- `c · 10^x` with one digit before the point: `d.ddde±y`. -/
def pushScientific (out : String) (c : Nat) (x : Int) : String :=
  let k := (decimalDigits c).utf8ByteSize - 1
  let y := x + k
  ((pushFixed out c k) ++ (if y < 0 then "e-" else "e+")) ++ decimalDigits y.natAbs

/-- The number `c · 10^(-f)` is less than `10^(-6)`. No large power is computed. -/
def isTiny (c f : Nat) : Bool :=
  6 < f && if f ≤ 256 then c < pow10 (f - 6) else log2 c < f - 6 || c < 10 ^ (f - 6)

/-- A number, in a form that depends on the number only: with all its digits, unless this takes more than 20
zeros at the end or it is less than `10^(-6)`. If `js`, then as ECMAScript writes it: with an exponent also if there are
more than 21 digits before the point. -/
def pushNumber (out : String) (n : @& JsonNumber) (js : Bool := false) : String :=
  let out := if n.neg then out.push '-' else out
  if 0 ≤ n.exp then
    if n.exp ≤ 20 ∧ (js = false ∨ (decimalDigits n.coeff).utf8ByteSize + n.exp.toNat ≤ 21) then
      pushMany '0' n.exp.toNat (out ++ decimalDigits n.coeff)
    else pushScientific out n.coeff n.exp
  else if isTiny n.coeff n.exp.natAbs then pushScientific out n.coeff n.exp
  else pushFixed out n.coeff n.exp.natAbs

/-! ## Arrays and objects -/

/-- The whitespace that is inserted, and the form of numbers. The numbers are depths: that of the elements for `first`, `next`, and that of
the array or object itself for `last`. An array or object without elements is written as `[]` or `{}`. -/
structure Space where
  /-- before the first element or member -/
  first : Nat → String
  /-- after each comma -/
  next : Nat → String
  /-- before the closing bracket -/
  last : Nat → String
  /-- after a colon -/
  colon : String
  /-- Numbers are written as by ECMAScript (`pushNumber`). -/
  js : Bool := false

/-- The arrays and objects around the innermost one, and how many of their elements are written. -/
inductive Around where
  | nil
  | cons (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (rest : Around)

/-- What remains to be written. -/
noncomputable def Around.remaining : Around → Nat
  | .nil => 0
  | .cons _ _ vs i rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

/-- A value that is not an array or object. -/
@[inline] def pushScalar (ascii js : Bool) (out : String) : Json → String
  | .null => out ++ "null"
  | .bool true => out ++ "true"
  | .bool false => out ++ "false"
  | .num n => pushNumber out n js
  | .str s => pushString ascii out s
  | _ => out

theorem sizeOf_drop {vs : Array Json} {i : Nat} (h : i < vs.size) :
    sizeOf (vs.toList.drop i) = 1 + sizeOf vs[i] + sizeOf (vs.toList.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

/-- Write the elements `i`, `i + 1`, … of the array, or the members of the object, then what is around it. Members are
the pairs of names and values at equal positions. `flush` may take the text written so far away. -/
@[specialize] def writeFrom {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (depth : Nat) (rest : Around)
    (out : String) : m String := do
  let out ← flush out
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    let out := if i = 0 then out ++ sp.first depth else out.push ',' ++ sp.next depth
    let out := if isObject then (pushString ascii out (names.getD i "")).push ':' ++ sp.colon else out
    match _ : values[i] with
    | .arr es =>
      writeFrom flush sp ascii false #[] es 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '[')
    | .obj ns vs =>
      writeFrom flush sp ascii true ns.keys vs 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '{')
    | v => writeFrom flush sp ascii isObject names values (i + 1) depth rest (pushScalar ascii sp.js out v)
  else
    let out := if i = 0 then out else out ++ sp.last (depth - 1)
    let out := out.push (if isObject then '}' else ']')
    match rest with
    | .nil => return out
    | .cons o ns vs i rest => writeFrom flush sp ascii o ns vs i (depth - 1) rest out
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Around.remaining, List.drop_zero]
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    omega
  · omega

/-- Append a value. -/
@[specialize] def writeValue {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (j : Json) (out : String) : m String :=
  match j with
  | .arr es => writeFrom flush sp ascii false #[] es 0 1 .nil (out.push '[')
  | .obj ns vs => writeFrom flush sp ascii true ns.keys vs 0 1 .nil (out.push '{')
  | j => pure (pushScalar ascii sp.js out j)

/-! ## The writer of the compiled program

`writeFrom` holds its place in the tree in a stack, and so counts one more reference to each array and object on its way, and to
each name. The functions here follow the tree by recursion and count nothing, which matters if several threads write one tree. They go
`room` levels down; for what is deeper they call `writeFrom`, so nesting is still limited by memory only. If there is no whitespace
(`plain`), they do not ask for it. -/

/-- `writeFrom` for what is at most `room` levels below. -/
@[specialize] def writeNear {m : Type → Type} [Monad m] (flush : String → m String) (sp : @& Space) (plain ascii : Bool)
    (room : Nat) (isObject : Bool) (names : @& Array String) (values : @& Array Json) (i : Nat) (depth : Nat) (out : String) :
    m String := do
  let out ← flush out
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    let out := if i = 0 then (if plain then out else out ++ sp.first depth)
      else if plain then out.push ',' else out.push ',' ++ sp.next depth
    let out :=
      if o : isObject then
        let out := (pushString ascii out (names[i]'(h.2.resolve_left (by simp [o])))).push ':'
        if plain then out else out ++ sp.colon
      else out
    match _ : values[i] with
    | .arr es =>
      let out ← match room with
        | 0 => writeFrom flush sp ascii false #[] es 0 (depth + 1) .nil (out.push '[')
        | room + 1 => writeNear flush sp plain ascii room false #[] es 0 (depth + 1) (out.push '[')
      writeNear flush sp plain ascii room isObject names values (i + 1) depth out
    | .obj ns vs =>
      let out ← match room with
        | 0 => writeFrom flush sp ascii true ns.keys vs 0 (depth + 1) .nil (out.push '{')
        | room + 1 => writeNear flush sp plain ascii room true ns.keys vs 0 (depth + 1) (out.push '{')
      writeNear flush sp plain ascii room isObject names values (i + 1) depth out
    | v => writeNear flush sp plain ascii room isObject names values (i + 1) depth (pushScalar ascii sp.js out v)
  else
    let out := if i = 0 || plain then out else out ++ sp.last (depth - 1)
    return out.push (if isObject then '}' else ']')
termination_by sizeOf (values.toList.drop i)
decreasing_by
  all_goals
    have e := sizeOf_drop h.1
    try rw [‹values[i] = Json.arr _›] at e
    try rw [‹values[i] = Json.obj _ _›] at e
    try (obtain ⟨vs⟩ := vs)
    try (obtain ⟨es⟩ := es)
    simp at e ⊢; omega

/-- How many levels are written by recursion. -/
def nearRoom : Nat := 100

/-- `writeValue`. -/
@[specialize] def writeValueFast {m : Type → Type} [Monad m] (flush : String → m String) (sp : @& Space) (plain ascii : Bool)
    (j : @& Json) (out : String) : m String :=
  match j with
  | .arr es => writeNear flush sp plain ascii nearRoom false #[] es 0 1 (out.push '[')
  | .obj ns vs => writeNear flush sp plain ascii nearRoom true ns.keys vs 0 1 (out.push '{')
  | j => pure (pushScalar ascii sp.js out j)

/-- There is no whitespace. -/
def Space.IsPlain (sp : Space) : Prop := (∀ d, sp.first d = "" ∧ sp.next d = "" ∧ sp.last d = "") ∧ sp.colon = ""

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {flush : String → m String} {sp : Space} {plain ascii : Bool}

/-- What is around an array or object is written after it. -/
theorem writeFrom_rest : ∀ (k : Nat) {o : Bool} {ns : Array String} {vs : Array Json} {i d : Nat} {rest : Around}
    {out : String}, sizeOf (vs.toList.drop i) ≤ k →
    writeFrom flush sp ascii o ns vs i d rest out =
      writeFrom flush sp ascii o ns vs i d .nil out >>= fun out =>
        match rest with
        | .nil => pure out
        | .cons o' ns' vs' i' rest' => writeFrom flush sp ascii o' ns' vs' i' (d - 1) rest' out := by
  intro k
  induction k with
  | zero =>
    intro o ns vs i d rest out h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro o ns vs i d rest out hk
    rw [writeFrom, writeFrom.eq_def flush sp ascii o ns vs i d .nil, bind_assoc]
    refine bind_congr fun out => ?_
    split
    · next h =>
      have hs := sizeOf_drop h.1
      dsimp only
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [ih (by omega), ih (rest := .cons o ns vs (i + 1) .nil) (by omega), bind_assoc]
        exact bind_congr fun out => ih (by omega)
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [ih (by omega), ih (rest := .cons o ns vs (i + 1) .nil) (by omega), bind_assoc]
        exact bind_congr fun out => ih (by omega)
      · exact ih (by omega)
    · rw [pure_bind]

theorem writeNear_eq (hp : plain = true → sp.IsPlain) : ∀ (k : Nat) {room : Nat} {o : Bool} {ns : Array String}
    {vs : Array Json} {i d : Nat} {out : String}, sizeOf (vs.toList.drop i) ≤ k →
    writeNear flush sp plain ascii room o ns vs i d out = writeFrom flush sp ascii o ns vs i d .nil out := by
  have e1 : ∀ d (s : String), (if plain then s else s ++ sp.first d) = s ++ sp.first d := fun d s => by
    split
    · next h => rw [((hp h).1 d).1, String.append_empty]
    · rfl
  have e2 : ∀ d (s : String), (if plain then s else s ++ sp.next d) = s ++ sp.next d := fun d s => by
    split
    · next h => rw [((hp h).1 d).2.1, String.append_empty]
    · rfl
  have e3 : ∀ (s : String), (if plain then s else s ++ sp.colon) = s ++ sp.colon := fun s => by
    split
    · next h => rw [(hp h).2, String.append_empty]
    · rfl
  have e4 : ∀ i d (s : String), (if (decide (i = 0) || plain) = true then s else s ++ sp.last d) =
      if i = 0 then s else s ++ sp.last d := fun i d s => by
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h : plain
      · simp [h, ((hp h).1 d).2.2]
      · simp [h0, h]
  intro k
  induction k with
  | zero =>
    intro room o ns vs i d out h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro room o ns vs i d out hk
    rw [writeNear, writeFrom]
    refine bind_congr fun out => ?_
    simp only [e1, e2, e3, e4]
    split
    · next h =>
      have hs := sizeOf_drop h.1
      have en : ∀ s : String, (if ho : o = true then
            (pushString ascii s (ns[i]'(h.2.resolve_left (by simp [ho])))).push ':' ++ sp.colon else s) =
          if o = true then (pushString ascii s (ns.getD i "")).push ':' ++ sp.colon else s := fun s => by
        split
        · next ho => simp [Array.getD, h.2.resolve_left (by simp [ho])]
        · rfl
      rw [en]
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [writeFrom_rest _ (rest := .cons o ns vs (i + 1) .nil) (Nat.le_refl _)]
        refine Eq.trans ?_ (bind_congr fun out => ih (room := room) (o := o) (ns := ns) (vs := vs) (i := i + 1) (by omega))
        cases room with
        | zero => rfl
        | succ room => exact congrArg (· >>= _) (ih (vs := es) (i := 0) (by omega))
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [writeFrom_rest _ (rest := .cons o ns vs (i + 1) .nil) (Nat.le_refl _)]
        refine Eq.trans ?_ (bind_congr fun out => ih (room := room) (o := o) (ns := ns) (vs := vs) (i := i + 1) (by omega))
        cases room with
        | zero => rfl
        | succ room => exact congrArg (· >>= _) (ih (vs := vs') (i := 0) (by omega))
      · exact ih (by omega)
    · rfl

theorem writeValueFast_eq (hp : plain = true → sp.IsPlain) (j : Json) (out : String) :
    writeValueFast flush sp plain ascii j out = writeValue flush sp ascii j out := by
  unfold writeValueFast writeValue
  split
  · exact writeNear_eq hp _ (Nat.le_refl _)
  · exact writeNear_eq hp _ (Nat.le_refl _)
  · rfl

end

end JsonLib.Internal
