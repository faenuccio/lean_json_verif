/-
# One array, element by element: what the reader has read

The text is read in one piece `t`, from `start o`. `Trace o t r ts w` says what the reader `r` has read: the text up to the
reader, `t.extract 0 r.pos`, is the byte order mark that was skipped (`t.extract 0 r.bomBytes`, empty or `EF BB BF`), then the
tokens `ts`, each with the whitespace before it, then the whitespace `w`, then, in a name, an element or another member, the bytes
of it read so far (`buf`). A token (`Tok`) is a byte of punctuation, a name with its quotes and the string it stands for, the
value of another member with its name and the tree it is read as, or an element and the value handed to the function. Each
element `x` has `fromBytes? α x (elemOptions o) = .ok v` for the value `v` that was handed over, and each other member is read
with `valueOptions o 1`; elements and other members have no whitespace around them (`Tight`).

The tokens follow the phase (`Shape`): at the root, `[`, then the elements separated by `,` (`elemsTok`), then `]`; in an object,
`{`, then the members separated by `,` (`objPre`), each a `Member`: a name, `:`, and either another member or the target array,
whose name is the target name, once. The elements handed over are `elemsOf` of the tokens, in their order, and the other members
kept are those of `keepOther` over `pairsOf` of the tokens (`keepOthers`).

Three checks of the reader that a reading of the whole text makes as well are kept: two by the trace, one beside it. With
`repeatedNames := .reject`, the names of the other members are distinct, and the name being read is not among them
(`Trace.distinct`), as `named` checks with `seen`: `seen` holds the names of the other members only, as `keepOther` adds
them, and the member with the array, whose name differs from theirs, can come only once (`Members`). Past `[` or `{`, the limit
on the depth leaves room for it, and past the `[` of the array for the array (`Trace.depth`, `Trace.depthArr`, with
`tooDeep`). Beside the trace, outside a byte order mark, a reader that goes on is within the limit `maxBytes`, the byte order
mark not counted (`InLimit`, `feed_inLimit`). Names are compared as the strings that `nameValue` reads them as, and each
name, element and other member is read with the options of the text (`valueOptions`, `elemOptions`), which carry the limits
on numbers and strings and the treatment of lone surrogates. The other checks of the reader (`maxElementBytes`,
`maxOtherBytes`, the member with the array given twice) only refuse more texts, and are not needed here.

The trace is kept by each byte (`stepByte_trace`), by each element, name and other member (`feedFrom_trace`), and by `feed`,
with its byte order mark (`feed_trace`); the piece fed may be any slice of `t`. At the end, `foldPieces_complete` and
`foldPieces_stopped` give the trace of a fold of `[t]` that is complete, or stopped by the function, with the values handed
over (`yields`, `Stops`); a complete fold has `t.size ≤ m + bomBytes` under `maxBytes := some m`. For `read`, `read_trace`
gives that `t` is `B ++ render ts ++ w`, where `B` is the byte order mark, and the values returned are those of the elements
among the tokens; `read_root` and `read_member` give the tokens: `[ x0 , … , xn ]` at the root, or `{`, the members separated
by `,`, and `}`, where one member, named as the target, holds `[ x0 , … , xn ]` and the others have other names; each token
comes after whitespace (`Trace.ws`), the `xi` have no whitespace around them, `xs[i]` is the value of `xi`, and the other
members returned are those kept by `keepOther`. They also give the three checks above: distinct names (with `.reject`), the
depth `tooDeep o 1 = false` or `tooDeep o 2 = false`, and the limit `maxBytes`. The count `otherBytes` and the bound
`targetSlack` of the name phase are not used here.

For the errors (`StreamErrors.lean`), the trace also says how the bytes so far of a value were scanned: in an element or another
member, the reference scan from the first byte takes all the others and ends in the state of the phase (`ScanOf`,
`Trace.scanOf`); in a name, likewise with the scan of a string (`Trace.nameOf`). And after an element or another member that is a
number, with no whitespace after it, the next byte of the text, if any, cannot stand in a number (`Trace.pend`): it ended the
number. `Shape` tells `objOpen`, after `{`, from `objNext`, after `,`, by the tokens.
-/
module

public import JsonLibVerif.StreamPieces

public section

namespace JsonLib.StreamTrace

open ArrayReader Internal Internal.Stream

/-! ## Tokens -/

/-- The options with which each element is read. -/
@[expose] def elemOptions (o : StreamOptions) : ReadOptions := valueOptions o (outer o)

/-- `elemOptions` written out: the options of the text, with neither a byte order mark nor a limit on the bytes, and with the
depth of the array taken from the limit on the depth (`outer_root`, `outer_member`). -/
theorem elemOptions_eq (o : StreamOptions) :
    elemOptions o =
      { o.read with
        skipBom := false
        limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - outer o) } } := rfl

theorem outer_root {o : StreamOptions} (h : o.target = .root) : outer o = 1 := by simp only [outer, h]

theorem outer_member {o : StreamOptions} {n : String} (h : o.target = .member n) : outer o = 2 := by simp only [outer, h]

/-- What has been read, apart from whitespace. -/
inductive Tok (α : Type) where
  /-- a byte of punctuation: `[`, `]`, `{`, `}`, `,` or `:` -/
  | punct (b : UInt8)
  /-- a name, with its quotes, and the string it stands for -/
  | name (x : ByteArray) (n : String)
  /-- the value of another member, with the name of the member, and the tree it is read as -/
  | other (x : ByteArray) (n : String) (v : Json)
  /-- an element, and the value handed to the function -/
  | elem (x : ByteArray) (v : α)

variable {α : Type}

/-- The bytes of a token. -/
@[expose] def Tok.bytes : Tok α → ByteArray
  | .punct b => ByteArray.empty.push b
  | .name x _ | .other x _ _ | .elem x _ => x

/-- The tokens, each after its whitespace. -/
@[expose] def render : List (ByteArray × Tok α) → ByteArray
  | [] => ByteArray.empty
  | (w, k) :: ts => w ++ k.bytes ++ render ts

/-- Only whitespace. -/
@[expose] def AllWs (w : ByteArray) : Prop := ∀ k (h : k < w.size), isWs w[k] = true

/-- Not empty, and with no whitespace at either end. -/
@[expose] def Tight (x : ByteArray) : Prop := ∃ h : 0 < x.size, isWs x[0] = false ∧ isWs (x[x.size - 1]'(by omega)) = false

/-- Not empty, and the last byte is not whitespace. -/
@[expose] def LastOk (x : ByteArray) : Prop := ∃ h : 0 < x.size, isWs (x[x.size - 1]'(by omega)) = false

/-- The bytes of a number so far: the first is `-` or a digit. -/
@[expose] def NumStart (x : ByteArray) : Prop := ∃ h : 0 < x.size, x[0] = 0x2D ∨ ((0x30 : UInt8) ≤ x[0] ∧ x[0] ≤ 0x39)

/-- The bytes of a literal so far, with `d` bytes to come: the first is that of `true` or `null`, with 4 bytes in all, or that
of `false`, with 5. -/
@[expose] def LitPart (x : ByteArray) (d : Nat) : Prop :=
  ∃ h : 0 < x.size, ((x[0] = 0x74 ∨ x[0] = 0x6E) ∧ x.size + d = 4) ∨ (x[0] = 0x66 ∧ x.size + d = 5)

/-- What is known of the bytes of a token. -/
@[expose] def Tok.Valid [FromJson α] (o : StreamOptions) : Tok α → Prop
  | .punct _ => True
  | .name x n => fromBytes? String x (valueOptions o 1) = .ok n
  | .other x _ v => fromBytes? Json x (valueOptions o 1) = .ok v ∧ Tight x
  | .elem x v => fromBytes? α x (elemOptions o) = .ok v ∧ Tight x

/-- The elements among the tokens, with their values. -/
@[expose] def elemsOf : List (Tok α) → List (ByteArray × α)
  | [] => []
  | .elem x v :: ks => (x, v) :: elemsOf ks
  | _ :: ks => elemsOf ks

/-- The other members among the tokens, with their names. -/
@[expose] def pairsOf : List (Tok α) → List (String × Json)
  | [] => []
  | .other _ n v :: ks => (n, v) :: pairsOf ks
  | _ :: ks => pairsOf ks

/-- The names of the other members among the tokens. -/
@[expose] def otherNames (ks : List (Tok α)) : List String := (pairsOf ks).map (·.1)

/-- The other members as the reader keeps them. -/
@[expose] def keepOthers (rule : RepeatedNames) (ps : List (String × Json)) :
    Array (Option (String × Json)) × Std.TreeMap String Nat :=
  ps.foldl (fun acc p => keepOther rule acc.1 acc.2 p.1 p.2) (#[], {})

/-- Lists of tokens, separated by `,`. -/
@[expose] def joinSep : List (List (Tok α)) → List (Tok α)
  | [] => []
  | l :: ls => l ++ ls.flatMap (fun l' => .punct 0x2C :: l')

/-- The elements, separated by `,`. -/
@[expose] def elemsTok (es : List (ByteArray × α)) : List (Tok α) := joinSep (es.map fun e => [.elem e.1 e.2])

/-- A member of the object. -/
inductive Member (α : Type) where
  /-- another member: its name, with its quotes, the string, and its value with the tree -/
  | other (x : ByteArray) (n : String) (y : ByteArray) (v : Json)
  /-- the member with the array: its name, with its quotes, the string, and the elements -/
  | target (x : ByteArray) (n : String) (es : List (ByteArray × α))

/-- The tokens of a member. -/
@[expose] def Member.toks : Member α → List (Tok α)
  | .other x n y v => [.name x n, .punct 0x3A, .other y n v]
  | .target x n es => [.name x n, .punct 0x3A, .punct 0x5B] ++ elemsTok es ++ [.punct 0x5D]

@[expose] def Member.isTarget : Member α → Bool
  | .other .. => false
  | .target .. => true

/-- Whether `n` is the name of the array. -/
@[expose] def isTargetName (o : StreamOptions) (n : String) : Bool :=
  match o.target with | .member t => n == t | .root => false

/-- Other members have other names than the array; the member with the array has its name. -/
@[expose] def Member.Fits (o : StreamOptions) : Member α → Prop
  | .other _ n _ _ => isTargetName o n = false
  | .target _ n _ => isTargetName o n = true

/-- The members fit, and the member with the array is among them once if `found`, else not. -/
@[expose] def Members (o : StreamOptions) (found : Bool) (ms : List (Member α)) : Prop :=
  (∀ m ∈ ms, m.Fits o) ∧ ms.countP Member.isTarget = if found then 1 else 0

/-- `{` and the members. -/
@[expose] def objPre (ms : List (Member α)) : List (Tok α) := .punct 0x7B :: joinSep (ms.map Member.toks)

/-- Where a member may start. -/
@[expose] def objStart (ms : List (Member α)) : List (Tok α) := if ms = [] then [.punct 0x7B] else objPre ms ++ [.punct 0x2C]

/-- Where an element may start. -/
@[expose] def arrStart (es : List (ByteArray × α)) : List (Tok α) := if es = [] then [] else elemsTok es ++ [.punct 0x2C]

/-- The array is the value of a member. -/
@[expose] def InObject (o : StreamOptions) : Prop := o.target ≠ .root

/-- The tokens before the elements: `[` at the root, else `{`, the members before, the name of the array, `:` and `[`. -/
@[expose] def Head (r : ArrayReader) (hd : List (Tok α)) : Prop :=
  match r.options.target with
  | .root => hd = [.punct 0x5B]
  | .member _ => r.found = true ∧ ∃ ms x n, Members r.options false ms ∧ isTargetName r.options n = true ∧
      hd = objStart ms ++ [.name x n, .punct 0x3A, .punct 0x5B]

/-- After a name: whether it is that of the array. -/
@[expose] def InName (r : ArrayReader) : Prop :=
  r.isTarget = isTargetName r.options r.current ∧ (r.isTarget = true → r.found = true)

/-- The tokens read in each phase. -/
@[expose] def Shape (r : ArrayReader) (ks : List (Tok α)) : Prop :=
  match r.phase with
  | .start | .bom _ => ks = [] ∧ r.found = false
  | .objOpen => (InObject r.options ∧ ∃ ms, Members r.options r.found ms ∧ ks = objStart ms) ∧ ks = [.punct 0x7B]
  | .objNext => (InObject r.options ∧ ∃ ms, Members r.options r.found ms ∧ ks = objStart ms) ∧ ks ≠ [.punct 0x7B]
  | .name _ => InObject r.options ∧ ∃ ms, Members r.options r.found ms ∧ ks = objStart ms
  | .colon => InObject r.options ∧ InName r ∧
      ∃ ms x, Members r.options (r.found && !r.isTarget) ms ∧ ks = objStart ms ++ [.name x r.current]
  | .value => InObject r.options ∧ InName r ∧
      ∃ ms x, Members r.options (r.found && !r.isTarget) ms ∧ ks = objStart ms ++ [.name x r.current, .punct 0x3A]
  | .other _ => (InObject r.options ∧ InName r ∧
      ∃ ms x, Members r.options (r.found && !r.isTarget) ms ∧ ks = objStart ms ++ [.name x r.current, .punct 0x3A]) ∧
      r.isTarget = false
  | .objAfter => InObject r.options ∧ ∃ ms, ms ≠ [] ∧ Members r.options r.found ms ∧ ks = objPre ms
  | .arrOpen => Head r ks
  | .arrNext => ∃ hd es, Head r hd ∧ es ≠ [] ∧ ks = hd ++ elemsTok es ++ [.punct 0x2C]
  | .elem _ => ∃ hd es, Head r hd ∧ ks = hd ++ arrStart es
  | .arrAfter => ∃ hd es, Head r hd ∧ es ≠ [] ∧ ks = hd ++ elemsTok es
  | .after =>
    match r.options.target with
    | .root => ∃ es, ks = .punct 0x5B :: elemsTok es ++ [.punct 0x5D]
    | .member _ => r.found = true ∧ ∃ ms, Members r.options r.found ms ∧ ks = objPre ms ++ [.punct 0x7D]

/-- Where a name, an element or another member starts, else the position of the reader. -/
@[expose] def mid (r : ArrayReader) : Nat := if r.phase.rank = 1 then r.bufStart else r.pos

/-- The scan `sc` is that of the bytes `x` of a value, so far: the reference scan from the first byte of `x` takes all the others
without stopping, and ends in `sc`, as far as `scan` reads it. -/
@[expose] def ScanOf (x : ByteArray) (sc : Scan) : Prop :=
  ∃ h : 0 < x.size, (scanRef x x.size (firstScan x[0]).norm 1).stop = .more ∧
    sc.norm = (firstScan x[0]).norm.carry (scanRef x x.size (firstScan x[0]).norm 1)

/-- The reader `r` has read `t` up to `r.pos`: the byte order mark, the tokens `ts`, the whitespace `w`, and in a name, an
element or another member, its bytes so far. -/
structure Trace [FromJson α] (o : StreamOptions) (t : ByteArray) (r : ArrayReader) (ts : List (ByteArray × Tok α))
    (w : ByteArray) : Prop where
  options : r.options = o
  shape : Shape r (ts.map (·.2))
  ws : ∀ p ∈ ts, AllWs p.1
  ws_end : AllWs w
  valid : ∀ p ∈ ts, p.2.Valid o
  count : r.count = (elemsOf (ts.map (·.2))).length
  others : (r.others, r.seen) = keepOthers o.read.repeatedNames (pairsOf (ts.map (·.2)))
  bom : r.bomBytes = 0 ∨ (r.bomBytes = 3 ∧ o.read.skipBom = true ∧
    ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)
  text : r.phase.isBom = false → t.extract 0 (mid r) = t.extract 0 r.bomBytes ++ render ts ++ w
  inBom : ∀ rest, r.phase = .bom rest → o.read.skipBom = true ∧ r.bomBytes = 0 ∧ ts = [] ∧
    ∃ h : 0 < t.size, t[0] = 0xEF ∧ (rest = 1 → ∃ h : 1 < t.size, t[1] = 0xBB)
  first : r.phase.rank = 1 → ∃ h : 0 < r.buf.size, isWs r.buf[0] = false
  last : ∀ sc, (r.phase = .elem sc ∨ r.phase = .other sc) → sc.scalar = true → LastOk r.buf
  scalar : ∀ sc, r.phase = .elem sc → sc.scalar = true →
    (sc.depth = 0 ∧ NumStart r.buf) ∨ (sc.depth ≠ 0 ∧ LitPart r.buf sc.depth)
  depth : r.phase ≠ .start → r.phase.isBom = false → tooDeep o 1 = false
  depthArr : Tok.punct 0x5B ∈ ts.map (·.2) → tooDeep o (outer o) = false
  distinct : o.read.repeatedNames = .reject → (otherNames (ts.map (·.2))).Nodup ∧
    ∀ sc, (r.phase = .colon ∨ r.phase = .value ∨ r.phase = .other sc) → r.current ∉ otherNames (ts.map (·.2))
  scanOf : ∀ sc, (r.phase = .elem sc ∨ r.phase = .other sc) → ScanOf r.buf sc
  nameOf : ∀ esc, r.phase = .name esc → ScanOf r.buf ⟨0, 0, true, esc, false⟩
  pend : r.phase.rank = 0 → w = ByteArray.empty → ∀ ts' w' x,
    ((∃ v, ts = ts' ++ [(w', .elem x v)]) ∨ ∃ n v, ts = ts' ++ [(w', .other x n v)]) → NumStart x →
    ∃ b, t[r.pos]? = some b ∧ isScalarByte b = false

/-! ## Lists of tokens -/

theorem render_append (ts us : List (ByteArray × Tok α)) : render (ts ++ us) = render ts ++ render us := by
  induction ts with
  | nil => simp only [List.nil_append, render, ByteArray.empty_append]
  | cons p ts ih => obtain ⟨w, k⟩ := p; simp only [List.cons_append, render, ih, ByteArray.append_assoc]

theorem elemsOf_append (ks ks' : List (Tok α)) : elemsOf (ks ++ ks') = elemsOf ks ++ elemsOf ks' := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp only [List.cons_append, elemsOf, ih]

theorem pairsOf_append (ks ks' : List (Tok α)) : pairsOf (ks ++ ks') = pairsOf ks ++ pairsOf ks' := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp only [List.cons_append, pairsOf, ih]

theorem joinSep_snoc {ls : List (List (Tok α))} (h : ls ≠ []) (l : List (Tok α)) :
    joinSep (ls ++ [l]) = joinSep ls ++ .punct 0x2C :: l := by
  cases ls with
  | nil => exact absurd rfl h
  | cons l0 ls => simp only [List.cons_append, joinSep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]

theorem arrStart_snoc (es : List (ByteArray × α)) (x : ByteArray) (v : α) :
    arrStart es ++ [.elem x v] = elemsTok (es ++ [(x, v)]) := by
  unfold arrStart elemsTok
  by_cases h : es = []
  · subst h; rfl
  · simp only [h, ↓reduceIte, List.map_append, List.map_singleton]
    rw [joinSep_snoc (by simpa using h), List.append_assoc]
    rfl

theorem objStart_snoc (ms : List (Member α)) (m : Member α) : objStart ms ++ m.toks = objPre (ms ++ [m]) := by
  unfold objStart objPre
  by_cases h : ms = []
  · subst h; simp only [↓reduceIte, List.nil_append, List.map_singleton, joinSep, List.flatMap_nil, List.append_nil,
      List.singleton_append]
  · simp only [h, ↓reduceIte, List.map_append, List.map_singleton]
    rw [joinSep_snoc (by simpa using h)]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

theorem elemsOf_elemsTok (es : List (ByteArray × α)) : elemsOf (elemsTok es) = es := by
  unfold elemsTok
  cases es with
  | nil => rfl
  | cons e es =>
    simp only [List.map_cons, joinSep, List.singleton_append]
    induction es generalizing e with
    | nil => rfl
    | cons e' es ih =>
      simp only [List.map_cons, List.flatMap_cons, elemsOf, List.cons_append, List.nil_append] at ih ⊢
      rw [ih e']

theorem pairsOf_elemsTok (es : List (ByteArray × α)) : pairsOf (elemsTok es) = [] := by
  unfold elemsTok
  cases es with
  | nil => rfl
  | cons e es =>
    simp only [List.map_cons, joinSep, List.singleton_append]
    induction es generalizing e with
    | nil => rfl
    | cons e' es ih =>
      simp only [List.map_cons, List.flatMap_cons, pairsOf, List.cons_append, List.nil_append] at ih ⊢
      rw [ih e']

theorem keepOthers_snoc (rule : RepeatedNames) (ps : List (String × Json)) (n : String) (v : Json) :
    keepOthers rule (ps ++ [(n, v)]) = keepOther rule (keepOthers rule ps).1 (keepOthers rule ps).2 n v := by
  simp only [keepOthers, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `keepOther` adds the name to the names seen. -/
theorem keepOther_seen (rule : RepeatedNames) (os : Array (Option (String × Json))) (s : Std.TreeMap String Nat)
    (n m : String) (v : Json) : (keepOther rule os s n v).2.contains m = (s.contains m || n == m) := by
  unfold keepOther
  have hc : (compare n m == Ordering.eq) = (n == m) := by
    cases h : (n == m) <;> simp_all
  cases rule <;> cases hg : s.get? n <;> simp only [Std.TreeMap.contains_insert, hc, Bool.or_comm]
  cases h : (n == m)
  · simp
  · have : n = m := by simpa using h
    subst this
    rw [← Std.TreeMap.isSome_getElem?_eq_contains, ← Std.TreeMap.get?_eq_getElem?, hg]
    rfl

/-- The names seen by the reader are those of the other members. -/
theorem keepOthers_seen (rule : RepeatedNames) (ps : List (String × Json)) (m : String) :
    (keepOthers rule ps).2.contains m = true ↔ m ∈ ps.map (·.1) := by
  suffices ∀ a : Array (Option (String × Json)) × Std.TreeMap String Nat,
      (ps.foldl (fun acc p => keepOther rule acc.1 acc.2 p.1 p.2) a).2.contains m = true ↔
        a.2.contains m = true ∨ m ∈ ps.map (·.1) by
    rw [keepOthers, this]
    simp only [Std.TreeMap.contains_emptyc, Bool.false_eq_true, false_or]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro a
    rw [List.foldl_cons, ih, keepOther_seen]
    simp only [Bool.or_eq_true, beq_iff_eq, List.map_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h.symm)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h.symm)
      · exact .inr h

theorem members_snoc_other {o : StreamOptions} {found : Bool} {ms : List (Member α)} (h : Members o found ms)
    {x y : ByteArray} {n : String} {v : Json} (hn : isTargetName o n = false) :
    Members o found (ms ++ [.other x n y v]) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.1 m hm
    · rw [List.mem_singleton.1 hm]; exact hn
  · rw [List.countP_append, h.2]; simp [Member.isTarget]

theorem members_snoc_target {o : StreamOptions} {ms : List (Member α)} (h : Members o false ms) {x : ByteArray} {n : String}
    {es : List (ByteArray × α)} (hn : isTargetName o n = true) : Members o true (ms ++ [.target x n es]) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.1 m hm
    · rw [List.mem_singleton.1 hm]; exact hn
  · rw [List.countP_append, h.2]; simp [Member.isTarget]

/-- The other member, with its name, or nothing for the member with the array. -/
@[expose] def Member.pairs : Member α → List (String × Json)
  | .other _ n _ v => [(n, v)]
  | .target .. => []

/-- The name of a member. -/
@[expose] def Member.name : Member α → String
  | .other _ n _ _ | .target _ n _ => n

theorem names_pairs {ms : List (Member α)} (h : ∀ m ∈ ms, m.isTarget = false) :
    (ms.flatMap Member.pairs).map (·.1) = ms.map Member.name := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (List.mem_cons_self ..)
    have := ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    cases m with
    | other => simp only [List.flatMap_cons, Member.pairs, List.map_cons, this, Member.name,
        List.singleton_append]
    | target => cases hm

theorem elemsOf_joinSep (ls : List (List (Tok α))) : elemsOf (joinSep ls) = ls.flatMap elemsOf := by
  cases ls with
  | nil => rfl
  | cons l ls =>
    simp only [joinSep, elemsOf_append, List.flatMap_cons]
    congr 1
    induction ls with
    | nil => rfl
    | cons l' ls ih => simp only [List.flatMap_cons, elemsOf_append, elemsOf, ih]

theorem pairsOf_joinSep (ls : List (List (Tok α))) : pairsOf (joinSep ls) = ls.flatMap pairsOf := by
  cases ls with
  | nil => rfl
  | cons l ls =>
    simp only [joinSep, pairsOf_append, List.flatMap_cons]
    congr 1
    induction ls with
    | nil => rfl
    | cons l' ls ih => simp only [List.flatMap_cons, pairsOf_append, pairsOf, ih]

theorem mem_joinSep {ls : List (List (Tok α))} {l : List (Tok α)} (hl : l ∈ ls) {k : Tok α} (hk : k ∈ l) :
    k ∈ joinSep ls := by
  cases ls with
  | nil => cases hl
  | cons l0 ls =>
    simp only [joinSep, List.mem_append, List.mem_flatMap, List.mem_cons]
    rcases List.mem_cons.1 hl with rfl | hl
    · exact .inl hk
    · exact .inr ⟨l, hl, .inr hk⟩

theorem mem_elemsOf {ks : List (Tok α)} {e : ByteArray × α} (h : e ∈ elemsOf ks) : Tok.elem e.1 e.2 ∈ ks := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    cases k with
    | elem x v =>
      simp only [elemsOf, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact .inl rfl
      · exact .inr (ih h)
    | _ => simp only [elemsOf] at h; exact List.mem_cons_of_mem _ (ih h)

theorem mem_elemsTok {es : List (ByteArray × α)} {e : ByteArray × α} (h : e ∈ es) : Tok.elem e.1 e.2 ∈ elemsTok es :=
  mem_joinSep (List.mem_map.2 ⟨e, h, rfl⟩) (List.mem_singleton_self _)

theorem elemsOf_toks (m : Member α) :
    elemsOf m.toks = match m with | .other .. => [] | .target _ _ es => es := by
  cases m with
  | other => rfl
  | target x n es => simp only [Member.toks, elemsOf_append, elemsOf_elemsTok, elemsOf, List.append_nil, List.nil_append]

theorem pairsOf_toks (m : Member α) : pairsOf m.toks = m.pairs := by
  cases m with
  | other => rfl
  | target x n es => simp only [Member.toks, Member.pairs, pairsOf_append, pairsOf_elemsTok, pairsOf, List.append_nil]

theorem elemsOf_others {ms : List (Member α)} (h : ∀ m ∈ ms, m.isTarget = false) :
    (ms.map Member.toks).flatMap elemsOf = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (List.mem_cons_self ..)
    cases m with
    | other =>
      have := ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
      simpa only [List.map_cons, List.flatMap_cons, elemsOf_toks, List.nil_append] using this
    | target => cases hm

theorem countP_eq_one {γ : Type} {p : γ → Bool} {l : List γ} (h : l.countP p = 1) :
    ∃ a b c, l = a ++ b :: c ∧ p b = true ∧ (∀ x ∈ a, p x = false) ∧ (∀ x ∈ c, p x = false) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.countP_cons] at h
    by_cases hy : p y = true
    · simp only [hy, ↓reduceIte] at h
      have h0 : l.countP p = 0 := by omega
      refine ⟨[], y, l, rfl, hy, fun x hx => ?_, fun x hx => ?_⟩
      · cases hx
      · simpa using List.countP_eq_zero.1 h0 x hx
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨a, b, c, rfl, hb, ha, hc⟩ := ih h
      refine ⟨y :: a, b, c, rfl, hb, fun x hx => ?_, hc⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hy
      · exact ha x hx

/-! ## Bytes -/

theorem isWs_of_isStart {b : UInt8} (h : isStart b = true) : isWs b = false := by
  revert h; revert b; decide

theorem isWs_of_isScalarByte {b : UInt8} (h : isScalarByte b = true) : isWs b = false := by
  revert h; revert b; decide

theorem allWs_push {w : ByteArray} (hw : AllWs w) {b : UInt8} (hb : isWs b = true) : AllWs (w ++ ByteArray.empty.push b) := by
  intro k hk
  rw [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty] at hk
  by_cases h : k < w.size
  · rw [ByteArray.getElem_append_left h]; exact hw k h
  · rw [ByteArray.getElem_append_right (by omega)]
    have : k - w.size = 0 := by omega
    simp only [this]; exact hb

theorem allWs_empty : AllWs ByteArray.empty := fun k hk => by simp at hk

theorem extract_succ {t : ByteArray} {p : Nat} (h : p < t.size) :
    t.extract 0 (p + 1) = t.extract 0 p ++ ByteArray.empty.push t[p] := by
  rw [← extract_one h, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega)]

theorem tight_of {x : ByteArray} (h1 : ∃ h : 0 < x.size, isWs x[0] = false) (h2 : LastOk x) : Tight x := by
  obtain ⟨h, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  exact ⟨h, h1, h2⟩

theorem first_append {x : ByteArray} (y : ByteArray) (h : ∃ h : 0 < x.size, isWs x[0] = false) :
    ∃ h : 0 < (x ++ y).size, isWs (x ++ y)[0] = false := by
  obtain ⟨h, h1⟩ := h
  exact ⟨by rw [ByteArray.size_append]; omega, by rw [ByteArray.getElem_append_left h]; exact h1⟩

theorem lastOk_append_empty {x a : ByteArray} {i j : Nat} (hij : j ≤ i) (h : LastOk x) : LastOk (x ++ a.extract i j) := by
  rw [ByteArray.extract_eq_empty_iff.2 (by omega), ByteArray.append_empty]; exact h

theorem lastOk_append_extract (x : ByteArray) {a : ByteArray} {i k : Nat} (hik : i ≤ k) (hk : k < a.size)
    (h : isWs a[k] = false) : LastOk (x ++ a.extract i (k + 1)) := by
  have hs : (x ++ a.extract i (k + 1)).size = x.size + (k + 1 - i) := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  refine ⟨by omega, ?_⟩
  have e : (x ++ a.extract i (k + 1))[(x ++ a.extract i (k + 1)).size - 1]'(by omega) = a[k] := by
    rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]
    congr 1; omega
  rw [e]; exact h

/-! ## The end of an element -/

theorem scanStep_go_byte {s s' : Scan} {b : UInt8} (hk : s.scalar = true) (h : scanStep s b = .go s') :
    isScalarByte b = true := by
  unfold scanStep at h
  simp only [hk, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hb; simpa using hb

theorem scanStep_stop_byte {s s' : Scan} {b : UInt8} {st : Stop} (hk : s.scalar = true)
    (h : scanStep s b = .stop 1 st s') : isScalarByte b = true := by
  unfold scanStep at h
  simp only [hk, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hb; simpa using hb

theorem scanStep_stop_str {s s' : Scan} {b : UInt8} {n : Nat} {st : Stop} (hk : s.scalar = false)
    (h : scanStep s b = .stop n st s') : n = 1 ∧ isWs b = false := by
  unfold scanStep at h
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals cases h
  all_goals first
    | (subst ‹b = 34›; exact ⟨rfl, rfl⟩)
    | (have hb := ‹(decide (b = 93) || decide (b = 125)) = true›
       simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
       rcases hb with rfl | rfl <;> exact ⟨rfl, rfl⟩)

/-- The bytes of a number or a literal that a scan takes are not whitespace. -/
theorem scanRef_scalar_ws {a : ByteArray} (e : Nat) {s : Scan} (i : Nat) (hk : s.scalar = true) :
    ∀ k (h : k < a.size), i ≤ k → k < (scanRef a e s i).i → isWs a[k] = false := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    intro k hk' h1 h2
    by_cases hki : k = i
    · subst hki; exact isWs_of_isScalarByte (scanStep_go_byte hk hs)
    · exact ih ((scanStep_scalar hs).trans hk) k hk' (by omega) h2
  | case2 s i h n st s' hs =>
    intro k hk' h1 h2
    simp only [Scan.out] at h2
    have := scanStep_stop_le hs
    obtain rfl : n = 1 := by omega
    obtain rfl : k = i := by omega
    exact isWs_of_isScalarByte (scanStep_stop_byte hk hs)
  | case3 s i h => intro k _ h1 h2; simp only [Scan.out] at h2; omega

/-- A scan of a string, an array or an object that has stopped took at least one byte, and the last is not whitespace. -/
theorem scanRef_str_last {a : ByteArray} (e : Nat) {s : Scan} (i : Nat) (hk : s.scalar = false)
    (hm : (scanRef a e s i).stop ≠ .more) :
    ∃ k, (scanRef a e s i).i = k + 1 ∧ i ≤ k ∧ ∃ h : k < a.size, isWs a[k] = false := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    obtain ⟨k, h1, h2, h3⟩ := ih ((scanStep_scalar hs).trans hk) hm
    exact ⟨k, h1, by omega, h3⟩
  | case2 s i h n st s' hs =>
    obtain ⟨rfl, hb⟩ := scanStep_stop_str hk hs
    exact ⟨i, rfl, Nat.le_refl _, h.2, hb⟩
  | case3 s i h => simp [Scan.out] at hm

/-- The bytes that a scan adds to `buf` end with a byte that is not whitespace, if the value has ended, or if it is a number or a
literal whose bytes so far do. -/
theorem lastOk_scan {buf a : ByteArray} (ha : a.size < USize.size) {e i : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e)
    (hv : sc.Valid) (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size)
    (hc : (scan a e sc i).stop ≠ .more ∨ sc.scalar = true) (hb : sc.scalar = true → LastOk buf) :
    LastOk (buf ++ a.extract i (max (scan a e sc i).i i)) := by
  rw [scan_eq ha he hi hv hd] at hc ⊢
  cases hk : sc.scalar
  · have hn : sc.norm.scalar = false := by rw [norm_scalar]; exact hk
    rcases hc with hc | hc
    · obtain ⟨k, h1, h2, h3, h4⟩ := scanRef_str_last e i hn hc
      rw [h1, Nat.max_eq_left (by omega)]
      exact lastOk_append_extract buf h2 h3 h4
    · rw [hk] at hc; cases hc
  · have hn : sc.norm.scalar = true := by rw [norm_scalar]; exact hk
    have hw := scanRef_scalar_ws (a := a) e i hn
    have hle := scanRef_le (a := a) e sc.norm (i := i) (by omega)
    generalize scanRef a e sc.norm i = x at hw hle
    by_cases hx : i < x.i
    · obtain ⟨k, hk1⟩ : ∃ k, x.i = k + 1 := ⟨x.i - 1, by omega⟩
      rw [hk1] at hw hle hx ⊢
      rw [Nat.max_eq_left (by omega)]
      exact lastOk_append_extract buf (by omega) (by omega) (hw k (by omega) (by omega) (by omega))
    · exact lastOk_append_empty (by omega) (hb hk)

/-! ## The scan of the bytes so far -/

theorem scanOf_one {b : UInt8} {sc : Scan} (h : sc.norm = (firstScan b).norm) : ScanOf (ByteArray.empty.push b) sc := by
  have e : (ByteArray.empty.push b)[0]'(by simp [ByteArray.size_push]) = b := rfl
  have hz : (ByteArray.empty.push b).size = 1 := by simp only [ByteArray.size_push, ByteArray.size_empty, Nat.zero_add]
  refine ⟨by omega, ?_, ?_⟩
  · rw [scanRef_end (by omega)]; rfl
  · rw [scanRef_end (by omega), e, carry_out]; exact h

theorem scanRef_ge {a : ByteArray} (e : Nat) (s : Scan) (i : Nat) : i ≤ (scanRef a e s i).i := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih => omega
  | case2 s i h n st s' hs => simp only [Scan.out]; omega
  | case3 s i h => exact Nat.le_refl _

/-- The bytes `y` after those of a value so far, scanned from where its scan is, without stopping. -/
theorem scanOf_append {x y : ByteArray} {sc : Scan} (h : ScanOf x sc) (hy : 0 < y.size)
    (hm : (scanRef y y.size sc.norm 0).stop = .more) {sc' : Scan}
    (hsc' : sc'.norm = (sc.carry (scanRef y y.size sc.norm 0)).norm) : ScanOf (x ++ y) sc' := by
  obtain ⟨h0, hR, hs⟩ := h
  have hx0 : (x ++ y)[0]'(by rw [ByteArray.size_append]; omega) = x[0] := ByteArray.getElem_append_left h0
  have hf0n : (firstScan x[0]).norm.norm = (firstScan x[0]).norm := norm_norm _
  have hf0v : (firstScan x[0]).norm.Valid := norm_valid (firstScan_valid _)
  obtain ⟨hn1, hv1⟩ := scanRef_carry hf0n hf0v hR
  rw [← hs] at hn1 hv1
  have hsz : (x ++ y).size = x.size + y.size := ByteArray.size_append
  have e1 : scanRef (x ++ y) (x ++ y).size (firstScan x[0]).norm 1 =
      (scanRef y y.size sc.norm 0).shift x.size := by
    rw [scanRef_append (a := x) y _ _ (by omega)]
    have e0 : scanRef x (x ++ y).size (firstScan x[0]).norm 1 = scanRef x x.size (firstScan x[0]).norm 1 := by
      rw [← scanRef_min (a := x) (x ++ y).size, Nat.min_eq_left (by omega)]
    rw [e0, ite_eq_left (show _ ∧ x.size < (x ++ y).size from ⟨hR, by omega⟩), ← hs,
      show (x ++ y).size - x.size = y.size by omega]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx0, e1]; exact hm
  · rw [hx0, e1, hsc']
    obtain ⟨hn2, -⟩ := scanRef_carry hn1 hv1 hm
    rw [← carry_norm, hn2]
    show sc.norm.carry (scanRef y y.size sc.norm 0) = _
    generalize scanRef y y.size sc.norm 0 = S
    rw [hs]; rfl

theorem scanStep_num {s : Scan} (hk : s.scalar = true) (h0 : s.depth = 0) (b : UInt8) :
    scanStep s b = if isScalarByte b then .go s else .stop 0 .closed s := by
  unfold scanStep; simp only [hk, h0, ↓reduceIte]; cases isScalarByte b <;> simp

theorem scanRef_num_depth {a : ByteArray} (e : Nat) {s : Scan} (i : Nat) (hk : s.scalar = true) (h0 : s.depth = 0) :
    (scanRef a e s i).depth = 0 := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    rw [scanStep_num hk h0] at hs
    split at hs
    · cases hs; exact ih hk h0
    · cases hs
  | case2 s i h n st s' hs =>
    rw [scanStep_num hk h0] at hs
    split at hs <;> (cases hs; try exact h0)
  | case3 s i h => exact h0

/-- A number ends at a byte that cannot stand in it. -/
theorem scanRef_num_closed {a : ByteArray} (e : Nat) {s : Scan} (i : Nat) (hk : s.scalar = true) (h0 : s.depth = 0)
    (hm : (scanRef a e s i).stop ≠ .more) : ∃ b, a[(scanRef a e s i).i]? = some b ∧ isScalarByte b = false := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    rw [scanStep_num hk h0] at hs
    split at hs
    · cases hs; exact ih hk h0 hm
    · cases hs
  | case2 s i h n st s' hs =>
    rw [scanStep_num hk h0] at hs
    split at hs
    · cases hs
    · rename_i hb
      cases hs
      refine ⟨a[i]'h.2, ?_, by simpa using hb⟩
      simp only [Scan.out, Nat.add_zero]
      exact getElem?_pos a i h.2
  | case3 s i h => simp [Scan.out] at hm

theorem firstScan_num : ∀ b : UInt8, (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39)) →
    (firstScan b).scalar = true ∧ (firstScan b).depth = 0 := by
  decide

theorem scanOf_num {x : ByteArray} {sc : Scan} (h : ScanOf x sc) (hn : NumStart x) :
    sc.norm.scalar = true ∧ sc.norm.depth = 0 := by
  obtain ⟨h0, -, hs⟩ := h
  obtain ⟨h0', hb⟩ := hn
  obtain ⟨k1, k2⟩ := firstScan_num _ hb
  rw [hs]
  have hk : (firstScan x[0]).norm.scalar = true := by rw [norm_scalar]; exact k1
  have hd : (firstScan x[0]).norm.depth = 0 := by rw [norm_depth]; exact k2
  exact ⟨hk, scanRef_num_depth _ _ hk hd⟩

theorem numStart_left {x y : ByteArray} (h : NumStart (x ++ y)) (hx : 0 < x.size) : NumStart x := by
  obtain ⟨_, h1⟩ := h
  exact ⟨hx, by rw [ByteArray.getElem_append_left hx] at h1; exact h1⟩

theorem extract_split (t : ByteArray) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    t.extract i j ++ t.extract j k = t.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

theorem extract_whole (t : ByteArray) {k : Nat} (hk : k ≤ t.size) : t.extract 0 k ++ t.extract k t.size = t := by
  rw [extract_split t (Nat.zero_le _) hk, ByteArray.extract_zero_size]

/-- The reference scan of `a` from `i` to its end is that of the bytes from `i`. -/
theorem scanRef_from {a : ByteArray} {i : Nat} (hi : i ≤ a.size) (s : Scan) :
    scanRef a a.size s i = (scanRef (a.extract i a.size) (a.extract i a.size).size s 0).shift i := by
  have hA : (a.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
  have hY : (a.extract i a.size).size = a.size - i := by rw [ByteArray.size_extract]; omega
  have := scanRef_append_right (a := a.extract 0 i) (a.extract i a.size) (a.size - i) s 0
  rw [extract_whole a hi, hA, Nat.add_zero, show i + (a.size - i) = a.size by omega] at this
  rw [this, hY]

/-- The bytes that the scan of an element or another member takes up to the end of the piece, without stopping. -/
theorem scanOf_more {a buf : ByteArray} (ha : a.size < USize.size) {E i : Nat} {sc : Scan} {sO : ScanOut}
    (h : ScanOf buf sc) (hi : i < a.size) (hiE : i ≤ E) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size)
    (hA : scan a (min a.size E) sc i = sO) (hm : sO.stop = .more) (hj : max sO.i i = a.size) :
    ScanOf (buf ++ a.extract i a.size) (sc.carry sO) := by
  rw [scan_eq_min ha hiE (by omega) hv hd] at hA
  have hmore := scanRef_more (a := a) hiE (by omega) (by rw [hA]; exact hm)
  rw [hA] at hmore
  have hEa : a.size ≤ E := by omega
  rw [← scanRef_min, Nat.min_eq_left hEa, scanRef_from (Nat.le_of_lt hi)] at hA
  subst hA
  exact scanOf_append h (by rw [ByteArray.size_extract]; omega) hm rfl

theorem norm_str (esc : Bool) : (⟨0, 0, true, esc, false⟩ : Scan).norm = ⟨0, 0, true, esc, false⟩ := by
  simp [Scan.norm]

/-- The bytes of a name that `strScan` takes up to the end of the piece, without its end. -/
theorem nameOf_more {a buf : ByteArray} (ha : a.size < USize.size) {E i : Nat} {esc escA : Bool} {u : USize}
    (h : ScanOf buf ⟨0, 0, true, esc, false⟩) (hi : i < a.size) (hiE : i < E)
    (hA : strScan a (min a.size E).toUSize i.toUSize esc = (u, escA, false)) (hj : max u.toNat (i + 1) = a.size) :
    ScanOf (buf ++ a.extract i a.size) ⟨0, 0, true, escA, false⟩ := by
  have hE : (min a.size E).toUSize.toNat = min a.size E := toNat_toUSize (by omega)
  have hI : i.toUSize.toNat = i := toNat_toUSize (by omega)
  have hc := strRef_cases ha (min a.size E).toUSize i.toUSize esc
  rw [strScan_ref ha] at hA
  rw [hE, hI] at hA hc
  simp only [Prod.mk.injEq] at hA
  obtain ⟨hu, hesc, hcl⟩ := hA
  rcases hc with hc | ⟨hc, hm⟩
  · rw [hc] at hcl; simp at hcl
  have hmore := scanRef_more (a := a) (e := min a.size E) (s := ⟨0, 0, true, esc, false⟩) (i := i)
    (by omega) (by omega) hm
  have hle := scanRef_le (a := a) (min a.size E) ⟨0, 0, true, esc, false⟩ (i := i) (by omega)
  have hu' : u.toNat = (scanRef a (min a.size E) ⟨0, 0, true, esc, false⟩ i).i := by
    rw [← hu, toNat_toUSize (by omega)]
  have hEa : a.size ≤ E := by omega
  rw [Nat.min_eq_left hEa, scanRef_from (Nat.le_of_lt hi)] at hc hm hesc
  refine scanOf_append h (by rw [ByteArray.size_extract]; omega) (by rw [norm_str]; exact hm) ?_
  rw [norm_str, norm_str]
  have e : (⟨0, 0, true, esc, false⟩ : Scan).carry
      (scanRef (a.extract i a.size) (a.extract i a.size).size ⟨0, 0, true, esc, false⟩ 0) =
      (⟨0, 0, true, esc, false⟩ : Scan).carry
      ((scanRef (a.extract i a.size) (a.extract i a.size).size ⟨0, 0, true, esc, false⟩ 0).shift i) := rfl
  rw [e, hc, ← hesc]; rfl

theorem named_eq {r r'' : ArrayReader} {at' : Unit → Position} {n : String} (h : r.named at' n = .ok r'') :
    (isTargetName r.options n && r.found) = false ∧
      (r.options.read.repeatedNames = .reject → r.seen.contains n = false) ∧
      r'' = { r with
        phase := .colon
        isTarget := isTargetName r.options n
        found := r.found || isTargetName r.options n
        current := n
        buf := .empty } := by
  unfold named at h
  dsimp only at h
  cases htg : r.options.target <;> simp only [htg] at h <;> simp only [isTargetName, htg]
  all_goals repeat' split at h
  all_goals first | (cases h; done) | (simp only [Except.ok.injEq] at h; subst h)
  all_goals exact ⟨by simp_all, fun hr => by
    rename_i hh; exact Bool.eq_false_iff.2 fun hc => hh (by simp [hr, hc]), rfl⟩

theorem mid_rank0 {r : ArrayReader} (h : r.phase.rank = 0) : mid r = r.pos := by unfold mid; rw [h]; rfl

theorem mid_rank1 {r : ArrayReader} (h : r.phase.rank = 1) : mid r = r.bufStart := by unfold mid; rw [h]; rfl

theorem members_nil (o : StreamOptions) : Members o false ([] : List (Member α)) := ⟨fun _ h => (by cases h), rfl⟩

theorem head_congr {r r' : ArrayReader} {hd : List (Tok α)} (ho : r'.options = r.options) (hf : r'.found = r.found)
    (h : Head r hd) : Head r' hd := by
  unfold Head at h ⊢; rw [ho, hf]; exact h

/-- The end of the array: `]` after the elements. -/
theorem shape_close {r r' : ArrayReader} {hd : List (Tok α)} {es : List (ByteArray × α)} (h : Head r hd)
    (hp : r'.phase = afterArray r.options) (ho : r'.options = r.options) (hf : r'.found = r.found) :
    Shape r' (hd ++ elemsTok es ++ [.punct 0x5D]) := by
  unfold Head at h
  unfold Shape afterArray at *
  rw [hp, ho, hf]
  cases ht : r.options.target with
  | root =>
    simp only [ht] at h ⊢
    exact ⟨es, by rw [h]; rfl⟩
  | member tn =>
    simp only [ht] at h ⊢
    obtain ⟨hfd, ms, x, n, hms, hn, rfl⟩ := h
    refine ⟨by simp [InObject, ht], ms ++ [.target x n es], by simp, ?_, ?_⟩
    · rw [hfd]; exact members_snoc_target hms hn
    · rw [← objStart_snoc]; simp only [Member.toks, List.append_assoc, List.cons_append, List.nil_append]

theorem objStart_head (ms : List (Member α)) : ∃ ks', objStart ms = .punct 0x7B :: ks' := by
  unfold objStart
  split
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

theorem head_head {r : ArrayReader} {hd : List (Tok α)} (h : Head r hd) :
    ∃ b hd', hd = .punct b :: hd' ∧ (b = 0x5B ∨ b = 0x7B) := by
  unfold Head at h
  split at h
  · exact ⟨_, _, h, .inl rfl⟩
  · obtain ⟨-, ms, x, n, -, -, rfl⟩ := h
    obtain ⟨ks', e⟩ := objStart_head ms
    exact ⟨0x7B, ks' ++ _, by rw [e]; rfl, .inr rfl⟩

/-- The tokens are none, before the text, or start with `[` or `{`. -/
theorem shape_head {r : ArrayReader} {ks : List (Tok α)} (h : Shape r ks) :
    (ks = [] ∧ (r.phase = .start ∨ ∃ rest, r.phase = .bom rest)) ∨
      ∃ b ks', ks = .punct b :: ks' ∧ (b = 0x5B ∨ b = 0x7B) := by
  unfold Shape at h
  cases hph : r.phase <;> simp only [hph] at h
  case start => exact .inl ⟨h.1, .inl rfl⟩
  case bom rest => exact .inl ⟨h.1, .inr ⟨_, rfl⟩⟩
  case colon | value =>
    obtain ⟨-, -, ms, x, -, rfl⟩ := h
    obtain ⟨ks', e⟩ := objStart_head ms
    exact .inr ⟨_, _, by rw [e]; rfl, .inr rfl⟩
  case other =>
    obtain ⟨⟨-, -, ms, x, -, rfl⟩, -⟩ := h
    obtain ⟨ks', e⟩ := objStart_head ms
    exact .inr ⟨_, _, by rw [e]; rfl, .inr rfl⟩
  case objAfter =>
    obtain ⟨-, ms, -, -, rfl⟩ := h
    exact .inr ⟨_, _, rfl, .inr rfl⟩
  case arrOpen =>
    obtain ⟨b, hd', rfl, hb⟩ := head_head h
    exact .inr ⟨b, hd', rfl, hb⟩
  case arrNext | arrAfter =>
    obtain ⟨hd, es, hh, -, rfl⟩ := h
    obtain ⟨b, hd', rfl, hb⟩ := head_head hh
    exact .inr ⟨b, _, rfl, hb⟩
  case elem =>
    obtain ⟨hd, es, hh, rfl⟩ := h
    obtain ⟨b, hd', rfl, hb⟩ := head_head hh
    exact .inr ⟨b, _, rfl, hb⟩
  case after =>
    split at h
    · obtain ⟨es, rfl⟩ := h
      exact .inr ⟨_, _, rfl, .inl rfl⟩
    · obtain ⟨-, ms, -, rfl⟩ := h
      exact .inr ⟨_, _, rfl, .inr rfl⟩
  all_goals
    obtain ⟨-, ms, -, rfl⟩ := (show InObject r.options ∧ ∃ ms, Members r.options r.found ms ∧ ks = objStart ms by
      first | exact h.1 | exact h)
    obtain ⟨ks', e⟩ := objStart_head ms
    exact .inr ⟨_, _, e, .inr rfl⟩

theorem byte0_eq {t X : ByteArray} {m : Nat} (h : t.extract 0 m = X) (hX : 0 < X.size) :
    ∃ h0 : 0 < t.size, t[0] = X[0] := by
  subst h
  have h0 : 0 < t.size := by rw [ByteArray.size_extract] at hX; omega
  refine ⟨h0, ?_⟩
  rw [ByteArray.getElem_extract]

theorem byte0_ne {w0 R : ByteArray} {b c : UInt8} (hw : AllWs w0) (hb : b ≠ c) (hc : isWs c = false)
    (h : 0 < (w0 ++ ByteArray.empty.push b ++ R).size) : (w0 ++ ByteArray.empty.push b ++ R)[0] ≠ c := by
  have hs : 0 < (w0 ++ ByteArray.empty.push b).size := by simp
  rw [ByteArray.getElem_append_left hs]
  by_cases h0 : 0 < w0.size
  · rw [ByteArray.getElem_append_left h0]
    intro e
    have := hw 0 h0
    rw [e, hc] at this
    cases this
  · rw [ByteArray.getElem_append_right (by omega)]
    have : 0 - w0.size = 0 := by omega
    simp only [this]
    exact hb

section
variable [FromJson α] {o : StreamOptions} {t : ByteArray}

omit [FromJson α] in
theorem pairsOf_snoc_ne (ks : List (Tok α)) {k : Tok α} (hk : ∀ x n v, k ≠ .other x n v) :
    pairsOf (ks ++ [k]) = pairsOf ks := by
  rw [pairsOf_append]
  cases k with
  | other x n v => exact absurd rfl (hk x n v)
  | _ => simp only [pairsOf, List.append_nil]

omit [FromJson α] in
theorem snoc_eq {ts ts' : List (ByteArray × Tok α)} {p q : ByteArray × Tok α} (h : ts ++ [p] = ts' ++ [q]) : p = q := by
  have := (List.append_inj' h rfl).2; simpa using this

omit [FromJson α] in
theorem nil_ne_snoc {ts' : List (ByteArray × Tok α)} {q : ByteArray × Tok α} : [] ≠ ts' ++ [q] := by simp

/-- A byte of whitespace, outside a name, an element or another member. -/
theorem Trace.wsByte {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hk : r.phase.rank = 0) (hb : r.phase.isBom = false) (hpU : r.pos < t.size) (hws : isWs t[r.pos] = true)
    (hk' : r'.phase.rank = 0) (hb' : r'.phase.isBom = false) (hpos : r'.pos = r.pos + 1) (ho : r'.options = r.options)
    (hc : r'.count = r.count) (hot : r'.others = r.others) (hse : r'.seen = r.seen) (hbb : r'.bomBytes = r.bomBytes)
    (hph : r'.phase = r.phase) (hcu : r'.current = r.current)
    (hsh : Shape r' (ts.map (·.2))) : Trace o t r' ts (w ++ ByteArray.empty.push t[r.pos]) where
  options := ho ▸ ht.options
  shape := hsh
  ws := ht.ws
  ws_end := allWs_push ht.ws_end hws
  valid := ht.valid
  count := hc ▸ ht.count
  others := hot ▸ hse ▸ ht.others
  bom := hbb ▸ ht.bom
  text := fun _ => by
    have e := ht.text hb
    rw [mid_rank0 hk] at e
    rw [mid_rank0 hk', hpos, extract_succ hpU, e, hbb]
    simp only [ByteArray.append_assoc]
  inBom := fun rest h => by rw [h] at hb'; cases hb'
  first := fun h => by rw [hk'] at h; cases h
  last := fun sc h => by rcases h with h | h <;> rw [h] at hk' <;> cases hk'
  scalar := fun sc h => by rw [h] at hk'; cases hk'
  depth := fun h1 h2 => ht.depth (hph ▸ h1) (hph ▸ h2)
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => hcu ▸ (ht.distinct hr).2 sc (hph ▸ h)⟩
  scanOf := fun sc h => by rcases h with h | h <;> rw [h] at hk' <;> cases hk'
  nameOf := fun esc h => by rw [h] at hk'; cases hk'
  pend := fun _ hw => absurd (congrArg ByteArray.size hw) (by simp [ByteArray.size_push])

/-- A byte of punctuation, outside a name, an element or another member. -/
theorem Trace.punctByte {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hk : r.phase.rank = 0) (hb : r.phase.isBom = false) (hpU : r.pos < t.size)
    (hk' : r'.phase.rank = 0) (hb' : r'.phase.isBom = false) (hpos : r'.pos = r.pos + 1) (ho : r'.options = r.options)
    (hc : r'.count = r.count) (hot : r'.others = r.others) (hse : r'.seen = r.seen) (hbb : r'.bomBytes = r.bomBytes)
    (hsh : Shape r' (ts.map (·.2) ++ [.punct t[r.pos]])) (hd1 : tooDeep o 1 = false)
    (hdA : t[r.pos] = 0x5B → tooDeep o (outer o) = false)
    (hdis : o.read.repeatedNames = .reject → ∀ sc, (r'.phase = .colon ∨ r'.phase = .value ∨ r'.phase = .other sc) →
      r'.current ∉ otherNames (ts.map (·.2))) :
    Trace o t r' (ts ++ [(w, .punct t[r.pos])]) ByteArray.empty where
  options := ho ▸ ht.options
  shape := by rw [List.map_append]; exact hsh
  ws := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact ht.ws p hp
    · rw [List.mem_singleton.1 hp]; exact ht.ws_end
  ws_end := allWs_empty
  valid := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact ht.valid p hp
    · rw [List.mem_singleton.1 hp]; trivial
  count := by rw [hc, ht.count, List.map_append, elemsOf_append]; simp [elemsOf]
  others := by rw [hot, hse, ht.others, List.map_append, pairsOf_append]; simp [pairsOf]
  bom := hbb ▸ ht.bom
  text := fun _ => by
    have e := ht.text hb
    rw [mid_rank0 hk] at e
    rw [mid_rank0 hk', hpos, extract_succ hpU, e, hbb, render_append]
    simp only [render, Tok.bytes, ByteArray.append_empty, ByteArray.append_assoc]
  inBom := fun rest h => by rw [h] at hb'; cases hb'
  first := fun h => by rw [hk'] at h; cases h
  last := fun sc h => by rcases h with h | h <;> rw [h] at hk' <;> cases hk'
  scalar := fun sc h => by rw [h] at hk'; cases hk'
  depth := fun _ _ => hd1
  depthArr := fun h => by
    rw [List.map_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ht.depthArr h
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, Tok.punct.injEq] at h
      exact hdA h.symm
  distinct := fun hr => by
    have e : otherNames ((ts ++ [(w, (Tok.punct t[r.pos] : Tok α))]).map (·.2)) = otherNames (ts.map (·.2)) := by
      rw [otherNames, List.map_append, List.map_cons, List.map_nil, pairsOf_snoc_ne _ (fun _ _ _ h => by cases h)]
      rfl
    rw [e]
    exact ⟨(ht.distinct hr).1, hdis hr⟩
  scanOf := fun sc h => by rcases h with h | h <;> rw [h] at hk' <;> cases hk'
  nameOf := fun esc h => by rw [h] at hk'; cases hk'
  pend := fun _ _ ts' w' x h => by
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> cases snoc_eq h

theorem scan_str_lt {a : ByteArray} (ha : a.size < USize.size) {e i : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e)
    (hv : sc.Valid) (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) (hk : sc.scalar = false)
    (hm : (scan a e sc i).stop ≠ .more) : i < (scan a e sc i).i := by
  rw [scan_eq ha he hi hv hd] at hm ⊢
  obtain ⟨k, h1, h2, -⟩ := scanRef_str_last e i (by rw [norm_scalar]; exact hk) hm
  omega

theorem scan_scalar_closed {a : ByteArray} {e i : Nat} {sc : Scan} (hk : sc.scalar = true)
    (h : (scan a e sc i).stop ≠ .more) : (scan a e sc i).stop = .closed := by
  unfold scan at h ⊢
  simp only [hk, ↓reduceIte] at h ⊢
  split
  · split <;> simp_all
  · split
    · rfl
    · split <;> simp_all

theorem numStart_append {x : ByteArray} (h : NumStart x) (y : ByteArray) : NumStart (x ++ y) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  rw [ByteArray.getElem_append_left h0]
  exact h1

theorem litPart_append {x y : ByteArray} {d d' : Nat} (h : LitPart x d) (hs : (x ++ y).size + d' = x.size + d) :
    LitPart (x ++ y) d' := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
  rw [ByteArray.getElem_append_left h0]
  rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl ⟨h2, by omega⟩
  · exact .inr ⟨h2, by omega⟩

theorem firstScan_byte : ∀ b : UInt8, isStart b = true → (firstScan b).scalar = true →
    ((firstScan b).depth = 0 ∧ (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39))) ∨
    ((firstScan b).depth ≠ 0 ∧ (((b = 0x74 ∨ b = 0x6E) ∧ 1 + (firstScan b).depth = 4) ∨
      (b = 0x66 ∧ 1 + (firstScan b).depth = 5))) := by
  decide

/-- The scan after the first byte of a number is that of a number, and after the first byte of a literal that of a literal. -/
theorem firstScan_kind {b : UInt8} (hst : isStart b = true) (hs : (firstScan b).scalar = true) :
    ((firstScan b).depth = 0 ∧ NumStart (ByteArray.empty.push b)) ∨
      ((firstScan b).depth ≠ 0 ∧ LitPart (ByteArray.empty.push b) (firstScan b).depth) := by
  have hz : (ByteArray.empty.push b).size = 1 := by simp [ByteArray.size_push]
  have h0 : 0 < (ByteArray.empty.push b).size := by omega
  have e : (ByteArray.empty.push b)[0] = b := rfl
  rcases firstScan_byte b hst hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h0, by rw [e]; exact h2⟩
  · exact .inr ⟨h1, h0, by rw [e, hz]; exact h2⟩

/-- The first byte of a name, an element or another member. -/
theorem Trace.openByte {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {p : Phase}
    (ht : Trace o t r ts w) (hk : r.phase.rank = 0) (hb : r.phase.isBom = false) (hpU : r.pos < t.size)
    (hst : isStart t[r.pos] = true) (hp : p.rank = 1) (hsh : Shape (r.openValue t[r.pos] p) (ts.map (·.2)))
    (hns : r.phase ≠ .start)
    (hdis : ∀ sc, p = .other sc → o.read.repeatedNames = .reject → r.current ∉ otherNames (ts.map (·.2)))
    (hfs : ∀ sc, p = .elem sc → sc = firstScan t[r.pos]) (hfo : ∀ sc, p = .other sc → sc = firstScan t[r.pos])
    (hnm : ∀ esc, p = .name esc → esc = false ∧ t[r.pos] = 0x22) :
    Trace o t (r.openValue t[r.pos] p) ts w where
  options := ht.options
  shape := hsh
  ws := ht.ws
  ws_end := ht.ws_end
  valid := ht.valid
  count := ht.count
  others := ht.others
  bom := ht.bom
  text := fun _ => by
    have e := ht.text hb
    rw [mid_rank0 hk] at e
    rw [mid_rank1 hp]
    exact e
  inBom := fun rest h => by simp only [openValue] at h; rw [h] at hp; cases hp
  first := fun _ => ⟨by simp [openValue], isWs_of_isStart hst⟩
  last := fun _ _ _ => ⟨by simp [openValue], isWs_of_isStart hst⟩
  scalar := fun sc h hs => by
    simp only [openValue] at h ⊢
    obtain rfl := hfs sc h
    exact firstScan_kind hst hs
  depth := fun _ _ => ht.depth hns hb
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => by
    simp only [openValue] at h ⊢
    rcases h with h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · exact hdis sc h hr⟩
  scanOf := fun sc h => by
    simp only [openValue] at h ⊢
    rcases h with h | h
    · exact scanOf_one (by rw [hfs sc h])
    · exact scanOf_one (by rw [hfo sc h])
  nameOf := fun esc h => by
    simp only [openValue] at h ⊢
    obtain ⟨rfl, hq⟩ := hnm esc h
    exact scanOf_one (by rw [hq]; decide)
  pend := fun h => by simp only [openValue] at h; rw [hp] at h; cases h

theorem Trace.nil {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (h : r.phase = .start ∨ ∃ rest, r.phase = .bom rest) : ts = [] := by
  have hsh := ht.shape
  rcases h with h | ⟨rest, h⟩ <;> (unfold Shape at hsh; rw [h] at hsh; exact List.map_eq_nil_iff.1 hsh.1)

/-- The first byte of a byte order mark. -/
theorem Trace.bomFirst {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hph : r.phase = .start) (hp0 : r.pos = 0) (hbb : r.bomBytes = 0) (hs : r.options.read.skipBom = true)
    (hpU : r.pos < t.size) (hEF : t[r.pos] = 0xEF) : Trace o t { r with phase := .bom 2, pos := 1 } ts ByteArray.empty where
  options := ht.options
  shape := by
    have hsh := ht.shape
    unfold Shape at hsh ⊢; rw [hph] at hsh; exact hsh
  ws := ht.ws
  ws_end := allWs_empty
  valid := ht.valid
  count := ht.count
  others := ht.others
  bom := ht.bom
  text := fun h => by cases h
  inBom := fun rest h => by
    cases h
    refine ⟨ht.options ▸ hs, hbb, ht.nil (.inl hph), by omega, by simp only [hp0] at hEF; exact hEF, fun h => by cases h⟩
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun _ h => by simp [Phase.isBom] at h
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => by simp at h⟩
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x h => by
    have hn := ht.nil (by first | exact .inl hph | exact .inr ⟨_, hph⟩)
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> (rw [hn] at h; exact absurd h nil_ne_snoc)

/-- The second byte of a byte order mark. -/
theorem Trace.bomSecond {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hph : r.phase = .bom 2) (hp1 : r.pos = 1) (hpU : r.pos < t.size) (hBB : t[r.pos] = 0xBB) :
    Trace o t { r with phase := .bom 1, pos := r.pos + 1 } ts ByteArray.empty where
  options := ht.options
  shape := by
    have hsh := ht.shape
    unfold Shape at hsh ⊢; rw [hph] at hsh; exact hsh
  ws := ht.ws
  ws_end := allWs_empty
  valid := ht.valid
  count := ht.count
  others := ht.others
  bom := ht.bom
  text := fun h => by cases h
  inBom := fun rest h => by
    cases h
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := ht.inBom 2 hph
    exact ⟨h1, h2, h3, h4, h5, fun _ => ⟨by omega, by simp only [hp1] at hBB; exact hBB⟩⟩
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun _ h => by simp [Phase.isBom] at h
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => by simp at h⟩
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x h => by
    have hn := ht.nil (by first | exact .inl hph | exact .inr ⟨_, hph⟩)
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> (rw [hn] at h; exact absurd h nil_ne_snoc)

/-- The last byte of a byte order mark. -/
theorem Trace.bomLast {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hph : r.phase = .bom 1) (hp2 : r.pos = 2) (hpU : r.pos < t.size) (hBF : t[r.pos] = 0xBF) :
    Trace o t { r with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ } ts ByteArray.empty where
  options := ht.options
  shape := by
    have hsh := ht.shape
    unfold Shape at hsh ⊢; rw [hph] at hsh; exact hsh
  ws := ht.ws
  ws_end := allWs_empty
  valid := ht.valid
  count := ht.count
  others := ht.others
  bom := by
    obtain ⟨h1, -, -, h4, h5, h6⟩ := ht.inBom 1 hph
    obtain ⟨h7, h8⟩ := h6 rfl
    exact .inr ⟨rfl, h1, by omega, h5, h8, by simp only [hp2] at hBF; exact hBF⟩
  text := fun _ => by
    obtain ⟨-, -, h3, -⟩ := ht.inBom 1 hph
    subst h3
    simp only [mid, Phase.rank, render, ByteArray.append_empty]
    rfl
  inBom := fun rest h => by cases h
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun h => absurd rfl h
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => by simp at h⟩
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x h => by
    have hn := ht.nil (by first | exact .inl hph | exact .inr ⟨_, hph⟩)
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> (rw [hn] at h; exact absurd h nil_ne_snoc)

/-- The steps outside a name, an element or another member keep the trace, and add no element. -/
theorem stepByte_trace {base : Nat} {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {p : Position}
    (hi : Inside t base r) (ht : Trace o t r ts w) (hk : r.phase.rank = 0) (hpU : r.pos < t.size)
    (h : stepByte r t[r.pos] p = .ok r') :
    ∃ ts' w', Trace o t r' ts' w' ∧ elemsOf (ts'.map (·.2)) = elemsOf (ts.map (·.2)) := by
  have hsh0 := ht.shape
  have hsh := ht.shape
  have hbo := hi.bom
  have hbl := hi.bom_le
  have hml := hi.mark_le
  have hpe : elemsOf ((ts ++ [(w, (Tok.punct t[r.pos] : Tok α))]).map (·.2)) = elemsOf (ts.map (·.2)) := by
    simp only [List.map_append, elemsOf_append, List.map_cons, List.map_nil, elemsOf, List.append_nil]
  generalize hB : t[r.pos] = B at h
  unfold stepByte at h
  dsimp only at h
  unfold Shape at hsh
  cases hph : r.phase
  all_goals simp only [hph] at h hsh
  all_goals try (rw [hph] at hk; simp [Phase.rank] at hk; done)
  case bom rest =>
    obtain ⟨hpr, hr12⟩ := hbo rest hph
    by_cases h2 : rest = 2
    · subst h2
      simp only [↓reduceIte] at h
      split at h
      · simp only [Except.ok.injEq] at h; subst h
        exact ⟨ts, _, ht.bomSecond hph (by omega) hpU (by rw [hB]; assumption), rfl⟩
      · cases h
    · have h1 : rest = 1 := by omega
      subst h1
      simp only [h2, ↓reduceIte] at h
      split at h
      · simp only [Except.ok.injEq] at h; subst h
        exact ⟨ts, _, ht.bomLast hph (by omega) hpU (by rw [hB]; assumption), rfl⟩
      · cases h
  all_goals have hb : r.phase.isBom = false := by rw [hph]; rfl
  all_goals repeat' split at h
  all_goals first | (cases h; done) | (simp only [Except.ok.injEq] at h; subst h)
  all_goals first
    | exact ⟨ts, _, ht.wsByte hk hb hpU (by rw [hB]; assumption) hk hb rfl rfl rfl rfl rfl rfl rfl rfl hsh0, rfl⟩
    | skip
  · -- the first byte of a byte order mark
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hs, hp0⟩, hEF⟩ := hc
    exact ⟨ts, _, ht.bomFirst hph hp0 (by omega) hs hpU (by rw [hB]; exact hEF), rfl⟩
  · -- `[` at the root
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 91›]
    · simp only [Shape, Head, ArrayReader.skip, ‹r.options.target = ArrayAt.root›, hsh.1, List.nil_append]
    · rw [← ht.options]; simpa using ‹¬tooDeep r.options 1 = true›
    · intro _
      rw [outer_root (by rw [← ht.options]; assumption), ← ht.options]
      simpa using ‹¬tooDeep r.options 1 = true›
    · intro _ sc h; simp at h
  · -- `{` at the root
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 123›]
    simp only [Shape, ArrayReader.skip]
    refine ⟨⟨fun h => ?_, [], by rw [hsh.2]; exact members_nil _, by rw [hsh.1]; simp only [List.nil_append, objStart,
      ↓reduceIte]⟩, by rw [hsh.1]; rfl⟩
    rw [‹r.options.target = ArrayAt.member _›] at h; cases h
    · rw [← ht.options]; simpa using ‹¬tooDeep r.options 1 = true›
    · intro h; rw [hB, ‹B = 123›] at h; exact absurd h (by decide)
    · intro _ sc h; simp at h
  · -- `}` after `{`, at the root
    exfalso
    rename_i hno
    cases htg : r.options.target with
    | root => exact hsh.1.1 htg
    | member n => exact hno n htg
  · -- a name after `{`
    rw [← hB]
    exact ⟨ts, w, ht.openByte hk hb hpU (by rw [hB, ‹B = 34›]; rfl) rfl (by simp only [Shape, openValue]; exact hsh.1)
      (by rw [hph]; nofun) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h; exact ⟨rfl, by rw [hB, ‹B = 34›]⟩), rfl⟩
  · exfalso
    rename_i hc _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, and_false] at hc
  · -- a name after `,`
    rw [← hB]
    exact ⟨ts, w, ht.openByte hk hb hpU (by rw [hB, ‹B = 34›]; rfl) rfl (by simp only [Shape, openValue]; exact hsh.1)
      (by rw [hph]; nofun) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h; exact ⟨rfl, by rw [hB, ‹B = 34›]⟩), rfl⟩
  · -- `:`
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 58›]
    simp only [Shape, InName, ArrayReader.skip] at hsh ⊢
    obtain ⟨h1, h2, ms, x, h3, h4⟩ := hsh
    exact ⟨h1, h2, ms, x, h3, by rw [h4]; simp only [List.append_assoc, List.singleton_append]⟩
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, ‹B = 58›] at h; exact absurd h (by decide)
    · intro hr sc _; exact (ht.distinct hr).2 sc (.inl hph)
  · -- `[` after the name of the array
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 91›]
    obtain ⟨h1, ⟨h2, h2'⟩, ms, x, h3, h4⟩ := hsh
    have hit : r.isTarget = true := ‹_›
    cases htg : r.options.target with
    | root => exact absurd htg h1
    | member tn =>
      simp only [Shape, Head, ArrayReader.skip, htg]
      refine ⟨h2' hit, ms, x, r.current, ?_, by rw [← h2]; exact hit, ?_⟩
      · rw [hit] at h3; simpa only [Bool.not_true, Bool.and_false] using h3
      · rw [h4]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro _
      have h2 : tooDeep r.options 2 = false := by simpa using ‹¬tooDeep r.options 2 = true›
      rw [← ht.options]
      unfold outer
      cases htg : r.options.target with
      | root => exact absurd htg hsh.1
      | member _ => exact h2
    · intro _ sc h; simp at h
  · -- the first byte of another member
    rw [← hB]
    refine ⟨ts, w, ht.openByte hk hb hpU (by rw [hB]; assumption) rfl ?_ (by rw [hph]; nofun)
      (fun sc _ hr => (ht.distinct hr).2 sc (.inr (.inl hph))) (fun _ h => by cases h) (fun _ h => by cases h; rfl)
      (fun _ h => by cases h), rfl⟩
    simp only [Shape, openValue]
    exact ⟨hsh, by simpa only [Bool.not_eq_true] using ‹¬r.isTarget = true›⟩
  · -- `,` after a member
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 44›]
    obtain ⟨h1, ms, hne, h3, h4⟩ := hsh
    simp only [Shape, ArrayReader.skip]
    refine ⟨⟨h1, ms, h3, by rw [h4]; simp only [objStart, hne, ↓reduceIte]⟩, ?_⟩
    rw [h4]; unfold objPre; intro h; simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff, List.cons_ne_self,
      and_false] at h
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, ‹B = 44›] at h; exact absurd h (by decide)
    · intro _ sc h; simp at h
  · -- `}` after the members
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 125›]
    obtain ⟨h1, ms, hne, h3, h4⟩ := hsh
    simp only [Shape, ArrayReader.skip, ‹r.options.target = _›]
    exact ⟨‹r.found = true›, ms, h3, by rw [h4]⟩
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, ‹B = 125›] at h; exact absurd h (by decide)
    · intro _ sc h; simp at h
  · exfalso
    exact hsh.1 ‹r.options.target = ArrayAt.root›
  · -- `]` after `[`
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, decide_true] at hc
    refine ⟨_, _, ht.punctByte hk hb hpU (afterArray_rank _) (afterArray_isBom _) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, hc.1]
    have e : (ts.map (·.2)) ++ [Tok.punct 0x5D] = (ts.map (·.2)) ++ elemsTok [] ++ [Tok.punct 0x5D] := by
      simp only [elemsTok, List.map_nil, joinSep, List.append_nil]
    rw [e]
    exact shape_close hsh rfl rfl rfl
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, hc.1] at h; exact absurd h (by decide)
    · intro _ sc h; unfold afterArray at h; split at h <;> simp at h
  · -- the first element
    rw [← hB]
    refine ⟨ts, w, ht.openByte hk hb hpU (by rw [hB]; assumption) rfl ?_ (by rw [hph]; nofun) (fun _ h => by cases h)
      (fun _ h => by cases h; rfl) (fun _ h => by cases h) (fun _ h => by cases h), rfl⟩
    simp only [Shape, openValue]
    exact ⟨_, [], head_congr rfl rfl hsh, by simp [arrStart]⟩
  · exfalso
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, and_false] at hc
  · -- an element after `,`
    rw [← hB]
    refine ⟨ts, w, ht.openByte hk hb hpU (by rw [hB]; assumption) rfl ?_ (by rw [hph]; nofun) (fun _ h => by cases h)
      (fun _ h => by cases h; rfl) (fun _ h => by cases h) (fun _ h => by cases h), rfl⟩
    obtain ⟨hd, es, h1, h2, h3⟩ := hsh
    simp only [Shape, openValue]
    exact ⟨hd, es, head_congr rfl rfl h1, by rw [h3]; simp only [arrStart, h2, ↓reduceIte, List.append_assoc]⟩
  · -- `,` after an element
    refine ⟨_, _, ht.punctByte hk hb hpU rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 44›]
    obtain ⟨hd, es, h1, h2, h3⟩ := hsh
    simp only [Shape, ArrayReader.skip]
    exact ⟨hd, es, head_congr rfl rfl h1, h2, by rw [h3]⟩
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, ‹B = 44›] at h; exact absurd h (by decide)
    · intro _ sc h; simp at h
  · -- `]` after an element
    refine ⟨_, _, ht.punctByte hk hb hpU (afterArray_rank _) (afterArray_isBom _) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_, hpe⟩
    rw [hB, ‹B = 93›]
    obtain ⟨hd, es, h1, h2, h3⟩ := hsh
    rw [h3]
    exact shape_close h1 rfl rfl rfl
    · exact ht.depth (by rw [hph]; nofun) hb
    · intro h; rw [hB, ‹B = 93›] at h; exact absurd h (by decide)
    · intro _ sc h; unfold afterArray at h; split at h <;> simp at h

/-- Past the start, in a text that begins with `EF`, a byte order mark has been skipped: else the trace would start with
whitespace, `[` or `{` (`shape_head`). -/
theorem Trace.bom_skipped {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hb : r.phase.isBom = false) (hs : r.phase = .start → 0 < r.pos) (h0 : 0 < t.size)
    (hEF : t[0] = 0xEF) : r.bomBytes = 3 := by
  rcases ht.bom with h | ⟨h, -⟩
  · exfalso
    have e := ht.text hb
    rw [h, ByteArray.extract_same, ByteArray.empty_append] at e
    have hEFws : isWs 0xEF = false := by decide
    rcases shape_head ht.shape with ⟨hnil, hph⟩ | ⟨b, ks', hks, hb'⟩
    · have hts : ts = [] := List.map_eq_nil_iff.1 hnil
      subst hts
      rcases hph with hph | ⟨rest, hph⟩
      · have hp := hs hph
        rw [mid_rank0 (by rw [hph]; rfl)] at e
        simp only [render, ByteArray.empty_append] at e
        have hwsz : 0 < w.size := by rw [← e, ByteArray.size_extract]; omega
        obtain ⟨_, e0⟩ := byte0_eq e hwsz
        have := ht.ws_end 0 hwsz
        rw [← e0, hEF, hEFws] at this
        cases this
      · rw [hph] at hb; cases hb
    · cases ts with
      | nil => cases hks
      | cons p rest =>
        obtain ⟨w0, k⟩ := p
        simp only [List.map_cons, List.cons.injEq] at hks
        obtain ⟨rfl, -⟩ := hks
        have hX : t.extract 0 (mid r) = w0 ++ ByteArray.empty.push b ++ (render rest ++ w) := by
          rw [e]; simp only [render, Tok.bytes, ByteArray.append_assoc]
        have hsz : 0 < (w0 ++ ByteArray.empty.push b ++ (render rest ++ w)).size := by simp; omega
        obtain ⟨_, e0⟩ := byte0_eq hX hsz
        exact byte0_ne (ht.ws _ (List.mem_cons_self ..)) (by rcases hb' with rfl | rfl <;> decide) hEFws hsz
          (e0 ▸ hEF)
  · exact h

/-! ## Names, elements and other members -/

omit [FromJson α] in
theorem shape_congr {r r' : ArrayReader} {ks : List (Tok α)} (h : Shape r ks) (h1 : r'.options = r.options)
    (h2 : r'.phase = r.phase) (h3 : r'.found = r.found) (h4 : r'.isTarget = r.isTarget) (h5 : r'.current = r.current) :
    Shape r' ks := by
  unfold Shape Head InName at *; rw [h1, h2, h3, h4, h5]; exact h

/-- Readers that differ only in fields that the trace does not read have the same trace. -/
theorem Trace.congr {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (h1 : r'.options = r.options) (h2 : r'.phase = r.phase) (h3 : r'.buf = r.buf) (h4 : r'.bufStart = r.bufStart)
    (h5 : r'.pos = r.pos) (h6 : r'.bomBytes = r.bomBytes) (h7 : r'.count = r.count) (h8 : r'.found = r.found)
    (h9 : r'.isTarget = r.isTarget) (h10 : r'.current = r.current) (h11 : r'.others = r.others)
    (h12 : r'.seen = r.seen) : Trace o t r' ts w where
  options := h1 ▸ ht.options
  shape := shape_congr ht.shape h1 h2 h8 h9 h10
  ws := ht.ws
  ws_end := ht.ws_end
  valid := ht.valid
  count := h7 ▸ ht.count
  others := h11 ▸ h12 ▸ ht.others
  bom := h6 ▸ ht.bom
  text := fun hb => by
    have e : mid r' = mid r := by unfold mid; rw [h2, h4, h5]
    rw [e, h6]; exact ht.text (h2 ▸ hb)
  inBom := fun rest h => by rw [h6]; exact ht.inBom rest (h2 ▸ h)
  first := fun h => by rw [h3]; exact ht.first (h2 ▸ h)
  last := fun sc h hs => by rw [h3]; exact ht.last sc (h2 ▸ h) hs
  scalar := fun sc h hs => by rw [h3]; exact ht.scalar sc (h2 ▸ h) hs
  depth := fun a b => ht.depth (h2 ▸ a) (h2 ▸ b)
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => h10 ▸ (ht.distinct hr).2 sc (h2 ▸ h)⟩
  scanOf := fun sc h => by rw [h3]; exact ht.scanOf sc (h2 ▸ h)
  nameOf := fun esc h => by rw [h3]; exact ht.nameOf esc (h2 ▸ h)
  pend := fun hk hw => by rw [h5]; exact ht.pend (h2 ▸ hk) hw

/-- `leave` keeps the trace. -/
theorem Trace.leave {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (a : ByteArray) (base : Nat) : Trace o t (r.leave a base) ts w := by
  unfold ArrayReader.leave
  dsimp only
  split <;> exact ht.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Bytes of a name, an element or another member that goes on. -/
theorem Trace.takeMore {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    (hk : r.phase.rank = 1) {P : ByteArray} {i j : Nat} {p : Phase} (hp : p.rank = 1)
    (hsh : Shape { r.take P i j with phase := p } (ts.map (·.2)))
    (hl : ∀ sc, (p = .elem sc ∨ p = .other sc) → sc.scalar = true → LastOk (r.buf ++ P.extract i j))
    (hpp : ∀ sc, p = .other sc → ∃ sc', r.phase = .other sc')
    (hsc : ∀ sc, p = .elem sc → sc.scalar = true →
      (sc.depth = 0 ∧ NumStart (r.buf ++ P.extract i j)) ∨ (sc.depth ≠ 0 ∧ LitPart (r.buf ++ P.extract i j) sc.depth))
    (hso : ∀ sc, (p = .elem sc ∨ p = .other sc) → ScanOf (r.buf ++ P.extract i j) sc)
    (hno : ∀ esc, p = .name esc → ScanOf (r.buf ++ P.extract i j) ⟨0, 0, true, esc, false⟩) :
    Trace o t { r.take P i j with phase := p } ts w where
  options := ht.options
  shape := hsh
  ws := ht.ws
  ws_end := ht.ws_end
  valid := ht.valid
  count := ht.count
  others := ht.others
  bom := ht.bom
  text := fun _ => by
    have e := ht.text (by cases h : r.phase <;> simp_all [Phase.rank, Phase.isBom])
    rw [mid_rank1 hk] at e
    rw [mid_rank1 hp]
    exact e
  inBom := fun rest h => by simp only at h; rw [h] at hp; cases hp
  first := fun _ => by simp only; rw [take_buf]; exact first_append _ (ht.first hk)
  last := fun sc h hs => by simp only at h ⊢; rw [take_buf]; exact hl sc h hs
  scalar := fun sc h hs => by simp only at h ⊢; rw [take_buf]; exact hsc sc h hs
  depth := fun _ _ => ht.depth (fun h => by rw [h] at hk; cases hk)
    (by cases h : r.phase <;> simp_all [Phase.rank, Phase.isBom])
  depthArr := ht.depthArr
  distinct := fun hr => ⟨(ht.distinct hr).1, fun sc h => by
    simp only at h ⊢
    rcases h with h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · obtain ⟨sc', h'⟩ := hpp sc h
      exact (ht.distinct hr).2 sc' (.inr (.inr h'))⟩
  scanOf := fun sc h => by simp only at h ⊢; rw [take_buf]; exact hso sc h
  nameOf := fun esc h => by simp only at h ⊢; rw [take_buf]; exact hno esc h
  pend := fun h => by simp only at h; rw [hp] at h; cases h

theorem text_close {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w x : ByteArray} (ht : Trace o t r ts w)
    (hk : r.phase.rank = 1) (hbs : r.bufStart ≤ r'.pos) (hx : x = t.extract r.bufStart r'.pos) {k : Tok α}
    (hkx : k.bytes = x) (hb' : r'.bomBytes = r.bomBytes) :
    t.extract 0 r'.pos = t.extract 0 r'.bomBytes ++ render (ts ++ [(w, k)]) ++ ByteArray.empty := by
  have e := ht.text (by cases h : r.phase <;> simp_all [Phase.rank, Phase.isBom])
  rw [mid_rank1 hk] at e
  have e2 := ByteArray.extract_append_extract (a := t) (i := 0) (j := r.bufStart) (k := r'.pos)
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hbs] at e2
  rw [← e2, e, ← hx, hb', render_append]
  simp only [render, hkx, ByteArray.append_empty, ByteArray.append_assoc]

omit [FromJson α] in
theorem mem_snoc {ts : List (ByteArray × Tok α)} {q : ByteArray × Tok α} {P : ByteArray × Tok α → Prop}
    (h : ∀ p ∈ ts, P p) (hq : P q) : ∀ p ∈ ts ++ [q], P p := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · rw [List.mem_singleton.1 hp]; exact hq

omit [FromJson α] in
theorem elemsOf_snoc_ne (ks : List (Tok α)) {k : Tok α} (hk : ∀ x v, k ≠ .elem x v) :
    elemsOf (ks ++ [k]) = elemsOf ks := by
  rw [elemsOf_append]
  cases k with
  | elem x v => exact absurd rfl (hk x v)
  | _ => simp only [elemsOf, List.append_nil]

/-- The end of an element, in the reader `r'` that has taken all its bytes. -/
theorem Trace.elemEnd {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    {sc : Scan} (hph : r.phase = .elem sc) {x : α} (ho : r'.options = r.options) (hc : r'.count = r.count)
    (hf : r'.found = r.found) (hot : r'.others = r.others) (hse : r'.seen = r.seen) (hbb : r'.bomBytes = r.bomBytes)
    (hbs : r.bufStart ≤ r'.pos) (htx : r'.buf = t.extract r.bufStart r'.pos)
    (hfi : ∃ h : 0 < r'.buf.size, isWs r'.buf[0] = false) (hv : fromBytes? α r'.buf (elemOptions o) = .ok x)
    (hl : LastOk r'.buf) (hpend : NumStart r'.buf → ∃ b, t[r'.pos]? = some b ∧ isScalarByte b = false) :
    Trace o t (closeElem r') (ts ++ [(w, .elem r'.buf x)]) ByteArray.empty where
  options := ho ▸ ht.options
  shape := by
    have hsh := ht.shape
    unfold Shape at hsh
    rw [hph] at hsh
    obtain ⟨hd, es, h1, h2⟩ := hsh
    unfold Shape
    simp only [ArrayReader.closeElem, List.map_append, List.map_cons, List.map_nil]
    refine ⟨hd, es ++ [(r'.buf, x)], head_congr ho hf h1, by simp, ?_⟩
    rw [h2, List.append_assoc, arrStart_snoc]
  ws := mem_snoc ht.ws ht.ws_end
  ws_end := allWs_empty
  valid := mem_snoc ht.valid ⟨hv, tight_of hfi hl⟩
  count := by
    show r'.count + 1 = _
    simp only [List.map_append, elemsOf_append, List.map_cons, List.map_nil, elemsOf, List.length_append,
      List.length_cons, List.length_nil, hc, ht.count]
  others := by
    show (r'.others, r'.seen) = _
    rw [List.map_append, List.map_cons, List.map_nil, pairsOf_snoc_ne _ (fun _ _ _ h => by cases h), hot, hse]
    exact ht.others
  bom := hbb ▸ ht.bom
  text := fun _ => by
    rw [mid_rank0 (by rfl)]
    exact text_close (r' := r') ht (by rw [hph]; rfl) hbs htx rfl hbb
  inBom := fun rest h => by cases h
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun _ _ => ht.depth (by rw [hph]; nofun) (by rw [hph]; rfl)
  depthArr := fun h => by
    rw [List.map_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ht.depthArr h
    · simp at h
  distinct := fun hr => by
    have e : otherNames ((ts ++ [(w, Tok.elem r'.buf x)]).map (fun p : ByteArray × Tok α => p.2)) =
        otherNames (ts.map (·.2)) := by
      rw [otherNames, List.map_append, List.map_cons, List.map_nil, pairsOf_snoc_ne _ (fun _ _ _ h => by cases h)]
      rfl
    rw [e]
    exact ⟨(ht.distinct hr).1, fun sc h => by simp [ArrayReader.closeElem] at h⟩
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x' h hn => by
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> cases snoc_eq h
    exact hpend hn

/-- The end of another member, in the reader `r'` that has taken all its bytes. -/
theorem Trace.otherEnd {r r' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    {sc : Scan} (hph : r.phase = .other sc) {v : Json} (ho : r'.options = r.options) (hc : r'.count = r.count)
    (hf : r'.found = r.found) (hcu : r'.current = r.current)
    (hot : r'.others = r.others) (hse : r'.seen = r.seen) (hbb : r'.bomBytes = r.bomBytes)
    (hbs : r.bufStart ≤ r'.pos) (htx : r'.buf = t.extract r.bufStart r'.pos)
    (hfi : ∃ h : 0 < r'.buf.size, isWs r'.buf[0] = false) (hv : fromBytes? Json r'.buf (valueOptions o 1) = .ok v)
    (hl : LastOk r'.buf) (hpend : NumStart r'.buf → ∃ b, t[r'.pos]? = some b ∧ isScalarByte b = false) :
    Trace o t (closeOther r' v) (ts ++ [(w, .other r'.buf r.current v)]) ByteArray.empty where
  options := ho ▸ ht.options
  shape := by
    have hsh := ht.shape
    unfold Shape at hsh
    rw [hph] at hsh
    obtain ⟨⟨h0, ⟨h1, -⟩, ms, x, h3, h4⟩, h5⟩ := hsh
    unfold Shape
    rw [show (closeOther r' v).phase = .objAfter from rfl, show (closeOther r' v).options = r'.options from rfl,
      show (closeOther r' v).found = r'.found from rfl, ho, hf]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine ⟨h0, ms ++ [.other x r.current r'.buf v], by simp, ?_, ?_⟩
    · rw [h5] at h3 h1
      simpa only [Bool.not_false, Bool.and_true] using members_snoc_other h3 h1.symm
    · rw [h4, ← objStart_snoc]; simp only [Member.toks, List.append_assoc, List.cons_append, List.nil_append]
  ws := mem_snoc ht.ws ht.ws_end
  ws_end := allWs_empty
  valid := mem_snoc ht.valid ⟨hv, tight_of hfi hl⟩
  count := by
    show r'.count = _
    rw [List.map_append, List.map_cons, List.map_nil, elemsOf_snoc_ne _ (fun _ _ h => by cases h), hc]
    exact ht.count
  others := by
    show ((keepOther r'.options.read.repeatedNames r'.others r'.seen r'.current v).1,
      (keepOther r'.options.read.repeatedNames r'.others r'.seen r'.current v).2) = _
    simp only [List.map_append, pairsOf_append, List.map_cons, List.map_nil, pairsOf]
    rw [keepOthers_snoc, ← ht.others, ho, hot, hse, hcu, ht.options]
  bom := hbb ▸ ht.bom
  text := fun _ => by
    rw [mid_rank0 (by rfl)]
    exact text_close (r' := r') ht (by rw [hph]; rfl) hbs htx rfl hbb
  inBom := fun rest h => by cases h
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun _ _ => ht.depth (by rw [hph]; nofun) (by rw [hph]; rfl)
  depthArr := fun h => by
    rw [List.map_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ht.depthArr h
    · simp at h
  distinct := fun hr => by
    have e : otherNames ((ts ++ [(w, (Tok.other r'.buf r.current v : Tok α))]).map (·.2)) =
        otherNames (ts.map (·.2)) ++ [r.current] := by
      simp [otherNames, pairsOf_append, pairsOf]
    rw [e]
    refine ⟨?_, fun sc h => by simp [ArrayReader.closeOther, ArrayReader.addOther] at h⟩
    rw [List.nodup_append]
    refine ⟨(ht.distinct hr).1, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    rintro rfl
    exact (ht.distinct hr).2 sc (.inr (.inr hph)) ha
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x' h hn => by
    rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> cases snoc_eq h
    exact hpend hn

/-- The end of a name, in the reader `r'` that has taken all its bytes, read by `named` as `r''`. -/
theorem Trace.nameEnd {r r' r'' : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    {esc : Bool} (hph : r.phase = .name esc) {n : String} {at' : Unit → Position} (ho : r'.options = r.options)
    (hc : r'.count = r.count) (hf : r'.found = r.found) (hot : r'.others = r.others) (hse : r'.seen = r.seen)
    (hbb : r'.bomBytes = r.bomBytes) (hbs : r.bufStart ≤ r'.pos) (htx : r'.buf = t.extract r.bufStart r'.pos)
    (hv : fromBytes? String r'.buf (valueOptions o 1) = .ok n) (hn : r'.named at' n = .ok r'') :
    Trace o t (closeName r' r'') (ts ++ [(w, .name r'.buf n)]) ByteArray.empty := by
  obtain ⟨hT, hS, rfl⟩ := named_eq hn
  generalize hR : closeName r' _ = R
  have hRf : R.options = r'.options ∧ R.phase = .colon ∧ R.count = r'.count ∧
      R.found = (r'.found || isTargetName r'.options n) ∧ R.isTarget = isTargetName r'.options n ∧ R.current = n ∧
      R.others = r'.others ∧ R.seen = r'.seen ∧ R.bomBytes = r'.bomBytes ∧ R.pos = r'.pos := by
    subst hR; unfold closeName; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hRf
  rw [ho] at h1 h4 h5 hT
  rw [hf] at h4 hT
  have hsh := ht.shape
  unfold Shape at hsh
  rw [hph] at hsh
  obtain ⟨i0, ms, i1, i2⟩ := hsh
  have hk0 : R.phase.rank = 0 := by rw [h2]; rfl
  refine ⟨h1 ▸ ht.options, ?_, mem_snoc ht.ws ht.ws_end, allWs_empty, mem_snoc ht.valid hv, ?_, ?_, ?_, fun _ => ?_,
    fun rest h => ?_, fun h => ?_, fun sc h => ?_, fun sc h => ?_, ?_, ?_, ?_, fun sc h => ?_, fun esc h => ?_,
    fun _ _ ts' w' x h => ?_⟩
  · unfold Shape InName
    rw [h2]
    simp only
    rw [h1, h4, h5, h6, List.map_append, List.map_cons, List.map_nil]
    refine ⟨i0, ⟨rfl, fun h => by simp [h]⟩, ms, r'.buf, ?_, by rw [i2]⟩
    cases hc' : isTargetName r.options n
    · simpa only [Bool.or_false, Bool.not_false, Bool.and_true] using i1
    · rw [hc'] at hT
      simp only [Bool.true_and] at hT
      rw [hT] at i1 ⊢
      exact i1
  · rw [h3, hc, List.map_append, List.map_cons, List.map_nil, elemsOf_snoc_ne _ (fun _ _ h => by cases h)]
    exact ht.count
  · rw [h7, h8, hot, hse, List.map_append, List.map_cons, List.map_nil, pairsOf_snoc_ne _ (fun _ _ _ h => by cases h)]
    exact ht.others
  · rw [h9, hbb]; exact ht.bom
  · rw [mid_rank0 hk0]
    exact text_close (r' := R) ht (by rw [hph]; rfl) (by rw [h10]; exact hbs) (by rw [h10]; exact htx) rfl
      (by rw [h9, hbb])
  · rw [h2] at h; cases h
  · rw [hk0] at h; cases h
  · rcases h with h | h <;> rw [h2] at h <;> cases h
  · rw [h2] at h; cases h
  · exact fun _ _ => ht.depth (by rw [hph]; nofun) (by rw [hph]; rfl)
  · intro h
    rw [List.map_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ht.depthArr h
    · simp at h
  · intro hr
    have e : otherNames ((ts ++ [(w, (Tok.name r'.buf n : Tok α))]).map (·.2)) = otherNames (ts.map (·.2)) := by
      rw [otherNames, List.map_append, List.map_cons, List.map_nil, pairsOf_snoc_ne _ (fun _ _ _ h => by cases h)]
      rfl
    rw [e]
    refine ⟨(ht.distinct hr).1, fun sc _ hn' => ?_⟩
    rw [h6] at hn'
    have hseen : r.seen = (keepOthers o.read.repeatedNames (pairsOf (ts.map (·.2)))).2 := by rw [← ht.others]
    have h1' := hS (by rw [ho, ht.options]; exact hr)
    rw [hse, hseen] at h1'
    have h2' := (keepOthers_seen o.read.repeatedNames _ n).2 hn'
    rw [h1'] at h2'
    cases h2'
  · rcases h with h | h <;> rw [h2] at h <;> cases h
  · rw [h2] at h; cases h
  · rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> cases snoc_eq h

omit [FromJson α] in
theorem shape_rank1 {r r' : ArrayReader} {ks : List (Tok α)} (h : Shape r ks) (h1 : r'.options = r.options)
    (h2 : (∃ e e', r.phase = .name e ∧ r'.phase = .name e') ∨ (∃ s s', r.phase = .elem s ∧ r'.phase = .elem s') ∨
      (∃ s s', r.phase = .other s ∧ r'.phase = .other s'))
    (h3 : r'.found = r.found) (h4 : r'.isTarget = r.isTarget) (h5 : r'.current = r.current) : Shape r' ks := by
  unfold Shape Head InName at *
  rw [h1, h3, h4, h5]
  rcases h2 with ⟨e, e', h6, h7⟩ | ⟨e, e', h6, h7⟩ | ⟨e, e', h6, h7⟩ <;> rw [h6] at h <;> rw [h7] <;> exact h

theorem element_ok {r : ArrayReader} {at' : Unit → Position} {next : Option UInt8} {x : α}
    (h : r.element (α := α) at' next = .ok x) : fromBytes? α r.buf (elemOptions r.options) = .ok x := by
  unfold ArrayReader.element at h
  dsimp only at h
  revert h
  cases hx : fromBytes? α r.buf (valueOptions r.options (outer r.options)) with
  | ok y => intro h; simp only [Except.ok.injEq] at h; subst h; exact hx
  | error e => cases e <;> intro h <;> cases h

theorem otherValue_ok {r : ArrayReader} {at' : Unit → Position} {next : Option UInt8} {v : Json}
    (h : r.otherValue at' next = .ok v) : fromBytes? Json r.buf (valueOptions r.options 1) = .ok v := by
  unfold ArrayReader.otherValue at h
  revert h
  cases hx : fromBytes? Json r.buf (valueOptions r.options 1) with
  | ok y => intro h; simp only [Except.ok.injEq] at h; subst h; rfl
  | error e => cases e <;> intro h <;> cases h

theorem nameValue_ok {r : ArrayReader} {at' : Unit → Position} {n : String} (h : r.nameValue at' = .ok n) :
    fromBytes? String r.buf (valueOptions r.options 1) = .ok n := by
  unfold ArrayReader.nameValue at h
  revert h
  cases hx : fromBytes? String r.buf (valueOptions r.options 1) with
  | ok y => intro h; simp only [Except.ok.injEq] at h; subst h; rfl
  | error e => cases e <;> intro h <;> cases h

end

/-! ## Elements handed over -/

/-- The values handed to the function. -/
@[expose] def vals (ts : List (ByteArray × Tok α)) : List α := (elemsOf (ts.map (·.2))).map (·.2)

section
variable {β : Type}

/-- The accumulator after `f` has had the values `xs`, from `acc`, if it asked for each next one. -/
@[expose] def yields (f : β → α → Id (ForInStep β)) : β → List α → Option β
  | acc, [] => some acc
  | acc, x :: xs =>
    match Id.run (f acc x) with
    | .yield acc' => yields f acc' xs
    | .done _ => none

/-- `f` has had the values `xs` from `acc0`, asked for each next one but at the last, where it stopped with `acc`. -/
@[expose] def Stops (f : β → α → Id (ForInStep β)) (acc0 : β) (xs : List α) (acc : β) : Prop :=
  ∃ ys x a, xs = ys ++ [x] ∧ yields f acc0 ys = some a ∧ Id.run (f a x) = .done acc

theorem yields_snoc (f : β → α → Id (ForInStep β)) {acc0 acc acc' : β} {xs : List α} {x : α}
    (h : yields f acc0 xs = some acc) (hy : Id.run (f acc x) = .yield acc') : yields f acc0 (xs ++ [x]) = some acc' := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [yields, Option.some.injEq] at h
    subst h
    simp only [List.nil_append, yields, hy]
  | cons y ys ih =>
    simp only [yields] at h
    simp only [List.cons_append, yields]
    split at h
    · exact ih h
    · cases h

theorem vals_snoc_elem (ts : List (ByteArray × Tok α)) (w x : ByteArray) (v : α) :
    vals (ts ++ [(w, .elem x v)]) = vals ts ++ [v] := by
  simp only [vals, List.map_append, List.map_cons, List.map_nil, elemsOf_append, elemsOf]

theorem vals_snoc {ts : List (ByteArray × Tok α)} {w : ByteArray} {k : Tok α} (hk : ∀ x v, k ≠ .elem x v) :
    vals (ts ++ [(w, k)]) = vals ts := by
  simp only [vals, List.map_append, List.map_cons, List.map_nil, elemsOf_snoc_ne _ hk]

/-- Where the function stopped, at the element `x`, the last token, with no whitespace after it: `rn` says whether the byte after
`x` was read, which only a number or a literal cut short may do. The reader is at least one byte past `S` unless it read that
byte, and that byte is before `E`. -/
@[expose] def StopAt (S E : Nat) (r : ArrayReader) (ts : List (ByteArray × Tok α)) (w : ByteArray) : Prop :=
  w = ByteArray.empty ∧ ∃ (rn : Bool) (ts' : List (ByteArray × Tok α)) (w' x : ByteArray) (v : α), ts = ts' ++ [(w', .elem x v)] ∧
    S + (if rn then 0 else 1) ≤ r.pos ∧ r.pos + (if rn then 1 else 0) ≤ E ∧
    (rn = true → NumStart x ∨ ∃ d, d ≠ 0 ∧ LitPart x d)

theorem StopAt.mono {S S' E E' : Nat} {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray}
    (h : StopAt S E r ts w) (hS : S' ≤ S) (hE : E ≤ E') : StopAt S' E' r ts w := by
  obtain ⟨hw, rn, ts', w', x, v, h1, h2, h3, h4⟩ := h
  exact ⟨hw, rn, ts', w', x, v, h1, by omega, by omega, h4⟩

/-- What `feedFrom` and `feed` give, from `S` up to `E`, from a reader with a trace whose values were handed over from `acc0`: an
error; or a reader at `E`, with a trace, and the accumulator after the values; or the stop of `f` at an element, with the trace
up to that element, and where it stopped (`StopAt`). -/
@[expose] def Outcome [FromJson α] (f : β → α → Id (ForInStep β)) (o : StreamOptions) (t : ByteArray) (acc0 : β) (S E : Nat) :
    Except StreamError (Fed β) → Prop
  | .error _ => True
  | .ok (.more r acc) => r.pos = E ∧ Inside t E r ∧ ∃ ts w, Trace o t r ts w ∧ yields f acc0 (vals ts) = some acc
  | .ok (.stopped acc n) => ∃ r ts w, Trace o t r ts w ∧ r.phase = .arrAfter ∧ r.count = n ∧ Stops f acc0 (vals ts) acc ∧
      StopAt S E r ts w

theorem Outcome.mono [FromJson α] {f : β → α → Id (ForInStep β)} {o : StreamOptions} {t : ByteArray} {acc0 : β}
    {S S' E E' : Nat} {x : Except StreamError (Fed β)} (h : Outcome f o t acc0 S E x) (hS : S' ≤ S)
    (hE : ∀ r acc, x = .ok (.more r acc) → E' = E) (hE' : E ≤ E') : Outcome f o t acc0 S' E' x := by
  rcases x with e | ⟨r, acc⟩ | ⟨acc, n⟩
  · trivial
  · rw [hE r acc rfl]; exact h
  · obtain ⟨r, ts, w, h1, h2, h3, h4, h5⟩ := h
    exact ⟨r, ts, w, h1, h2, h3, h4, h5.mono hS hE'⟩

end

section
variable [FromJson α] {β : Type} {o : StreamOptions} {t : ByteArray}

theorem whole_eq {a : ByteArray} {base : Nat} (ha : t.extract base (base + a.size) = a) (hab : base + a.size ≤ t.size) :
    t.extract 0 base ++ a ++ t.extract (base + a.size) t.size = t := by
  have h1 := ByteArray.extract_append_extract (a := t) (i := 0) (j := base) (k := base + a.size)
  have h2 := ByteArray.extract_append_extract (a := t) (i := 0) (j := base + a.size) (k := t.size)
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega)] at h1 h2
  have e : t.extract 0 base ++ t.extract base (base + a.size) ++ t.extract (base + a.size) t.size = t := by
    rw [h1, h2, ByteArray.extract_zero_size]
  rwa [ha] at e

theorem extract_piece {a : ByteArray} {base i j : Nat} (ha : t.extract base (base + a.size) = a) (hij : i ≤ j)
    (hj : j ≤ a.size) :
    a.extract i j = t.extract (base + i) (base + i + (j - i)) := by
  rw [← ha, ByteArray.extract_extract]
  congr 1 <;> omega

theorem getElem_piece {a : ByteArray} {base i : Nat} (ha : t.extract base (base + a.size) = a) (hi : i < a.size)
    (hab : base + a.size ≤ t.size) : a[i] = t[base + i]'(by omega) := by
  have e : a[i] = (t.extract base (base + a.size))[i]'(by rw [ByteArray.size_extract]; omega) := by
    congr 1; exact ha.symm
  rw [e, ByteArray.getElem_extract]

theorem leave_pos (r : ArrayReader) (a : ByteArray) (base : Nat) : (r.leave a base).pos = r.pos := by
  unfold ArrayReader.leave; dsimp only; split <;> rfl

theorem outcome_end (f : β → α → Id (ForInStep β)) (acc0 : β) {a : ByteArray} {base : Nat}
    (ha : t.extract base (base + a.size) = a) (hab : base + a.size ≤ t.size) {r : ArrayReader} {acc : β}
    {ts : List (ByteArray × Tok α)} {w : ByteArray} (hp : r.pos = base + a.size) (hr : Inside t base r)
    (ht : Trace o t r ts w) (hy : yields f acc0 (vals ts) = some acc) :
    Outcome f o t acc0 base (base + a.size) (.ok (.more (r.leave a base) acc)) := by
  have hT : (t.extract 0 base).size = base := by rw [ByteArray.size_extract]; omega
  have hW := whole_eq ha hab
  have hi := leave_inside (T := t.extract 0 base) hW (hT ▸ hr) (by rw [hT]; exact hp)
  rw [ByteArray.size_append, hT] at hi
  exact ⟨by rw [leave_pos]; exact hp, hi, ts, w, ht.leave a base, hy⟩

/-- The piece `a`, whose byte 0 is at `base`, is in the text `t`, which has fewer bytes than `USize.size`. -/
structure Piece (t a : ByteArray) (base : Nat) : Prop where
  size : t.size < USize.size
  eq : t.extract base (base + a.size) = a
  le : base + a.size ≤ t.size

/-- `feedFrom_trace` for runs shorter than `n`. -/
def TraceUpTo (f : β → α → Id (ForInStep β)) (o : StreamOptions) (t a : ByteArray) (base : Nat) (acc0 : β) (n : Nat) :
    Prop :=
  ∀ (i : Nat) (r : ArrayReader) (acc : β) (ts : List (ByteArray × Tok α)) (w : ByteArray),
    2 * (a.size - i) + r.phase.rank < n → i ≤ a.size → r.pos = base + i → Inside t base r → Trace o t r ts w →
    yields f acc0 (vals ts) = some acc → Outcome f o t acc0 base (base + a.size) (Id.run (feedFrom f a base i r acc))

theorem take_pos (r : ArrayReader) (X : ByteArray) (i j : Nat) : (r.take X i j).pos = r.pos + (j - i) := rfl

theorem buf_take {r : ArrayReader} {a : ByteArray} {i j : Nat} (hbuf : r.buf = t.extract r.bufStart r.pos)
    (hbs : r.bufStart ≤ r.pos) (hext : a.extract i j = t.extract r.pos (r.pos + (j - i))) :
    (r.take a i j).buf = t.extract r.bufStart (r.take a i j).pos := by
  rw [take_buf, hbuf, hext, take_pos, ByteArray.extract_append_extract, Nat.min_eq_left hbs, Nat.max_eq_right (by omega)]

section
variable {f : β → α → Id (ForInStep β)} {a : ByteArray} {base : Nat} {acc0 : β}

theorem trace_elem (P : Piece t a base) {n i : Nat} {r : ArrayReader} {acc : β} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {sc : Scan} (ih : TraceUpTo f o t a base acc0 n) (hn : 2 * (a.size - i) + 1 < n + 1)
    (hi : i < a.size) (hp : r.pos = base + i) (hr : Inside t base r) (ht : Trace o t r ts w)
    (hy : yields f acc0 (vals ts) = some acc) (hph : r.phase = .elem sc) :
    Outcome f o t acc0 base (base + a.size) (Id.run (feedFrom f a base i r acc)) := by
  have hs := P.size
  have hle := P.le
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hval := hr.scan sc (.inl hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hpU := hr.pos_le
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; omega
  have ha' : a.size < USize.size := by omega
  have hda : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hval.2 h; omega
  generalize hL : r.options.maxElementBytes - r.buf.size = L
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA
  have hAle : sA.i ≤ min a.size (i + L + 1) := by
    rw [← hA]; exact scan_le ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
  generalize hj : max sA.i i = j
  have hja : j ≤ a.size := by omega
  have hij : i ≤ j := by omega
  have hext : a.extract i j = t.extract r.pos (r.pos + (j - i)) := by rw [hp]; exact extract_piece P.eq hij hja
  have hlast : (sA.stop ≠ .more ∨ sc.scalar = true) → LastOk (r.buf ++ a.extract i j) := fun hc => by
    have := lastOk_scan (buf := r.buf) (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega)
      hval.1 hda (by rw [hA]; exact hc)
      (ht.last sc (.inl hph))
    rwa [hA, hj] at this
  rw [feedFrom_elem f hi hph (by rw [hL]; exact hA) hj, hL]
  split
  · trivial
  rename_i h1
  split
  · -- the element goes on beyond the piece
    rename_i hm
    have hjA : j = a.size := by
      simp only [hm, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, true_and, not_or] at h1; omega
    subst hjA
    have hsc : ∀ sc', (Phase.elem (sc.carry sA) = .elem sc' ∨ Phase.elem (sc.carry sA) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (a.size - i)) := by
      intro sc' h'
      simp only [Phase.elem.injEq, reduceCtorEq, or_false] at h'
      subst h'
      have hv := scan_carry_valid (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
        (by rw [hA]; exact hm)
      have hdep := scan_depth (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
      rw [hA] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hi1 := hr.take (P := a) (i := i) (j := a.size) (p := .elem (sc.carry sA)) hk1 (by omega) hext rfl hsc
    have ht1 := ht.takeMore (P := a) (i := i) (j := a.size) hk1 (p := .elem (sc.carry sA)) rfl
      (shape_rank1 ht.shape rfl (.inr (.inl ⟨_, _, hph, rfl⟩)) rfl rfl rfl)
      (fun sc' h hs => by
        simp only [Phase.elem.injEq, reduceCtorEq, or_false] at h
        subst h
        exact hlast (.inr hs))
      (fun _ h => by cases h)
      (fun sc' h hs => by
        simp only [Phase.elem.injEq] at h
        subst h
        have hs0 : sc.scalar = true := hs
        obtain ⟨i1, i2, i3, -⟩ := scan_scalar ha' (e := min a.size (i + L + 1)) (i := i) (Nat.min_le_left _ _)
          (by omega) hs0
        rw [hA] at i1 i2 i3
        rcases ht.scalar sc hph hs0 with ⟨hd0, hn⟩ | ⟨hd0, hl⟩
        · exact .inl ⟨i2 hd0, numStart_append hn _⟩
        · obtain ⟨j1, j2⟩ := i3 hm hd0
          refine .inr ⟨by simp only [Scan.carry]; omega, litPart_append hl ?_⟩
          simp only [ByteArray.size_append, ByteArray.size_extract, Scan.carry]
          omega)
      (fun sc' h => by
        simp only [Phase.elem.injEq, reduceCtorEq, or_false] at h
        subst h
        exact scanOf_more ha' (ht.scanOf sc (.inl hph)) hi (by omega) hval.1 hda hA hm hj)
      (fun _ h => by cases h)
    exact outcome_end f acc0 P.eq P.le (by simp only [take]; omega) hi1 ht1 hy
  · -- the element ends in the piece
    rename_i hm
    have hm' : sA.stop ≠ .more := fun h => hm h
    split
    · trivial
    rename_i x hx
    have hfx : fromBytes? α (r.take a i j).buf (elemOptions o) = .ok x := by rw [← ht.options]; exact element_ok hx
    have hpos : (r.take a i j).pos = r.pos + (j - i) := rfl
    have htx := buf_take hbuf (by omega) hext
    have ht1 := ht.elemEnd hph (r' := r.take a i j) rfl rfl rfl rfl rfl rfl (by rw [hpos]; omega) htx
      (by rw [take_buf]; exact first_append _ (ht.first hk1)) hfx (by rw [take_buf]; exact hlast (.inl hm'))
      (fun hn => by
        have hn0 := numStart_left (by rwa [take_buf] at hn) (ht.first hk1).1
        obtain ⟨k1, k2⟩ := scanOf_num (ht.scanOf sc (.inl hph)) hn0
        have e := scan_eq ha' (Nat.min_le_left _ _) (by omega) hval.1 hda (sc := sc) (i := i)
          (e := min a.size (i + L + 1))
        rw [hA] at e
        obtain ⟨b, hb1, hb2⟩ := scanRef_num_closed (a := a) (min a.size (i + L + 1)) i k1 k2 (by rw [← e]; exact hm')
        rw [← e] at hb1
        have hji : sA.i = j := by
          have := scanRef_ge (a := a) (min a.size (i + L + 1)) sc.norm i
          rw [← e] at this; omega
        rw [hji] at hb1
        have hjlt : j < a.size := by
          rcases Nat.lt_or_ge j a.size with h' | h'
          · exact h'
          · rw [getElem?_neg a j (by omega)] at hb1; cases hb1
        refine ⟨b, ?_, hb2⟩
        rw [show (r.take a i j).pos = base + j by simp only [take]; omega, getElem?_pos t (base + j) (by omega),
          ← getElem_piece P.eq hjlt P.le]
        rw [getElem?_pos a j hjlt] at hb1
        exact hb1)
    generalize hf : f acc x = y
    cases y with
    | done acc' =>
      refine ⟨_, _, _, ht1, rfl, rfl, ⟨vals ts, x, acc, vals_snoc_elem _ _ _ _, hy, hf⟩, rfl,
        decide (sA.stop = .closed) && readsNext sc i j, ts, w, _, x, rfl, ?_, ?_, ?_⟩
      · show base + _ ≤ r.pos + (j - i)
        split
        · omega
        · rename_i hrn
          have hij' : i < j := by
            cases hk : sc.scalar
            · have := scan_str_lt ha' (e := min a.size (i + L + 1)) (i := i) (Nat.min_le_left _ _) (by omega) hval.1 hda
                hk (by rw [hA]; exact hm')
              rw [hA] at this
              omega
            · have hcl : sA.stop = .closed := by
                rw [← hA]; exact scan_scalar_closed hk (by rw [hA]; exact hm')
              simp only [hcl, decide_true, Bool.true_and, readsNext, hk, Bool.or_eq_true, decide_eq_true_eq, not_or,
                Nat.not_lt] at hrn
              omega
          omega
      · show r.pos + (j - i) + _ ≤ base + a.size
        split
        · rename_i hrn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrn
          have := scan_reads_lt ha' (e := min a.size (i + L + 1)) (i := i) (Nat.min_le_left _ _) (by omega)
            (by rw [hA]; exact hrn.1) (by rw [hA, hj]; exact hrn.2)
          rw [hA, hj] at this
          omega
        · omega
      · intro hrn
        simp only [Bool.and_eq_true, decide_eq_true_eq, readsNext, Bool.or_eq_true] at hrn
        obtain ⟨-, hk, hrd⟩ := hrn
        rw [take_buf]
        rcases ht.scalar sc hph hk with ⟨hd0, hn⟩ | ⟨hd0, hl⟩
        · exact .inl (numStart_append hn _)
        · have hlt : j < i + sc.depth := by simpa [hd0] using hrd
          refine .inr ⟨sc.depth - (j - i), by omega, litPart_append hl ?_⟩
          simp only [ByteArray.size_append, ByteArray.size_extract]
          omega
    | yield acc' =>
      exact ih j _ acc' _ _ (show 2 * (a.size - j) + 0 < n by omega) hja (show r.pos + (j - i) = _ by omega)
        (hr.rank0 rfl rfl rfl (by simp only [take, closeElem]; omega) (by simp only [take, closeElem]; omega) rfl rfl)
        ht1 (by rw [vals_snoc_elem]; exact yields_snoc f hy hf)

theorem trace_other (P : Piece t a base) {n i : Nat} {r : ArrayReader} {acc : β} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {sc : Scan} (ih : TraceUpTo f o t a base acc0 n) (hn : 2 * (a.size - i) + 1 < n + 1)
    (hi : i < a.size) (hp : r.pos = base + i) (hr : Inside t base r) (ht : Trace o t r ts w)
    (hy : yields f acc0 (vals ts) = some acc) (hph : r.phase = .other sc) :
    Outcome f o t acc0 base (base + a.size) (Id.run (feedFrom f a base i r acc)) := by
  have hs := P.size
  have hle := P.le
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hval := hr.scan sc (.inr hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hpU := hr.pos_le
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; omega
  have ha' : a.size < USize.size := by omega
  have hda : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hval.2 h; omega
  generalize hL : r.otherRoom = L
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA
  have hAle : sA.i ≤ min a.size (i + L + 1) := by
    rw [← hA]; exact scan_le ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
  generalize hj : max sA.i i = j
  have hja : j ≤ a.size := by omega
  have hij : i ≤ j := by omega
  have hext : a.extract i j = t.extract r.pos (r.pos + (j - i)) := by rw [hp]; exact extract_piece P.eq hij hja
  have hlast : (sA.stop ≠ .more ∨ sc.scalar = true) → LastOk (r.buf ++ a.extract i j) := fun hc => by
    have := lastOk_scan (buf := r.buf) (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega)
      hval.1 hda (by rw [hA]; exact hc)
      (ht.last sc (.inr hph))
    rwa [hA, hj] at this
  rw [feedFrom_other f hi hph (by rw [hL]; exact hA) hj, hL]
  split
  · trivial
  rename_i h1
  split
  · rename_i hm
    have hjA : j = a.size := by
      simp only [hm, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, true_and, not_or] at h1; omega
    subst hjA
    have hsc : ∀ sc', (Phase.other (sc.carry sA) = .elem sc' ∨ Phase.other (sc.carry sA) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (a.size - i)) := by
      intro sc' h'
      simp only [Phase.other.injEq, reduceCtorEq, false_or] at h'
      subst h'
      have hv := scan_carry_valid (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
        (by rw [hA]; exact hm)
      have hdep := scan_depth (e := min a.size (i + L + 1)) (i := i) ha' (Nat.min_le_left _ _) (by omega) hval.1 hda
      rw [hA] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hi1 := hr.take (P := a) (i := i) (j := a.size) (p := .other (sc.carry sA)) hk1 (by omega) hext rfl hsc
    have ht1 := ht.takeMore (P := a) (i := i) (j := a.size) hk1 (p := .other (sc.carry sA)) rfl
      (shape_rank1 ht.shape rfl (.inr (.inr ⟨_, _, hph, rfl⟩)) rfl rfl rfl)
      (fun sc' h hs => by
        simp only [Phase.other.injEq, reduceCtorEq, false_or] at h
        subst h
        exact hlast (.inr hs))
      (fun _ _ => ⟨_, hph⟩) (fun _ h => by cases h)
      (fun sc' h => by
        simp only [Phase.other.injEq, reduceCtorEq, false_or] at h
        subst h
        exact scanOf_more ha' (ht.scanOf sc (.inr hph)) hi (by omega) hval.1 hda hA hm hj)
      (fun _ h => by cases h)
    exact outcome_end f acc0 P.eq P.le (by simp only [take]; omega) hi1 ht1 hy
  · rename_i hm
    have hm' : sA.stop ≠ .more := fun h => hm h
    split
    · trivial
    rename_i v hv
    have hfv : fromBytes? Json (r.take a i j).buf (valueOptions o 1) = .ok v := by
      rw [← ht.options]; exact otherValue_ok hv
    have hpos : (r.take a i j).pos = r.pos + (j - i) := rfl
    have htx := buf_take hbuf (by omega) hext
    have ht1 := ht.otherEnd hph (r' := r.take a i j) rfl rfl rfl rfl rfl rfl rfl (by rw [hpos]; omega) htx
      (by rw [take_buf]; exact first_append _ (ht.first hk1)) hfv (by rw [take_buf]; exact hlast (.inl hm'))
      (fun hn => by
        have hn0 := numStart_left (by rwa [take_buf] at hn) (ht.first hk1).1
        obtain ⟨k1, k2⟩ := scanOf_num (ht.scanOf sc (.inr hph)) hn0
        have e := scan_eq ha' (Nat.min_le_left _ _) (by omega) hval.1 hda (sc := sc) (i := i)
          (e := min a.size (i + L + 1))
        rw [hA] at e
        obtain ⟨b, hb1, hb2⟩ := scanRef_num_closed (a := a) (min a.size (i + L + 1)) i k1 k2 (by rw [← e]; exact hm')
        rw [← e] at hb1
        have hji : sA.i = j := by
          have := scanRef_ge (a := a) (min a.size (i + L + 1)) sc.norm i
          rw [← e] at this; omega
        rw [hji] at hb1
        have hjlt : j < a.size := by
          rcases Nat.lt_or_ge j a.size with h' | h'
          · exact h'
          · rw [getElem?_neg a j (by omega)] at hb1; cases hb1
        refine ⟨b, ?_, hb2⟩
        rw [show (r.take a i j).pos = base + j by simp only [take]; omega, getElem?_pos t (base + j) (by omega),
          ← getElem_piece P.eq hjlt P.le]
        rw [getElem?_pos a j hjlt] at hb1
        exact hb1)
    exact ih j _ acc _ _ (show 2 * (a.size - j) + 0 < n by omega) hja (show r.pos + (j - i) = _ by omega)
      (hr.rank0 rfl rfl rfl (by simp only [take, closeOther, addOther]; omega)
        (by simp only [take, closeOther, addOther]; omega) rfl rfl)
      ht1 (by rw [vals_snoc (fun _ _ h => by cases h)]; exact hy)

theorem trace_name (P : Piece t a base) {n i : Nat} {r : ArrayReader} {acc : β} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {esc : Bool} (ih : TraceUpTo f o t a base acc0 n) (hn : 2 * (a.size - i) + 1 < n + 1)
    (hi : i < a.size) (hp : r.pos = base + i) (hr : Inside t base r) (ht : Trace o t r ts w)
    (hy : yields f acc0 (vals ts) = some acc) (hph : r.phase = .name esc) :
    Outcome f o t acc0 base (base + a.size) (Id.run (feedFrom f a base i r acc)) := by
  have hs := P.size
  have hle := P.le
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hpU := hr.pos_le
  have ha' : a.size < USize.size := by omega
  generalize hL : r.nameRoom = L
  have hbd := strScan_le ha' (e := min a.size (i + L + 1)) (k := i) (Nat.min_le_left _ _) (by omega) esc
  rcases hA : strScan a (min a.size (i + L + 1)).toUSize i.toUSize esc with ⟨uA, escA, closedA⟩
  rw [hA] at hbd
  simp only at hbd
  generalize hj : max uA.toNat (i + 1) = j
  have hja : j ≤ a.size := by omega
  have hij : i ≤ j := by omega
  have hext : a.extract i j = t.extract r.pos (r.pos + (j - i)) := by rw [hp]; exact extract_piece P.eq hij hja
  rw [feedFrom_name f (u := uA) (esc' := escA) (closed := closedA) (j := j) hi hph (by rw [hL]; exact hA) hj, hL]
  split
  · trivial
  split
  · -- the name ends in the piece
    split
    · split <;> trivial
    rename_i nm hnm
    split
    · trivial
    rename_i r'' hr''
    split
    · trivial
    have hfn : fromBytes? String (r.take a i j).buf (valueOptions o 1) = .ok nm := by
      rw [← ht.options]; exact nameValue_ok hnm
    have hpos : (r.take a i j).pos = r.pos + (j - i) := rfl
    have htx := buf_take hbuf (by omega) hext
    have ht1 := ht.nameEnd hph (r' := r.take a i j) rfl rfl rfl rfl rfl rfl (by rw [hpos]; omega) htx hfn hr''
    obtain ⟨n1, n2, n3, n4⟩ := named_ok hr''
    obtain ⟨c1, c2, c3, c4, c5⟩ := closeName_fields (r.take a i j) r''
    have hpos' : (closeName (r.take a i j) r'').pos = r.pos + (j - i) := by rw [c4, n4]; rfl
    have hbb : (closeName (r.take a i j) r'').bomBytes = r.bomBytes := by rw [c3, n3]; rfl
    have hrk : (closeName (r.take a i j) r'').phase.rank = 0 := by rw [c5]; rfl
    have hib : (closeName (r.take a i j) r'').phase.isBom = false := by rw [c5]; rfl
    exact ih j _ acc _ _ (by rw [hrk]; omega) hja (by rw [hpos']; omega)
      (hr.rank0 (by rw [c1, n1]; rfl) (by rw [c2, n2]; rfl) hbb (by rw [hpos']; omega) (by rw [hpos']; omega) hrk hib)
      ht1 (by rw [vals_snoc (fun _ _ h => by cases h)]; exact hy)
  · -- the name goes on beyond the piece
    split
    · trivial
    rename_i hcl hja'
    have hjA : j = a.size := by omega
    subst hjA
    have hi1 := hr.take (P := a) (i := i) (j := a.size) (p := .name escA) hk1 (by omega) hext rfl
      (fun sc' h' => by rcases h' with h' | h' <;> cases h')
    have ht1 := ht.takeMore (P := a) (i := i) (j := a.size) hk1 (p := .name escA) rfl
      (shape_rank1 ht.shape rfl (.inl ⟨_, _, hph, rfl⟩) rfl rfl rfl)
      (fun sc' h _ => by rcases h with h | h <;> cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by rcases h with h | h <;> cases h)
      (fun _ h => by
        cases h
        have hcf : closedA = false := by simpa using hcl
        rw [hcf] at hA
        exact nameOf_more ha' (E := i + L + 1) (ht.nameOf esc hph) hi (by omega) hA hj)
    exact outcome_end f acc0 P.eq P.le (by simp only [take]; omega) hi1 ht1 hy

end

theorem trace_upTo {a : ByteArray} {base : Nat} (P : Piece t a base) (f : β → α → Id (ForInStep β)) (acc0 : β) (n : Nat) :
    TraceUpTo f o t a base acc0 n := by
  induction n with
  | zero => intro _ _ _ _ _ hn; omega
  | succ n ih =>
  intro i r acc ts w hn hi hp hr ht hy
  have hle := P.le
  by_cases hia : i < a.size
  case neg =>
    obtain rfl : i = a.size := by omega
    rw [feedFrom_end f (Nat.lt_irrefl _)]
    exact outcome_end f acc0 P.eq P.le hp hr ht hy
  have hrk := Phase.rank_le r.phase
  by_cases hk0 : r.phase.rank = 0
  · have hpU : r.pos < t.size := by omega
    have hB : a[i] = t[r.pos] := by rw [getElem_piece P.eq hia P.le]; simp only [hp]
    rw [feedFrom_byte f hia hk0, hB]
    cases h1 : stepByte r t[r.pos] (r.posIn a base r.pos) with
    | error e => trivial
    | ok r' =>
      obtain ⟨hi1, hp1⟩ := stepByte_inside hr hk0 hpU rfl h1
      obtain ⟨ts', w', ht', he⟩ := stepByte_trace hr ht hk0 hpU h1
      exact ih (i + 1) r' acc ts' w' (by have := Phase.rank_le r'.phase; omega) (by omega) (by omega) hi1 ht'
        (by rw [vals, he]; exact hy)
  · have hk1 : r.phase.rank = 1 := by omega
    have hn' : 2 * (a.size - i) + 1 < n + 1 := by rw [hk1] at hn; exact hn
    rcases Phase.rank_cases hk1 with ⟨esc, h⟩ | ⟨sc, h⟩ | ⟨sc, h⟩
    · exact trace_name P ih hn' hia hp hr ht hy h
    · exact trace_other P ih hn' hia hp hr ht hy h
    · exact trace_elem P ih hn' hia hp hr ht hy h

/-- Reading a piece of the text `t` from its start, with the reader at its byte 0 and a trace, gives an error, or a reader at
the end of the piece with a trace, or the stop of the function, with the trace up to the element where it stopped. -/
theorem feedFrom_trace {a : ByteArray} {base : Nat} (P : Piece t a base) (f : β → α → Id (ForInStep β)) (acc0 : β)
    {r : ArrayReader} {acc : β} {ts : List (ByteArray × Tok α)} {w : ByteArray} (hp : r.pos = base) (hr : Inside t base r)
    (ht : Trace o t r ts w) (hy : yields f acc0 (vals ts) = some acc) :
    Outcome f o t acc0 base (base + a.size) (Id.run (feedFrom f a base 0 r acc)) :=
  trace_upTo P f acc0 _ 0 r acc ts w (Nat.lt_succ_self _) (Nat.zero_le _) (by omega) hr ht hy

theorem piece_of {a : ByteArray} {base : Nat} (hs : t.size < USize.size) (ha : t.extract base (base + a.size) = a)
    (hab : base + a.size ≤ t.size) : Piece t a base := ⟨hs, ha, hab⟩

theorem slice_prefix {a : ByteArray} {base k : Nat} (ha : t.extract base (base + a.size) = a) (hk : k ≤ a.size) :
    t.extract base (base + (a.extract 0 k).size) = a.extract 0 k := by
  have e := extract_piece (i := 0) (j := k) ha (Nat.zero_le _) hk
  rw [ByteArray.size_extract, Nat.min_eq_left hk, Nat.sub_zero, e]
  congr 1 <;> omega

theorem slice_tail {a : ByteArray} {base : Nat} (ha : t.extract base (base + a.size) = a) (h0 : 0 < a.size) :
    t.extract (base + 1) (base + 1 + (a.extract 1 a.size).size) = a.extract 1 a.size := by
  have e := extract_piece (i := 1) (j := a.size) ha h0 (Nat.le_refl _)
  rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_refl _), e]

/-- `feed` keeps the trace: the byte order mark is read byte by byte, and a piece that passes the limit `maxBytes` is read up
to it, then refused (`feed_inLimit` gives that a reader that goes on is within the limit). -/
theorem feed_trace (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) :
    ∀ (n : Nat) (piece : ByteArray) (r : ArrayReader) (acc : β) (ts : List (ByteArray × Tok α)) (w : ByteArray),
      piece.size = n → t.extract r.pos (r.pos + piece.size) = piece → r.pos + piece.size ≤ t.size →
      Inside t r.pos r → Trace o t r ts w → yields f acc0 (vals ts) = some acc →
      Outcome f o t acc0 r.pos (r.pos + piece.size) (Id.run (feed f r piece acc)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro piece r acc ts w hn ha hab hr ht hy
  by_cases hb : StartsBom r piece
  · have h0 : 0 < piece.size := hb.1
    rw [feed_bom f hb, Id.run_bind]
    have hX := feedFrom_trace (a := piece.extract 0 1) (piece_of hs (slice_prefix ha h0)
      (by rw [ByteArray.size_extract]; omega)) f acc0 rfl hr ht hy
    generalize Id.run (feedFrom f (piece.extract 0 1) r.pos 0 r acc) = x at hX ⊢
    rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
    · trivial
    · obtain ⟨hp', hi', ts', w', ht', hy'⟩ := hX
      have hsz : (piece.extract 0 1).size = 1 := by rw [ByteArray.size_extract]; omega
      have hsz' : (piece.extract 1 piece.size).size = piece.size - 1 := by rw [ByteArray.size_extract]; omega
      rw [hsz] at hp' hi'
      have := ih (piece.size - 1) (by omega) (piece.extract 1 piece.size) r' acc' ts' w' hsz'
        (by rw [hp']; exact slice_tail ha h0) (by rw [hsz', hp']; omega) (by rw [hp']; exact hi') ht' hy'
      rw [hsz', hp', show r.pos + 1 + (piece.size - 1) = r.pos + piece.size by omega] at this
      exact this.mono (by omega) (fun _ _ _ => rfl) (Nat.le_refl _)
    · exact hX.mono (Nat.le_refl _) (fun _ _ h => by cases h) (by rw [ByteArray.size_extract]; omega)
  · cases hm : r.options.read.limits.maxBytes with
    | none =>
      rw [feed_none f hb hm]
      exact feedFrom_trace (piece_of hs ha hab) f acc0 rfl hr ht hy
    | some m =>
      by_cases hle : piece.size ≤ m + r.bomBytes - r.pos
      · rw [feed_fits f hb hm hle]
        exact feedFrom_trace (piece_of hs ha hab) f acc0 rfl hr ht hy
      · rw [feed_over f hb hm hle, Id.run_bind]
        have hX := feedFrom_trace (a := piece.extract 0 (m + r.bomBytes - r.pos))
          (piece_of hs (slice_prefix ha (by omega)) (by rw [ByteArray.size_extract]; omega)) f acc0 rfl hr ht hy
        generalize Id.run (feedFrom f (piece.extract 0 (m + r.bomBytes - r.pos)) r.pos 0 r acc) = x at hX ⊢
        rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
        · trivial
        · trivial
        · exact hX.mono (Nat.le_refl _) (fun _ _ h => by cases h) (by rw [ByteArray.size_extract]; omega)

/-- The reader `r'`, after `r` in the text, has skipped the byte order mark that `r` skipped. -/
theorem Trace.bom_le {base : Nat} {r r' : ArrayReader} {ts ts' : List (ByteArray × Tok α)} {w w' : ByteArray}
    (hi : Inside t base r) (ht : Trace o t r ts w) (ht' : Trace o t r' ts' w') (hb' : r'.phase.isBom = false)
    (hp : r.pos ≤ r'.pos) : r.bomBytes ≤ r'.bomBytes := by
  rcases ht.bom with h | ⟨h, -, h3, hEF, -, -⟩
  · omega
  · have := hi.bom_le
    have := hi.mark_le
    rw [h, ht'.bom_skipped hb' (fun _ => by omega) (by omega) hEF]
    exact Nat.le_refl _

/-- Outside a byte order mark, the reader is within the limit `maxBytes`, the byte order mark not counted. -/
@[expose] def InLimit (r : ArrayReader) : Prop :=
  r.phase.isBom = false → ∀ m, r.options.read.limits.maxBytes = some m → r.pos ≤ m + r.bomBytes

/-- A reader that goes on is within the limit `maxBytes`. -/
@[expose] def FedInLimit : Except StreamError (Fed β) → Prop
  | .ok (.more r _) => InLimit r
  | _ => True

/-- `feed` keeps the reader within the limit `maxBytes`: a piece that passes it is refused. -/
theorem feed_inLimit (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) :
    ∀ (n : Nat) (piece : ByteArray) (r : ArrayReader) (acc : β) (ts : List (ByteArray × Tok α)) (w : ByteArray),
      piece.size = n → t.extract r.pos (r.pos + piece.size) = piece → r.pos + piece.size ≤ t.size →
      Inside t r.pos r → Trace o t r ts w → yields f acc0 (vals ts) = some acc → InLimit r →
      FedInLimit (Id.run (feed f r piece acc)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro piece r acc ts w hn ha hab hr ht hy hl
  by_cases hb : StartsBom r piece
  · have h0 : 0 < piece.size := hb.1
    have hpre : r.pos ≤ 2 ∧ ∃ h : 0 < t.size, t[0] = 0xEF := by
      have h3 := hb.2.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with h3 | ⟨⟨hst, hp0⟩, hpc⟩
      · cases hph : r.phase with
        | bom rest =>
          obtain ⟨hpr, hr12⟩ := hr.bom rest hph
          obtain ⟨-, -, -, h0', hEF, -⟩ := ht.inBom rest hph
          exact ⟨by omega, h0', hEF⟩
        | _ => rw [hph] at h3; cases h3
      · have e := getElem_piece ha h0 hab
        rw [getElem?_pos piece 0 h0, Option.some.injEq] at hpc
        refine ⟨by omega, by omega, ?_⟩
        rw [← hpc, e]
        simp only [hp0, Nat.add_zero]
    rw [feed_bom f hb, Id.run_bind]
    have hX := feedFrom_trace (a := piece.extract 0 1) (piece_of hs (slice_prefix ha h0)
      (by rw [ByteArray.size_extract]; omega)) f acc0 rfl hr ht hy
    generalize Id.run (feedFrom f (piece.extract 0 1) r.pos 0 r acc) = x at hX ⊢
    rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
    · trivial
    · obtain ⟨hp', hi', ts', w', ht', hy'⟩ := hX
      have hsz : (piece.extract 0 1).size = 1 := by rw [ByteArray.size_extract]; omega
      have hsz' : (piece.extract 1 piece.size).size = piece.size - 1 := by rw [ByteArray.size_extract]; omega
      rw [hsz] at hp' hi'
      refine ih (piece.size - 1) (by omega) (piece.extract 1 piece.size) r' acc' ts' w' hsz'
        (by rw [hp']; exact slice_tail ha h0) (by rw [hsz', hp']; omega) (by rw [hp']; exact hi') ht' hy' ?_
      intro hb' m _
      obtain ⟨hp2, h0', hEF⟩ := hpre
      have := ht'.bom_skipped hb' (fun _ => by omega) h0' hEF
      omega
    · trivial
  · cases hm : r.options.read.limits.maxBytes with
    | none =>
      rw [feed_none f hb hm]
      have hX := feedFrom_trace (piece_of hs ha hab) f acc0 rfl hr ht hy
      generalize Id.run (feedFrom f piece r.pos 0 r acc) = x at hX ⊢
      rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
      · trivial
      · obtain ⟨-, -, ts', w', ht', -⟩ := hX
        intro _ m' hm'
        rw [ht'.options, ← ht.options, hm] at hm'
        cases hm'
      · trivial
    | some m =>
      by_cases hle : piece.size ≤ m + r.bomBytes - r.pos
      · rw [feed_fits f hb hm hle]
        have hX := feedFrom_trace (piece_of hs ha hab) f acc0 rfl hr ht hy
        generalize Id.run (feedFrom f piece r.pos 0 r acc) = x at hX ⊢
        rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
        · trivial
        · obtain ⟨hp', -, ts', w', ht', -⟩ := hX
          intro hb' m' hm'
          rw [ht'.options, ← ht.options, hm] at hm'
          cases hm'
          cases hbr : r.phase.isBom
          · have hle2 := hl hbr m hm
            have hmono := ht.bom_le hr ht' hb' (by omega)
            omega
          · obtain ⟨rest, hph⟩ : ∃ rest, r.phase = .bom rest := by
              cases h : r.phase <;> simp_all [Phase.isBom]
            obtain ⟨hpr, hr12⟩ := hr.bom rest hph
            obtain ⟨hsk, -, -, h0', hEF, -⟩ := ht.inBom rest hph
            have hp0 : piece.size = 0 := by
              apply Classical.byContradiction
              intro hne
              exact hb ⟨by omega, by rw [ht.options]; exact hsk, by simp [hph, Phase.isBom]⟩
            have := ht'.bom_skipped hb' (fun _ => by omega) h0' hEF
            omega
        · trivial
      · rw [feed_over f hb hm hle, Id.run_bind]
        generalize Id.run (feedFrom f (piece.extract 0 (m + r.bomBytes - r.pos)) r.pos 0 r acc) = x
        rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩ <;> trivial

theorem inside_start (o : StreamOptions) (t : ByteArray) : Inside t 0 (start o) := by
  have := (ready_start o).inside.append_right (R := t)
  rwa [ByteArray.empty_append] at this

theorem trace_start (o : StreamOptions) (t : ByteArray) : Trace o t (start o) ([] : List (ByteArray × Tok α)) .empty where
  options := rfl
  shape := ⟨rfl, rfl⟩
  ws := fun _ h => by cases h
  ws_end := allWs_empty
  valid := fun _ h => by cases h
  count := rfl
  others := rfl
  bom := .inl rfl
  text := fun _ => by simp only [mid, start, Phase.rank]; simp [render]
  inBom := fun rest h => by cases h
  first := fun h => by cases h
  last := fun sc h => by rcases h with h | h <;> cases h
  scalar := fun sc h => by cases h
  depth := fun h => absurd rfl h
  depthArr := fun h => by cases h
  distinct := fun _ => ⟨List.nodup_nil, fun sc h => by simp [start] at h⟩
  scanOf := fun sc h => by rcases h with h | h <;> cases h
  nameOf := fun esc h => by cases h
  pend := fun _ _ ts' w' x h => by rcases h with ⟨v, h⟩ | ⟨n, v, h⟩ <;> exact absurd h nil_ne_snoc

theorem finish_complete {r : ArrayReader} {acc acc' : β} {n : Nat} {others : Array (String × Json)}
    (h : r.finish acc = .ok (.complete acc' n others)) :
    r.phase = .after ∧ acc' = acc ∧ n = r.count ∧
      others = (match r.options.target with | .root => #[] | .member _ => r.others.filterMap id) := by
  unfold ArrayReader.finish at h
  cases hph : r.phase <;> simp only [hph] at h
  all_goals first | (cases h; done) | skip
  · split at h <;> cases h
  · split at h <;> cases h
  · refine ⟨rfl, ?_⟩
    cases htg : r.options.target <;> simp only [htg] at h ⊢
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · cases h

theorem finish_ne_stopped {r : ArrayReader} {acc acc' : β} {n : Nat} : r.finish acc ≠ .ok (.stopped acc' n) := by
  intro h
  unfold ArrayReader.finish at h
  cases hph : r.phase <;> simp only [hph] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' split at h) <;> cases h

theorem foldPieces_one (f : β → α → Id (ForInStep β)) (r : ArrayReader) (acc : β) :
    Id.run (foldPieces f r acc [t]) =
      match Id.run (feed f r t acc) with
      | .error e => .error e
      | .ok (.stopped acc n) => .ok (.stopped acc n)
      | .ok (.more r acc) => r.finish acc := by
  simp only [foldPieces, Id.run_bind]
  generalize Id.run (feed f r t acc) = x
  rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩ <;> rfl

theorem outcome_start (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) :
    Outcome f o t acc0 0 t.size (Id.run (feed f (start o) t acc0)) := by
  have := feed_trace (o := o) f acc0 hs t.size t (start o) acc0 [] .empty rfl
    (by simp only [start, Nat.zero_add, ByteArray.extract_zero_size]) (by simp only [start, Nat.zero_add, Nat.le_refl])
    (inside_start o t) (trace_start o t) rfl
  simpa only [start, Nat.zero_add] using this

theorem inLimit_start (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) :
    FedInLimit (Id.run (feed f (start o) t acc0)) := by
  have := feed_inLimit (o := o) f acc0 hs t.size t (start o) acc0 [] .empty rfl
    (by simp only [start, Nat.zero_add, ByteArray.extract_zero_size]) (by simp only [start, Nat.zero_add, Nat.le_refl])
    (inside_start o t) (trace_start o t) rfl (fun _ _ _ => Nat.zero_le _)
  simpa only [start, Nat.zero_add] using this

/-- A fold of the one piece `t` that is complete: the reader is at the end of `t`, after the array, with a trace whose values
were handed to `f`, from `acc0` to `acc`; `n` counts them, and `others` are the other members kept. Under `maxBytes := some m`,
`t.size ≤ m + r.bomBytes`. -/
theorem foldPieces_complete (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) {acc : β} {n : Nat}
    {others : Array (String × Json)} (h : Id.run (foldPieces f (start o) acc0 [t]) = .ok (.complete acc n others)) :
    ∃ r ts w, Trace o t r ts w ∧ r.pos = t.size ∧ r.phase = .after ∧ yields f acc0 (vals ts) = some acc ∧
      n = (vals ts).length ∧ others = (match o.target with | .root => #[] | .member _ => r.others.filterMap id) ∧
      ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + r.bomBytes := by
  have hO := outcome_start (o := o) f acc0 hs
  have hL := inLimit_start (o := o) f acc0 hs
  rw [foldPieces_one] at h
  generalize Id.run (feed f (start o) t acc0) = x at hO hL h
  rcases x with e | ⟨r, acc'⟩ | ⟨acc', k⟩
  · cases h
  · obtain ⟨hp, -, ts, w, ht, hy⟩ := hO
    obtain ⟨hph, rfl, rfl, rfl⟩ := finish_complete h
    refine ⟨r, ts, w, ht, hp, hph, hy, ?_, by rw [ht.options], fun m hm => ?_⟩
    · rw [ht.count, vals, List.length_map]
    · rw [← hp]
      exact hL (by rw [hph]; rfl) m (by rw [ht.options]; exact hm)
  · cases h

/-- A fold of the one piece `t` that `f` stopped: the reader is after the element at which `f` stopped, with a trace whose
values were handed to `f`, and `n` counts them. -/
theorem foldPieces_stopped (f : β → α → Id (ForInStep β)) (acc0 : β) (hs : t.size < USize.size) {acc : β} {n : Nat}
    (h : Id.run (foldPieces f (start o) acc0 [t]) = .ok (.stopped acc n)) :
    ∃ r ts w, Trace o t r ts w ∧ r.phase = .arrAfter ∧ n = (vals ts).length ∧ Stops f acc0 (vals ts) acc ∧
      StopAt 0 t.size r ts w := by
  have hO := outcome_start (o := o) f acc0 hs
  rw [foldPieces_one] at h
  generalize Id.run (feed f (start o) t acc0) = x at hO h
  rcases x with e | ⟨r, acc'⟩ | ⟨acc', k⟩
  · cases h
  · exact absurd h finish_ne_stopped
  · cases h
    obtain ⟨r, ts, w, ht, hph, hc, hst, hat⟩ := hO
    exact ⟨r, ts, w, ht, hph, by rw [← hc, ht.count, vals, List.length_map], hst, hat⟩

/-! ## What `read` reads -/

/-- What is known of the bytes of a member: the name is read as its string, another member as its tree, with no whitespace
around it, and each element as its value, with no whitespace around it. -/
@[expose] def Member.Valid (o : StreamOptions) : Member α → Prop
  | .other x n y v => fromBytes? String x (valueOptions o 1) = .ok n ∧ fromBytes? Json y (valueOptions o 1) = .ok v ∧ Tight y
  | .target x n es => fromBytes? String x (valueOptions o 1) = .ok n ∧
      ∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2 ∧ Tight e.1

theorem Trace.valid_of {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    {k : Tok α} (hk : k ∈ ts.map (·.2)) : k.Valid o := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  exact ht.valid p hp

theorem Trace.member_valid {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} (ht : Trace o t r ts w)
    {ms : List (Member α)} {ks : List (Tok α)} (hks : ts.map (·.2) = objPre ms ++ ks) {m : Member α} (hm : m ∈ ms) :
    m.Valid o := by
  have hin : ∀ k ∈ m.toks, k.Valid o := fun k hk => ht.valid_of (by
    rw [hks, objPre]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (mem_joinSep (List.mem_map.2 ⟨m, hm, rfl⟩) hk)))
  cases m with
  | other x n y v =>
    exact ⟨hin (.name x n) (by simp [Member.toks]), hin (.other y n v) (by simp [Member.toks])⟩
  | target x n es =>
    refine ⟨hin (.name x n) (by simp [Member.toks]), fun e he => hin (.elem e.1 e.2) ?_⟩
    simp only [Member.toks, List.mem_append]
    exact .inl (.inr (mem_elemsTok he))

omit [FromJson α] in
theorem yields_push (acc : Array α) (xs : List α) :
    yields (fun (a : Array α) x => (pure (.yield (a.push x)) : Id (ForInStep (Array α)))) acc xs = some (acc ++ xs.toArray) := by
  induction xs generalizing acc with
  | nil => simp [yields]
  | cons x xs ih => simp [yields, ih]

/-- What `read` gives on one piece `t`: the reader read all of `t`, which is the byte order mark, the tokens `ts` each after
its whitespace, and the whitespace `w`; the values returned are those of the elements among the tokens, and the other members
returned are those kept from the other members among the tokens. With `repeatedNames := .reject` the names of the other
members are distinct, and under `maxBytes := some m`, `t.size ≤ m + r.bomBytes`. -/
theorem read_trace (hs : t.size < USize.size) {xs : Array α} {others : Array (String × Json)}
    (h : ArrayReader.read α [t] o = .ok (xs, others)) :
    ∃ r ts w, Trace o t r ts w ∧ r.pos = t.size ∧ r.phase = .after ∧ t = t.extract 0 r.bomBytes ++ render ts ++ w ∧
      xs.toList = vals ts ∧
      others = (match o.target with
        | .root => #[]
        | .member _ => (keepOthers o.read.repeatedNames (pairsOf (ts.map (·.2)))).1.filterMap id) ∧
      (o.read.repeatedNames = .reject → (otherNames (ts.map (·.2))).Nodup) ∧
      ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + r.bomBytes := by
  unfold ArrayReader.read at h
  split at h
  · rename_i xs' n' others' hF
    cases h
    obtain ⟨r, ts, w, ht, hp, hph, hy, -, ho, hlim⟩ := foldPieces_complete _ #[] hs hF
    refine ⟨r, ts, w, ht, hp, hph, ?_, ?_, ?_, fun hr => (ht.distinct hr).1, hlim⟩
    · have e := ht.text (by rw [hph]; rfl)
      rwa [mid_rank0 (by rw [hph]; rfl), hp, ByteArray.extract_zero_size] at e
    · rw [yields_push, Option.some.injEq] at hy
      rw [← hy, List.toList_toArray, Array.toList_append, List.toList_toArray]
      rfl
    · rw [ho]
      cases o.target with
      | root => rfl
      | member _ =>
        simp only
        rw [← ht.others]
  · rename_i xs' n' hF
    obtain ⟨r, ts, w, -, -, -, ⟨ys, x, a, -, -, hd⟩, -⟩ := foldPieces_stopped _ #[] hs hF
    cases hd
  · cases h

/-- What `read` gives on one piece `t`, for the array at the root: `t` is the byte order mark, then `[`, the elements
separated by `,`, and `]`, with whitespace around each; the elements are read as the values returned, and have no whitespace
around them. The limit on the depth leaves room for the array (`tooDeep o 1 = false`), and under `maxBytes := some m`,
`t.size ≤ m + r.bomBytes`. -/
theorem read_root (hs : t.size < USize.size) {xs : Array α} {others : Array (String × Json)}
    (h : ArrayReader.read α [t] o = .ok (xs, others)) (hroot : o.target = .root) :
    ∃ r ts w es, Trace o t r ts w ∧ t = t.extract 0 r.bomBytes ++ render ts ++ w ∧
      ts.map (·.2) = .punct 0x5B :: elemsTok es ++ [.punct 0x5D] ∧ xs.toList = es.map (·.2) ∧
      (∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2 ∧ Tight e.1) ∧ others = #[] ∧ tooDeep o 1 = false ∧
      ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + r.bomBytes := by
  obtain ⟨r, ts, w, ht, -, hph, htext, hxs, ho, -, hlim⟩ := read_trace hs h
  have hS := ht.shape
  simp only [Shape, hph, ht.options, hroot] at hS
  obtain ⟨es, hks⟩ := hS
  have hel : elemsOf (ts.map (·.2)) = es := by
    rw [hks]
    simp only [List.cons_append, elemsOf, elemsOf_append, elemsOf_elemsTok, List.append_nil]
  refine ⟨r, ts, w, es, ht, htext, hks, by rw [hxs, vals, hel], fun e he => ?_, by rw [ho, hroot], ?_, hlim⟩
  · exact ht.valid_of (k := .elem e.1 e.2) (mem_elemsOf (by rw [hel]; exact he))
  · rw [← outer_root hroot]
    exact ht.depthArr (by rw [hks]; exact List.mem_cons_self ..)

/-- What `read` gives on one piece `t`, for the array that is the value of the member `nm`: `t` is the byte order mark, then
`{`, the members separated by `,`, and `}`, with whitespace around each token; one member is that with the array, named `nm`,
whose elements are read as the values returned; the others have other names, and those kept are returned. With
`repeatedNames := .reject` the names of all members are distinct; the limit on the depth leaves room for the object and the
array (`tooDeep o 2 = false`); and under `maxBytes := some m`, `t.size ≤ m + r.bomBytes`. -/
theorem read_member (hs : t.size < USize.size) {xs : Array α} {others : Array (String × Json)}
    (h : ArrayReader.read α [t] o = .ok (xs, others)) {nm : String} (hm : o.target = .member nm) :
    ∃ r ts w before x es after, Trace o t r ts w ∧ t = t.extract 0 r.bomBytes ++ render ts ++ w ∧
      ts.map (·.2) = objPre (before ++ .target x nm es :: after) ++ [.punct 0x7D] ∧
      (∀ m ∈ before ++ after, m.isTarget = false ∧ m.Fits o) ∧
      (∀ m ∈ before ++ .target x nm es :: after, m.Valid o) ∧ xs.toList = es.map (·.2) ∧
      others = (keepOthers o.read.repeatedNames ((before ++ after).flatMap Member.pairs)).1.filterMap id ∧
      (o.read.repeatedNames = .reject → ((before ++ .target x nm es :: after).map Member.name).Nodup) ∧
      tooDeep o 2 = false ∧ ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + r.bomBytes := by
  obtain ⟨r, ts, w, ht, -, hph, htext, hxs, ho, hnd, hlim⟩ := read_trace hs h
  have hS := ht.shape
  simp only [Shape, hph, ht.options, hm] at hS
  obtain ⟨hf, ms, ⟨hfit, hcount⟩, hks⟩ := hS
  rw [hf] at hcount
  obtain ⟨before, m, after, rfl, hmt, hb, ha⟩ := countP_eq_one hcount
  cases m with
  | other => cases hmt
  | target x n es =>
  have hn : n = nm := by
    have := hfit _ (List.mem_append_right _ (List.mem_cons_self ..))
    simpa [Member.Fits, isTargetName, hm] using this
  subst hn
  have hba : ∀ m ∈ before ++ after, m.isTarget = false := fun m hm' => by
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact hb m hm'
    · exact ha m hm'
  have hel : elemsOf (ts.map (·.2)) = es := by
    rw [hks, objPre]
    simp only [List.cons_append, elemsOf_append, elemsOf_joinSep, List.map_append, List.map_cons, List.flatMap_append,
      List.flatMap_cons, elemsOf_others hb, elemsOf_others ha, elemsOf_toks, elemsOf, List.append_nil, List.nil_append]
  have hpa : pairsOf (ts.map (·.2)) = (before ++ after).flatMap Member.pairs := by
    rw [hks, objPre]
    simp only [List.cons_append, pairsOf, pairsOf_append, pairsOf_joinSep, List.flatMap_map, pairsOf_toks,
      List.append_nil, List.flatMap_append, List.flatMap_cons]
    rfl
  have hfit' : ∀ m ∈ before ++ after, m.Fits o := fun m hm' => hfit m (by
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact List.mem_append_left _ hm'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm'))
  refine ⟨r, ts, w, before, x, es, after, ht, htext, hks, fun m hm' => ⟨hba m hm', hfit' m hm'⟩,
    fun m hm' => ht.member_valid hks hm', by rw [hxs, vals, hel], by rw [ho, hm, hpa], fun hr => ?_, ?_, hlim⟩
  · have h1 := hnd hr
    rw [otherNames, hpa, names_pairs hba] at h1
    rw [List.map_append, List.map_cons]
    refine (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨fun hin => ?_, by rw [← List.map_append]; exact h1⟩)
    rw [← List.map_append] at hin
    obtain ⟨m, hm', hmn⟩ := List.mem_map.1 hin
    have hf := hfit' m hm'
    have hT := hba m hm'
    cases m with
    | other x' n' y' v' =>
      simp only [Member.Fits, Member.name] at hf hmn
      rw [hmn] at hf
      simp [isTargetName, hm] at hf
    | target => cases hT
  · rw [← outer_member hm]
    refine ht.depthArr ?_
    rw [hks, objPre]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (mem_joinSep (List.mem_map.2 ⟨_,
      List.mem_append_right _ (List.mem_cons_self ..), rfl⟩) ?_))
    simp [Member.toks]

end

end JsonLib.StreamTrace
