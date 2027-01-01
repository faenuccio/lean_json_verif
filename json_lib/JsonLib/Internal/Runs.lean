/-
# Runs of scalars in the writer

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

In the compact layout, where two or more elements of an array (or members of an object) in a row are neither arrays nor objects,
in the fast mode (`-K cRoutines=true`) the compiled program writes them all with one call of `pushRun`: commas, names with their
colons, and values. The routine asks for room once for each value and writes with raw stores, the digits of a number eight at a
time at their final place (`json_lib_push_run` in `c/routines.c`). `writePlain` is `writeNear` with these runs, and
`writePlain_eq` says that it writes the same text. All in Lean, the default, the library keeps `writeNear` (`JsonLib/Write.lean`).
-/
module

public import JsonLib.Internal.Write
import JsonLib.Internal.CRoutine

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- Not an array or object. -/
@[inline] def isScalar : Json → Bool
  | .arr _ | .obj _ _ => false
  | _ => true

/-- The first position from `i` on that is not below `n` and the size, or holds an array or object. -/
def scalarEnd (values : @& Array Json) (n i : @& Nat) : Nat :=
  if h : i < n ∧ i < values.size then
    if isScalar values[i] then scalarEnd values n (i + 1) else i
  else i
termination_by n - i

theorem scalarEnd_spec (values : Array Json) (n i : Nat) :
    i ≤ scalarEnd values n i ∧
    (i ≤ n → i ≤ values.size → scalarEnd values n i ≤ n ∧ scalarEnd values n i ≤ values.size) ∧
    ∀ k (hk : k < values.size), i ≤ k → k < scalarEnd values n i → isScalar values[k] = true := by
  induction i using scalarEnd.induct values n with
  | case1 i h hs ih =>
    rw [scalarEnd, dite_eq_left h, ite_eq_left hs]
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨by omega, fun _ _ => ih2 (by omega) (by omega), fun k hk hik hkj => ?_⟩
    by_cases e : k = i
    · subst e; exact hs
    · exact ih3 k hk (by omega) hkj
  | case2 i h hs =>
    rw [scalarEnd, dite_eq_left h, ite_eq_right hs]
    exact ⟨Nat.le_refl _, fun h1 h2 => ⟨h1, h2⟩, fun k _ h1 h2 => absurd h2 (by omega)⟩
  | case3 i h =>
    rw [scalarEnd, dite_eq_right h]
    exact ⟨Nat.le_refl _, fun h1 h2 => ⟨h1, h2⟩, fun k _ h1 h2 => absurd h2 (by omega)⟩

-- `scalarEnd` in C: the tags of the values, without a call for each (`json_lib_scalar_end`).
c_routine @[extern "json_lib_scalar_end"] def scalarEndC (values : @& Array Json) (n i : @& Nat) : Nat := scalarEnd values n i
c_routine @[csimp] theorem scalarEnd_c : @scalarEnd = @scalarEndC := by funext vs n i; rfl

/-- The elements (or members) from `i` to `j - 1` in the compact layout: a comma before each but the first of the array or
object, for a member its name and a colon, then the value as `pushScalar` writes it, in the usual form of numbers (not that of
ECMAScript, which only `writeCanonical` uses, and which does not go through runs). -/
def pushRun (ascii isObject : Bool) (names : @& Array String) (values : @& Array Json) (i j : @& Nat) (out : String) :
    String :=
  if i < j then
    let out := if i = 0 then out else out.push ','
    let out := if isObject then (pushString ascii out (names.getD i "")).push ':' else out
    pushRun ascii isObject names values (i + 1) j (pushScalar ascii false (some 5000) out (values.getD i .null))
  else out
termination_by j - i

-- `pushRun` in C (`json_lib_push_run`). The routine reads the values as the compiled program lays out `Json` in memory; see
-- "What has to be trusted" in `README.md`.
c_routine @[extern "json_lib_push_run"] def pushRunC (ascii isObject : Bool) (names : @& Array String)
    (values : @& Array Json) (i j : @& Nat) (out : String) : String := pushRun ascii isObject names values i j out
c_routine @[csimp] theorem pushRun_c : @pushRun = @pushRunC := by funext ascii o ns vs i j out; rfl

-- `allCopied` from the start, which the routine for runs calls for strings of more than 32 bytes.
c_routine @[export json_lib_all_copied_lean] def allCopiedOwned (ascii : Bool) (s : String) : Bool := allCopied ascii s 0

-- `pushParts`, which the routine for runs calls for a number whose coefficient or exponent is not a scalar.
c_routine @[export json_lib_push_parts_lean] def pushPartsOwned (out : String) (neg : Bool) (coeff : Nat) (exp : Int) :
    String := pushParts out neg coeff exp false (some 5000)

/-- How far a run may go: the number of elements, or of members (pairs of a name and a value). -/
@[inline] def runBound (isObject : Bool) (names : @& Array String) (values : @& Array Json) : Nat :=
  if isObject then min values.size names.size else values.size

/-- The whitespace of the compact layout. -/
def plainSpace : Space := ⟨fun _ => "", fun _ => "", fun _ => "", "", false, some 5000⟩

theorem sizeOf_drop_le : ∀ (l : List Json) (i j : Nat), i ≤ j → sizeOf (l.drop j) ≤ sizeOf (l.drop i)
  | [], _, _, _ => by simp
  | _ :: _, 0, 0, _ => Nat.le_refl _
  | a :: l, 0, j + 1, _ => by
    have := sizeOf_drop_le l 0 j (Nat.zero_le _)
    simp only [List.drop_zero, List.drop_succ_cons, List.cons.sizeOf_spec, ge_iff_le] at this ⊢; omega
  | _ :: l, i + 1, j + 1, h => by simpa using sizeOf_drop_le l i j (by omega)
  | _ :: _, _ + 1, 0, h => absurd h (by omega)

/-- `writeNear` in the compact layout, with `pure` for `flush`, and runs of scalars written by `pushRun`. -/
def writePlain (ascii : Bool) (room : Nat) (isObject : Bool) (names : @& Array String) (values : @& Array Json) (i depth : Nat)
    (out : String) : String :=
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    if i + 1 < (runBound isObject names values) ∧ isScalar values[i] = true ∧
        isScalar (values.getD (i + 1) .null) = true then
      writePlain ascii room isObject names values
        (scalarEnd values (runBound isObject names values) (i + 2)) depth
        (pushRun ascii isObject names values i
          (scalarEnd values (runBound isObject names values) (i + 2)) out)
    else
      let out := if i = 0 then out else out.push ','
      let out :=
        if o : isObject then (pushString ascii out (names[i]'(h.2.resolve_left (by simp [o])))).push ':'
        else out
      match _ : values[i]'h.1 with
      | .arr es =>
        let out := match room with
          | 0 => Id.run (writeFrom pure plainSpace ascii false #[] es 0 (depth + 1) .nil (out.push '['))
          | room + 1 => writePlain ascii room false #[] es 0 (depth + 1) (out.push '[')
        writePlain ascii room isObject names values (i + 1) depth out
      | .obj ns vs =>
        let out := match room with
          | 0 => Id.run (writeFrom pure plainSpace ascii true ns.keys vs 0 (depth + 1) .nil (out.push '{'))
          | room + 1 => writePlain ascii room true ns.keys vs 0 (depth + 1) (out.push '{')
        writePlain ascii room isObject names values (i + 1) depth out
      | v => writePlain ascii room isObject names values (i + 1) depth (pushScalar ascii false (some 5000) out v)
  else out.push (if isObject then '}' else ']')
termination_by sizeOf (values.toList.drop i)
decreasing_by
  · have e := sizeOf_drop h.1
    have := sizeOf_drop_le values.toList (i + 1)
      (scalarEnd values (runBound isObject names values) (i + 2))
      (by have := (scalarEnd_spec values (runBound isObject names values) (i + 2)).1; omega)
    omega
  all_goals
    have e := sizeOf_drop h.1
    try rw [‹values[i] = Json.arr _›] at e
    try rw [‹values[i] = Json.obj _ _›] at e
    try (obtain ⟨vs⟩ := vs)
    try (obtain ⟨es⟩ := es)
    simp only [Json.arr.sizeOf_spec, Json.obj.sizeOf_spec, Array.mk.sizeOf_spec, List.drop_zero, gt_iff_lt] at e ⊢
    omega

/-- `writeValueFast` in the compact layout, with `pure` for `flush`. -/
def writePlainValue (ascii : Bool) (j : @& Json) (out : String) : String :=
  match j with
  | .arr es => writePlain ascii nearRoom false #[] es 0 1 (out.push '[')
  | .obj ns vs => writePlain ascii nearRoom true ns.keys vs 0 1 (out.push '{')
  | j => pushScalar ascii false (some 5000) out j

/-- Writing a run of scalars from `i` to `j` is writing them one after the other. -/
theorem writeNear_run {ascii : Bool} {room : Nat} {o : Bool} {ns : Array String} {vs : Array Json} {d : Nat} :
    ∀ (m i j : Nat) (out : String), j - i = m → i ≤ j → j ≤ vs.size → (o = true → j ≤ ns.size) →
    (∀ k (hk : k < vs.size), i ≤ k → k < j → isScalar vs[k] = true) →
    writeNear (m := Id) pure plainSpace true ascii room o ns vs i d out =
      writeNear (m := Id) pure plainSpace true ascii room o ns vs j d (pushRun ascii o ns vs i j out) := by
  intro m
  induction m with
  | zero =>
    intro i j out hm hij _ _ _
    have : i = j := by omega
    subst this
    rw [pushRun, ite_eq_right (Nat.lt_irrefl _)]
  | succ m ih =>
    intro i j out hm hij hj hn hs
    have hi : i < vs.size := by omega
    have hsi := hs i hi (Nat.le_refl _) (by omega)
    have hni : o = false ∨ i < ns.size := by
      cases o <;> simp_all only [Std.le_refl, Bool.false_eq_true, Bool.true_eq_false, false_implies, forall_const, true_or,
        false_or] <;> omega
    rw [pushRun, ite_eq_left (by omega), ← ih (i + 1) j _ (by omega) (by omega) hj hn
      (fun k hk h1 h2 => hs k hk (by omega) h2)]
    rw [writeNear]
    simp only [pure_bind]
    rw [dite_eq_left ⟨hi, hni⟩]
    have eg : vs.getD i .null = vs[i] := by simp [Array.getD, hi]
    rw [eg]
    split
    · next es he => rw [he] at hsi; simp [isScalar] at hsi
    · next ns' vs' he => rw [he] at hsi; simp [isScalar] at hsi
    · next h1 h2 =>
      congr 1
      cases o
      · simp [plainSpace]
      · have hn' : i < ns.size := by simp only [Bool.true_eq_false, false_or] at hni; exact hni
        simp [Array.getD, hn', plainSpace]

theorem writePlain_eq {ascii : Bool} : ∀ (k : Nat) {room : Nat} {o : Bool} {ns : Array String} {vs : Array Json} {i d : Nat}
    {out : String}, sizeOf (vs.toList.drop i) ≤ k →
    writePlain ascii room o ns vs i d out = Id.run (writeNear (m := Id) pure plainSpace true ascii room o ns vs i d out) := by
  intro k
  induction k with
  | zero =>
    intro room o ns vs i d out h
    have : 0 < sizeOf (vs.toList.drop i) := by
      cases vs.toList.drop i <;> simp only [List.nil.sizeOf_spec, List.cons.sizeOf_spec, Nat.lt_add_one] <;> omega
    omega
  | succ k ih =>
    intro room o ns vs i d out hk
    rw [writePlain]
    split
    · next h =>
      have hs := sizeOf_drop h.1
      split
      · next hr =>
        generalize hn : runBound o ns vs = n at hr ⊢
        have hnv : n ≤ vs.size := by subst hn; unfold runBound; split <;> omega
        have hnn : o = true → n ≤ ns.size := fun ho => by
          subst hn; simp only [runBound, ho, ite_true]; exact Nat.min_le_right _ _
        obtain ⟨s1, s2, s3⟩ := scalarEnd_spec vs n (i + 2)
        have ⟨b1, b2⟩ := s2 (by omega) (by omega)
        have hi1 : i + 1 < vs.size := by omega
        have hgi : vs.getD (i + 1) .null = vs[i + 1] := by simp [Array.getD, hi1]
        rw [ih (by
          have := sizeOf_drop_le vs.toList (i + 1) (scalarEnd vs n (i + 2)) (by omega)
          omega)]
        rw [writeNear_run _ i (scalarEnd vs n (i + 2)) out rfl (by omega) b2 (fun ho => by have := hnn ho; omega)
          (fun k hk h1 h2 => by
            rcases Nat.lt_or_ge k (i + 2) with h3 | h3
            · rcases Nat.lt_or_ge k (i + 1) with h4 | h4
              · have : k = i := by omega
                subst this; exact hr.2.1
              · have : k = i + 1 := by omega
                subst this; rw [← hgi]; exact hr.2.2
            · exact s3 k hk h3 h2)]
      · next hr =>
        rw [writeNear]
        have e1 : ∀ d, plainSpace.first d = "" := fun _ => rfl
        have e2 : ∀ d, plainSpace.next d = "" := fun _ => rfl
        have e3 : plainSpace.colon = "" := rfl
        have e4 : plainSpace.js = false := rfl
        have e5 : plainSpace.zeros = some 5000 := rfl
        simp only [pure_bind, dite_eq_left h, ite_true, e1, e2, e3, e4, e5, String.append_empty]
        generalize (if i = 0 then out else out.push ',') = out0
        cases o <;> simp only [Bool.false_eq_true, ↓reduceDIte]
        all_goals
          split
          · next es hes =>
            rw [hes] at hs
            have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by
              obtain ⟨es⟩ := es; simp only [List.drop_zero, Json.arr.sizeOf_spec, Array.mk.sizeOf_spec]; omega
            cases room with
            | zero =>
              simp only
              split
              · next es2 hes2 => rw [hes] at hes2; cases hes2; rw [ih (by omega)]; rfl
              · next hes2 => rw [hes] at hes2; cases hes2
              · next h1 _ => exact (h1 es hes).elim
            | succ room =>
              simp only
              split
              · next es2 hes2 =>
                rw [hes] at hes2; cases hes2; rw [ih (vs := es) (i := 0) (by omega), ih (by omega)]; rfl
              · next hes2 => rw [hes] at hes2; cases hes2
              · next h1 _ => exact (h1 es hes).elim
          · next ns' vs' hes =>
            rw [hes] at hs
            have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by
              obtain ⟨es⟩ := vs'; simp only [List.drop_zero, Json.obj.sizeOf_spec, Array.mk.sizeOf_spec]; omega
            cases room with
            | zero =>
              simp only
              split
              · next hes2 => rw [hes] at hes2; cases hes2
              · next ns2 vs2 hes2 => rw [hes] at hes2; cases hes2; rw [ih (by omega)]; rfl
              · next _ h2 => exact (h2 ns' vs' hes).elim
            | succ room =>
              simp only
              split
              · next hes2 => rw [hes] at hes2; cases hes2
              · next ns2 vs2 hes2 =>
                rw [hes] at hes2; cases hes2; rw [ih (vs := vs') (i := 0) (by omega), ih (by omega)]; rfl
              · next _ h2 => exact (h2 ns' vs' hes).elim
          · next h1 h2 =>
            split
            · next es2 hes2 => exact (h1 es2 hes2).elim
            · next ns2 vs2 hes2 => exact (h2 ns2 vs2 hes2).elim
            · rw [ih (by omega)]
    · next h => rw [writeNear]; simp only [pure_bind, dite_eq_right h]; simp

end JsonLib.Internal
