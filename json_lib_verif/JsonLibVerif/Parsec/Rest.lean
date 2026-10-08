/-
The remaining input of a string parser, as a list of characters.

The state of `Std.Internal.Parsec.String.Parser` is a `Sigma String.Pos`: a string together with
a valid position in it. Reasoning about positions directly is awkward (byte offsets, validity
proofs, slices), so this file introduces the single abstraction

  `rest it : List Char`, the characters from the position of `it` to the end of the string,

defined as `(it.1.sliceFrom it.2).copy.toList`, and proves the interface through which every
later proof sees the input:

* R1 `rest_mk_startPos`: at the start position, `rest` is the whole string;
* R2 `hasNext_iff`/`hasNext_eq_false_iff`: `Input.hasNext` means `rest ≠ []`;
* R3 `rest_eq_cons`, `curr'_eq_head`, `rest_next'`: stepping consumes the head of `rest`;
* R4 `Spec.ws`: `ws` drops the leading whitespace (`Grammar.IsWs`; `isWs_iff` relates the
  predicate to the character set tested by the toolchain's private `skipWs`);
* R5 `Spec.pstring`, `Spec.skipString`: `pstring s` succeeds exactly when `s.toList` is a prefix
  of `rest`, consuming it, and otherwise fails at the same position.

On top of these come the weakest-precondition (WP) specifications of the primitive parsers
specialised to the string input and stated in terms of `rest` (`Spec.any_rest`, `Spec.peek!_rest`,
…), and corollaries of the bridge lemmas of `JsonLibVerif.Parsec.WP` for `Parser.run`.

Two forms of specification are provided for every primitive. The `_rest` form is registered
with `@[spec]` (at priority `high`, so that it is preferred to the generic lemmas of
`JsonLibVerif.Parsec.WP`): its precondition is `rest it = cs` for a schematic `cs`, which
`mspec`/`mvcgen` instantiate with the current input, and its postcondition is the strongest one,
so `mvcgen` always continues through it and leaves the case analysis on `cs` to the user; the
resulting verification conditions are pure propositions about lists that `mleave; simp_all`
(with `decide := true` for literal inputs) discharges, see the smoke tests at the end. The
`_cons`/`_nil`/`_append` forms are total-correctness specifications for an input of known shape,
for use with `mspec` or in manual proofs; they are not registered, and `mvcgen` keeps using the
registered `_rest` forms even when they are passed explicitly.
-/
module

public import JsonLibVerif.Parsec.WP
public import JsonLib.Grammar.Grammar
import all Std.Internal.Parsec.String
import all Std.Internal.Parsec.Basic
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace Std.Internal.Parsec.String

open Std.Do Std.Internal.Parsec Grammar

variable {α : Type}

/-- The remaining input: the characters from the current position to the end of the string.

The definition is irreducible: after this file, positions are never unfolded again, and
`decide`/`trivial` (run by `mvcgen` on verification conditions) must not try to evaluate it. -/
@[irreducible]
def rest (it : Sigma String.Pos) : List Char := (it.1.sliceFrom it.2).copy.toList

theorem rest_def (it : Sigma String.Pos) : rest it = (it.1.sliceFrom it.2).copy.toList := by
  unfold rest
  rfl

/-! ### R1–R3: the interface of `rest` with the `Input` instance -/

/-- R1. -/
@[simp]
theorem rest_mk_startPos (s : String) : rest ⟨s, s.startPos⟩ = s.toList := by
  rw [rest_def, (String.splits_startPos s).copy_sliceFrom_eq]

theorem rest_eq_nil_iff (it : Sigma String.Pos) : rest it = [] ↔ it.2 = it.1.endPos := by
  rw [rest_def]
  exact Iff.trans String.toList_eq_nil_iff it.2.splits.eq_endPos_iff.symm

theorem hasNext_eq (it : Sigma String.Pos) :
    Input.hasNext (elem := Char) (idx := String.Pos.Raw) it = decide (¬ it.2.IsAtEnd) := rfl

/-- R2. -/
theorem hasNext_iff (it : Sigma String.Pos) :
    Input.hasNext (elem := Char) (idx := String.Pos.Raw) it = true ↔ rest it ≠ [] := by
  rw [hasNext_eq, decide_eq_true_iff, String.Pos.isAtEnd_iff]
  exact not_congr (rest_eq_nil_iff it).symm

/-- R2, negative form. -/
theorem hasNext_eq_false_iff (it : Sigma String.Pos) :
    Input.hasNext (elem := Char) (idx := String.Pos.Raw) it = false ↔ rest it = [] := by
  rw [hasNext_eq, decide_eq_false_iff_not, String.Pos.isAtEnd_iff, rest_eq_nil_iff]
  exact Classical.not_not

theorem ne_endPos_of_hasNext {it : Sigma String.Pos}
    (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) : it.2 ≠ it.1.endPos := by
  rw [hasNext_eq, decide_eq_true_iff, String.Pos.isAtEnd_iff] at h
  exact h

theorem next'_eq (it : Sigma String.Pos) (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) :
    Input.next' it h = ⟨it.1, it.2.next (ne_endPos_of_hasNext h)⟩ := rfl

theorem curr'_eq (it : Sigma String.Pos) (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) :
    Input.curr' it h = it.2.get (ne_endPos_of_hasNext h) := rfl

/-- The raw form of R3: stepping a position consumes the head of `rest`. -/
theorem rest_mk_next (s : String) (p : s.Pos) (hp : p ≠ s.endPos) :
    rest ⟨s, p⟩ = p.get hp :: rest ⟨s, p.next hp⟩ := by
  rw [rest_def, rest_def]
  show (s.sliceFrom p).copy.toList = p.get hp :: (s.sliceFrom (p.next hp)).copy.toList
  rw [(p.splits_next_right hp).copy_sliceFrom_eq, String.toList_append, String.toList_singleton]
  rfl

/-- R3. -/
theorem rest_eq_cons (it : Sigma String.Pos) (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) :
    rest it = Input.curr' it h :: rest (Input.next' it h) :=
  rest_mk_next it.1 it.2 (ne_endPos_of_hasNext h)

theorem rest_next' (it : Sigma String.Pos) (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) :
    rest (Input.next' it h) = (rest it).tail := by
  rw [rest_eq_cons it h]
  rfl

theorem curr'_eq_head (it : Sigma String.Pos) (h : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it) :
    Input.curr' it h = (rest it).head ((hasNext_iff it).1 h) := by
  simp [rest_eq_cons it h]

/-- Advancing by `n` positions drops `n` characters. -/
theorem rest_nextn (it : Sigma String.Pos) (n : Nat) :
    rest ⟨it.1, it.2.nextn n⟩ = (rest it).drop n := by
  rw [rest_def, rest_def]
  show (it.1.sliceFrom (it.2.nextn n)).copy.toList = _
  rw [(it.2.splits.nextn n).copy_sliceFrom_eq, String.toList_ofList]

/-! ### R4: whitespace -/

/-- `Grammar.IsWs` is the character set tested by the toolchain's `skipWs`. -/
theorem isWs_iff (c : Char) : IsWs c ↔ (c = '\t' ∨ c = '\n' ∨ c = '\x0d' ∨ c = ' ') := by
  unfold IsWs
  constructor <;> (intro h; rcases h with h | h | h | h <;> simp [h])

private theorem rest_skipWs (s : String) (p : s.Pos) :
    rest ⟨s, skipWs p⟩ = (rest ⟨s, p⟩).dropWhile (fun c => decide (IsWs c)) := by
  induction p using String.Pos.next_induction with
  | next x hx ih =>
    rw [skipWs.eq_def]
    have hx' : ¬ x.IsAtEnd := hx
    rw [dite_eq_left hx']
    rw [rest_mk_next s x hx, List.dropWhile_cons]
    dsimp only
    by_cases hc : x.get hx = '\t' ∨ x.get hx = '\n' ∨ x.get hx = '\x0d' ∨ x.get hx = ' '
    · rw [ite_eq_left hc, ih, ite_eq_left]
      exact decide_eq_true ((isWs_iff _).2 hc)
    · rw [ite_eq_right hc, ite_eq_right, rest_mk_next s x hx]
      exact fun h' => hc ((isWs_iff _).1 (of_decide_eq_true h'))
  | endPos =>
    rw [skipWs.eq_def]
    have : (rest ⟨s, s.endPos⟩) = [] := (rest_eq_nil_iff _).2 rfl
    simp [this]

/-- R4: `ws` succeeds, without failing, and drops the leading whitespace. -/
@[spec]
theorem Spec.ws (cs : List Char) :
    Triple String.ws (fun it => ⌜rest it = cs⌝)
      (⇓ _ it' => ⌜rest it' = cs.dropWhile (fun c => decide (IsWs c))⌝) := by
  intro it h
  rw [wp_apply]
  unfold String.ws
  dsimp only at h ⊢
  rw [← h]
  exact rest_skipWs it.1 it.2

/-! ### R5: literal strings -/

/-- `pstring s` by cases on whether `s` is a prefix of the remaining input. -/
theorem pstring_eq (s : String) (it : Sigma String.Pos) :
    pstring s it = if s.toList <+: rest it then .success ⟨it.1, it.2.nextn s.length⟩ s
      else .error it (.other s!"expected: {s}") := by
  unfold pstring
  simp only [String.Slice.startsWith_string_iff]
  rw [rest_def]

/-- R5, strongest form: `pstring s` succeeds exactly when `s.toList` is a prefix of the input,
consuming it; otherwise it fails at the same position. -/
@[spec]
theorem Spec.pstring (s : String) (cs : List Char) :
    Triple (String.pstring s) (fun it => ⌜rest it = cs⌝)
      post⟨fun r it' => ⌜r = s ∧ s.toList <+: cs ∧ rest it' = cs.drop s.length⌝,
        fun e it' => ⌜¬ s.toList <+: cs ∧ e = .other s!"expected: {s}" ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply, pstring_eq]
  dsimp only at h
  subst h
  by_cases hp : s.toList <+: rest it
  · rw [ite_eq_left hp]
    exact ⟨rfl, hp, rest_nextn it s.length⟩
  · rw [ite_eq_right hp]
    exact ⟨hp, rfl, rfl⟩

/-- R5, total form: on an input starting with `s`, `pstring s` succeeds and consumes `s`. -/
theorem Spec.pstring_append (s : String) (cs : List Char) :
    Triple (String.pstring s) (fun it => ⌜rest it = s.toList ++ cs⌝)
      (⇓ r it' => ⌜r = s ∧ rest it' = cs⌝) := by
  intro it h
  rw [wp_apply, pstring_eq]
  dsimp only at h
  rw [ite_eq_left (h ▸ List.prefix_append _ _)]
  refine ⟨rfl, ?_⟩
  rw [rest_nextn, h, List.drop_left' String.length_toList]

theorem skipString_eq (s : String) (it : Sigma String.Pos) :
    skipString s it = match pstring s it with
      | .success it' _ => .success it' ()
      | .error it' e => .error it' e := by
  show Parsec.bind (pstring s) (fun _ => Parsec.pure ()) it = _
  unfold Parsec.bind
  cases pstring s it <;> rfl

/-- R5 for `skipString`, strongest form. -/
@[spec]
theorem Spec.skipString (s : String) (cs : List Char) :
    Triple (String.skipString s) (fun it => ⌜rest it = cs⌝)
      post⟨fun _ it' => ⌜s.toList <+: cs ∧ rest it' = cs.drop s.length⌝,
        fun e it' => ⌜¬ s.toList <+: cs ∧ e = .other s!"expected: {s}" ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply, skipString_eq, pstring_eq]
  dsimp only at h
  subst h
  by_cases hp : s.toList <+: rest it
  · rw [ite_eq_left hp]
    exact ⟨hp, rest_nextn it s.length⟩
  · rw [ite_eq_right hp]
    exact ⟨hp, rfl, rfl⟩

/-- R5 for `skipString`, total form. -/
theorem Spec.skipString_append (s : String) (cs : List Char) :
    Triple (String.skipString s) (fun it => ⌜rest it = s.toList ++ cs⌝)
      (⇓ _ it' => ⌜rest it' = cs⌝) := by
  intro it h
  rw [wp_apply, skipString_eq, pstring_eq]
  dsimp only at h
  rw [ite_eq_left (h ▸ List.prefix_append _ _)]
  show rest ⟨it.1, it.2.nextn s.length⟩ = cs
  rw [rest_nextn, h, List.drop_left' String.length_toList]

/-! ### The primitive parsers on string input, in terms of `rest`

The `_rest` lemmas are the strongest postconditions for a schematic input `cs`; the `_cons`/`_nil`
lemmas are total-correctness forms for inputs of known shape. -/

/-- `any` consumes the head of the input and fails with `.eof` on empty input. -/
@[spec high]
theorem Spec.any_rest (cs : List Char) :
    Triple (Parsec.any : Parser Char) (fun it => ⌜rest it = cs⌝)
      post⟨fun c it' => ⌜cs = c :: rest it'⌝, fun e it' => ⌜cs = [] ∧ e = .eof ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply]
  unfold Parsec.any
  dsimp only at h
  subst h
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [dite_eq_left hc]
    exact rest_eq_cons it hc
  · rw [dite_eq_right hc]
    exact ⟨(hasNext_eq_false_iff it).1 (Bool.eq_false_iff.2 hc), rfl, rfl⟩

theorem Spec.any_cons (c : Char) (cs : List Char) :
    Triple (Parsec.any : Parser Char) (fun it => ⌜rest it = c :: cs⌝)
      (⇓ r it' => ⌜r = c ∧ rest it' = cs⌝) := by
  intro it h
  rw [wp_apply]
  unfold Parsec.any
  dsimp only at h
  have hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it :=
    (hasNext_iff it).2 (by rw [show rest it = c :: cs from h]; simp)
  rw [dite_eq_left hc]
  have := rest_eq_cons it hc
  rw [h] at this
  exact ⟨(List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩

/-- `peek!` returns the head of the input without consuming it and fails with `.eof` on empty
input. -/
@[spec high]
theorem Spec.peek!_rest (cs : List Char) :
    Triple (Parsec.peek! : Parser Char) (fun it => ⌜rest it = cs⌝)
      post⟨fun c it' => ⌜rest it' = cs ∧ ∃ cs', cs = c :: cs'⌝,
        fun e it' => ⌜cs = [] ∧ e = .eof ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply]
  unfold Parsec.peek!
  dsimp only at h
  subst h
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [dite_eq_left hc]
    exact ⟨rfl, _, rest_eq_cons it hc⟩
  · rw [dite_eq_right hc]
    exact ⟨(hasNext_eq_false_iff it).1 (Bool.eq_false_iff.2 hc), rfl, rfl⟩

theorem Spec.peek!_cons (c : Char) (cs : List Char) :
    Triple (Parsec.peek! : Parser Char) (fun it => ⌜rest it = c :: cs⌝)
      (⇓ r it' => ⌜r = c ∧ rest it' = c :: cs⌝) := by
  intro it h
  rw [wp_apply]
  unfold Parsec.peek!
  dsimp only at h
  have hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it :=
    (hasNext_iff it).2 (by rw [show rest it = c :: cs from h]; simp)
  rw [dite_eq_left hc]
  have := rest_eq_cons it hc
  rw [h] at this
  exact ⟨(List.cons.inj this).1.symm, h⟩

/-- `peek?` returns the head of the input, if any, without consuming it and never fails. -/
@[spec high]
theorem Spec.peek?_rest (cs : List Char) :
    Triple (Parsec.peek? : Parser (Option Char)) (fun it => ⌜rest it = cs⌝)
      (⇓ r it' => ⌜rest it' = cs ∧ r = cs.head?⌝) := by
  intro it h
  rw [wp_apply]
  unfold Parsec.peek?
  dsimp only at h
  subst h
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [dite_eq_left hc]
    refine ⟨rfl, ?_⟩
    rw [rest_eq_cons it hc]
    rfl
  · rw [dite_eq_right hc]
    refine ⟨rfl, ?_⟩
    rw [(hasNext_eq_false_iff it).1 (Bool.eq_false_iff.2 hc)]
    rfl

/-- `skip` consumes one character and fails with `.eof` on empty input. -/
@[spec high]
theorem Spec.skip_rest (cs : List Char) :
    Triple (Parsec.skip : Parser Unit) (fun it => ⌜rest it = cs⌝)
      post⟨fun _ it' => ⌜rest it' = cs.tail ∧ cs ≠ []⌝, fun e it' => ⌜cs = [] ∧ e = .eof ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply]
  unfold Parsec.skip
  dsimp only at h
  subst h
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [dite_eq_left hc]
    exact ⟨rest_next' it hc, (hasNext_iff it).1 hc⟩
  · rw [dite_eq_right hc]
    exact ⟨(hasNext_eq_false_iff it).1 (Bool.eq_false_iff.2 hc), rfl, rfl⟩

theorem Spec.skip_cons (c : Char) (cs : List Char) :
    Triple (Parsec.skip : Parser Unit) (fun it => ⌜rest it = c :: cs⌝) (⇓ _ it' => ⌜rest it' = cs⌝) := by
  intro it h
  rw [wp_apply]
  unfold Parsec.skip
  dsimp only at h
  have hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it :=
    (hasNext_iff it).2 (by rw [show rest it = c :: cs from h]; simp)
  rw [dite_eq_left hc]
  show rest (Input.next' it hc) = cs
  rw [rest_next', h]
  rfl

/-- `eof` succeeds exactly on empty input, without moving. -/
@[spec high]
theorem Spec.eof_rest (cs : List Char) :
    Triple (Parsec.eof : Parser Unit) (fun it => ⌜rest it = cs⌝)
      post⟨fun _ it' => ⌜cs = [] ∧ rest it' = cs⌝,
        fun e it' => ⌜cs ≠ [] ∧ e = .other "expected end of input" ∧ rest it' = cs⌝⟩ := by
  intro it h
  rw [wp_apply]
  unfold Parsec.eof
  dsimp only at h
  subst h
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [ite_eq_left hc]
    exact ⟨(hasNext_iff it).1 hc, rfl, rfl⟩
  · rw [ite_eq_right hc]
    exact ⟨(hasNext_eq_false_iff it).1 (Bool.eq_false_iff.2 hc), rfl⟩

theorem Spec.eof_nil :
    Triple (Parsec.eof : Parser Unit) (fun it => ⌜rest it = []⌝) (⇓ _ it' => ⌜rest it' = []⌝) := by
  intro it h
  rw [wp_apply]
  unfold Parsec.eof
  dsimp only at h
  have hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it = false :=
    (hasNext_eq_false_iff it).2 h
  rw [ite_eq_right (by simp [hc])]
  exact h

/-- `isEof` tests for empty input, without moving and without failing. -/
@[spec high]
theorem Spec.isEof_rest (cs : List Char) :
    Triple (Parsec.isEof : Parser Bool) (fun it => ⌜rest it = cs⌝)
      (⇓ b it' => ⌜rest it' = cs ∧ b = cs.isEmpty⌝) := by
  intro it h
  rw [wp_apply]
  dsimp only at h
  subst h
  refine ⟨rfl, ?_⟩
  show (!Input.hasNext it) = (rest it).isEmpty
  by_cases hc : Input.hasNext (elem := Char) (idx := String.Pos.Raw) it
  · rw [hc, List.isEmpty_eq_false_iff.2 ((hasNext_iff it).1 hc)]
    rfl
  · have hc' := Bool.eq_false_iff.2 hc
    rw [hc', List.isEmpty_iff.2 ((hasNext_eq_false_iff it).1 hc')]
    rfl

/-! ### `Parser.run` -/

theorem run_eq_ok_iff (p : Parser α) (s : String) (a : α) :
    p.run s = .ok a ↔ ∃ it', p ⟨s, s.startPos⟩ = .success it' a := by
  unfold Parser.run
  split <;> simp_all

theorem run_eq_error_iff (p : Parser α) (s : String) :
    (∃ msg, p.run s = .error msg) ↔ ∃ it' e, p ⟨s, s.startPos⟩ = .error it' e := by
  unfold Parser.run
  split <;> simp_all

/-- Soundness for `Parser.run`: a triple with trivial failure part and precondition
`rest it = s.toList` yields the success postcondition of a successful run. -/
theorem run_ok_sound {p : Parser α} {s : String} {a : α} (hrun : p.run s = .ok a)
    {Q : α → List Char → Prop}
    (hspec : Triple p (fun it => ⌜rest it = s.toList⌝) (⇓? a it' => ⌜Q a (rest it')⌝)) :
    ∃ cs', Q a cs' := by
  obtain ⟨it', h⟩ := (run_eq_ok_iff p s a).1 hrun
  exact ⟨_, of_success_of_triple (P := fun it => rest it = s.toList)
    (Q := fun a it' => Q a (rest it')) h (rest_mk_startPos s) hspec⟩

/-- Completeness for `Parser.run`: a total-correctness triple with precondition
`rest it = s.toList` yields a successful run. -/
theorem run_ok_of_triple {p : Parser α} {s : String} {Q : α → List Char → Prop}
    (hspec : Triple p (fun it => ⌜rest it = s.toList⌝) (⇓ a it' => ⌜Q a (rest it')⌝)) :
    ∃ a cs', p.run s = .ok a ∧ Q a cs' := by
  obtain ⟨it', a, h, hQ⟩ := exists_success_of_triple (P := fun it => rest it = s.toList)
    (Q := fun a it' => Q a (rest it')) (rest_mk_startPos s) hspec
  exact ⟨a, _, (run_eq_ok_iff p s a).2 ⟨it', h⟩, hQ⟩

/-- Failure for `Parser.run`: a triple with success part `False` yields a failing run. -/
theorem run_error_of_triple {p : Parser α} {s : String} {E : Parsec.Error → List Char → Prop}
    (hspec : Triple p (fun it => ⌜rest it = s.toList⌝)
      post⟨fun _ _ => ⌜False⌝, fun e it' => ⌜E e (rest it')⌝⟩) :
    ∃ msg, p.run s = .error msg := by
  obtain ⟨it', e, h, -⟩ := exists_error_of_triple (P := fun it => rest it = s.toList)
    (E := fun e it' => E e (rest it')) (rest_mk_startPos s) hspec
  exact (run_eq_error_iff p s).2 ⟨it', e, h⟩

/-! ### Discharging failure conditions

After `mvcgen`, the verification condition for the failure part of a specification has the form
`(fun e it' => ⌜…⌝, ()) ⊢ₑ Q.2`, which `mleave` does not unfold. This lemma turns it into an
ordinary proposition, so that `simp_all` finishes it. -/

/-- Entailment of failure conditions, pointwise. -/
@[simp]
theorem exceptConds_entails_iff {ι : Type} {x y : ExceptConds (PostShape' ι)} :
    (x ⊢ₑ y) ↔ ∀ e it, (x.1 e it).down → (y.1 e it).down := by
  constructor
  · intro h e it hx
    exact h.1 e it hx
  · intro h
    exact ⟨fun e it hx => h e it hx, trivial⟩

/-! ### Smoke tests -/

/-- `ws; skipString "null"; eof` accepts `"  null"`. -/
example : Triple (do ws; skipString "null"; Parsec.eof : Parser Unit)
    (fun it => ⌜rest it = "  null".toList⌝) (⇓ _ it' => ⌜rest it' = []⌝) := by
  mvcgen
  all_goals (mleave; simp_all (config := { decide := true }) [IsWs])

/-- `skipString "null"` rejects `"nul"`. -/
example (it : Sigma String.Pos) (h : rest it = "nul".toList) :
    ∃ it' e, skipString "null" it = .error it' e := by
  obtain ⟨it', e, he, -⟩ := exists_error_of_triple (p := skipString "null")
    (P := fun it => rest it = "nul".toList) (E := fun _ _ => True) h (by
      mvcgen
      all_goals (mleave; simp_all (config := { decide := true })))
  exact ⟨it', e, he⟩

/-- The total-correctness forms, passed explicitly, for an input of known shape. -/
example (cs : List Char) :
    Triple (do let c ← Parsec.any; Parsec.skip; pure c : Parser Char)
      (fun it => ⌜rest it = 'a' :: 'b' :: cs⌝) (⇓ r it' => ⌜r = 'a' ∧ rest it' = cs⌝) := by
  mvcgen [Spec.any_cons, Spec.skip_cons]
  all_goals (mleave; simp_all)

end Std.Internal.Parsec.String
