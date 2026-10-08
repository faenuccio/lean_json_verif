/-
Weakest-precondition reasoning for `Std.Internal.Parsec`.

A parser `Parsec ι α` is a function `ι → ParseResult α ι` and is isomorphic to the exception
state monad `EStateM Parsec.Error ι`. The toolchain provides neither a `LawfulMonad` instance nor
an instance of the weakest-precondition (WP) class `WP` for it, so the verification-condition
generator `mvcgen` of `Std.Do` cannot be used on parsers out of the box. This file supplies

* `LawfulMonad (Parsec ι)`;
* `WP (Parsec ι) (.except Parsec.Error (.arg ι .pure))` and `WPMonad`, copied from the instances
  for `EStateM` (`Std.Do.WP.Basic`, `Std.Do.WP.Monad`). The postcondition shape has an exception
  layer for `Parsec.Error` outside a state layer for the input `ι`, so that a postcondition
  `Q : PostCond α _` consists of a success part `Q.1 : α → ι → Prop` and a failure part
  `Q.2.1 : Parsec.Error → ι → Prop`, both of which see the input position at which the parser
  stopped;
* `@[spec]` Hoare-triple lemmas for the primitive parsers of `Std.Internal.Parsec.Basic`
  (`fail`, `any`, `peek!`, `peek?`, `skip`, `eof`, `isEof`, `attempt`, `notFollowedBy`) and for
  the alternation `attempt p <|> q`, generic over the input type `ι` through the class `Input`;
* bridge lemmas between Hoare triples and the raw application `p it`, in both directions:
  a triple with trivial failure part yields the success postcondition of every successful run
  (`of_success_of_triple`), and a total-correctness triple (`⇓`, no throw) yields the existence of
  a successful run (`exists_success_of_triple`).

The precondition of every spec lemma is the weakest one, so that `mvcgen` never has to guess:
`⦃fun it => if h : Input.hasNext it then Q.1 (Input.curr' it h) it else Q.2.1 .eof it⦄ peek! ⦃Q⦄`
says that `peek!` succeeds with the current element and unchanged input when there is an element,
and fails with `.eof` otherwise.

Naming: inside a declaration `theorem Spec.foo`, the namespace `Spec` is open, so the primitive
parsers are referred to by their qualified names `Parsec.any`, `Parsec.attempt`, … to avoid
capture by the spec lemmas of the same name.
-/
module

public import Std.Internal.Parsec
import all Std.Internal.Parsec.Basic
public import Std.Do
public import Std.Tactic.Do
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace Std.Internal.Parsec

open Std.Do

variable {ι α β elem idx : Type} [DecidableEq idx] [DecidableEq elem]

/-! ### The monad laws -/

theorem bind_def (x : Parsec ι α) (f : α → Parsec ι β) : x >>= f = Parsec.bind x f := rfl

theorem pure_def (a : α) : (pure a : Parsec ι α) = Parsec.pure a := rfl

instance instLawfulMonad : LawfulMonad (Parsec ι) := LawfulMonad.mk' (Parsec ι)
  (id_map := fun x => by
    funext it
    show Parsec.bind x (Parsec.pure ∘ id) it = x it
    unfold Parsec.bind
    cases x it <;> rfl)
  (pure_bind := fun a f => by
    funext it
    rfl)
  (bind_assoc := fun x f g => by
    funext it
    show Parsec.bind (Parsec.bind x f) g it = Parsec.bind x (fun a => Parsec.bind (f a) g) it
    unfold Parsec.bind
    cases x it <;> rfl)

/-! ### The weakest-precondition interpretation -/

/-- The postcondition shape of `Parsec ι`: an exception layer for `Parsec.Error` outside a state
layer for the input `ι`. -/
abbrev PostShape' (ι : Type) : PostShape := .except Parsec.Error (.arg ι .pure)

instance instWP : WP (Parsec ι) (PostShape' ι) where
  wp x :=
    { trans := fun Q it => match x it with
        | .success it' a => Q.1 a it'
        | .error it' e => Q.2.1 e it'
      conjunctiveRaw := by
        intro _ _
        apply SPred.bientails.of_eq
        ext it
        dsimp
        cases x it <;> simp }

/-- The interpretation `wp⟦p⟧ Q it` of a parser, by cases on the result of `p it`. -/
theorem wp_apply (p : Parsec ι α) (Q : PostCond α (PostShape' ι)) (it : ι) :
    wp⟦p⟧ Q it = match p it with
      | .success it' a => Q.1 a it'
      | .error it' e => Q.2.1 e it' := rfl

theorem wp_apply_of_success {p : Parsec ι α} {Q : PostCond α (PostShape' ι)} {it it' : ι} {a : α}
    (h : p it = .success it' a) : wp⟦p⟧ Q it = Q.1 a it' := by
  rw [wp_apply, h]

theorem wp_apply_of_error {p : Parsec ι α} {Q : PostCond α (PostShape' ι)} {it it' : ι}
    {e : Parsec.Error} (h : p it = .error it' e) : wp⟦p⟧ Q it = Q.2.1 e it' := by
  rw [wp_apply, h]

instance instWPMonad : WPMonad (Parsec ι) (PostShape' ι) where
  wp_pure a := by
    ext Q : 1
    rfl
  wp_bind x f := by
    ext Q : 2
    simp only [PredTrans.apply_Bind_bind]
    rw [wp_apply, wp_apply, bind_def]
    unfold Parsec.bind
    cases x _ <;> rfl

/-! ### Specifications of the primitive parsers

Every lemma is stated with the weakest precondition for an arbitrary postcondition `Q`, in the
form `mvcgen` and `mspec` consume. -/

@[spec]
theorem Spec.fail (msg : String) {Q : PostCond α (PostShape' ι)} :
    Triple (Parsec.fail msg : Parsec ι α) (fun it => Q.2.1 (.other msg) it) Q := by
  intro it h
  exact h

variable [Input ι elem idx]

@[spec]
theorem Spec.any {Q : PostCond elem (PostShape' ι)} :
    Triple (Parsec.any : Parsec ι elem)
      (fun it => if h : Input.hasNext it then Q.1 (Input.curr' it h) (Input.next' it h)
        else Q.2.1 .eof it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.any
  dsimp only at h
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.peek! {Q : PostCond elem (PostShape' ι)} :
    Triple (Parsec.peek! : Parsec ι elem)
      (fun it => if h : Input.hasNext it then Q.1 (Input.curr' it h) it else Q.2.1 .eof it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.peek!
  dsimp only at h
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.peek? {Q : PostCond (Option elem) (PostShape' ι)} :
    Triple (Parsec.peek? : Parsec ι (Option elem))
      (fun it => if h : Input.hasNext it then Q.1 (some (Input.curr' it h)) it
        else Q.1 none it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.peek?
  dsimp only at h
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.skip {Q : PostCond Unit (PostShape' ι)} :
    Triple (Parsec.skip : Parsec ι Unit)
      (fun it => if h : Input.hasNext it then Q.1 () (Input.next' it h) else Q.2.1 .eof it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.skip
  dsimp only at h
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.eof {Q : PostCond Unit (PostShape' ι)} :
    Triple (Parsec.eof : Parsec ι Unit)
      (fun it => if Input.hasNext it then Q.2.1 (.other "expected end of input") it
        else Q.1 () it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.eof
  dsimp only at h
  by_cases hc : Input.hasNext it
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.isEof {Q : PostCond Bool (PostShape' ι)} :
    Triple (Parsec.isEof : Parsec ι Bool) (fun it => Q.1 (!Input.hasNext it) it) Q := by
  intro it h
  exact h

/-- `attempt p` behaves like `p` except that a failure is reported at the starting position. -/
@[spec]
theorem Spec.attempt (p : Parsec ι α) {Q : PostCond α (PostShape' ι)} :
    Triple (Parsec.attempt p) (fun it => wp⟦p⟧ (Q.1, fun e _ => Q.2.1 e it, ()) it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.attempt
  dsimp only at h
  rw [wp_apply] at h
  revert h
  cases p it <;> intro h <;> exact h

/-- `notFollowedBy p` never moves the position: it fails (with an empty message) when `p`
succeeds and succeeds when `p` fails. -/
@[spec]
theorem Spec.notFollowedBy (p : Parsec ι α) {Q : PostCond Unit (PostShape' ι)} :
    Triple (Parsec.notFollowedBy p)
      (fun it => wp⟦p⟧ (fun _ _ => Q.2.1 (.other "") it, fun _ _ => Q.1 () it, ()) it) Q := by
  intro it h
  rw [wp_apply]
  unfold Parsec.notFollowedBy
  dsimp only at h
  rw [wp_apply] at h
  revert h
  cases p it <;> intro h <;> exact h

/-- Alternation with a backtracking left branch, the only alternation used by the JSON parser:
since `attempt p` fails without moving the position, `q` runs from the original position after
a failure of `p`, whatever `p` consumed. -/
@[spec]
theorem Spec.attempt_orElse (p q : Parsec ι α) {Q : PostCond α (PostShape' ι)} :
    Triple (Parsec.attempt p <|> q) (fun it => wp⟦p⟧ (Q.1, fun _ _ => wp⟦q⟧ Q it, ()) it) Q := by
  intro it h
  dsimp only at h
  rw [wp_apply] at h
  show (match Parsec.orElse (Parsec.attempt p) (fun _ => q) it with
    | .success it' a => Q.1 a it'
    | .error it' e => Q.2.1 e it').down
  unfold Parsec.orElse Parsec.tryCatch Parsec.attempt
  revert h
  cases p it with
  | success rem a => intro h; exact h
  | error pos err =>
    intro h
    dsimp only
    rw [ite_eq_left rfl]
    exact h

/-! ### Bridge lemmas: from Hoare triples to runs and back -/

/-- Soundness form: a triple whose failure part is trivial yields the success postcondition of
every successful run. -/
theorem of_success_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop} {it it' : ι}
    {a : α} (hrun : p it = .success it' a) (hP : P it)
    (hspec : Triple p (fun it => ⌜P it⌝) (⇓? a it' => ⌜Q a it'⌝)) :
    Q a it' := by
  have := hspec it hP
  rw [wp_apply_of_success hrun] at this
  exact this

/-- The failure counterpart of `of_success_of_triple`: the failure part of a triple holds at
every failing run. -/
theorem of_error_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop}
    {E : Parsec.Error → ι → Prop} {it it' : ι} {e : Parsec.Error}
    (hrun : p it = .error it' e) (hP : P it)
    (hspec : Triple p (fun it => ⌜P it⌝) post⟨fun a it' => ⌜Q a it'⌝, fun e it' => ⌜E e it'⌝⟩) :
    E e it' := by
  have := hspec it hP
  rw [wp_apply_of_error hrun] at this
  exact this

/-- Completeness form: a total-correctness triple (no throw) yields a successful run satisfying
the postcondition. -/
theorem exists_success_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop} {it : ι}
    (hP : P it)
    (hspec : Triple p (fun it => ⌜P it⌝) (⇓ a it' => ⌜Q a it'⌝)) :
    ∃ it' a, p it = .success it' a ∧ Q a it' := by
  have := hspec it hP
  rw [wp_apply] at this
  split at this
  · exact ⟨_, _, ‹_›, this⟩
  · exact absurd this (by simp)

/-- Failure form: a triple whose success part is `False` yields a failing run satisfying the
failure part. -/
theorem exists_error_of_triple {p : Parsec ι α} {P : ι → Prop} {E : Parsec.Error → ι → Prop}
    {it : ι} (hP : P it)
    (hspec : Triple p (fun it => ⌜P it⌝) post⟨fun _ _ => ⌜False⌝, fun e it' => ⌜E e it'⌝⟩) :
    ∃ it' e, p it = .error it' e ∧ E e it' := by
  have := hspec it hP
  rw [wp_apply] at this
  split at this
  · exact absurd this (by simp)
  · exact ⟨_, _, ‹_›, this⟩

/-- A total-correctness triple excludes failing runs. -/
theorem ne_error_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop} {it it' : ι}
    {e : Parsec.Error} (hP : P it)
    (hspec : Triple p (fun it => ⌜P it⌝) (⇓ a it' => ⌜Q a it'⌝)) :
    p it ≠ .error it' e := by
  obtain ⟨it'', a, h, -⟩ := exists_success_of_triple hP hspec
  simp [h]

/-! ### Smoke test -/

example (it₀ : ι) : Triple (do let c ← Parsec.peek!; Parsec.skip; pure c : Parsec ι elem)
    (fun it => ⌜it = it₀ ∧ Input.hasNext it⌝)
    (⇓ c it' => ⌜∃ h : Input.hasNext it₀, c = Input.curr' it₀ h ∧ it' = Input.next' it₀ h⌝) := by
  mvcgen
  obtain ⟨rfl, hn⟩ := ‹_ ∧ _›
  rw [dite_eq_left hn]
  mvcgen
  rw [dite_eq_left hn]
  mvcgen
  exact hn

end Std.Internal.Parsec
