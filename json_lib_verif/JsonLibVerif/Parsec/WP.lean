/-
Weakest-precondition reasoning for `Std.Internal.Parsec`.

A parser `Parsec ι α` is a function `ι → ParseResult α ι` and is isomorphic to the exception
state monad `EStateM Parsec.Error ι`. The toolchain provides neither a `LawfulMonad` instance nor
a weakest-precondition (WP) interpretation of it in the program logic `Std.WP`, so the
verification-condition generator `vcgen` cannot be used on parsers out of the box.

This file supplies:

* `LawfulMonad (Parsec ι)`;
* `WP (Parsec ι α) α (ι → Prop) (Parsec.Error → ι → Prop)` and `WPMonad`, modelled on the
  instances for `EStateM` (`Std.WP.Monad.Instances`). An assertion is a predicate on the input
  `ι`; a specification `⦃pre⦄ p ⦃post; eposts⦄` has a success postcondition
  `post : α → ι → Prop` and a failure postcondition `eposts : Parsec.Error → ι → Prop`,
  both of which see the input position at which the parser stopped. When `eposts` is omitted
  it is `⊥` (the parser does not fail), which is total correctness;
* `@[spec]` Hoare-triple lemmas for the primitive parsers of `Std.Internal.Parsec.Basic`
  (`fail`, `any`, `peek!`, `peek?`, `skip`, `eof`, `isEof`, `attempt`, `notFollowedBy`) and for
  the alternation `attempt p <|> q`, generic over the input type `ι` through the class `Input`;
* bridge lemmas between Hoare triples and the raw application `p it`, in both directions:
  a triple whose failure postcondition is trivial yields the success postcondition of every
  successful run (`of_success_of_triple`), and a total-correctness triple yields the existence
  of a successful run (`exists_success_of_triple`).

The precondition of every spec lemma is the weakest one:
`⦃fun it => if h : Input.hasNext it then post (Input.curr' it h) it else eposts .eof it⦄
  peek! ⦃post; eposts⦄`
says that `peek!` succeeds with the current element and unchanged input when there is an element,
and fails with `.eof` otherwise.

Naming: inside a declaration `theorem Spec.foo`, the namespace `Spec` is open, so the primitive
parsers are referred to by their qualified names `Parsec.any`, `Parsec.attempt`, … to avoid
capture by the spec lemmas of the same name.
-/
module

public import Std.Internal.Parsec
import all Std.Internal.Parsec.Basic
public import Std.WP

@[expose] public section

namespace Std.Internal.Parsec

open Std.WP Lean.Order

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

/-- The interpretation of a parser: the success postcondition at a successful run, the failure
postcondition at a failing one, both at the position where the parser stopped. -/
instance instWP : WP (Parsec ι α) α (ι → Prop) (Parsec.Error → ι → Prop) where
  trans x := PredTrans.mk (fun post eposts it => match x it with
    | .success it' a => post a it'
    | .error it' e => eposts e it') fun hpost heposts it => by
    cases hx : x it with
    | success it' a => simpa [hx] using hpost a it'
    | error it' e => simpa [hx] using heposts e it'

/-- The interpretation `wp p post eposts it` of a parser, by cases on the result of `p it`. -/
theorem wp_apply (p : Parsec ι α) (post : α → ι → Prop) (eposts : Parsec.Error → ι → Prop)
    (it : ι) :
    wp p post eposts it = match p it with
      | .success it' a => post a it'
      | .error it' e => eposts e it' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

theorem wp_apply_of_success {p : Parsec ι α} {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} {it it' : ι} {a : α}
    (h : p it = .success it' a) : wp p post eposts it = post a it' := by
  rw [wp_apply, h]

theorem wp_apply_of_error {p : Parsec ι α} {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} {it it' : ι} {e : Parsec.Error}
    (h : p it = .error it' e) : wp p post eposts it = eposts e it' := by
  rw [wp_apply, h]

instance instWPMonad : WPMonad (Parsec ι) (ι → Prop) (Parsec.Error → ι → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ _ h := by
    rw [wp_apply]
    exact h
  bind_le_wp_bind x f _ _ it h := by
    rw [wp_apply] at h
    rw [wp_apply, bind_def]
    unfold Parsec.bind
    revert h
    cases x it with
    | success it' a => intro h; dsimp only at h ⊢; rw [wp_apply] at h; exact h
    | error it' e => exact id

/-- A triple for a parser, pointwise: the precondition at an input implies the weakest
precondition there. -/
theorem triple_iff {p : Parsec ι α} {pre : ι → Prop} {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} :
    Triple p pre post eposts ↔ ∀ it, pre it → wp p post eposts it :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

/-- A triple for a parser, by cases on its result. -/
theorem triple_iff_apply {p : Parsec ι α} {pre : ι → Prop} {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} :
    Triple p pre post eposts ↔ ∀ it, pre it → match p it with
      | .success it' a => post a it'
      | .error it' e => eposts e it' := by
  simp only [triple_iff, wp_apply]

/-! ### Specifications of the primitive parsers

Every lemma is stated with the weakest precondition for arbitrary postconditions `post` and
`eposts`. -/

@[spec]
theorem Spec.fail (msg : String) {post : α → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => eposts (.other msg) it⦄ (Parsec.fail msg : Parsec ι α) ⦃post; eposts⦄ :=
  triple_iff_apply.2 fun _ h => h

variable [Input ι elem idx]

@[spec]
theorem Spec.any {post : elem → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => if h : Input.hasNext it then post (Input.curr' it h) (Input.next' it h)
        else eposts .eof it⦄
      (Parsec.any : Parsec ι elem) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  unfold Parsec.any
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.peek! {post : elem → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => if h : Input.hasNext it then post (Input.curr' it h) it else eposts .eof it⦄
      (Parsec.peek! : Parsec ι elem) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  unfold Parsec.peek!
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.peek? {post : Option elem → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => if h : Input.hasNext it then post (some (Input.curr' it h)) it else post none it⦄
      (Parsec.peek? : Parsec ι (Option elem)) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  unfold Parsec.peek?
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.skip {post : Unit → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => if h : Input.hasNext it then post () (Input.next' it h) else eposts .eof it⦄
      (Parsec.skip : Parsec ι Unit) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  unfold Parsec.skip
  by_cases hc : Input.hasNext it
  · rw [dite_eq_left hc] at h ⊢; exact h
  · rw [dite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.eof {post : Unit → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => if Input.hasNext it then eposts (.other "expected end of input") it
        else post () it⦄
      (Parsec.eof : Parsec ι Unit) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  unfold Parsec.eof
  by_cases hc : Input.hasNext it
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢; exact h

@[spec]
theorem Spec.isEof {post : Bool → ι → Prop} {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => post (!Input.hasNext it) it⦄ (Parsec.isEof : Parsec ι Bool) ⦃post; eposts⦄ :=
  triple_iff_apply.2 fun _ h => h

/-- `attempt p` behaves like `p` except that a failure is reported at the starting position. -/
@[spec]
theorem Spec.attempt (p : Parsec ι α) {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => wp p post (fun e _ => eposts e it) it⦄ (Parsec.attempt p) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  rw [wp_apply] at h
  unfold Parsec.attempt
  revert h
  cases p it <;> exact id

/-- `notFollowedBy p` never moves the position: it fails (with an empty message) when `p`
succeeds and succeeds when `p` fails. -/
@[spec]
theorem Spec.notFollowedBy (p : Parsec ι α) {post : Unit → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => wp p (fun _ _ => eposts (.other "") it) (fun _ _ => post () it) it⦄
      (Parsec.notFollowedBy p) ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  rw [wp_apply] at h
  unfold Parsec.notFollowedBy
  revert h
  cases p it <;> exact id

/-- Alternation with a backtracking left branch, the only alternation used by the JSON parser:
since `attempt p` fails without moving the position, `q` runs from the original position after
a failure of `p`, whatever `p` consumed. -/
@[spec]
theorem Spec.attempt_orElse (p q : Parsec ι α) {post : α → ι → Prop}
    {eposts : Parsec.Error → ι → Prop} :
    ⦃fun it => wp p post (fun _ _ => wp q post eposts it) it⦄ (Parsec.attempt p <|> q)
      ⦃post; eposts⦄ := by
  refine triple_iff_apply.2 fun it h => ?_
  rw [wp_apply] at h
  show (match Parsec.orElse (Parsec.attempt p) (fun _ => q) it with
    | .success it' a => post a it'
    | .error it' e => eposts e it')
  unfold Parsec.orElse Parsec.tryCatch Parsec.attempt
  revert h
  cases p it with
  | success rem a => exact id
  | error pos err =>
    intro h
    rw [wp_apply] at h
    dsimp only
    rw [ite_eq_left rfl]
    exact h

/-! ### Bridge lemmas: from Hoare triples to runs and back -/

/-- Soundness form: a triple whose failure postcondition is trivial yields the success
postcondition of every successful run. -/
theorem of_success_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop}
    {E : Parsec.Error → ι → Prop} {it it' : ι} {a : α}
    (hrun : p it = .success it' a) (hP : P it) (hspec : ⦃P⦄ p ⦃Q; E⦄) : Q a it' := by
  have := triple_iff.1 hspec it hP
  rwa [wp_apply_of_success hrun] at this

/-- The failure counterpart of `of_success_of_triple`: the failure postcondition of a triple
holds at every failing run. -/
theorem of_error_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop}
    {E : Parsec.Error → ι → Prop} {it it' : ι} {e : Parsec.Error}
    (hrun : p it = .error it' e) (hP : P it) (hspec : ⦃P⦄ p ⦃Q; E⦄) : E e it' := by
  have := triple_iff.1 hspec it hP
  rwa [wp_apply_of_error hrun] at this

/-- Completeness form: a total-correctness triple (no failure) yields a successful run
satisfying the postcondition. -/
theorem exists_success_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop} {it : ι}
    (hP : P it) (hspec : ⦃P⦄ p ⦃Q⦄) : ∃ it' a, p it = .success it' a ∧ Q a it' := by
  have := triple_iff.1 hspec it hP
  rw [wp_apply] at this
  split at this
  · exact ⟨_, _, ‹_›, this⟩
  · simp at this

/-- Failure form: a triple whose success postcondition is `False` yields a failing run
satisfying the failure postcondition. -/
theorem exists_error_of_triple {p : Parsec ι α} {P : ι → Prop} {E : Parsec.Error → ι → Prop}
    {it : ι} (hP : P it) (hspec : ⦃P⦄ p ⦃fun _ _ => False; E⦄) :
    ∃ it' e, p it = .error it' e ∧ E e it' := by
  have := triple_iff.1 hspec it hP
  rw [wp_apply] at this
  split at this
  · simp at this
  · exact ⟨_, _, ‹_›, this⟩

/-- A total-correctness triple excludes failing runs. -/
theorem ne_error_of_triple {p : Parsec ι α} {P : ι → Prop} {Q : α → ι → Prop} {it it' : ι}
    {e : Parsec.Error} (hP : P it) (hspec : ⦃P⦄ p ⦃Q⦄) : p it ≠ .error it' e := by
  obtain ⟨it'', a, h, -⟩ := exists_success_of_triple hP hspec
  simp [h]

/-! ### Smoke test

`vcgen` stops at the case split on `Input.hasNext` in the precondition of `Spec.peek!`; once the
case is decided, the rest of the program is again a triple. -/

example (it₀ : ι) : ⦃fun it => it = it₀ ∧ Input.hasNext it⦄
    (do let c ← Parsec.peek!; Parsec.skip; pure c : Parsec ι elem)
    ⦃fun c it' => ∃ h : Input.hasNext it₀, c = Input.curr' it₀ h ∧ it' = Input.next' it₀ h⦄ := by
  vcgen
  have hn : Input.hasNext it₀ = true := ‹_›
  rw [dite_eq_left hn, binderNameHint]
  refine triple_iff.1 ?_ it₀ rfl
  vcgen
  subst_vars
  rw [dite_eq_left hn, binderNameHint, wp_apply]
  exact ⟨hn, rfl, rfl⟩

end Std.Internal.Parsec
