/-
# The loops that read a stream

`foldArray`, `Doc.parseStream` and `Doc.foldLines` are `ArrayReader.foldSource`, `Reader.readSource` and
`LineReader.foldSource` with a read of the stream as the source of pieces. These are loops over any monad, by `repeatM`,
which unfolds in a monad with `Lean.Order.MonadTail` (`repeatM.Internal.eq_of_monadTail`). Given the pieces of a list, none
of them empty, one after the other in a state monad (`popPiece`), and an empty piece at its end, each loop gives what the
reader gives for this list: `foldPieces`, `Reader.read`, and `LineReader.read` with `f` applied to each line in order.

Why `repeatM`: a `partial def` cannot be unfolded in proofs, and a loop over any monad need not end, so it cannot be defined
by well-founded recursion. `partial_fixpoint` would need its tactic to use the monotonicity of `bind` in a `MonadTail` monad,
which that of Lean 4.37 does not. `repeatM` is total, unfolds by `repeatM.Internal.eq_of_monadTail`, and is compiled as a
recursion of the same body (`repeatM.erased`).
-/
module

public import JsonLibVerif.Lines
public import JsonLib.Stream
import Init.Internal.Order.While

public section

namespace JsonLib

open Lean.Order

/-- The source of the pieces of a list: the first piece, which it takes away, or an empty piece at the end. -/
abbrev StreamLoop.popPiece {m : Type → Type} [Monad m] : StateT (List ByteArray) m ByteArray :=
  modifyGet fun ps => (ps.headD .empty, ps.tail)

open StreamLoop

/-! ## `foldArray` -/

/-- One step of `foldSource`. -/
theorem ArrayReader.foldSource_eq {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [MonadLiftT n m] [MonadTail m]
    {α β : Type} [FromJson α] (next : m ByteArray) (f : β → α → n (ForInStep β)) (r : ArrayReader) (acc : β) :
    foldSource next f r acc = (do
      let piece ← next
      if piece.isEmpty then return r.finish acc
      match ← liftM (r.feed f piece acc) with
      | .error e => return .error e
      | .ok (.stopped acc n) => return .ok (.stopped acc n)
      | .ok (.more r acc) => foldSource next f r acc) := by
  haveI : Nonempty (Except StreamError (StreamEnd β)) := ⟨.ok (.stopped acc 0)⟩
  conv => lhs; unfold foldSource
  rw [repeatM.Internal.eq_of_monadTail]
  simp only [repeatM.body, bind_assoc]
  refine bind_congr fun piece => ?_
  split
  · simp
  · simp only [bind_assoc]
    refine bind_congr fun x => ?_
    rcases x with e | (_ | _) <;> simp [foldSource]

variable {n : Type → Type} [Monad n] [LawfulMonad n] [MonadTail n]

/-- Given the pieces of a list, if no piece in it is empty, `foldSource` gives what `foldPieces` gives. -/
theorem ArrayReader.foldSource_pop {α β : Type} [FromJson α] (f : β → α → n (ForInStep β)) :
    ∀ (r : ArrayReader) (acc : β) (ps : List ByteArray), (∀ p ∈ ps, 0 < p.size) →
      (foldSource popPiece f r acc).run' ps = foldPieces f r acc ps := by
  intro r acc ps hp
  induction ps generalizing r acc with
  | nil =>
    rw [foldSource_eq]
    simp [foldPieces, ByteArray.isEmpty]
  | cons p ps ih =>
    rw [foldSource_eq]
    have hp0 : p.isEmpty = false := by simpa [ByteArray.isEmpty] using Nat.pos_iff_ne_zero.mp (hp p (by simp))
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_modifyGet, List.headD_eq_head?_getD, List.head?_cons,
      Option.getD_some, List.tail_cons, pure_bind, hp0, Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift,
      monadLift_self, bind_pure_comp, bind_map_left, map_bind, foldPieces]
    refine bind_congr fun x => ?_
    rcases x with e | (_ | _)
    · simp
    · simp only
      exact ih _ _ fun q hq => hp q (by simp [hq])
    · simp

/-! ## `Doc.parseStream` -/

/-- One step of `readSource`. -/
theorem Reader.readSource_eq {m : Type → Type} [Monad m] [LawfulMonad m] [MonadTail m] (next : m ByteArray) (r : Reader) :
    readSource next r = (do
      let piece ← next
      if piece.isEmpty then return r.finish
      match r.feed piece with
      | .ok r => readSource next r
      | .error e => return .error e) := by
  haveI : Nonempty (Except ParseError Doc) := ⟨r.finish⟩
  conv => lhs; unfold readSource
  rw [repeatM.Internal.eq_of_monadTail]
  simp only [repeatM.body, bind_assoc]
  refine bind_congr fun piece => ?_
  split
  · simp
  · cases e : r.feed piece <;> simp [readSource]

/-- Given the pieces of a list, if no piece in it is empty, `readSource` gives what `read` gives. -/
theorem Reader.readSource_pop : ∀ (r : Reader) (ps : List ByteArray), (∀ p ∈ ps, 0 < p.size) →
    (readSource popPiece r).run' ps =
      (pure (match ps.foldlM feed r with | .ok r => r.finish | .error e => .error e) : n _) := by
  intro r ps hp
  induction ps generalizing r with
  | nil =>
    rw [readSource_eq]
    simp only [ByteArray.isEmpty, beq_iff_eq, ByteArray.size_eq_zero_iff, StateT.run'_eq, StateT.run_bind,
      StateT.run_modifyGet, List.headD_eq_head?_getD, List.head?_nil, Option.getD_none, List.tail_nil, pure_bind,
      ↓reduceIte, StateT.run_pure, map_pure, List.foldlM_nil]
    rfl
  | cons p ps ih =>
    rw [readSource_eq]
    have hp0 : p.isEmpty = false := by simpa [ByteArray.isEmpty] using Nat.pos_iff_ne_zero.mp (hp p (by simp))
    simp only [StateT.run'_eq, List.foldlM_cons]
    simp only [StateT.run_bind, StateT.run_modifyGet, List.headD_eq_head?_getD, List.head?_cons, Option.getD_some,
      List.tail_cons, pure_bind, hp0, Bool.false_eq_true, ↓reduceIte]
    cases e : r.feed p with
    | error e => simp only [StateT.run_pure, map_pure]; rfl
    | ok r' =>
      simp only
      exact ih r' fun q hq => hp q (by simp [hq])

/-! ## `Doc.foldLines` -/

/-- One step of `foldSource`. -/
theorem LineReader.foldSource_eq {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [MonadLiftT n m] [MonadTail m]
    {β : Type} (next : m ByteArray) (f : β → Nat → Except ParseError Doc → n β) (r : LineReader) (acc : β) :
    foldSource next f r acc = (do
      let piece ← next
      if piece.isEmpty then
        match r.finish with
        | some (k, l) => liftM (f acc k l)
        | none => return acc
      else
        let (acc, r) ← liftM (r.foldPiece f piece acc)
        foldSource next f r acc) := by
  haveI : Nonempty β := ⟨acc⟩
  conv => lhs; unfold foldSource
  rw [repeatM.Internal.eq_of_monadTail]
  simp only [repeatM.body, bind_assoc]
  refine bind_congr fun piece => ?_
  split
  · rcases r.finish with _ | ⟨k, l⟩ <;> simp
  · simp only [bind_assoc]
    refine bind_congr fun x => ?_
    simp [foldSource]

/-- `readFrom` puts its results after `out`. -/
theorem LineReader.readFrom_append (r : LineReader) (out : Array (Nat × Except ParseError Doc)) :
    ∀ ps, readFrom r out ps = out ++ readFrom r #[] ps := by
  intro ps
  induction ps generalizing r out with
  | nil => simp [readFrom]
  | cons p ps ih => simp only [readFrom]; rw [ih, ih (out := #[] ++ _)]; simp

/-- Given the pieces of a list, if no piece in it is empty, `foldSource` gives `f` what `readFrom` gives, in order. -/
theorem LineReader.foldSource_pop {β : Type} (f : β → Nat → Except ParseError Doc → n β) :
    ∀ (r : LineReader) (acc : β) (ps : List ByteArray), (∀ p ∈ ps, 0 < p.size) →
      (foldSource popPiece f r acc).run' ps = (readFrom r #[] ps).foldlM (fun acc x => f acc x.1 x.2) acc := by
  intro r acc ps hp
  induction ps generalizing r acc with
  | nil =>
    rw [foldSource_eq]
    simp only [ByteArray.isEmpty, beq_iff_eq, ByteArray.size_eq_zero_iff, StateT.run'_eq, StateT.run_bind,
      StateT.run_modifyGet, List.headD_eq_head?_getD, List.head?_nil, Option.getD_none, List.tail_nil, pure_bind,
      ↓reduceIte, readFrom, Array.empty_append, List.size_toArray, List.length_nil, Nat.zero_add, Array.foldlM_append',
      List.foldlM_toArray', List.foldlM_nil, Option.foldlM_toArray]
    cases r.finish <;> simp
  | cons p ps ih =>
    rw [foldSource_eq]
    have hp0 : p.isEmpty = false := by simpa [ByteArray.isEmpty] using Nat.pos_iff_ne_zero.mp (hp p (by simp))
    simp only [foldPiece_eq, bind_pure_comp, liftM_map, bind_map_left, StateT.run'_eq, StateT.run_bind,
      StateT.run_modifyGet, List.headD_eq_head?_getD, List.head?_cons, Option.getD_some, List.tail_cons, pure_bind, hp0,
      Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, map_bind, readFrom, Array.empty_append]
    rw [readFrom_append, Array.foldlM_append]
    refine bind_congr fun x => ?_
    exact ih _ _ fun q hq => hp q (by simp [hq])

end JsonLib
