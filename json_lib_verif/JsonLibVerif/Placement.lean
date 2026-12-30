/-
# The elements of an array in a document

`ArrayIn a P es E`: the text `a` has at `P` an array `[ W x0 W , ... , xn W ]` that ends just before `E`, where `es` lists the
elements `xi`, each with its position `Pi` (`BytesAt a Pi xi`), and `W` is white space (`Blank`). Where each `xi` alone is the
text of a document and has no white space at its ends (`Bare`), `elems_placed` says that the node of the array has the elements
`ns`, one for each `xi`, with `ns[i].start = Pi` and `ns[i].source = xi`. It needs the state of the machine at `P`, with the index
`T` and the open arrays and objects `S` before the array: the node of the array is the one after `T`. `root_elems` and
`parseBytes_elems` give it for an array at the root, `elems_after` for an array after any text `A` over which the machine
passes to a state where it expects a value, such as the value of a member of an object; `sources_eq` puts the texts of the
elements together as `ns.map Doc.Node.source`.

The machine part: `run_element` reads one element with `run_append` and the white space after it (`run_ws`), `run_elems` and
`run_array` the whole array, and `array_index` reads off the final index: the entry of the array, its second number, and for each
element its index alone, shifted (`placed` is the index after the elements). The document part: `root_bare` says that the value
of a document without white space around it starts at 0 and ends with the text: `run_bare` traces the machine on a number, a
literal or a string to its end (`ScalarAt`), and for an array or an object `root_bracketed` finds the end by counting
brackets. `node_placed` then turns the shifted entries of an element into the node: of the same kind and size in the index, at
`Pi`, with the end `Pi + xi.size`, where for an array or an object `close_at` counts the same brackets inside the larger text.

For the later steps: a datum that `fromBytes?` reads from `xi`, with no byte order mark to skip, gives the document part of the
hypothesis of `elems_placed` (`doc_of_fromBytes`); that `xi` is `Bare` must come from elsewhere. `ns[i].source = xi` then lets
`fromBytes?` read `ns[i].source` as it reads `xi`, with the same options. For an object at the root, `elems_after` needs the
state of the machine after the text before the value of the member, `runPiece A 0 0 .init = .ok ⟨c, T, S⟩`, which is still to
be traced through the names and values of the members before it.
-/
module

public import JsonLibVerif.IndexShift
public import JsonLibVerif.Walk
public import JsonLibVerif.Source

public section

namespace JsonLib.Internal.Machine

/-! ## An array in a text -/

/-- The bytes of `a` from `i` to `j` are white space. -/
@[expose] def Blank (a : ByteArray) (i j : Nat) : Prop := i ≤ j ∧ ∀ k, i ≤ k → k < j → ∃ h : k < a.size, isWs a[k] = true

/-- The text `a` has the bytes `x` at the position `P`. -/
@[expose] def BytesAt (a : ByteArray) (P : Nat) (x : ByteArray) : Prop := ∃ A R, a = A ++ x ++ R ∧ A.size = P

/-- From the position `i` on, `a` has the elements `es` of an array, each with its position, with white space around them and
commas between them, and then the `]` that closes the array, just before `E`. The bytes of an element may be any, even none:
only the hypotheses of `elems_placed` (a document, `Bare`) make them a value. -/
inductive Elems (a : ByteArray) : Nat → List (Nat × ByteArray) → Nat → Prop
  | last {i P q : Nat} {x : ByteArray} (h1 : Blank a i P) (h2 : BytesAt a P x) (h3 : Blank a (P + x.size) q)
      (h4 : a[q]? = some 0x5D) : Elems a i [(P, x)] (q + 1)
  | cons {i P q E : Nat} {x : ByteArray} {es : List (Nat × ByteArray)} (h1 : Blank a i P) (h2 : BytesAt a P x)
      (h3 : Blank a (P + x.size) q) (h4 : a[q]? = some 0x2C) (h : Elems a (q + 1) es E) : Elems a i ((P, x) :: es) E

/-- The text `a` has at `P` an array with the elements `es`, each with its position, which ends just before `E`. As for
`Elems`, the elements are pinned down only by the hypotheses of `elems_placed`. -/
inductive ArrayIn (a : ByteArray) (P : Nat) : List (Nat × ByteArray) → Nat → Prop
  | empty {q : Nat} (h0 : a[P]? = some 0x5B) (h1 : Blank a (P + 1) q) (h2 : a[q]? = some 0x5D) : ArrayIn a P [] (q + 1)
  | elems {es : List (Nat × ByteArray)} {E : Nat} (h0 : a[P]? = some 0x5B) (h : Elems a (P + 1) es E) : ArrayIn a P es E

theorem Elems.bytesAt {a : ByteArray} {i E : Nat} {es : List (Nat × ByteArray)} (h : Elems a i es E) :
    ∀ e ∈ es, BytesAt a e.1 e.2 := by
  induction h with
  | last _ h2 => intro e he; rw [List.mem_singleton] at he; subst he; exact h2
  | cons _ h2 _ _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h2
    · exact ih e he

theorem ArrayIn.bytesAt {a : ByteArray} {P E : Nat} {es : List (Nat × ByteArray)} (h : ArrayIn a P es E) :
    ∀ e ∈ es, BytesAt a e.1 e.2 := by
  cases h with
  | empty => intro e he; cases he
  | elems _ h => exact h.bytesAt

/-- The index of the value `x` alone, if the machine accepts it. -/
@[expose] def alone (x : ByteArray) : Array Nat :=
  match run x 0 .init with
  | .ok t => t
  | .error _ => #[]

theorem alone_eq {x : ByteArray} {t : Array Nat} (h : run x 0 .init = .ok t) : alone x = t := by
  rw [alone, h]

/-- The index after the elements `es`, each with its position, where the index before them is `T`. -/
@[expose] def placed (T : Array Nat) : List (Nat × ByteArray) → Array Nat
  | [] => T
  | e :: es => placed (T ++ shiftIdx e.1 T.size (alone e.2)) es

theorem placed_append (T : Array Nat) (es es' : List (Nat × ByteArray)) :
    placed T (es ++ es') = placed (placed T es) es' := by
  induction es generalizing T with
  | nil => rfl
  | cons e es ih => exact ih _

theorem placed_prefix : ∀ (T : Array Nat) (es : List (Nat × ByteArray)), ∃ U, placed T es = T ++ U
  | T, [] => ⟨#[], by rw [placed, Array.append_empty]⟩
  | T, e :: es => by
    obtain ⟨U, hU⟩ := placed_prefix (T ++ shiftIdx e.1 T.size (alone e.2)) es
    exact ⟨_, by rw [placed, hU, Array.append_assoc]⟩

theorem size_placed_le (T : Array Nat) (es : List (Nat × ByteArray)) : T.size ≤ (placed T es).size := by
  obtain ⟨U, hU⟩ := placed_prefix T es
  rw [hU, Array.size_append]; omega

theorem getElem?_placed {T : Array Nat} {j : Nat} (hj : j < T.size) (es : List (Nat × ByteArray)) :
    (placed T es)[j]? = T[j]? := by
  obtain ⟨U, hU⟩ := placed_prefix T es
  rw [hU, Array.getElem?_append_left hj]

/-- The entries of the element `k`, shifted, stand in the index after the elements. -/
theorem getElem?_placed_element (T : Array Nat) {es : List (Nat × ByteArray)} {k : Nat} (hk : k < es.length) {j : Nat}
    (hj : j < (alone es[k].2).size) :
    (placed T es)[(placed T (es.take k)).size + j]? =
      some (shiftAt es[k].1 (placed T (es.take k)).size (alone es[k].2) j) := by
  have e : es = es.take k ++ es[k] :: es.drop (k + 1) := by simp
  have e2 : placed T es = placed (placed T (es.take k) ++ shiftIdx es[k].1 (placed T (es.take k)).size (alone es[k].2))
      (es.drop (k + 1)) := by
    conv => lhs; rw [e]
    rw [placed_append, placed]
  rw [e2]
  generalize placed T (es.take k) = V
  rw [getElem?_placed (by rw [Array.size_append, size_shiftIdx]; omega), Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, getElem?_pos _ j (by rwa [size_shiftIdx]), getElem_shiftIdx]

/-! ## The machine on an array -/

theorem stepAfter_sep {b : UInt8} (hb : b = 0x2C ∨ b = 0x5D) (T : Array Nat) (o : Nat) (S : Stack) :
    stepAfter b T (.array o S) = .ok (if b = 0x2C then ⟨.value, T, .array o S⟩ else close o T S) := by
  rcases hb with rfl | rfl <;> rfl

/-- **An element**: from its first byte, the machine reads the element `x` and the white space after it, and goes on after the
comma or the `]` that follows, with the index of `x`, shifted, behind `T`. -/
theorem run_element {a : ByteArray} {P q : Nat} {x : ByteArray} (hx : BytesAt a P x) (hr : ∃ t, run x 0 .init = .ok t)
    (hq : Blank a (P + x.size) q) {b : UInt8} (hb : a[q]? = some b) (hb' : b = 0x2C ∨ b = 0x5D) {c : Control}
    (hc : c = .value ∨ c = .valueOrClose) (T : Array Nat) (o : Nat) (S : Stack) :
    run a P ⟨c, T, .array o S⟩ = run a (q + 1) (if b = 0x2C then ⟨.value, T ++ shiftIdx P T.size (alone x), .array o S⟩
      else close o (T ++ shiftIdx P T.size (alone x)) S) := by
  obtain ⟨A, R, rfl, rfl⟩ := hx
  obtain ⟨t, ht⟩ := hr
  rw [alone_eq ht]
  have hs : (A ++ x ++ R).size = A.size + x.size + R.size := by simp only [ByteArray.size_append]
  have hq1 : q < (A ++ x ++ R).size := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [getElem?_neg (A ++ x ++ R) q (by omega)] at hb
    cases hb
  have hb2 : (A ++ x ++ R)[q] = b := by rw [getElem?_pos (A ++ x ++ R) q hq1] at hb; exact Option.some.inj hb
  have hR : R[0]? = (A ++ x ++ R)[A.size + x.size]? := by
    have := hq.1
    rw [getElem?_pos (A ++ x ++ R) (A.size + x.size) (by omega)]
    have h0 : 0 < R.size := by omega
    rw [getElem?_pos R 0 h0, ByteArray.getElem_append_right (by simp only [ByteArray.size_append]; omega)]
    simp only [ByteArray.size_append, Nat.sub_self]
  have hsep : ∀ S', stepAfter b (T ++ shiftIdx A.size T.size t) (.array o S') =
      .ok (if b = 0x2C then ⟨.value, T ++ shiftIdx A.size T.size t, .array o S'⟩
        else close o (T ++ shiftIdx A.size T.size t) S') := fun S' => stepAfter_sep hb' _ _ _
  by_cases he : q = A.size + x.size
  · subst he
    rw [hb] at hR
    rw [run_append T (.array o S) ht hc (.inr (by rcases hb' with rfl | rfl <;> simp)) hR, hsep]
  · obtain ⟨h0, hw0⟩ := hq.2 (A.size + x.size) (Nat.le_refl _) (by have := hq.1; omega)
    rw [getElem?_pos (A ++ x ++ R) _ h0] at hR
    rw [run_append T (.array o S) ht hc (.inl hw0) hR]
    simp only [stepAfter, hw0, ite_true]
    rw [run_ws (j := q) (by have := hq.1; omega) (fun k h1 h2 => hq.2 k (by omega) h2) (.inr (.inr rfl)), run_lt hq1, hb2]
    simp only [step]
    rw [hsep]

/-- **The elements of an array**, from the byte after `[` or after the first comma: the machine reads them, and goes on after the
`]` with the array closed. -/
theorem run_elems {a : ByteArray} {i E : Nat} {es : List (Nat × ByteArray)} (h : Elems a i es E)
    (hr : ∀ e ∈ es, ∃ t, run e.2 0 .init = .ok t) {c : Control} (hc : c = .value ∨ c = .valueOrClose) (T : Array Nat) (o : Nat)
    (S : Stack) : run a i ⟨c, T, .array o S⟩ = run a E (close o (placed T es) S) := by
  induction h generalizing c T with
  | last h1 h2 h3 h4 =>
    rw [run_ws h1.1 h1.2 (by rcases hc with rfl | rfl <;> simp),
      run_element h2 (hr _ (List.mem_singleton_self _)) h3 h4 (.inr rfl) hc]
    rfl
  | cons h1 h2 h3 h4 _ ih =>
    rw [run_ws h1.1 h1.2 (by rcases hc with rfl | rfl <;> simp), run_element h2 (hr _ List.mem_cons_self) h3 h4 (.inl rfl) hc]
    simp only [ite_true]
    exact ih (fun e he => hr e (by simp [he])) (.inl rfl) _

/-- **An array**: from its `[`, the machine reads the array, and goes on after its `]`. -/
theorem run_array {a : ByteArray} {P E : Nat} {es : List (Nat × ByteArray)} (h : ArrayIn a P es E)
    (hr : ∀ e ∈ es, ∃ t, run e.2 0 .init = .ok t) {c : Control} (hc : c = .value ∨ c = .valueOrClose) (T : Array Nat)
    (S : Stack) : run a P ⟨c, T, S⟩ = run a E (close T.size (placed ((T.push (8 * P + kArray)).push 0) es) S) := by
  have h0 : a[P]? = some 0x5B := by cases h <;> assumption
  have hP : P < a.size := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [getElem?_neg a P (by omega)] at h0
    cases h0
  have hb : a[P] = 0x5B := by rw [getElem?_pos a P hP] at h0; exact Option.some.inj h0
  have e : step P a[P] ⟨c, T, S⟩ = .ok ⟨.valueOrClose, (T.push (8 * P + kArray)).push 0, .array T.size S⟩ := by
    rw [hb]; rcases hc with rfl | rfl <;> rfl
  rw [run_lt hP, e]
  dsimp only
  cases h with
  | empty _ h1 h2 =>
    have hq : _ < a.size := Nat.lt_of_not_le fun h => by rw [getElem?_neg a _ (Nat.not_lt.2 h)] at h2; cases h2
    rw [run_ws h1.1 h1.2 (.inr (.inl rfl)), run_lt hq]
    rw [getElem?_pos a _ hq] at h2
    rw [Option.some.inj h2]
    rfl
  | elems _ h => exact run_elems h hr (.inr rfl) _ _ _

/-- **The index of an array**: in the index that the machine gives for the whole text, the array has its entry at `T.size`, with
the second number the size of the index after its elements, and each element `k` has, from the size of the index before it on,
the index of the element alone, shifted. -/
theorem array_index {a : ByteArray} {P E : Nat} {es : List (Nat × ByteArray)} (h : ArrayIn a P es E)
    (hr : ∀ e ∈ es, ∃ t, run e.2 0 .init = .ok t) {c : Control} (hc : c = .value ∨ c = .valueOrClose) {T : Array Nat}
    {S : Stack} (hS : StackOk T S) {u : Array Nat} (hu : run a P ⟨c, T, S⟩ = .ok u) :
    u[T.size]? = some (8 * P + kArray) ∧ u[T.size + 1]? = some (placed ((T.push (8 * P + kArray)).push 0) es).size ∧
      ∀ k (hk : k < es.length) j, j < (alone es[k].2).size →
        u[(placed ((T.push (8 * P + kArray)).push 0) (es.take k)).size + j]? = some (shiftAt es[k].1
          (placed ((T.push (8 * P + kArray)).push 0) (es.take k)).size (alone es[k].2) j) := by
  rw [run_array h hr hc] at hu
  generalize hT2 : (T.push (8 * P + kArray)).push 0 = T2 at hu ⊢
  have s2 : T2.size = T.size + 2 := by rw [← hT2]; simp only [Array.size_push]
  have hle := size_placed_le T2 es
  have keep : ∀ j v, T.size ≤ j → j ≠ T.size + 1 → (placed T2 es)[j]? = some v → u[j]? = some v := by
    intro j v h1 h2 h3
    have hj : j < (placed T2 es).size := by
      rcases Nat.lt_or_ge j (placed T2 es).size with h | h
      · exact h
      · rw [getElem?_neg _ _ (by omega)] at h3; cases h3
    refine run_keeps ⟨by simp only [close, Array.size_setIfInBounds]; exact hj, ?_, hS.avoids h1⟩ hu
    simp only [close]
    rw [Array.getElem?_setIfInBounds, ite_eq_right (by omega)]
    exact h3
  refine ⟨keep _ _ (Nat.le_refl _) (by omega) ?_, ?_, fun k hk j hj => ?_⟩
  · rw [getElem?_placed (by omega), ← hT2, Array.getElem?_push, ite_eq_right (by simp), Array.getElem?_push_size]
  · refine run_keeps ⟨by simp only [close, Array.size_setIfInBounds]; omega, ?_, hS.avoids (by omega)⟩ hu
    simp only [close]
    rw [Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by omega)]
  · have := size_placed_le T2 (es.take k)
    exact keep _ _ (by omega) (by omega) (getElem?_placed_element T2 hk hj)

/-! ## A value alone, without white space around it -/

/-- The text `v` neither begins nor ends with white space. -/
@[expose] def Bare (v : ByteArray) : Prop :=
  ∃ h : 0 < v.size, isWs (v[0]'h) = false ∧ isWs (v[v.size - 1]'(by omega)) = false

/-- Where a number, a literal or a string ends whose entry has the numbers `k` and `e`. -/
@[expose] def scalarStop (k e : Nat) : Nat := if k % 8 = kString then e / 2 else e

/-- The machine on a text that is a number, a literal or a string with the first number `k`, at the position `i`. -/
inductive ScalarAt (v : ByteArray) (k : Nat) (i : Nat) : State → Prop
  | string {esc : Bool} {s : StringState} (hk : k % 8 = kString) : ScalarAt v k i ⟨.string false esc s, #[k], .nil⟩
  | number {s : NumberState} (hk : k % 8 ≠ kString) : ScalarAt v k i ⟨.number s, #[k], .nil⟩
  | literal {r : List UInt8} (hk : k % 8 ≠ kString) : ScalarAt v k i ⟨.literal r, #[k], .nil⟩
  | done {e : Nat} (he : scalarStop k e ≤ i) (hw : ∀ j, scalarStop k e ≤ j → j < i → ∃ h : j < v.size, isWs v[j] = true) :
      ScalarAt v k i ⟨.after, #[k].push e, .nil⟩

theorem ScalarAt.step {v : ByteArray} {k i : Nat} {s s' : State} (h : ScalarAt v k i s) (hi : i < v.size)
    (e : step i v[i] s = .ok s') : ScalarAt v k (i + 1) s' := by
  cases h with
  | string hk =>
    simp only [Internal.step, stepString] at e
    repeat' split at e
    all_goals first
      | contradiction
      | cases e; done
      | (cases e; exact .string hk)
      | (cases e
         try simp only [Bool.false_eq_true, ite_false]
         have e2 : ∀ esc : Bool, scalarStop k (2 * (i + 1) + esc.toNat) = i + 1 := fun esc => by
           simp only [scalarStop, hk, ite_true]; have := Bool.toNat_le esc; omega
         exact .done (by rw [e2]; omega) fun j h1 h2 => by rw [e2] at h1; omega)
  | number hk =>
    simp only [Internal.step] at e
    split at e
    · cases e; exact .number hk
    · split at e
      · unfold stepAfter at e
        split at e
        · next hw =>
          cases e
          refine .done (by simp only [scalarStop, hk, ite_false]; omega) fun j h1 h2 => ?_
          simp only [scalarStop, hk, ite_false] at h1
          obtain rfl : j = i := by omega
          exact ⟨hi, hw⟩
        · cases e
      · cases e
  | literal hk =>
    rename_i r
    cases r with
    | nil => cases e
    | cons x r =>
      simp only [Internal.step] at e
      repeat' split at e
      all_goals first
        | cases e; done
        | (cases e; exact .literal hk)
        | (cases e
           refine .done (by simp only [scalarStop, hk, ite_false]; omega) fun j h1 h2 => ?_
           simp only [scalarStop, hk, ite_false] at h1
           omega)
  | done he hw =>
    simp only [Internal.step, stepAfter] at e
    split at e
    · next hb =>
      cases e
      refine .done (by omega) fun j h1 h2 => ?_
      rcases Nat.lt_or_ge j i with h | h
      · exact hw j h1 h
      · obtain rfl : j = i := by omega
        exact ⟨hi, hb⟩
    · cases e

theorem ScalarAt.run {v : ByteArray} {k i : Nat} {s : State} {u : Array Nat} (h : ScalarAt v k i s) (hi0 : i ≤ v.size)
    (hu : run v i s = .ok u) (hb : Bare v) : ∃ e, u = #[k].push e ∧ scalarStop k e = v.size := by
  fun_induction Internal.run v i s with
  | case1 i s hi s1 hs ih => exact ih (h.step hi hs) hi hu
  | case2 => cases hu
  | case3 i s hi t hf =>
    cases hu
    obtain ⟨h0, -, hl⟩ := hb
    cases h with
    | string => cases hf
    | literal => cases hf
    | number hk =>
      simp only [finish] at hf
      split at hf
      · cases hf; exact ⟨i, rfl, by simp only [scalarStop, hk, ite_false]; omega⟩
      · cases hf
    | done he hw =>
      cases hf
      refine ⟨_, rfl, Nat.le_antisymm (by omega) (Nat.not_lt.1 fun hlt => ?_)⟩
      obtain ⟨_, hw'⟩ := hw (v.size - 1) (by omega) (by omega)
      rw [hw'] at hl; cases hl
  | case4 => cases hu

/-- **A value alone, without white space around it**: its first entry starts at 0, and it is an array or an object, or a number,
a literal or a string that ends where the text ends. -/
theorem run_bare {v : ByteArray} {u : Array Nat} (hu : run v 0 .init = .ok u) (hb : Bare v) :
    (∃ k, (k = kArray ∨ k = kObject) ∧ u[0]? = some k) ∨
      ∃ k e, k < 8 ∧ k ≠ kArray ∧ k ≠ kObject ∧ u = #[k].push e ∧ scalarStop k e = v.size := by
  have ⟨h0, hf, _⟩ := hb
  have e : step 0 v[0] State.init = stepValue 0 v[0] .value #[] .nil := by
    simp only [State.init, Internal.step, hf, Bool.false_eq_true, ite_false]
  rw [run_lt h0, e] at hu
  cases hs : stepValue 0 v[0] .value #[] .nil with
  | error => rw [hs] at hu; cases hu
  | ok s1 =>
    rw [hs] at hu
    dsimp only at hu
    unfold stepValue at hs
    repeat' split at hs
    all_goals first
      | cases hs; done
      | (cases hs; exact .inl ⟨_, .inl rfl, run_keeps ⟨by simp, rfl, by simp [Avoids]⟩ hu⟩)
      | (cases hs; exact .inl ⟨_, .inr rfl, run_keeps ⟨by simp, rfl, by simp [Avoids]⟩ hu⟩)
      | (cases hs
         obtain ⟨e, h1, h2⟩ := ScalarAt.run (.string (by decide)) (by omega) hu hb
         exact .inr ⟨_, e, by decide, by decide, by decide, h1, h2⟩)
      | (cases hs
         obtain ⟨e, h1, h2⟩ := ScalarAt.run (.number (by decide)) (by omega) hu hb
         exact .inr ⟨_, e, by decide, by decide, by decide, h1, h2⟩)
      | (cases hs
         obtain ⟨e, h1, h2⟩ := ScalarAt.run (.literal (by decide)) (by omega) hu hb
         exact .inr ⟨_, e, by decide, by decide, by decide, h1, h2⟩)

end JsonLib.Internal.Machine

namespace JsonLib

open JsonSpec Internal Internal.Machine

/-! ## The ends of a document without white space around its value -/

theorem entryAt_of_getElem? {t : Array Nat} {p v : Nat} (h : t[p]? = some v) : entryAt t p = v := by
  unfold entryAt
  split
  · next hp => rw [getElem?_pos t p hp] at h; exact Option.some.inj h
  · next hp => rw [getElem?_neg t p hp] at h; cases h

theorem getD_eq_entryAt (t : Array Nat) (p : Nat) : t[p]?.getD 0 = entryAt t p := by
  unfold entryAt
  split
  · next hp => rw [getElem?_pos t p hp, Option.getD_some]
  · next hp => rw [getElem?_neg t p hp, Option.getD_none]

/-- The root of a document covers its whole index. -/
theorem sizeAt_root (d : Doc) : sizeAt d.packed 0 = d.packed.size ∧ 0 < d.packed.size := by
  obtain ⟨T, c, _, _, hE⟩ := index_describes d.small d.valid
  have e := sizeAt_eq (p := 0) hE (by rw [Nat.mul_zero, List.drop_zero]; exact List.prefix_refl _)
  have h2 := hE.two_le
  rw [Array.length_toList, size_unpack] at e h2
  exact ⟨by omega, by omega⟩

theorem bare_ws {d : Doc} {w V w' : List Char} (hT : d.HasText (w ++ V ++ w')) (hw : Ws w) (hw' : Ws w')
    (hb : Bare d.bytes) : w = [] ∧ w' = [] := by
  obtain ⟨h0, hf, hl⟩ := hb
  have get : ∀ {j : Nat} {b : UInt8} (hj : j < d.bytes.size), d.bytes.data.toList[j]? = some b → d.bytes[j] = b := by
    intro j b hj h
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hj)] at h
    rw [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList]
    exact Option.some.inj h
  have hs : d.bytes.size = d.bytes.data.toList.length := Array.length_toList.symm
  constructor
  · cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨b, hb, hb'⟩ := ws_char (hw a List.mem_cons_self)
      have e : d.bytes.data.toList[0]? = some b := by
        rw [← hT, List.cons_append, List.cons_append, ← List.singleton_append, utf8String_append, utf8String_singleton, hb]
        rfl
      rw [get h0 e] at hf
      rw [hf] at hb'
      cases hb'
  · rcases List.eq_nil_or_concat w' with h | ⟨L, a, rfl⟩
    · exact h
    · obtain ⟨b, hb, hb'⟩ := ws_char (hw' a (by simp))
      have e1 : d.bytes.data.toList = utf8String (w ++ V ++ L) ++ [b] := by
        rw [← hT, List.concat_eq_append, ← List.append_assoc, utf8String_snoc, hb]
      have e : d.bytes.data.toList[d.bytes.size - 1]? = some b := by
        rw [hs, e1, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getElem?_concat_length]
      rw [get (by omega) e] at hl
      rw [hl] at hb'
      cases hb'

/-- The search for the end of an array or object finds it, wherever the text of the array or object stands. -/
theorem close_at {d : Doc} {o c : Char} {x : List Char} {i : Nat} {R : List UInt8}
    (hd : d.bytes.data.toList.drop i = utf8String (o :: (x ++ [c])) ++ R) (hb : Bracketed d o c (o :: (x ++ [c])))
    (ho : o = '[' ∨ o = '{') (hc : c = ']' ∨ c = '}') :
    Doc.Node.stop.close (d := d) i 0 d.bytes.size = i + pos (o :: (x ++ [c])) := by
  obtain ⟨w, y, w', e, hw, hw', hy⟩ := hb
  have no : ¬ IsWs o ∧ ¬ IsWs c := by rcases ho with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  cases w with
  | cons v w => exact absurd (by rw [(List.cons.inj e).1]; exact hw v (by simp)) no.1
  | nil =>
    have e := (List.cons.inj e).2
    cases List.eq_nil_or_concat w' with
    | inr h =>
      obtain ⟨w₁, v, rfl⟩ := h
      have e : x ++ [c] = (y ++ c :: w₁) ++ [v] := by simpa using e
      have := (List.append_inj' e rfl).2
      exact absurd (by rw [(List.cons.inj this).1]; exact hw' v (by simp)) no.2
    | inl h =>
      subst h
      obtain ⟨rfl, _⟩ := List.append_inj' e rfl
      have hcb : utf8 c = [UInt8.ofNat c.toNat] := byte c (by rcases hc with rfl | rfl <;> decide)
      have hd : d.bytes.data.toList.drop i = utf8String ([o] ++ x) ++ (utf8String [c] ++ R) := by
        rw [hd, ← List.append_assoc, ← utf8String_append, List.singleton_append, List.cons_append]
      have hl : (utf8String ([o] ++ x) ++ (utf8String [c] ++ R)).length ≤ d.bytes.size := by
        rw [← hd, List.length_drop, Array.length_toList]; exact Nat.sub_le _ _
      obtain ⟨f, hf, e1⟩ := (Crosses.append (Crosses.opens (d := d) (m := 0) ho) (hy 0)).run hd hl
      rw [utf8String_singleton, hcb] at hf hd
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have hd' : d.bytes.data.toList.drop (i + (utf8String ([o] ++ x)).length) = UInt8.ofNat c.toNat :: R := by
        rw [← List.drop_drop, hd, List.drop_left]; rfl
      have hlen : pos (o :: (x ++ [c])) = (utf8String ([o] ++ x)).length + 1 := by
        rw [show o :: (x ++ [c]) = ([o] ++ x) ++ [c] by simp, pos_append]
        simp [pos, utf8String_singleton, hcb]
      rw [e1, Doc.Node.stop.close, hlen, ← Nat.add_assoc]
      simp only [Crosses.byte_at hd']
      rcases hc with rfl | rfl <;> simp [Char.toNat]

/-- The text of an array or object without white space around it: the search for its end finds the end of the text. -/
theorem close_bracketed {d : Doc} {o c : Char} {V : List Char} (hT : d.HasText V) (hb : ∀ D : Doc, Bracketed D o c V)
    (hbare : Bare d.bytes) (ho : o = '[' ∨ o = '{') (hc : c = ']' ∨ c = '}') :
    ∃ x, V = o :: (x ++ [c]) ∧ Doc.Node.stop.close (d := d) 0 0 d.bytes.size = d.bytes.size := by
  obtain ⟨w, y, w', rfl, hw, hw', _⟩ := hb d
  have e : w ++ o :: (y ++ c :: w') = w ++ (o :: (y ++ [c])) ++ w' := by simp
  rw [e] at hT
  obtain ⟨rfl, rfl⟩ := bare_ws hT hw hw' hbare
  rw [List.nil_append, List.append_nil] at hT
  refine ⟨y, by simp, ?_⟩
  have := close_at (i := 0) (R := []) (by rw [List.drop_zero, List.append_nil, hT]) (by simpa using hb d) ho hc
  rw [this, Nat.zero_add, pos, hT, Array.length_toList]
  rfl

/-- The value of a document without white space around it, if it is an array or an object: its text, which the search for its
end finds, and which counts its brackets in every document. -/
theorem root_bracketed {d : Doc} (hb : Bare d.bytes) (hk : d.root.code = kArray ∨ d.root.code = kObject) :
    Doc.Node.stop.close (d := d) 0 0 d.bytes.size = d.bytes.size ∧ ∃ o c x, (o = '[' ∨ o = '{') ∧ (c = ']' ∨ c = '}') ∧
      d.HasText (o :: (x ++ [c])) ∧ ∀ D : Doc, Bracketed D o c (o :: (x ++ [c])) := by
  obtain ⟨T, c, hT, hJ, _⟩ := index_describes d.small d.valid
  have hs : d.root.Says c := d.root_says.2 ⟨T, hT, hJ⟩
  rw [hs.code] at hk
  obtain ⟨w1, body, w2, hw1, hw2, rfl, hv⟩ := jsonText_iff.1 hJ
  obtain ⟨rfl, rfl⟩ := bare_ws hT hw1 hw2 hb
  rw [List.nil_append, List.append_nil] at hT
  have key : ∀ {o c : Char}, (o = '[' ∨ o = '{') → (c = ']' ∨ c = '}') → (∀ D : Doc, Bracketed D o c body) →
      Doc.Node.stop.close (d := d) 0 0 d.bytes.size = d.bytes.size ∧ ∃ o c x, (o = '[' ∨ o = '{') ∧ (c = ']' ∨ c = '}') ∧
        d.HasText (o :: (x ++ [c])) ∧ ∀ D : Doc, Bracketed D o c (o :: (x ++ [c])) := by
    intro o c ho hc hB
    obtain ⟨x, rfl, h⟩ := close_bracketed hT hB hb ho hc
    exact ⟨h, o, c, x, ho, hc, hT, hB⟩
  cases c with
  | array cs => cases hv with | array ha => exact key (.inl rfl) (.inl rfl) fun _ => bracketed_array ha
  | object ms => cases hv with | object ha => exact key (.inr rfl) (.inr rfl) fun _ => bracketed_object ha
  | null => exact absurd hk (by decide)
  | bool b => cases b <;> exact absurd hk (by decide)
  | number => exact absurd hk (by simp only [codeOf]; decide)
  | string => exact absurd hk (by simp only [codeOf]; decide)

theorem Doc.root_entry (d : Doc) : d.root.entry = 0 := by simp only [Doc.Node.entry, Doc.root, node_slot]

theorem node_entry (d : Doc) (q : Nat) : (node d q).entry = 2 * q := by simp only [Doc.Node.entry, node_slot]

/-- The kind of the entry `p` of the packed index, from the unpacked index. -/
theorem kind_packed {d : Doc} {p : Nat} : entryAt d.packed p &&& 7 = entryAt d.index (2 * p) % 8 := kindAt_eq _ _

/-- **The value of a document without white space around it** starts at 0 and ends with the text. -/
theorem root_bare {d : Doc} (hb : Bare d.bytes) : d.root.start = 0 ∧ d.root.stop = d.bytes.size := by
  have hu := run_doc d
  have hst : d.root.start = entryAt d.index 0 / 8 := by rw [d.root.start_eq, d.root_entry]
  have hco : d.root.code = entryAt d.index 0 % 8 := by rw [d.root.code_eq, d.root_entry]
  rcases run_bare hu hb with ⟨k, hk, h0⟩ | ⟨k, e, hk8, hka, hko, he, hend⟩
  · have e0 : entryAt d.index 0 = k := entryAt_of_getElem? h0
    have hs : d.root.start = 0 := by rw [hst, e0]; rcases hk with rfl | rfl <;> rfl
    have hc : d.root.code = k := by rw [hco, e0]; rcases hk with rfl | rfl <;> rfl
    have hn : k ≠ kString := by rcases hk with rfl | rfl <;> decide
    refine ⟨hs, ?_⟩
    rw [Doc.Node.stop]
    simp only [hc, hn, hk, ite_true, ite_false, hs]
    exact (root_bracketed hb (hc ▸ hk)).1
  · have e0 : entryAt d.index 0 = k := by show entryAt (unpack d.packed) 0 = k; rw [he]; rfl
    have e1 : entryAt d.index 1 = e := by show entryAt (unpack d.packed) 1 = e; rw [he]; rfl
    have hs : d.root.start = 0 := by rw [hst, e0]; omega
    have hc : d.root.code = k := by rw [hco, e0]; omega
    refine ⟨hs, ?_⟩
    rw [Doc.Node.stop]
    by_cases hks : k = kString
    · simp only [hc, hks, ite_true]
      rw [Doc.Node.second_eq (by rw [d.root_entry, e0, hks]; rfl), d.root_entry, e1, ← hend, scalarStop]
      simp only [hks, Nat.mod_eq_of_lt (show kString < 8 by decide), ite_true]
    · simp only [hc, hks, hka, hko, or_self, ite_false]
      have h' : entryAt (unpack d.packed) (2 * d.root.slot) = k := by
        rw [show 2 * d.root.slot = 0 by simp only [Doc.root, node_slot]]; exact e0
      rw [Doc.Node.endOf, endAt_eq (by rw [h']; omega) (by rw [h']; omega) (by rw [h']; omega)]
      rw [show 2 * d.root.slot + 1 = 1 by simp only [Doc.root, node_slot]]
      rw [← hend, scalarStop, ite_eq_right (by omega)]
      exact e1

theorem source_bytesAt {d : Doc} {n : d.Node} {P : Nat} {x : ByteArray} (hx : BytesAt d.bytes P x) (h1 : n.start = P)
    (h2 : n.stop = P + x.size) : n.source = x := by
  obtain ⟨A, R, hA, rfl⟩ := hx
  rw [Doc.Node.source, h1, h2, hA, ByteArray.append_assoc]
  rw [show (A ++ (x ++ R)).extract A.size (A.size + x.size) = (A ++ (x ++ R)).extract (A.size + 0) (A.size + x.size) from rfl,
    ByteArray.extract_append_size_add,
    ByteArray.extract_append_eq_left rfl]

/-- **A value placed in a document**: where the document has at `P` the bytes of the document `d'`, without white space around
them, and its entries `2 * q` and `2 * q + 1` are the first entry of `d'`, shifted, the node `q` is the value of `d'`: of its
kind, of its size in the index, at `P` and with the text of `d'`. -/
theorem node_placed {d d' : Doc} {P q : Nat} (hx : BytesAt d.bytes P d'.bytes) (hb : Bare d'.bytes)
    (h0 : d.index[2 * q]? = some (shiftAt P (2 * q) d'.index 0))
    (h1 : d.index[2 * q + 1]? = some (shiftAt P (2 * q) d'.index 1)) :
    q < d.packed.size ∧ sizeAt d.packed q = d'.packed.size ∧ (node d q).code = d'.root.code ∧ (node d q).start = P ∧
      (node d q).stop = P + d'.bytes.size ∧ (node d q).source = d'.bytes := by
  obtain ⟨hs', hst'⟩ := root_bare hb
  obtain ⟨hsz, hpos⟩ := sizeAt_root d'
  generalize hk : entryAt d'.index 0 = k
  generalize he : entryAt d'.index 1 = e
  have hk8 : k < 8 := by rw [d'.root.start_eq, d'.root_entry, hk] at hs'; omega
  have hc' : d'.root.code = k := by rw [d'.root.code_eq, d'.root_entry, hk]; omega
  have e0 : entryAt d.index (2 * q) = k + 8 * P := by
    rw [entryAt_of_getElem? h0, shiftAt, getD_eq_entryAt, hk]; rfl
  have e1 : entryAt d.index (2 * q + 1) = if k = kString then e + 2 * P
      else if k = kArray ∨ k = kObject then (if e = 0 then 0 else e + 2 * q) else e + P := by
    rw [entryAt_of_getElem? h1, shiftAt]
    simp only [Nat.sub_self, getD_eq_entryAt, hk, he, Nat.mod_eq_of_lt hk8, show (1 % 2 = 0) = False by decide, ite_false]
  have hn := node_entry d q
  have hc : (node d q).code = k := by rw [Doc.Node.code_eq, hn, e0]; omega
  have hs : (node d q).start = P := by rw [Doc.Node.start_eq, hn, e0]; omega
  have hq : q < d.packed.size := by
    have := (getElem?_eq_some_iff.1 h1).1
    rw [Doc.index, size_unpack] at this; omega
  have hkp : entryAt d.packed q &&& 7 = k := by rw [kind_packed, e0]; omega
  have hkp' : entryAt d'.packed 0 &&& 7 = k := by rw [kind_packed, Nat.mul_zero, hk]; omega
  have key : (node d q).stop = P + d'.bytes.size ∧ sizeAt d.packed q = d'.packed.size := by
    by_cases hks : k = kString
    · have hst : d'.root.stop = e / 2 := by
        rw [Doc.Node.stop]
        simp only [hc', hks, ite_true]
        rw [Doc.Node.second_eq (by rw [d'.root_entry, hk, hks]; rfl), d'.root_entry, he]
      have hsz1 : sizeAt d.packed q = 1 := by simp only [sizeAt, hkp, hks]; rfl
      have hsz1' : sizeAt d'.packed 0 = 1 := by simp only [sizeAt, hkp', hks]; rfl
      refine ⟨?_, by omega⟩
      rw [Doc.Node.stop]
      simp only [hc, hks, ite_true]
      rw [Doc.Node.second_eq (by rw [hn, e0, hks]; omega), hn, e1]
      simp only [hks, ite_true]
      omega
    by_cases hka : k = kArray ∨ k = kObject
    · have hr' : restOf (entryAt d'.packed 0) = d'.packed.size := by
        rw [← hsz]; simp only [sizeAt, hkp', hka, ite_true]
      have he' : e = 2 * d'.packed.size := by
        rw [← he, Doc.index, show (1 : Nat) = 2 * 0 + 1 from rfl, ← second_eq, secondAt, kindAt, hkp']
        simp only [hka, ite_true, hr', stopAt]
        rw [ite_eq_right (by omega)]; omega
      have hstop := stopAt_eq (t := d.packed) (p := q) (by rw [← Doc.index, e0]; omega)
        (by rw [← Doc.index, e1]; simp only [hks, hka, ite_true, ite_false]; split <;> omega)
      rw [← Doc.index, e1] at hstop
      simp only [hks, hka, ite_true, ite_false] at hstop
      rw [ite_eq_right (by omega)] at hstop
      refine ⟨?_, ?_⟩
      · obtain ⟨_, o, c, x, ho, hcl, hT, hB⟩ := root_bracketed hb (hc' ▸ hka)
        rw [Doc.Node.stop]
        simp only [hc, hks, hka, ite_true, ite_false, hs]
        obtain ⟨A, R, hA, hP⟩ := hx
        have hd : d.bytes.data.toList.drop P = utf8String (o :: (x ++ [c])) ++ R.data.toList := by
          rw [hA, ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append, hT, ← hP,
            List.append_assoc, List.drop_left' (by rw [Array.length_toList]; rfl)]
        rw [close_at hd (hB d) ho hcl, pos, hT, Array.length_toList]
        rfl
      · simp only [sizeAt, hkp, hka, ite_true]
        simp only [stopAt] at hstop
        omega
    · have hka' := not_or.1 hka
      have hst : d'.root.stop = e := by
        rw [Doc.Node.stop]
        simp only [hc', hks, hka, ite_false]
        have h0' : 2 * d'.root.slot = 0 := by simp only [Doc.root, node_slot]
        rw [Doc.Node.endOf, endAt_eq (by rw [h0', ← Doc.index, hk]; omega) (by rw [h0', ← Doc.index, hk]; omega)
          (by rw [h0', ← Doc.index, hk]; omega)]
        rw [show 2 * d'.root.slot + 1 = 1 by simp only [Doc.root, node_slot], ← Doc.index, he]
      have hsz1 : sizeAt d.packed q = 1 := by simp only [sizeAt, hkp, hka]; rfl
      have hsz1' : sizeAt d'.packed 0 = 1 := by simp only [sizeAt, hkp', hka]; rfl
      refine ⟨?_, by omega⟩
      rw [Doc.Node.stop]
      simp only [hc, hks, hka, ite_false]
      rw [Doc.Node.endOf, endAt_eq (by rw [node_slot, ← Doc.index, e0]; omega) (by rw [node_slot, ← Doc.index, e0]; omega)
        (by rw [node_slot, ← Doc.index, e0]; omega), node_slot, ← Doc.index, e1]
      simp only [hks, hka, ite_false]
      omega
  exact ⟨hq, key.2, hc.trans hc'.symm, hs, key.1, source_bytesAt hx hs key.1⟩

/-! ## The elements of an array in a document -/

/-- The slots of the elements `es`, each with its position, where the index before them is `V`. -/
@[expose] def elemSlots (V : Array Nat) : List (Nat × ByteArray) → List Nat
  | [] => []
  | e :: es => V.size / 2 :: elemSlots (V ++ shiftIdx e.1 V.size (alone e.2)) es

theorem length_elemSlots : ∀ (V : Array Nat) (es : List (Nat × ByteArray)), (elemSlots V es).length = es.length
  | _, [] => rfl
  | V, e :: es => by rw [elemSlots, List.length_cons, length_elemSlots, List.length_cons]

theorem getElem_elemSlots : ∀ (V : Array Nat) (es : List (Nat × ByteArray)) (k : Nat) (hk : k < (elemSlots V es).length),
    (elemSlots V es)[k] = (placed V (es.take k)).size / 2
  | _, [], _, hk => by simp [elemSlots] at hk
  | V, e :: es, 0, _ => rfl
  | V, e :: es, k + 1, hk => by
    rw [List.take_succ_cons, placed]
    exact getElem_elemSlots _ es k _

theorem placed_even : ∀ {V : Array Nat} {es : List (Nat × ByteArray)}, V.size % 2 = 0 →
    (∀ e ∈ es, (alone e.2).size % 2 = 0) → (placed V es).size % 2 = 0
  | _, [], hV, _ => hV
  | V, e :: es, hV, he => by
    rw [placed]
    refine placed_even ?_ fun e' h => he e' (List.mem_cons_of_mem _ h)
    rw [Array.size_append, size_shiftIdx]
    have := he e List.mem_cons_self
    omega

theorem starts_elemSlots {t : Array Nat} : ∀ {V : Array Nat} {es : List (Nat × ByteArray)}, V.size % 2 = 0 →
    (∀ k (hk : k < es.length), (placed V (es.take k)).size / 2 < t.size ∧
      sizeAt t ((placed V (es.take k)).size / 2) = (alone es[k].2).size / 2 ∧ (alone es[k].2).size % 2 = 0 ∧
        0 < (alone es[k].2).size) →
    starts t (V.size / 2) ((placed V es).size / 2) = elemSlots V es
  | V, [], _, _ => starts_end
  | V, e :: es, hV, H => by
    obtain ⟨h1, h2, h3, h4⟩ := H 0 (by simp)
    simp only [List.take_zero, placed, List.getElem_cons_zero] at h1 h2 h3 h4
    have hV' : (V ++ shiftIdx e.1 V.size (alone e.2)).size % 2 = 0 := by
      rw [Array.size_append, size_shiftIdx]; omega
    have hle := size_placed_le (V ++ shiftIdx e.1 V.size (alone e.2)) es
    rw [Array.size_append, size_shiftIdx] at hle
    have ha : after t (V.size / 2) = (V ++ shiftIdx e.1 V.size (alone e.2)).size / 2 := by
      rw [after, h2, Array.size_append, size_shiftIdx]; omega
    rw [starts, placed, ite_eq_left (by omega), dite_eq_left ⟨by rw [ha, Array.size_append, size_shiftIdx]; omega, h1⟩, ha,
      starts_elemSlots hV' fun k hk => ?_, elemSlots]
    have := H (k + 1) (by simp only [List.length_cons]; omega)
    simpa only [List.take_succ_cons, placed, List.getElem_cons_succ] using this

theorem alone_doc {x : ByteArray} {d : Doc} (h : d.bytes = x) : alone x = d.index := alone_eq (h ▸ run_doc d)

/-- **The elements of an array in a document**: where the machine reads the text of the document from `P` on, with the index
`T` and the open arrays and objects `S` before it, and the text has at `P` an array whose elements `es` are each, alone, the text
of a document without white space around it, the node after `T` is that array, at `P`, and its elements are at the positions of
`es`, with their texts. -/
theorem elems_placed {d : Doc} {P E : Nat} {es : List (Nat × ByteArray)} (h : ArrayIn d.bytes P es E)
    (hd : ∀ e ∈ es, ∃ d' : Doc, d'.bytes = e.2 ∧ Bare e.2) {c : Control} (hc : c = .value ∨ c = .valueOrClose)
    {T : Array Nat} {S : Stack} (hT : T.size % 2 = 0) (hS : StackOk T S) (hu : run d.bytes P ⟨c, T, S⟩ = .ok d.index) :
    (node d (T.size / 2)).code = kArray ∧ (node d (T.size / 2)).start = P ∧
      ∃ ns, (node d (T.size / 2)).elems? = .ok ns ∧ ns.size = es.length ∧
        ∀ k (h1 : k < ns.size) (h2 : k < es.length), ns[k].start = es[k].1 ∧ ns[k].source = es[k].2 := by
  have hr : ∀ e ∈ es, ∃ t, run e.2 0 .init = .ok t := fun e he =>
    let ⟨d', h1, _⟩ := hd e he
    ⟨_, h1 ▸ run_doc d'⟩
  have heven : ∀ e ∈ es, (alone e.2).size % 2 = 0 ∧ 0 < (alone e.2).size := fun e he => by
    obtain ⟨d', h1, _⟩ := hd e he
    rw [alone_doc h1, Doc.index, size_unpack]
    have := (sizeAt_root d').2
    omega
  obtain ⟨i0, i1, iel⟩ := array_index h hr hc hS hu
  generalize hT2 : (T.push (8 * P + kArray)).push 0 = T2 at i1 iel
  have s2 : T2.size = T.size + 2 := by rw [← hT2]; simp only [Array.size_push]
  have hF := placed_even (V := T2) (by omega) (fun e he => (heven e he).1)
  have hle := size_placed_le T2 es
  have hn : (node d (T.size / 2)).entry = T.size := by rw [node_entry]; omega
  have e0 : entryAt d.index T.size = 8 * P + kArray := entryAt_of_getElem? i0
  have hcode : (node d (T.size / 2)).code = kArray := by rw [Doc.Node.code_eq, hn, e0]; simp only [kArray]; omega
  have hstart : (node d (T.size / 2)).start = P := by rw [Doc.Node.start_eq, hn, e0]; simp only [kArray]; omega
  have hstop : (node d (T.size / 2)).stopSlot = (placed T2 es).size / 2 := by
    have := stopAt_eq (t := d.packed) (p := T.size / 2)
      (by rw [← Doc.index, show 2 * (T.size / 2) = T.size by omega, e0]; simp only [kArray]; omega)
      (by rw [← Doc.index, show 2 * (T.size / 2) + 1 = T.size + 1 by omega, entryAt_of_getElem? i1]; omega)
    rw [← Doc.index, show 2 * (T.size / 2) + 1 = T.size + 1 by omega, entryAt_of_getElem? i1] at this
    rw [Doc.Node.stopSlot, node_slot]; omega
  -- each element is the value of its document
  have each : ∀ k (hk : k < es.length), ∃ d' : Doc, d'.bytes = es[k].2 ∧ (placed T2 (es.take k)).size / 2 < d.packed.size ∧
      sizeAt d.packed ((placed T2 (es.take k)).size / 2) = d'.packed.size ∧
      (node d ((placed T2 (es.take k)).size / 2)).start = es[k].1 ∧
      (node d ((placed T2 (es.take k)).size / 2)).source = es[k].2 := by
    intro k hk
    obtain ⟨d', h1, hb⟩ := hd es[k] (List.getElem_mem hk)
    have hev : (placed T2 (es.take k)).size % 2 = 0 :=
      placed_even (by omega) fun e he => (heven e (List.mem_of_mem_take he)).1
    have hq : 2 * ((placed T2 (es.take k)).size / 2) = (placed T2 (es.take k)).size := by omega
    have ha := alone_doc h1
    have h2 := (heven _ (List.getElem_mem hk)).2
    have hw : BytesAt d.bytes es[k].1 d'.bytes := h1 ▸ h.bytesAt _ (List.getElem_mem hk)
    have j0 := iel k hk 0 h2
    have j1 := iel k hk 1 (by have := (heven _ (List.getElem_mem hk)).1; omega)
    rw [Nat.add_zero, ← hq, ha] at j0
    rw [← hq, ha] at j1
    obtain ⟨r1, r2, -, r4, -, r6⟩ := node_placed hw (h1 ▸ hb) j0 j1
    exact ⟨d', h1, r1, r2, r4, h1 ▸ r6⟩
  have hst : starts d.packed (T.size / 2 + 1) ((placed T2 es).size / 2) = elemSlots T2 es := by
    rw [show T.size / 2 + 1 = T2.size / 2 by omega]
    refine starts_elemSlots (by omega) fun k hk => ?_
    obtain ⟨d', h1, r1, r2, -, -⟩ := each k hk
    have := heven _ (List.getElem_mem hk)
    rw [alone_doc h1, Doc.index, size_unpack] at this ⊢
    exact ⟨r1, by rw [r2]; omega, by omega, by omega⟩
  refine ⟨hcode, hstart, _, by rw [elems?_starts, ite_eq_left hcode, node_slot, hstop, hst], ?_, fun k h1 h2 => ?_⟩
  · simp only [List.size_toArray, List.length_map, length_elemSlots]
  · simp only [List.getElem_toArray, List.getElem_map]
    rw [getElem_elemSlots]
    obtain ⟨_, _, _, _, r4, r6⟩ := each k h2
    exact ⟨r4, r6⟩

/-- **The elements of an array after a prefix**: where the text of the document is `A ++ B`, the machine passes over `A` to a
state where it expects a value, and `B` begins with an array whose elements `es` are each, alone, the text of a document without
white space around it, the node after the index of `A` is that array, at `A.size`, and its elements are at the positions of `es`,
with their texts. This covers the value of a member of an object, with `A` the text up to the value. -/
theorem elems_after {d : Doc} {A B : ByteArray} (hab : d.bytes = A ++ B) {c : Control} {T : Array Nat} {S : Stack}
    (hp : runPiece A 0 0 .init = .ok ⟨c, T, S⟩) (hc : c = .value ∨ c = .valueOrClose) {E : Nat}
    {es : List (Nat × ByteArray)} (h : ArrayIn d.bytes A.size es E) (hd : ∀ e ∈ es, ∃ d' : Doc, d'.bytes = e.2 ∧ Bare e.2) :
    (node d (T.size / 2)).code = kArray ∧ (node d (T.size / 2)).start = A.size ∧
      ∃ ns, (node d (T.size / 2)).elems? = .ok ns ∧ ns.size = es.length ∧
        ∀ k (h1 : k < ns.size) (h2 : k < es.length), ns[k].start = es[k].1 ∧ ns[k].source = es[k].2 := by
  have hw := runPiece_wf wf_init hp
  have hT : T.size % 2 = 0 := by have := hw.parity; rcases hc with rfl | rfl <;> exact this
  have hu := run_doc d
  have e := runPiece_eq .empty A B 0 .init (Nat.zero_le _)
  simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, hp] at e
  rw [hab, e] at hu
  rw [← hab] at hu
  exact elems_placed h hd hc hT hw.stack hu

/-- **The elements of an array at the root**: where the text of the document is white space, then an array whose elements `es`
are each, alone, the text of a document without white space around it, the root is that array, and its elements are at the
positions of `es`, with their texts. -/
theorem root_elems {d : Doc} {P E : Nat} {es : List (Nat × ByteArray)} (hw : Blank d.bytes 0 P) (h : ArrayIn d.bytes P es E)
    (hd : ∀ e ∈ es, ∃ d' : Doc, d'.bytes = e.2 ∧ Bare e.2) :
    d.root.code = kArray ∧ d.root.start = P ∧ ∃ ns, d.root.elems? = .ok ns ∧ ns.size = es.length ∧
      ∀ k (h1 : k < ns.size) (h2 : k < es.length), ns[k].start = es[k].1 ∧ ns[k].source = es[k].2 := by
  have hu := run_doc d
  rw [State.init, run_ws hw.1 hw.2 (.inl rfl)] at hu
  exact elems_placed (T := #[]) (S := .nil) h hd (.inl rfl) rfl trivial hu

/-- The texts of the elements, in their order, are those of `es`. -/
theorem sources_eq {d : Doc} {ns : Array d.Node} {es : List (Nat × ByteArray)} (hs : ns.size = es.length)
    (h : ∀ k (h1 : k < ns.size) (h2 : k < es.length), ns[k].start = es[k].1 ∧ ns[k].source = es[k].2) :
    ns.map Doc.Node.source = (es.map Prod.snd).toArray := by
  refine Array.ext (by simp [hs]) fun k h1 h2 => ?_
  simp only [Array.getElem_map, List.getElem_toArray, List.getElem_map]
  exact (h k (by simpa using h1) (by simpa using h2)).2

/-- Where `fromBytes?` reads a datum from a text without a byte order mark to skip, the text is that of a document. -/
theorem doc_of_fromBytes {α : Type} [FromJson α] {x : ByteArray} {o : ReadOptions} {y : α} (hb : o.skipBom = false)
    (h : fromBytes? α x o = .ok y) : ∃ d : Doc, d.bytes = x :=
  let ⟨d, _, h1, _⟩ := run_of_fromBytes hb h
  ⟨d, h1⟩

/-- **The elements of an array that `Doc.parseBytes` reads**: as `root_elems`, for the text `t`. -/
theorem parseBytes_elems {t : ByteArray} {o : ReadOptions} {d : Doc} (hb : o.skipBom = false)
    (hp : Doc.parseBytes t o = .ok d) {P E : Nat} {es : List (Nat × ByteArray)} (hw : Blank t 0 P) (h : ArrayIn t P es E)
    (hd : ∀ e ∈ es, ∃ d' : Doc, d'.bytes = e.2 ∧ Bare e.2) :
    d.root.code = kArray ∧ d.root.start = P ∧ ∃ ns, d.root.elems? = .ok ns ∧ ns.size = es.length ∧
      ∀ k (h1 : k < ns.size) (h2 : k < es.length), ns[k].start = es[k].1 ∧ ns[k].source = es[k].2 := by
  obtain ⟨e, -⟩ := run_of_parseBytes hb hp
  subst e
  exact root_elems hw h hd

end JsonLib
