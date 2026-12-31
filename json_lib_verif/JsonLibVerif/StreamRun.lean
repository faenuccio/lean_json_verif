/-
# One array, element by element: the reader on a text in the form of `RootForm`

The converse of `StreamAccept`, on the side of the reader: for a text in one piece in the form of `RootForm` (the byte order
mark, then the tokens of an array at the root, each after its white space, then white space), where each element is within
`maxElementBytes`, is accepted alone by the machine, and is read by `fromBytes?` as its value (`ElemOk`), `read` returns these
values (`read_of_form`). `StreamConverse` finds this form in a text that `Doc.parseBytes` accepts.

The reader follows the tokens (`array_run`, `elems_run`): white space is skipped (`ws_run`), punctuation moves the phase
(`step_open`, `step_comma`, `step_close`, `step_closeOpen`), and an element is found by the scan, which ends exactly where the
element ends, since the machine accepts the element alone (`scan_elem`, from `scanL_value`): the scan and the machine agree
while the scan goes on (`corr_go`), and where the scan stops the machine has ended the value (`corr_stop`), so that a byte after
the end of the value would be refused, unless it is white space, which an element does not end with. The element is then read
by `fromBytes?`, as `ElemOk` says, and handed to the function (`elem_run`). A byte order mark is read one byte at a time
(`feed_bomByte`), after `read_join` has cut the text there; the limit `maxBytes` leaves the body whole (`feed_whole`); at the
end, `finish` completes (`finish_after`).
-/
module

public import JsonLibVerif.StreamErrors
public import JsonLibVerif.StreamPieces

public section

namespace JsonLib.StreamRun
open Internal Internal.Stream StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept

/-! ## The scan of a value that the machine accepts -/

/-- After a value, at the root, the machine takes only white space. -/
theorem afold_after : ∀ {l : List UInt8} {q' : Q}, afold l (.after, []) = some q' → ∀ b ∈ l, isWs b = true
  | [], _, _, b, hb => by cases hb
  | x :: l, q', h, b, hb => by
    simp only [afold, astep, aAfter] at h
    by_cases hx : isWs x = true
    · simp only [hx, ↓reduceIte] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hx
      · exact afold_after h b hb
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem last_ws {l : List UInt8} (hl : l ≠ []) (h : ∀ b ∈ l, isWs b = true) (h' : ∀ b ∈ l.getLast?, isWs b = false) :
    False := by
  obtain ⟨b, hb⟩ : ∃ b, l.getLast? = some b := by
    cases hg : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hl
    | some b => exact ⟨b, rfl⟩
  have h1 := h' b (by rw [hb]; rfl)
  rw [h b (List.mem_of_getLast? hb)] at h1
  cases h1

/-- **The scan of the rest of a value.** If the scan and the machine agree, and the machine accepts the bytes `l` from there,
which do not end with white space, then the scan, given `l` and then a byte that cannot stand in a number, closes the value at
the end of `l`. -/
theorem scanL_value (c : UInt8) (rest : List UInt8) (hc : isScalarByte c = false) :
    ∀ (l : List UInt8) (s : Scan) (q : Q) (i : Nat), Corr s q → (∃ q', afold l q = some q' ∧ afinish q' = true) →
      (∀ b ∈ l.getLast?, isWs b = false) →
      (scanL s (l ++ c :: rest) i).i = i + l.length ∧ (scanL s (l ++ c :: rest) i).stop = .closed
  | [], s, q, i, hcor, ⟨q', hq', hf⟩, _ => by
    simp only [afold, Option.some.injEq] at hq'
    subst hq'
    obtain ⟨d, k, str, esc, scl⟩ := s
    obtain ⟨cq, st⟩ := q
    cases scl with
    | true =>
      rw [corr_scalar] at hcor
      obtain ⟨hst, hcor⟩ := hcor
      simp only at hst
      subst hst
      rcases hcor with ⟨rfl, -⟩ | ⟨x, r, hx, -⟩
      · simp only [List.nil_append, scanL, scanStep, ↓reduceIte, hc, Bool.not_false]
        exact ⟨rfl, rfl⟩
      · simp only at hx; subst hx; cases hf
    | false =>
      cases str with
      | true =>
        rw [corr_str] at hcor
        obtain ⟨⟨nm, e, ss, hcq, -⟩, -⟩ := hcor
        simp only at hcq; subst hcq
        rcases st with _ | ⟨y, st⟩
        · cases hf
        · rw [afinish_cons (List.cons_ne_nil _ _)] at hf; cases hf
      | false =>
        rw [corr_out] at hcor
        obtain ⟨-, hd, hl, -⟩ := hcor
        simp only at hl hd
        rcases st with _ | ⟨y, st⟩
        · simp only [List.length_nil] at hl; omega
        · exact absurd hf (by rw [afinish_cons (List.cons_ne_nil _ _)]; decide)
  | b :: l, s, q, i, hcor, ⟨q', hq', hf⟩, hlast => by
    simp only [afold] at hq'
    revert hq'
    cases hq1 : astep q b with
    | none => intro h; cases h
    | some q1 =>
      intro hq'
      simp only [List.cons_append, scanL]
      cases hs : scanStep s b with
      | go s' =>
        have ih := scanL_value c rest hc l s' q1 (i + 1) (corr_go hcor hs hq1) ⟨q', hq', hf⟩ (fun x hx => by
          cases l with
          | nil => cases hx
          | cons y l => exact hlast x (by rw [List.getLast?_cons_cons]; exact hx))
        simp only [List.length_cons]
        exact ⟨by rw [ih.1]; omega, ih.2⟩
      | stop n st s' =>
        obtain ⟨hcut, hcl, h0n, hn1⟩ := corr_stop hcor hs
        have hst : st = .closed := by
          cases st with
          | more => exact absurd rfl (scanStep_stop hs)
          | cut => rw [hcut rfl] at hq1; cases hq1
          | closed => rfl
        subst hst
        by_cases hn : n = 0
        · subst hn
          obtain ⟨hsc, hsb⟩ := h0n rfl
          -- a number ends at `b`, which is then white space at the root; a literal cannot be cut short
          obtain ⟨d, k, str, esc, scl⟩ := s
          simp only at hsc; subst hsc
          rw [corr_scalar] at hcor
          obtain ⟨cq, sq⟩ := q
          obtain ⟨hst, hcor⟩ := hcor
          simp only at hst; subst hst
          rcases hcor with ⟨-, ns, hns⟩ | ⟨x, r, hx, -, hall⟩
          · simp only at hns; subst hns
            simp only [astep] at hq1
            cases hn : ns.step b with
            | some _ => rw [numStep_scalar hn] at hsb; cases hsb
            | none =>
              simp only [hn] at hq1
              split at hq1
              · simp only [aAfter] at hq1
                by_cases hw : isWs b = true
                · simp only [hw, ↓reduceIte, Option.some.injEq] at hq1
                  subst hq1
                  have hall := afold_after hq'
                  exact (last_ws (l := b :: l) (List.cons_ne_nil _ _) (fun y hy => by
                    rcases List.mem_cons.1 hy with rfl | hy
                    · exact hw
                    · exact hall y hy) hlast).elim
                · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hq1; cases hq1
              · cases hq1
          · simp only at hx; subst hx
            simp only [astep] at hq1
            have : b ≠ x := fun h => by rw [h, hall x List.mem_cons_self] at hsb; cases hsb
            simp only [this, ↓reduceIte] at hq1; cases hq1
        · have hn' := hn1 hn; subst hn'
          have hq1' := hcl rfl rfl q1 hq1
          subst hq1'
          cases l with
          | nil => exact ⟨rfl, rfl⟩
          | cons y l =>
            have hall := afold_after hq'
            exact (last_ws (l := y :: l) (List.cons_ne_nil _ _) hall (fun x hx => hlast x (by
              rw [List.getLast?_cons_cons]; exact hx))).elim

theorem arun_cons {b : UInt8} {l : List UInt8} {q : Q} (h : arun (b :: l) q = true) :
    ∃ q0, astep q b = some q0 ∧ ∃ q', afold l q0 = some q' ∧ afinish q' = true := by
  simp only [arun, afold] at h
  cases h0 : astep q b with
  | none => rw [h0] at h; cases h
  | some q0 =>
    rw [h0] at h
    dsimp only at h
    cases h1 : afold l q0 with
    | none => rw [h1] at h; cases h
    | some q' => rw [h1] at h; exact ⟨q0, rfl, q', h1, h⟩

/-- **The scan of an element.** In the piece `a`, the value `x0 :: xs` starts at `p` and is followed by a byte `c` that cannot
stand in a number. If the machine accepts the value alone, and it fits the window, the scan from after `x0` closes it at its end. -/
theorem scan_elem {a : ByteArray} (ha : a.size < USize.size) {p L : Nat} {x0 c : UInt8} {xs rest : List UInt8}
    (hd : a.data.toList.drop (p + 1) = xs ++ c :: rest) (hc : isScalarByte c = false) (hw : isWs x0 = false)
    (hlast : ∀ b ∈ (x0 :: xs).getLast?, isWs b = false) (hrun : arun (x0 :: xs) (.value, []) = true) (hL : xs.length ≤ L) :
    (scan a (min a.size (p + 1 + L + 1)) (firstScan x0) (p + 1)).i = p + 1 + xs.length ∧
      (scan a (min a.size (p + 1 + L + 1)) (firstScan x0) (p + 1)).stop = .closed := by
  have hsz : a.size = p + 1 + (xs.length + 1 + rest.length) := by
    have := congrArg List.length hd
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data, List.length_append, List.length_cons] at this
    omega
  rw [scan_eq_min ha (by omega) (by omega) (firstScan_valid x0) (fun h => by
    have := (firstScan_depth x0).2 h; omega), scanRef_eq_scanL, hd]
  obtain ⟨k, hk⟩ : ∃ k, p + 1 + L + 1 - (p + 1) = xs.length + 1 + k := ⟨L - xs.length, by omega⟩
  have ht : (xs ++ c :: rest).take (xs.length + 1 + k) = xs ++ c :: rest.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), show xs.length + 1 + k - xs.length = k + 1 by omega,
      List.take_succ_cons]
  rw [hk, ht]
  obtain ⟨q0, h0, q', h1, hf⟩ := arun_cons hrun
  exact scanL_value c (rest.take k) hc xs _ q0 (p + 1) (corr_first hw h0) ⟨q', h1, hf⟩ (fun b hb => by
    cases xs with
    | nil => cases hb
    | cons y l => exact hlast b (by rw [List.getLast?_cons_cons]; exact hb))


/-! ## The reader on the tokens -/

/-- The function with which `read` folds the elements. -/
@[expose] def pushF (α : Type) : Array α → α → Id (ForInStep (Array α)) := fun xs x => pure (.yield (xs.push x))

theorem read_eq (α : Type) [FromJson α] (ps : List ByteArray) (o : StreamOptions) :
    read α ps o = match Id.run (foldPieces (pushF α) (start o) #[] ps) with
      | .ok (.complete xs _ others) => .ok (xs, others)
      | .ok (.stopped xs _) => .ok (xs, #[])
      | .error e => .error e := rfl

/-- The phases in which white space is skipped. -/
@[expose] def WsPhase (p : Phase) : Prop :=
  p = .start ∨ p = .objOpen ∨ p = .objNext ∨ p = .colon ∨ p = .value ∨ p = .objAfter ∨ p = .arrOpen ∨ p = .arrNext ∨
    p = .arrAfter ∨ p = .after

theorem wsPhase_arrOpen : WsPhase .arrOpen := by
  simp only [WsPhase, eq_self, or_true, true_or]
theorem wsPhase_arrNext : WsPhase .arrNext := by
  simp only [WsPhase, eq_self, or_true, true_or]
theorem wsPhase_arrAfter : WsPhase .arrAfter := by
  simp only [WsPhase, eq_self, or_true, true_or]
theorem wsPhase_after : WsPhase .after := by
  simp only [WsPhase, eq_self, or_true]
theorem wsPhase_start : WsPhase .start := by
  simp only [WsPhase, eq_self, true_or]

theorem WsPhase.rank {p : Phase} (h : WsPhase p) : p.rank = 0 := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst h; rfl)

theorem stepByte_ws {r : ArrayReader} {b : UInt8} {at' : Position} (hp : WsPhase r.phase) (hb : isWs b = true) :
    stepByte r b at' = .ok r.skip := by
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> simp only [stepByte, h, hb, ↓reduceIte]

section
variable {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))

theorem ws_run_n {a : ByteArray} {base : Nat} : ∀ (n i : Nat) (r : ArrayReader) (acc : β), WsPhase r.phase →
    i + n ≤ a.size → (∀ j (h : j < a.size), i ≤ j → j < i + n → isWs a[j] = true) →
    feedFrom f a base i r acc = feedFrom f a base (i + n) { r with pos := r.pos + n } acc
  | 0, i, r, acc, _, _, _ => rfl
  | n + 1, i, r, acc, hp, hn, hw => by
    have hi : i < a.size := by omega
    rw [feedFrom_byte f hi hp.rank, stepByte_ws hp (hw i hi (Nat.le_refl _) (by omega))]
    dsimp only
    rw [ws_run_n n (i + 1) r.skip acc hp (by omega) (fun j hj h1 h2 => hw j hj (by omega) (by omega))]
    simp only [ArrayReader.skip, Nat.add_assoc, Nat.add_comm 1 n]

/-- White space is skipped. -/
theorem ws_run {a A w R : ByteArray} (ha : a = A ++ w ++ R) {i : Nat} (hi : A.size = i) (hw : AllWs w) {base : Nat}
    {r : ArrayReader} (acc : β) (hp : WsPhase r.phase) :
    feedFrom f a base i r acc = feedFrom f a base (i + w.size) { r with pos := r.pos + w.size } acc := by
  subst ha hi
  refine ws_run_n f w.size A.size r acc hp (by simp only [ByteArray.size_append]; omega) fun j hj h1 h2 => ?_
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega), ByteArray.getElem_append_right h1]
  exact hw _ (by omega)

/-- A byte outside a name, an element or another member. -/
theorem byte_run {a A R : ByteArray} {b : UInt8} (ha : a = A ++ ByteArray.empty.push b ++ R) {i : Nat} (hi : A.size = i)
    {base : Nat} {r r' : ArrayReader} (acc : β) (hp : r.phase.rank = 0) (hs : stepByte r b (r.posIn a base r.pos) = .ok r') :
    feedFrom f a base i r acc = feedFrom f a base (i + 1) r' acc := by
  subst hi
  have hi : A.size < a.size := by subst ha; simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega
  have hb : a[A.size] = b := by
    subst ha
    rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega),
      ByteArray.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self]
    rfl
  rw [feedFrom_byte f hi hp, hb, hs]

end

theorem isStart_of_aValue {b : UInt8} {st : List Bool} {q : Q} (h : aValue b st = some q) : isStart b = true := by
  unfold aValue at h
  by_cases h1 : b = 0x22
  · subst h1; decide
  by_cases h2 : b = 0x5B
  · subst h2; decide
  by_cases h3 : b = 0x7B
  · subst h3; decide
  by_cases h4 : b = 0x2D
  · subst h4; decide
  by_cases h5 : b = 0x30
  · subst h5; decide
  by_cases h6 : isDigit b = true
  · simp only [isStart, h6, Bool.or_true, Bool.true_or]
  by_cases h7 : b = 0x6E
  · subst h7; decide
  by_cases h8 : b = 0x74
  · subst h8; decide
  by_cases h9 : b = 0x66
  · subst h9; decide
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, Bool.false_eq_true] at h
  cases h

theorem toList_cons {x : ByteArray} (h : 0 < x.size) : x.data.toList = x[0] :: x.data.toList.tail := by
  cases hx : x.data.toList with
  | nil => have := congrArg List.length hx; simp only [Array.length_toList, ByteArray.size_data, List.length_nil] at this; omega
  | cons y l =>
    have : x.data.toList[0]'(by rw [hx]; exact Nat.zero_lt_succ _) = y := by simp only [hx, List.getElem_cons_zero]
    rw [← this]
    simp only [Array.getElem_toList, List.tail_cons]
    rfl

theorem getLast_toList {x : ByteArray} (h : 0 < x.size) : x.data.toList.getLast? = some (x[x.size - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?]
  simp only [Array.length_toList, ByteArray.size_data, Array.getElem?_toList]
  rw [getElem?_pos x.data (x.size - 1) (by simp only [ByteArray.size_data]; omega)]
  rfl

/-- **An element.** In the phase before an element, the reader takes the element `x`, which the machine accepts alone and which
is followed by a byte that cannot stand in a number, reads it as its value, and hands it to the function. -/
theorem elem_run {α : Type} [FromJson α] {a A x R : ByteArray} (hs : a.size < USize.size) (ha : a = A ++ x ++ R) {i : Nat}
    (hi : A.size = i) {c : UInt8}
    (hc0 : R[0]? = some c) (hc : isScalarByte c = false) {base : Nat} {r : ArrayReader} (acc : Array α) {v : α}
    (hph : r.phase = .arrOpen ∨ r.phase = .arrNext) (ht : Tight x) (hrun : arun x.data.toList (.value, []) = true)
    (hsz : x.size ≤ r.options.maxElementBytes) (hv : fromBytes? α x (elemOptions r.options) = .ok v) :
    ∃ x0, feedFrom (pushF α) a base i r acc =
      feedFrom (pushF α) a base (i + x.size)
        (closeElem ((r.openValue x0 (.elem (firstScan x0))).take a (i + 1) (i + x.size))) (acc.push v) := by
  subst hi
  obtain ⟨h0, hw0, hwl⟩ := ht
  have hR : 0 < R.size := Nat.pos_of_ne_zero fun h => by
    rw [getElem?_neg R 0 (by omega)] at hc0
    cases hc0
  have hR0 : R.data.toList = c :: R.data.toList.tail := by
    have := toList_cons hR
    rw [getElem?_pos R 0 hR, Option.some.injEq] at hc0
    rw [hc0] at this
    exact this
  have hsa : a.size = A.size + x.size + R.size := by subst ha; simp only [ByteArray.size_append]
  have hi : A.size < a.size := by omega
  have hax : a[A.size] = x[0] := by
    subst ha
    rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self]
  have hxl := toList_cons h0
  obtain ⟨q0, hq0, -⟩ := arun_cons (hxl ▸ hrun)
  have hst : isStart x[0] = true := by
    simp only [astep, hw0, Bool.false_eq_true, ↓reduceIte] at hq0
    exact isStart_of_aValue hq0
  have hne : x[0] ≠ 0x5D := fun h => by rw [h] at hst; exact absurd hst (by decide)
  have hmax : r.options.maxElementBytes ≠ 0 := by omega
  have hstep : stepByte r x[0] (r.posIn a base r.pos) = .ok (r.openValue x[0] (.elem (firstScan x[0]))) := by
    rcases hph with hp | hp <;>
      simp only [stepByte, hp, hw0, hst, hne, hmax, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [feedFrom_byte (pushF α) hi (by rcases hph with hp | hp <;> (rw [hp]; rfl)), hax, hstep]
  dsimp only
  refine ⟨x[0], ?_⟩
  generalize hr1 : r.openValue x[0] (.elem (firstScan x[0])) = r1
  have hb1 : r1.buf.size = 1 := by subst hr1; rfl
  have ho1 : r1.options = r.options := by subst hr1; rfl
  have hd : a.data.toList.drop (A.size + 1) = x.data.toList.tail ++ c :: R.data.toList.tail := by
    subst ha
    rw [ByteArray.toList_data_append, ByteArray.toList_data_append, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by simp only [Array.length_toList, ByteArray.size_data]; omega),
      List.nil_append, show A.size + 1 - A.data.toList.length = 1 by simp only [Array.length_toList, ByteArray.size_data]; omega,
      List.drop_append]
    have hxs : x.data.toList.length = x.size := by simp only [Array.length_toList, ByteArray.size_data]
    rw [show 1 - x.data.toList.length = 0 by omega, List.drop_zero, List.drop_one]
    exact congrArg _ hR0
  have hlen : x.data.toList.tail.length = x.size - 1 := by simp only [List.length_tail, Array.length_toList, ByteArray.size_data]
  have hsc := scan_elem hs (p := A.size) (L := r1.options.maxElementBytes - r1.buf.size) hd hc hw0
    (by rw [← hxl, getLast_toList h0]; intro b hb; cases hb; exact hwl) (hxl ▸ hrun) (by rw [hlen, hb1, ho1]; omega)
  rw [hlen] at hsc
  have hj : max (scan a (min a.size (A.size + 1 + (r1.options.maxElementBytes - r1.buf.size) + 1)) (firstScan x[0])
      (A.size + 1)).i (A.size + 1) = A.size + x.size := by rw [hsc.1]; omega
  have hph1 : r1.phase = .elem (firstScan x[0]) := by subst hr1; rfl
  rw [feedFrom_elem (pushF α) (by omega) hph1 rfl hj, hsc.2]
  have hbuf : (r1.take a (A.size + 1) (A.size + x.size)).buf = x := by
    rw [take_buf]
    subst hr1 ha
    apply bytes_toList_inj
    rw [ByteArray.toList_data_append, toList_extract, hd,
      show A.size + x.size - (A.size + 1) = x.data.toList.tail.length by rw [hlen]; omega, List.take_left]
    exact Eq.trans rfl hxl.symm
  have hv' : fromBytes? α (r1.take a (A.size + 1) (A.size + x.size)).buf
      (valueOptions (r1.take a (A.size + 1) (A.size + x.size)).options
        (outer (r1.take a (A.size + 1) (A.size + x.size)).options)) = .ok v := by
    rw [hbuf]; exact (take_options r1 a _ _).symm ▸ ho1.symm ▸ hv
  simp only [show A.size + x.size - (A.size + 1) = x.size - 1 by omega, hb1, ho1, ArrayReader.element, hv', pushF]
  have hno : ¬ (x.size - 1 > r.options.maxElementBytes - 1) := by omega
  simp only [hno, decide_false, Bool.false_or, reduceCtorEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-! ## Punctuation -/

theorem step_open {r : ArrayReader} {at' : Position} (hp : r.phase = .start) (ht : r.options.target = .root)
    (hd : tooDeep r.options 1 = false) : stepByte r 0x5B at' = .ok { r.skip with phase := .arrOpen } := by
  have h1 : isWs 0x5B = false := by decide
  have h2 : ¬ ((0x5B : UInt8) = 0xEF) := by decide
  simp only [stepByte, hp, ht, hd, h1, h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem step_closeOpen {r : ArrayReader} {at' : Position} (hp : r.phase = .arrOpen) :
    stepByte r 0x5D at' = .ok { r.skip with phase := afterArray r.options } := by
  have h1 : isWs 0x5D = false := by decide
  simp only [stepByte, hp, h1, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

theorem step_comma {r : ArrayReader} {at' : Position} (hp : r.phase = .arrAfter) :
    stepByte r 0x2C at' = .ok { r.skip with phase := .arrNext } := by
  have h1 : isWs 0x2C = false := by decide
  simp only [stepByte, hp, h1, Bool.false_eq_true, ↓reduceIte]

theorem step_close {r : ArrayReader} {at' : Position} (hp : r.phase = .arrAfter) :
    stepByte r 0x5D at' = .ok { r.skip with phase := afterArray r.options } := by
  have h1 : isWs 0x5D = false := by decide
  have h2 : ¬ ((0x5D : UInt8) = 0x2C) := by decide
  simp only [stepByte, hp, h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem afterArray_root {o : StreamOptions} (h : o.target = .root) : afterArray o = .after := by
  simp only [afterArray, h]

/-! ## The array at the root -/

variable {α : Type}

/-- What is asked of an element: no white space at its ends, accepted alone by the machine, within `maxElementBytes`, and read
as its value. -/
@[expose] def ElemOk [FromJson α] (o : StreamOptions) (e : ByteArray × α) : Prop :=
  Tight e.1 ∧ arun e.1.data.toList (.value, []) = true ∧ e.1.size ≤ o.maxElementBytes ∧
    fromBytes? α e.1 (elemOptions o) = .ok e.2

theorem next_byte {w Rest : ByteArray} {b : UInt8} (hw : AllWs w) (hb : isScalarByte b = false) :
    ∃ c, (w ++ ByteArray.empty.push b ++ Rest)[0]? = some c ∧ isScalarByte c = false := by
  by_cases h : 0 < w.size
  · refine ⟨w[0], ?_, ?_⟩
    · rw [getElem?_pos _ 0 (by simp only [ByteArray.size_append]; omega)]
      rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega), ByteArray.getElem_append_left h]
    · have := hw 0 h
      cases hs : isScalarByte w[0] with
      | false => rfl
      | true => rw [isWs_of_isScalarByte hs] at this; cases this
  · refine ⟨b, ?_, hb⟩
    have hw0 : w.size = 0 := by omega
    rw [getElem?_pos _ 0 (by simp only [ByteArray.size_append, ByteArray.size_push]; omega)]
    rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, ByteArray.size_push]; omega),
      ByteArray.getElem_append_right (by omega)]
    simp only [hw0, Nat.sub_self]
    rfl

theorem toList_push_append (acc : Array α) (v : α) (l : List α) : (acc.push v).toList ++ l = acc.toList ++ v :: l := by
  simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]

/-- The sizes of appended bytes. -/
macro "sizes" : tactic =>
  `(tactic| (simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty] <;> omega))

/-- What the array leaves as it was: whether the member with the array has been found, the names seen, and the bytes of other
members counted. -/
@[expose] def Kept (r r' : ArrayReader) : Prop := r'.found = r.found ∧ r'.seen = r.seen ∧ r'.otherBytes = r.otherBytes

theorem Kept.trans {r r' r'' : ArrayReader} (h : Kept r r') (h' : Kept r' r'') : Kept r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- The elements of the array and the `]` after them. -/
theorem elems_run [FromJson α] {a : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions} :
    ∀ (es : List (ByteArray × α)) (e : ByteArray × α) (A Rest : ByteArray) (ts : List (ByteArray × Tok α))
      (r : ArrayReader) (acc : Array α) (i : Nat), a = A ++ render ts ++ Rest → A.size = i →
      ts.map (·.2) = .elem e.1 e.2 :: sepTail es ++ [.punct 0x5D] → (∀ p ∈ ts, AllWs p.1) →
      (r.phase = .arrOpen ∨ r.phase = .arrNext) → r.options = o → (∀ e' ∈ e :: es, ElemOk o e') →
      ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = afterArray o ∧ r'.options = o ∧ Kept r r' ∧
        acc'.toList = acc.toList ++ (e :: es).map (·.2) ∧
        feedFrom (pushF α) a base i r acc = feedFrom (pushF α) a base (i + (render ts).size) r' acc'
  | [], e, A, Rest, ts, r, acc, i, ha, hi, hts, hws, hph, ho, hok => by
    obtain ⟨w1, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨w2, rfl⟩ := snd_one hts1
    have hw1 := hws _ List.mem_cons_self
    have hw2 := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨ht, hrun, hsz, hv⟩ := hok e List.mem_cons_self
    have hrender : render [(w1, .elem e.1 e.2), (w2, (.punct 0x5D : Tok α))] =
        w1 ++ e.1 ++ (w2 ++ ByteArray.empty.push 0x5D) := by
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    rw [hrender] at ha ⊢
    rw [ws_run (pushF α) (A := A) (w := w1) (R := e.1 ++ (w2 ++ ByteArray.empty.push 0x5D) ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) hi hw1 acc
      (by rcases hph with h | h <;> rw [h] <;> first | exact wsPhase_arrOpen | exact wsPhase_arrNext)]
    obtain ⟨c, hc0, hc⟩ := next_byte (Rest := Rest) hw2 (b := 0x5D) (by decide)
    obtain ⟨x0, hx⟩ := elem_run hs (A := A ++ w1) (x := e.1) (R := w2 ++ ByteArray.empty.push 0x5D ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (i := i + w1.size) (by sizes) hc0 hc (base := base)
      (r := { r with pos := r.pos + w1.size }) acc (by simpa only using hph) ht hrun (by rw [ho]; exact hsz)
      (by rw [ho]; exact hv)
    rw [hx]
    generalize hr2 : closeElem _ = r2
    have hp2 : r2.phase = .arrAfter := by subst hr2; rfl
    have ho2 : r2.options = o := by subst hr2; exact ho
    rw [ws_run (pushF α) (A := A ++ w1 ++ e.1) (w := w2) (R := ByteArray.empty.push 0x5D ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hw2 _ (hp2 ▸ wsPhase_arrAfter),
      byte_run (pushF α) (A := A ++ w1 ++ e.1 ++ w2) (b := 0x5D) (R := Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp2]; rfl)
      (step_close (r := { r2 with pos := r2.pos + w2.size }) hp2),
      show i + w1.size + e.1.size + w2.size + 1 = i + (w1 ++ e.1 ++ (w2 ++ ByteArray.empty.push 0x5D)).size by sizes]
    have hk2 : Kept r r2 := by subst hr2; exact ⟨rfl, rfl, rfl⟩
    refine ⟨_, _, ?_, ?_, ?_, by rw [Array.toList_push]; rfl, rfl⟩
    · show afterArray r2.options = afterArray o
      rw [ho2]
    · exact ho2
    · exact hk2
  | e' :: es, e, A, Rest, ts, r, acc, i, ha, hi, hts, hws, hph, ho, hok => by
    obtain ⟨w1, ts1, rfl, hts1⟩ := snd_cons hts
    rw [sepTail_cons] at hts1
    obtain ⟨w2, ts2, rfl, hts2⟩ := snd_cons hts1
    have hw1 := hws _ List.mem_cons_self
    have hw2 := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨ht, hrun, hsz, hv⟩ := hok e List.mem_cons_self
    have hrender : render ((w1, .elem e.1 e.2) :: (w2, (.punct 0x2C : Tok α)) :: ts2) =
        w1 ++ e.1 ++ (w2 ++ ByteArray.empty.push 0x2C ++ render ts2) := by
      simp only [render, Tok.bytes, ByteArray.append_assoc]
    rw [hrender] at ha ⊢
    rw [ws_run (pushF α) (A := A) (w := w1) (R := e.1 ++ (w2 ++ ByteArray.empty.push 0x2C ++ render ts2) ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) hi hw1 acc
      (by rcases hph with h | h <;> rw [h] <;> first | exact wsPhase_arrOpen | exact wsPhase_arrNext)]
    obtain ⟨c, hc0, hc⟩ := next_byte (Rest := render ts2 ++ Rest) hw2 (b := 0x2C) (by decide)
    obtain ⟨x0, hx⟩ := elem_run hs (A := A ++ w1) (x := e.1) (R := w2 ++ ByteArray.empty.push 0x2C ++ (render ts2 ++ Rest))
      (by rw [ha]; simp only [ByteArray.append_assoc]) (i := i + w1.size) (by sizes) hc0 hc (base := base)
      (r := { r with pos := r.pos + w1.size }) acc (by simpa only using hph) ht hrun (by rw [ho]; exact hsz)
      (by rw [ho]; exact hv)
    rw [hx]
    generalize hr2 : closeElem _ = r2
    have hp2 : r2.phase = .arrAfter := by subst hr2; rfl
    have ho2 : r2.options = o := by subst hr2; exact ho
    rw [ws_run (pushF α) (A := A ++ w1 ++ e.1) (w := w2) (R := ByteArray.empty.push 0x2C ++ render ts2 ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hw2 _ (hp2 ▸ wsPhase_arrAfter),
      byte_run (pushF α) (A := A ++ w1 ++ e.1 ++ w2) (b := 0x2C) (R := render ts2 ++ Rest)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp2]; rfl)
      (step_comma (r := { r2 with pos := r2.pos + w2.size }) hp2)]
    have hk2 : Kept r r2 := by subst hr2; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨r', acc', hp', ho', hk', hacc', hrun'⟩ := elems_run hs es e' (A ++ w1 ++ e.1 ++ w2 ++ ByteArray.empty.push 0x2C)
      Rest ts2 { { r2 with pos := r2.pos + w2.size }.skip with phase := .arrNext } (acc.push e.2)
      (i + w1.size + e.1.size + w2.size + 1) (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes)
      (by rw [hts2]; rfl) (fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) (.inr rfl) ho2
      (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    rw [hrun', show i + w1.size + e.1.size + w2.size + 1 + (render ts2).size =
        i + (w1 ++ e.1 ++ (w2 ++ ByteArray.empty.push 0x2C ++ render ts2)).size by sizes]
    exact ⟨r', acc', hp', ho', hk2.trans hk', by rw [hacc', toList_push_append]; rfl, rfl⟩

/-- **The array at the root, in one piece.** From the start, the reader reads the tokens of an array at the root and the white
space after them to the end of the piece, and hands over the elements in their order. -/
theorem array_run [FromJson α] {a A w : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions}
    (hroot : o.target = .root) (hdeep : tooDeep o 1 = false) {ts : List (ByteArray × Tok α)} {es : List (ByteArray × α)}
    (ha : a = A ++ render ts ++ w) (hts : ts.map (·.2) = .punct 0x5B :: elemsTok es ++ [.punct 0x5D])
    (hws : ∀ p ∈ ts, AllWs p.1) (hw : AllWs w) (hok : ∀ e ∈ es, ElemOk o e) {r : ArrayReader} (acc : Array α)
    (hp : r.phase = .start) (ho : r.options = o) :
    ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = .after ∧ r'.options = o ∧
      acc'.toList = acc.toList ++ es.map (·.2) ∧
      feedFrom (pushF α) a base A.size r acc = pure (.ok (.more (r'.leave a base) acc')) := by
  obtain ⟨w0, ts1, rfl, hts1⟩ := snd_cons hts
  have hw0 := hws _ List.mem_cons_self
  have hrender : render ((w0, (.punct 0x5B : Tok α)) :: ts1) = w0 ++ ByteArray.empty.push 0x5B ++ render ts1 := by
    simp only [render, Tok.bytes]
  rw [hrender] at ha
  rw [ws_run (pushF α) (A := A) (w := w0) (R := ByteArray.empty.push 0x5B ++ render ts1 ++ w)
    (by rw [ha]; simp only [ByteArray.append_assoc]) rfl hw0 acc (hp ▸ wsPhase_start),
    byte_run (pushF α) (A := A ++ w0) (b := 0x5B) (R := render ts1 ++ w)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp]; rfl)
    (step_open (r := { r with pos := r.pos + w0.size }) hp (by rw [← hroot, ← ho]) (by rw [← hdeep, ← ho]))]
  generalize hr1 : ({ { r with pos := r.pos + w0.size }.skip with phase := .arrOpen } : ArrayReader) = r1
  have hp1 : r1.phase = .arrOpen := by subst hr1; rfl
  have ho1 : r1.options = o := by subst hr1; exact ho
  obtain ⟨r2, acc2, hp2, ho2, hacc2, hrun2⟩ : ∃ (r2 : ArrayReader) (acc2 : Array α), r2.phase = .after ∧ r2.options = o ∧
      acc2.toList = acc.toList ++ es.map (·.2) ∧
      feedFrom (pushF α) a base (A.size + w0.size + 1) r1 acc =
        feedFrom (pushF α) a base (A.size + w0.size + 1 + (render ts1).size) r2 acc2 := by
    cases es with
    | nil =>
      obtain ⟨wk, rfl⟩ := snd_one hts1
      have hwk := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hr : render [(wk, (.punct 0x5D : Tok α))] = wk ++ ByteArray.empty.push 0x5D := by
        simp only [render, Tok.bytes, ByteArray.append_empty]
      rw [hr] at ha ⊢
      rw [ws_run (pushF α) (A := A ++ w0 ++ ByteArray.empty.push 0x5B) (w := wk) (R := ByteArray.empty.push 0x5D ++ w)
          (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hwk acc (hp1 ▸ wsPhase_arrOpen),
        byte_run (pushF α) (A := A ++ w0 ++ ByteArray.empty.push 0x5B ++ wk) (b := 0x5D) (R := w)
          (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp1]; rfl)
          (step_closeOpen (r := { r1 with pos := r1.pos + wk.size }) hp1),
        show A.size + w0.size + 1 + wk.size + 1 = A.size + w0.size + 1 + (wk ++ ByteArray.empty.push 0x5D).size by sizes]
      refine ⟨_, _, ?_, ?_, by simp only [List.map_nil, List.append_nil], rfl⟩
      · show afterArray r1.options = .after
        rw [ho1, afterArray_root hroot]
      · exact ho1
    | cons e es =>
      rw [elemsTok_cons] at hts1
      obtain ⟨r2, acc2, hp2, ho2, -, hacc2, hrun2⟩ := elems_run hs (base := base) es e (A ++ w0 ++ ByteArray.empty.push 0x5B)
        w ts1 r1 acc (A.size + w0.size + 1) (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hts1
        (fun p hp => hws p (List.mem_cons_of_mem _ hp)) (.inl hp1) ho1 hok
      exact ⟨r2, acc2, by rw [hp2, afterArray_root hroot], ho2, hacc2, hrun2⟩
  rw [hrun2, ws_run (pushF α) (A := A ++ w0 ++ ByteArray.empty.push 0x5B ++ render ts1) (w := w) (R := ByteArray.empty)
    (by rw [ha, ByteArray.append_empty]; simp only [ByteArray.append_assoc]) (by sizes) hw acc2 (hp2 ▸ wsPhase_after),
    feedFrom_end (pushF α) (by rw [ha]; simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega)]
  exact ⟨_, acc2, by simp only [hp2], by simp only [ho2], hacc2, rfl⟩

/-! ## Pieces, the byte order mark and the end -/

theorem leave_fields (r : ArrayReader) (a : ByteArray) (base : Nat) :
    (r.leave a base).phase = r.phase ∧ (r.leave a base).pos = r.pos ∧ (r.leave a base).options = r.options ∧
      (r.leave a base).bomBytes = r.bomBytes := by
  by_cases h : r.mark ≤ base + a.size <;> simp only [ArrayReader.leave, h, ↓reduceIte, and_self]

theorem leave_kept (r : ArrayReader) (a : ByteArray) (base : Nat) : Kept r (r.leave a base) := by
  by_cases h : r.mark ≤ base + a.size <;> simp only [ArrayReader.leave, h, ↓reduceIte] <;> exact ⟨rfl, rfl, rfl⟩

section
variable {m : Type → Type} [Monad m] {β : Type} [FromJson α] (f : β → α → m (ForInStep β))

theorem feed_nil (r : ArrayReader) (acc : β) :
    ArrayReader.feed f r ByteArray.empty acc = pure (.ok (.more (r.leave ByteArray.empty r.pos) acc)) := by
  have h : ¬ StartsBom r ByteArray.empty := fun h => by have := h.1; rw [ByteArray.size_empty] at this; omega
  have he : ¬ 0 < ByteArray.empty.size := by rw [ByteArray.size_empty]; omega
  cases hm : r.options.read.limits.maxBytes with
  | none => rw [feed_none f h hm, feedFrom_end f he]
  | some n => rw [feed_fits f h hm (by rw [ByteArray.size_empty]; omega), feedFrom_end f he]

/-- A byte of a byte order mark, alone in a piece. -/
theorem feed_bomByte [LawfulMonad m] {r r' : ArrayReader} {b : UInt8} (acc : β) (hb : StartsBom r (ByteArray.empty.push b))
    (hs : ∀ p, stepByte r b p = .ok r') :
    ∃ R : ArrayReader, (R.phase = r'.phase ∧ R.pos = r'.pos ∧ R.options = r'.options ∧ R.bomBytes = r'.bomBytes) ∧ Kept r' R ∧
      ArrayReader.feed f r (ByteArray.empty.push b) acc = pure (.ok (.more R acc)) := by
  have e1 : (ByteArray.empty.push b).extract 0 1 = ByteArray.empty.push b := by
    apply bytes_toList_inj; rw [toList_extract]; rfl
  have e2 : (ByteArray.empty.push b).extract 1 (ByteArray.empty.push b).size = ByteArray.empty := by
    apply bytes_toList_inj; rw [toList_extract]; rfl
  have h1 : 0 < (ByteArray.empty.push b).size := by simp only [ByteArray.size_push, ByteArray.size_empty]; omega
  rw [feed_bom f hb, e1, feedFrom_byte f h1 (startsBom_rank hb), show (ByteArray.empty.push b)[0] = b from rfl, hs]
  dsimp only
  rw [feedFrom_end f (by simp only [ByteArray.size_push, ByteArray.size_empty]; omega), pure_bind]
  simp only [andThen]
  rw [e2, feed_nil f]
  obtain ⟨h1, h2, h3, h4⟩ := leave_fields r' (ByteArray.empty.push b) r.pos
  obtain ⟨h1', h2', h3', h4'⟩ := leave_fields (r'.leave (ByteArray.empty.push b) r.pos) ByteArray.empty
    (r'.leave (ByteArray.empty.push b) r.pos).pos
  exact ⟨_, ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3, h4'.trans h4⟩, (leave_kept _ _ _).trans (leave_kept _ _ _), rfl⟩

/-- A piece in which no byte order mark is looked for, within `maxBytes`, is read whole. -/
theorem feed_whole {r : ArrayReader} {p : ByteArray} (acc : β) (hb : ¬ StartsBom r p)
    (hm : ∀ n, r.options.read.limits.maxBytes = some n → p.size ≤ n + r.bomBytes - r.pos) :
    ArrayReader.feed f r p acc = feedFrom f p r.pos 0 r acc := by
  cases h : r.options.read.limits.maxBytes with
  | none => exact feed_none f hb h
  | some n => exact feed_fits f hb h (hm n h)

end

/-- `finish` after the array at the root. -/
theorem finish_after {β : Type} {r : ArrayReader} (acc : β) (hp : r.phase = .after) (hroot : r.options.target = .root) :
    r.finish acc = .ok (.complete acc r.count #[]) := by
  simp only [ArrayReader.finish, hp, hroot]

theorem leave_found (r : ArrayReader) (a : ByteArray) (base : Nat) : (r.leave a base).found = r.found := by
  by_cases h : r.mark ≤ base + a.size <;> simp only [ArrayReader.leave, h, ↓reduceIte]

/-- **The reader on a text, from its body**: where the text `t` is a byte order mark of `B` bytes and a body `X` that does not
begin with one, within `maxBytes`, and the reader from the start reads `X` to the phase after the value, with the member with
the array found, and the values `L`, `read` returns `L`, and no other members at the root. -/
theorem read_of_body [FromJson α] {o : StreamOptions} {t X : ByteArray} {B : Nat} {L : List α} (hs : t.size < USize.size)
    (hbom : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF))
    (ht : t = t.extract 0 B ++ X) (hX0 : X[0]? ≠ some 0xEF)
    (hlim : ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B)
    (body : ∀ (r : ArrayReader), r.phase = .start → r.options = o → r.found = false → r.otherBytes = 0 → r.seen = {} →
      ∀ base, ∃ (r' : ArrayReader) (acc' : Array α),
      r'.phase = .after ∧ r'.options = o ∧ (o.target = .root ∨ r'.found = true) ∧ acc'.toList = L ∧
      feedFrom (pushF α) X base 0 r #[] = pure (.ok (.more (r'.leave X base) acc'))) :
    ∃ others, read α [t] o = .ok (L.toArray, others) ∧ (o.target = .root → others = #[]) := by
  have hB : B ≤ t.size := by rcases hbom with rfl | ⟨rfl, -, h3, -⟩ <;> omega
  have hXsz : t.size = B + X.size := by
    conv => lhs; rw [ht]
    rw [ByteArray.size_append, ByteArray.size_extract]
    omega
  -- the end
  have fin : ∀ (r' : ArrayReader) (acc' : Array α) base, r'.phase = .after → r'.options = o →
      (o.target = .root ∨ r'.found = true) → acc'.toList = L →
      ∃ others, (match Id.run (foldPieces (pushF α) (r'.leave X base) acc' []) with
        | .ok (.complete xs _ others) => (.ok (xs, others) : Except StreamError (Array α × Array (String × Json)))
        | .ok (.stopped xs _) => .ok (xs, #[])
        | .error e => .error e) = .ok (L.toArray, others) ∧ (o.target = .root → others = #[]) := by
    intro r' acc' base hp ho hf hacc
    obtain ⟨h1, -, h3, -⟩ := leave_fields r' X base
    have hacc' : acc' = L.toArray := by rw [← Array.toList_inj, hacc, List.toList_toArray]
    rw [ArrayReader.foldPieces.eq_1]
    simp only [ArrayReader.finish, h1, hp, h3, ho, leave_found, hacc']
    cases hto : o.target with
    | root => exact ⟨#[], rfl, fun _ => rfl⟩
    | member n =>
      rw [hto] at hf
      have hf' : r'.found = true := by
        rcases hf with h | h
        · cases h
        · exact h
      simp only [hf', ↓reduceIte]
      exact ⟨_, rfl, fun h => by cases h⟩
  rcases hbom with rfl | ⟨rfl, hsk, h3, h0, h1, h2⟩
  · -- no byte order mark: the text is the body
    have htX : t = X := by
      rw [ht, show t.extract 0 0 = ByteArray.empty from bytes_toList_inj (by rw [toList_extract]; rfl),
        ByteArray.empty_append]
    have hnb : ¬ StartsBom (start o) X := fun h => by
      have h3 := h.2.2
      simp only [start, Phase.isBom, Bool.false_or, decide_true, Bool.true_and, decide_eq_true_eq] at h3
      exact hX0 h3
    rw [htX, read_eq, ArrayReader.foldPieces.eq_2,
      feed_whole (pushF α) #[] hnb (fun n hn => by have := hlim n hn; simp only [start]; omega)]
    obtain ⟨r', acc', hp', ho', hf', hacc, hrun⟩ := body (start o) rfl rfl rfl rfl rfl 0
    rw [show (start o).pos = 0 from rfl, hrun]
    exact fin r' acc' 0 hp' ho' hf' hacc
  · -- the byte order mark, one byte at a time, then the body
    have e3 : t.extract 0 3 = ByteArray.empty.push 0xEF ++ ByteArray.empty.push 0xBB ++ ByteArray.empty.push 0xBF := by
      rw [← extract_split t (i := 0) (j := 2) (k := 3) (by omega) (by omega),
        ← extract_split t (i := 0) (j := 1) (k := 2) (by omega) (by omega),
        extract_one (p := 0) (by omega), extract_one (p := 1) (by omega), extract_one (p := 2) (by omega), h0, h1, h2]
    have hjoin : t = join [ByteArray.empty.push 0xEF, ByteArray.empty.push 0xBB, ByteArray.empty.push 0xBF, X] := by
      simp only [join, ByteArray.append_empty]
      rw [ht, e3]
      simp only [ByteArray.append_assoc]
    rw [hjoin, ← read_join α _ o (by rw [← hjoin]; exact hs), read_eq, ArrayReader.foldPieces.eq_2]
    have hw1 : isWs 0xEF = false := by decide
    obtain ⟨R1, ⟨p1, q1, o1, b1⟩, k1, hf1⟩ := feed_bomByte (pushF α) (r := start o) (b := 0xEF)
      (r' := { start o with phase := .bom 2, pos := 1 }) #[]
      ⟨by simp only [ByteArray.size_push, ByteArray.size_empty]; omega, hsk, rfl⟩
      (fun p => by simp only [stepByte, start, hw1, hsk, Bool.true_and, decide_true, ↓reduceIte, Bool.false_eq_true])
    replace p1 : R1.phase = .bom 2 := p1
    replace o1 : R1.options = o := o1
    rw [hf1]
    simp only [pure_bind]
    rw [ArrayReader.foldPieces.eq_2]
    obtain ⟨R2, ⟨p2, q2, o2, b2⟩, k2, hf2⟩ := feed_bomByte (pushF α) (r := R1) (b := 0xBB)
      (r' := { R1 with phase := .bom 1, pos := R1.pos + 1 }) #[]
      ⟨by simp only [ByteArray.size_push, ByteArray.size_empty]; omega, by rw [o1]; exact hsk, by rw [p1]; rfl⟩
      (fun p => by simp only [stepByte, p1, ↓reduceIte])
    replace p2 : R2.phase = .bom 1 := p2
    replace o2 : R2.options = o := o2.trans o1
    rw [hf2]
    simp only [pure_bind]
    rw [ArrayReader.foldPieces.eq_2]
    obtain ⟨R3, ⟨p3, q3, o3, b3⟩, k3, hf3⟩ := feed_bomByte (pushF α) (r := R2) (b := 0xBF)
      (r' := { R2 with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ }) #[]
      ⟨by simp only [ByteArray.size_push, ByteArray.size_empty]; omega, by rw [o2]; exact hsk, by rw [p2]; rfl⟩
      (fun p => by simp only [stepByte, p2, show ¬ ((1 : Nat) = 2) by decide, ↓reduceIte])
    replace p3 : R3.phase = .start := p3
    replace q3 : R3.pos = 3 := q3
    replace b3 : R3.bomBytes = 3 := b3
    replace o3 : R3.options = o := o3.trans o2
    rw [hf3]
    simp only [pure_bind]
    rw [ArrayReader.foldPieces.eq_2]
    have hnb : ¬ StartsBom R3 X := fun h => by
      have h3 := h.2.2
      rw [p3, q3] at h3
      simp only [Phase.isBom, decide_true, Bool.true_and, Bool.false_or, show ¬ ((3 : Nat) = 0) by decide, decide_false,
        Bool.false_and, Bool.false_eq_true] at h3
    rw [feed_whole (pushF α) #[] hnb (fun n hn => by
      have := hlim n (by rw [o3] at hn; exact hn); rw [b3, q3]; omega)]
    have k3' : Kept (start o) R3 := ((show Kept (start o) { start o with phase := .bom 2, pos := 1 } from ⟨rfl, rfl, rfl⟩).trans
      k1).trans ((show Kept R1 { R1 with phase := .bom 1, pos := R1.pos + 1 } from ⟨rfl, rfl, rfl⟩).trans k2) |>.trans
      ((show Kept R2 { R2 with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ } from
        ⟨rfl, rfl, rfl⟩).trans k3)
    obtain ⟨r', acc', hp', ho', hf', hacc, hrun⟩ := body R3 p3 o3 k3'.1 k3'.2.2 k3'.2.1 R3.pos
    rw [hrun]
    exact fin r' acc' R3.pos hp' ho' hf' hacc


/-- **The reader on a text in the form of `RootForm`**, with each element within `maxElementBytes` and accepted alone by the
machine, gives the values of the elements. -/
theorem read_of_form [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {es : List (ByteArray × α)} (hs : t.size < USize.size) (hroot : o.target = .root)
    (hbom : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF))
    (hws : ∀ p ∈ ts, AllWs p.1) (hw : AllWs w) (htext : t = t.extract 0 B ++ render ts ++ w)
    (hts : ts.map (·.2) = .punct 0x5B :: elemsTok es ++ [.punct 0x5D]) (hok : ∀ e ∈ es, ElemOk o e)
    (hdeep : tooDeep o 1 = false) (hlim : ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B) :
    read α [t] o = .ok ((es.map (·.2)).toArray, #[]) := by
  obtain ⟨w0, ts1, hts0, -⟩ := snd_cons hts
  have hw0 : AllWs w0 := hws _ (hts0 ▸ List.mem_cons_self)
  generalize hXd : render ts ++ w = X
  have hhd : X.data.toList.head? ≠ some 0xEF := by rw [← hXd, hts0]; exact head_ne hw0 (by decide)
  have hX0 : X[0]? ≠ some 0xEF := by
    rw [show X[0]? = X.data.toList.head? by
      by_cases h : 0 < X.size
      · rw [getElem?_pos X 0 h, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp only [Array.length_toList, ByteArray.size_data]; exact h)]
        rfl
      · rw [getElem?_neg X 0 h, List.head?_eq_getElem?, List.getElem?_eq_none (by simp only [Array.length_toList, ByteArray.size_data]; omega)]]
    exact hhd
  have ht : t = t.extract 0 B ++ X := by rw [← hXd, ← ByteArray.append_assoc]; exact htext
  have hXsz : t.size = B + X.size := by
    have hB : B ≤ t.size := by rcases hbom with rfl | ⟨rfl, -, h3, -⟩ <;> omega
    conv => lhs; rw [ht]
    rw [ByteArray.size_append, ByteArray.size_extract]
    omega
  obtain ⟨others, h, h0⟩ := read_of_body (L := es.map (·.2)) hs hbom ht hX0 hlim fun r hp ho _ _ _ base => by
    obtain ⟨r', acc', hp', ho', hacc, hrun⟩ := array_run (A := ByteArray.empty) (a := X) (w := w) (by omega) (base := base)
      hroot hdeep (ts := ts) (es := es) (by rw [ByteArray.empty_append, hXd]) hts hws hw hok #[] hp ho
    rw [ByteArray.size_empty] at hrun
    exact ⟨r', acc', hp', ho', .inl hroot, by rw [hacc]; rfl, hrun⟩
  rw [h, h0 hroot]

end JsonLib.StreamRun
