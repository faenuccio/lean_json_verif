/-
# One array, element by element: where the reader refuses a text

Where `ArrayReader` refuses a text with an error of syntax that `Doc.parseBytes` also makes for a text that is not JSON (an
unexpected byte or end, a control character, bytes that are not UTF-8: `Covered`), or because it is longer than `maxBytes`,
`Doc.parseBytes` refuses the text too (`errors_one`, for the text in one piece). The kind and the place of the two errors are not
compared.

The proof goes through the machine without its index (`StreamMachine.lean`): a text that `Doc.parseBytes` accepts is within
`maxBytes`, and the machine accepts its body (`doc_run`). So it is enough to show that the machine refuses the body, or that the
body is over the limit.

The machine follows the tokens of the trace (`tokNext`, `tokFold`): the tokens of each phase take it from the start to the state
of the phase (`shape_fold`, `PhaseQ`), and the bytes do the same, but for a number at the end that may still go on
(`tok_fold1`, `tok_fold`, `trace_mach`): `settle` takes such a number as ended. A name that `fromBytes?` reads takes the machine
from where a name may stand to `:` (`name_fold`), and an element or another member from where a value may stand to after it
(`value_fold`). Outside a name, an element or another member, the state after the bytes so far does with the next byte what
the state of the phase does: after a number, the next byte ends it (`Trace.pend`, `trace_q`).

The fold refuses the text at the shortest prefix that `feed` refuses, or at its end (`finish`). At the last byte of that prefix
(`feed_one`): outside a name, an element or another member, the byte that `stepByte` refuses as unexpected is refused by the
machine in the state of the phase (`step_refuses`, `rank0_refuses`); a byte order mark cut short leaves `EF` at the start of the
body (`bom_refuse`); the limit `maxBytes` is passed by the body (`feed_one`). In an element or another member, the value that
`fromBytes?` refuses with a covered kind, read alone, is refused by the machine (`fromBytes_refused`), and so inside the arrays
and objects around it, up to the byte that closed it (`close_refuse`, with `value_close` and the scan of the value); or the value
is read, and the byte after it, which ended a number, cannot follow a value (`after_refuse`). In a name, the same with
`name_close`. At the end of the text, the state of the phase is not final, or the text ends inside a value or a name
(`finish_refuse`, with `value_finish` and `name_finish`).
-/
module

public import JsonLibVerif.StreamMachine
public import JsonLibVerif.StreamStop

public section

namespace JsonLib.StreamErrors

open Internal Internal.Stream StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamMember StreamStop

variable {α : Type}

/-! ## The machine on the tokens -/

/-- A number that may end is taken as ended: what whitespace or punctuation after it sees. -/
@[expose] def settle : Q → Q
  | (.number ns, st) => if ns.complete then (.after, st) else (.number ns, st)
  | q => q

/-- A state in which whitespace changes nothing, but a number that may end. -/
@[expose] def Calm (q : Q) : Prop :=
  q.1 = .value ∨ q.1 = .valueOrClose ∨ q.1 = .nameOrClose ∨ q.1 = .name ∨ q.1 = .colon ∨ q.1 = .after ∨
    ∃ ns, q.1 = .number ns ∧ ns.complete = true

/-- The bytes of punctuation. -/
@[expose] def IsPunct (b : UInt8) : Prop := b = 0x5B ∨ b = 0x5D ∨ b = 0x7B ∨ b = 0x7D ∨ b = 0x2C ∨ b = 0x3A

instance (b : UInt8) : Decidable (IsPunct b) := by unfold IsPunct; infer_instance

/-- What a token does to the machine, a number taken as ended. -/
@[expose] def tokNext : Q → Tok α → Option Q
  | q, .punct b => if IsPunct b then astep q b else none
  | (c, st), .name _ _ => if (c = .name ∨ c = .nameOrClose) ∧ st.head? = some true then some (.colon, st) else none
  | (c, st), .other _ _ _ => if c = .value then some (.after, st) else none
  | (c, st), .elem _ _ => if c = .value ∨ c = .valueOrClose then some (.after, st) else none

/-- The tokens, one after the other. -/
@[expose] def tokFold : List (Tok α) → Q → Option Q
  | [], q => some q
  | k :: ks, q => (tokNext q k).bind (tokFold ks)

theorem tokFold_append (ks ks' : List (Tok α)) (q : Q) : tokFold (ks ++ ks') q = (tokFold ks q).bind (tokFold ks') := by
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, tokFold]
    cases tokNext q k with
    | none => rfl
    | some q' => exact ih q'

/-- The last token is an element or another member that is a number. -/
@[expose] def LastNum (ts : List (ByteArray × Tok α)) : Prop :=
  ∃ ts' w' x, ((∃ v, ts = ts' ++ [(w', .elem x v)]) ∨ ∃ n v, ts = ts' ++ [(w', .other x n v)]) ∧ NumStart x

theorem ws_not_scalar {b : UInt8} (hb : isWs b = true) : isScalarByte b = false := by
  revert hb; unfold isWs isScalarByte isDigit; generalize b = c; revert c; decide

theorem calm_ws {q : Q} {b : UInt8} (hq : Calm q) (hb : isWs b = true) :
    astep q b = some (settle q) ∧ Calm (settle q) ∧ settle (settle q) = settle q ∧ ∀ ns, (settle q).1 ≠ .number ns := by
  obtain ⟨c, st⟩ := q
  rcases hq with h | h | h | h | h | h | ⟨ns, h, hc⟩
  all_goals simp only at h; subst h
  any_goals (simp only [astep, hb, ↓reduceIte, settle, Calm, reduceCtorEq, false_and, exists_false, or_self, or_false, ne_eq,
    not_false_eq_true, implies_true, and_self, or_true, aAfter]; done)
  have hn : ns.step b = none := by
    cases h : ns.step b with
    | none => rfl
    | some _ => exact absurd (numStep_scalar h) (by simp [ws_not_scalar hb])
  simp [astep, aAfter, settle, Calm, hb, hn, hc]

theorem ws_fold {q : Q} (hq : Calm q) : ∀ (w : List UInt8), (∀ b ∈ w, isWs b = true) →
    ∃ q', afold w q = some q' ∧ Calm q' ∧ settle q' = settle q ∧ (∀ ns, q'.1 = .number ns → w = [] ∧ q' = q)
  | [], _ => ⟨q, rfl, hq, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | b :: w, hw => by
    obtain ⟨hs, hc', hss, hn⟩ := calm_ws hq (hw b (List.mem_cons_self ..))
    obtain ⟨q', h1, h2, h3, h4⟩ := ws_fold hc' w (fun b' hb' => hw b' (List.mem_cons_of_mem _ hb'))
    refine ⟨q', by simp only [afold, hs]; exact h1, h2, by rw [h3, hss], fun ns h => ?_⟩
    obtain ⟨-, rfl⟩ := h4 ns h
    exact absurd h (hn ns)

theorem settle_settle (q : Q) : settle (settle q) = settle q := by
  obtain ⟨c, st⟩ := q
  cases c <;> simp only [settle]
  rename_i ns
  by_cases h : ns.complete = true <;> simp [h]

theorem astep_settle {q : Q} {b : UInt8} (hq : Calm q) (hb : isScalarByte b = false) : astep q b = astep (settle q) b := by
  obtain ⟨c, st⟩ := q
  rcases hq with h | h | h | h | h | h | ⟨ns, h, hc⟩
  all_goals simp only at h; subst h
  all_goals try rfl
  have hn : ns.step b = none := by
    cases h : ns.step b with
    | none => rfl
    | some _ => exact absurd (numStep_scalar h) (by simp [hb])
  simp [astep, settle, hn, hc]

theorem punct_scalar {b : UInt8} (h : IsPunct b) : isScalarByte b = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The control of a calm state, a number taken as ended. -/
@[expose] def Settled (c : Control) : Prop :=
  c = .value ∨ c = .valueOrClose ∨ c = .nameOrClose ∨ c = .name ∨ c = .colon ∨ c = .after

theorem calm_settle {q : Q} (hq : Calm q) : ∃ c, settle q = (c, q.2) ∧ Settled c := by
  obtain ⟨c, st⟩ := q
  rcases hq with h | h | h | h | h | h | ⟨ns, h, hc⟩
  all_goals simp only at h; subst h
  all_goals first
    | exact ⟨_, rfl, by simp [Settled]⟩
    | exact ⟨.after, by simp [settle, hc], by simp [Settled]⟩

theorem settled_calm {c : Control} {st : List Bool} (h : Settled c) : Calm (c, st) ∧ settle (c, st) = (c, st) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [Calm], rfl⟩

/-- After punctuation, the machine is calm, and not in a number. -/
theorem punct_calm {c : Control} {st : List Bool} {q1 : Q} {b : UInt8} (hc : Settled c) (hp : IsPunct b)
    (h : astep (c, st) b = some q1) : ∃ c1, q1 = (c1, q1.2) ∧ Settled c1 := by
  obtain ⟨c1, st1⟩ := q1
  refine ⟨c1, rfl, ?_⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases st with _ | ⟨_ | _, r⟩ <;>
  simp +decide only [astep, ↓reduceIte, aValue, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, aAfter, List.nil_eq] at h <;>
  (try obtain ⟨rfl, -⟩ := h) <;> simp [Settled]

/-! ## The tokens, byte by byte -/

/-- In a string read alone, or after it. -/
@[expose] def InD (q : Q) : Prop := q = (.after, []) ∨ ∃ e ss, q = (.string false e ss, [])

/-- A step from a string read alone, or after it, ends in such a state, and the machine for a name takes the same step. -/
theorem inD_step {q q1 : Q} {b : UInt8} (hq : InD q) (h : astep q b = some q1) :
    InD q1 ∧ astep (nameMap q) b = some (nameMap q1) := by
  rcases hq with rfl | ⟨e, ss, rfl⟩
  · simp only [astep] at h
    rcases aAfter_some h with ⟨hw, rfl⟩ | ⟨x, r, hst, -⟩
    · exact ⟨.inl rfl, by simp [nameMap, astep, hw]⟩
    · cases hst
  · simp only [astep] at h
    have h2 := aString_nm b e ss []
    rw [h, Option.map_some] at h2
    refine ⟨?_, by simpa [nameMap, astep] using h2⟩
    obtain ⟨c1, st1⟩ := q1
    obtain ⟨h1, h3⟩ := aString_shape h
    simp only at h1 h3; subst h1
    rcases h3 with ⟨e', ss', rfl⟩ | h3
    · exact .inr ⟨e', ss', rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3; subst h3; exact .inl rfl

/-- `inD_step` over a list of bytes. -/
theorem inD_fold : ∀ (l : List UInt8) {q q1 : Q}, InD q → afold l q = some q1 →
    InD q1 ∧ afold l (nameMap q) = some (nameMap q1)
  | [], _, _, hq, h => by cases h; exact ⟨hq, rfl⟩
  | b :: l, q, q1, hq, h => by
    simp only [afold] at h ⊢
    revert h
    cases h1 : astep q b with
    | none => intro h; cases h
    | some q2 =>
      intro h
      obtain ⟨hd, hs⟩ := inD_step hq h1
      rw [hs]
      exact inD_fold l hd h

theorem ws_list_fold {c : Control} {st : List Bool} (hc : c = .value ∨ c = .name ∨ c = .nameOrClose) :
    ∀ (w : List UInt8), (∀ b ∈ w, isWs b = true) → afold w (c, st) = some (c, st)
  | [], _ => rfl
  | b :: w, hw => by
    have hb := hw b (List.mem_cons_self ..)
    have : astep (c, st) b = some (c, st) := by rcases hc with rfl | rfl | rfl <;> simp only [astep, hb, ↓reduceIte]
    simp only [afold, this]
    exact ws_list_fold hc w (fun b' h => hw b' (List.mem_cons_of_mem _ h))

/-- **A name, byte by byte**: a name that `fromBytes?` reads takes the machine from where a name may stand to `:`. -/
theorem name_fold {x : ByteArray} {p : ReadOptions} {n : String} (hb : p.skipBom = false) (h : fromBytes? String x p = .ok n)
    {cn : Control} (hcn : cn = .name ∨ cn = .nameOrClose) (S : List Bool) :
    afold x.data.toList (cn, true :: S) = some (.colon, true :: S) := by
  obtain ⟨us, ⟨W1, K, W2, hW1, -, hx, hK, -⟩, -⟩ := name_of_fromBytes hb h
  obtain ⟨body, rfl, -⟩ := hK
  have e : x.data.toList = utf8String W1 ++ 0x22 :: utf8String (body ++ ['"'] ++ W2) := by
    rw [← hx]
    simp only [utf8String_append, List.cons_append, utf8String_cons, List.append_assoc]
    rfl
  obtain ⟨d, -, -, hrun⟩ := Internal.Machine.run_of_fromBytes hb h
  have hr := run_ok_iff x 0 .init
  rw [hrun, List.drop_zero, init_proj, e] at hr
  replace hr : arun (utf8String W1 ++ 0x22 :: utf8String (body ++ ['"'] ++ W2)) (.value, []) = true := by rw [← hr]; rfl
  rw [e]
  have hw := ws_bytes hW1
  generalize utf8String W1 = W at hw hr ⊢
  generalize utf8String (body ++ ['"'] ++ W2) = R at hr ⊢
  simp only [arun, afold_append, ws_list_fold (.inl rfl) W hw, Option.bind_some, afold] at hr
  simp only [show astep (.value, []) 0x22 = some (.string false false .plain, []) from rfl] at hr
  have hR : ∃ q1, afold R (.string false false .plain, []) = some q1 ∧ afinish q1 = true := by
    revert hr
    cases afold R (.string false false .plain, []) with
    | none => intro h; cases h
    | some q1 => intro h; exact ⟨q1, rfl, h⟩
  obtain ⟨q1, hq1, hf⟩ := hR
  obtain ⟨hd, hm⟩ := inD_fold R (.inr ⟨_, _, rfl⟩) hq1
  have hq1' : q1 = (.after, []) := by
    rcases hd with h | ⟨e, ss, rfl⟩
    · exact h
    · cases hf
  subst hq1'
  have h1 : afold (W ++ 0x22 :: R) (cn, [true]) = some (.colon, [true]) := by
    rw [afold_append, ws_list_fold (by rcases hcn with rfl | rfl <;> simp only [reduceCtorEq, or_false, or_true]) W hw,
      Option.bind_some, afold, name_first hcn]
    exact hm
  exact afold_lift S _ h1 (st := [true])

theorem afinish_true {q : Q} (h : afinish q = true) : q = (.after, []) ∨ ∃ ns, q = (.number ns, []) ∧ ns.complete = true := by
  obtain ⟨c, st⟩ := q
  cases c <;> rcases st with _ | ⟨_, _⟩ <;> simp_all [afinish]

/-- **A value, byte by byte**: a value that `fromBytes?` reads takes the machine from where a value may stand to after it, or to
a number that may end; then the value starts as a number. -/
theorem value_fold {β : Type} [FromJson β] {x : ByteArray} {p : ReadOptions} {v : β} (hb : p.skipBom = false)
    (h : fromBytes? β x p = .ok v) (ht : Tight x) {c : Control} (hc : c = .value ∨ c = .valueOrClose) (S : List Bool) :
    ∃ q', afold x.data.toList (c, S) = some q' ∧ Calm q' ∧ settle q' = (.after, S) ∧
      (∀ ns, q'.1 = .number ns → NumStart x) := by
  obtain ⟨d, -, -, hrun⟩ := Internal.Machine.run_of_fromBytes hb h
  have hr := run_ok_iff x 0 .init
  rw [hrun, List.drop_zero, init_proj] at hr
  replace hr : arun x.data.toList (.value, []) = true := by rw [← hr]; rfl
  obtain ⟨h0, hw0, -⟩ := ht
  have hx : x.data.toList = x[0] :: x.data.toList.tail := by
    have hne : x.data.toList ≠ [] := by
      intro hl; have := congrArg List.length hl
      simp only [Array.length_toList, ByteArray.size_data, List.length_nil] at this; omega
    obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have : x[0] = y := by rw [get_toList h0]; simp only [hl, List.getElem_cons_zero]
    rw [this, hl]; rfl
  rw [hx] at hr ⊢
  generalize x.data.toList.tail = xs at hr ⊢
  have hF : ∃ qf, afold (x[0] :: xs) (.value, []) = some qf ∧ afinish qf = true := by
    revert hr; unfold arun
    cases afold (x[0] :: xs) (.value, []) with
    | none => intro h; cases h
    | some qf => intro h; exact ⟨qf, rfl, h⟩
  obtain ⟨qf, hqf, hf⟩ := hF
  have h5 : x[0] ≠ 0x5D := by
    intro h5; rw [h5] at hqf; simp [afold, astep, aValue, isWs, isDigit] at hqf
  have hv : astep (c, S) x[0] = astep (.value, S) x[0] := by
    rcases hc with rfl | rfl
    · rfl
    · exact astep_valueOrClose hw0 h5
  obtain ⟨cf, stf⟩ := qf
  have hL := afold_lift S (x[0] :: xs) (c := .value) (st := []) hqf
  simp only [List.nil_append] at hL
  have hL' : afold (x[0] :: xs) (c, S) = some (cf, stf ++ S) := by
    simp only [afold, hv] at hL ⊢; exact hL
  refine ⟨_, hL', ?_⟩
  rcases afinish_true hf with h1 | ⟨ns, h1, hns⟩
  · cases h1; exact ⟨by simp [Calm], rfl, fun _ h => by cases h⟩
  · cases h1
    refine ⟨.inr (.inr (.inr (.inr (.inr (.inr ⟨ns, rfl, hns⟩))))), by simp [settle, hns], fun _ _ => ?_⟩
    exact ⟨h0, num_start hw0 hqf⟩

theorem settle_ne_after {q : Q} {c : Control} {st : List Bool} (h : settle q = (c, st)) (hc : c ≠ .after) : q = (c, st) := by
  obtain ⟨c', st'⟩ := q
  cases c' <;> simp only [settle] at h <;> try exact h
  rename_i ns
  by_cases hn : ns.complete = true
  · simp only [hn, ↓reduceIte, Prod.mk.injEq] at h; exact absurd h.1.symm hc
  · simp only [hn] at h; exact h

theorem allWs_list {w : ByteArray} (hw : AllWs w) : ∀ b ∈ w.data.toList, isWs b = true := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hi' : i < w.size := by simpa using hi
  rw [← get_toList hi']
  exact hw i hi'

theorem toList_append (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

/-- **One token, byte by byte**: from a calm state, whitespace and a valid token take the machine where `tokNext` says, but for a
number that may still end, which is then an element or another member. -/
theorem tok_fold1 [FromJson α] {o : StreamOptions} {q q1 : Q} {w : ByteArray} {k : Tok α} (hq : Calm q) (hw : AllWs w)
    (hk : k.Valid o) (h : tokNext (settle q) k = some q1) :
    ∃ q', afold (w ++ k.bytes).data.toList q = some q' ∧ Calm q' ∧ settle q' = q1 ∧
      (∀ ns, q'.1 = .number ns → (∃ x v, k = .elem x v ∧ NumStart x) ∨ ∃ x n v, k = .other x n v ∧ NumStart x) := by
  obtain ⟨q2, hf2, hc2, hs2, -⟩ := ws_fold hq _ (allWs_list hw)
  rw [toList_append, afold_append, hf2, Option.bind_some]
  obtain ⟨c, hsc, hset⟩ := calm_settle hc2
  rw [← hs2, hsc] at h
  cases k with
  | punct b =>
    simp only [tokNext] at h
    by_cases hp : IsPunct b
    · simp only [hp, ↓reduceIte] at h
      have e : (Tok.bytes (α := α) (.punct b)).data.toList = [b] := by simp only [Tok.bytes, ByteArray.data_push,
        ByteArray.data_empty, List.push_toArray, List.nil_append]
      rw [e]
      obtain ⟨c1, hq1, hs1⟩ := punct_calm hset hp h
      obtain ⟨h1, h2⟩ := settled_calm (st := q1.2) hs1
      refine ⟨q1, by simp only [afold, astep_settle hc2 (punct_scalar hp), hsc, h], hq1 ▸ h1, hq1 ▸ h2, fun ns hn => ?_⟩
      rw [hq1] at hn
      simp only at hn; subst hn
      rcases hs1 with h | h | h | h | h | h <;> cases h
    · simp [hp] at h
  | name x n =>
    simp only [tokNext] at h
    by_cases hn : (c = .name ∨ c = .nameOrClose) ∧ q2.2.head? = some true
    · simp only [hn, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨hcn, hh⟩ := hn
      have hq2 := settle_ne_after hsc (by rcases hcn with rfl | rfl <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      obtain ⟨S, hS⟩ : ∃ S, q2.2 = true :: S := by
        cases h2 : q2.2 with
        | nil => rw [h2] at hh; cases hh
        | cons y S => rw [h2] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨S, by rw [hh]⟩
      rw [hq2, hS]
      refine ⟨_, name_fold rfl hk hcn S, by simp [Calm], rfl, fun ns h => by cases h⟩
    · simp only [hn, ↓reduceIte] at h; cases h
  | other x n v =>
    simp only [tokNext] at h
    by_cases hv : c = .value
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      subst h hv
      have hq2 := settle_ne_after hsc (by simp)
      rw [hq2]
      obtain ⟨q', h1, h2, h3, h4⟩ := value_fold rfl hk.1 hk.2 (.inl rfl) q2.2
      exact ⟨q', h1, h2, h3, fun ns hn => .inr ⟨x, n, v, rfl, h4 ns hn⟩⟩
    · simp only [hv, ↓reduceIte] at h; cases h
  | elem x v =>
    simp only [tokNext] at h
    by_cases hv : c = .value ∨ c = .valueOrClose
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hq2 := settle_ne_after hsc (by rcases hv with rfl | rfl <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      rw [hq2]
      obtain ⟨q', h1, h2, h3, h4⟩ := value_fold rfl hk.1 hk.2 hv q2.2
      exact ⟨q', h1, h2, h3, fun ns hn => .inl ⟨x, v, rfl, h4 ns hn⟩⟩
    · simp only [hv, ↓reduceIte] at h; cases h

/-- **The machine over rendered tokens**: if the tokens take the settled state `settle q` to `q1`, then their bytes, with
whitespace between them, take `q` to a calm state that settles to `q1`. It is in a number only if there are no tokens or the
last one is a number. -/
theorem tok_fold [FromJson α] {o : StreamOptions} : ∀ (ts : List (ByteArray × Tok α)) {q q1 : Q}, Calm q →
    (∀ p ∈ ts, AllWs p.1) → (∀ p ∈ ts, p.2.Valid o) → tokFold (ts.map (·.2)) (settle q) = some q1 →
    ∃ q', afold (render ts).data.toList q = some q' ∧ Calm q' ∧ settle q' = q1 ∧
      (∀ ns, q'.1 = .number ns → (ts = [] ∧ q' = q) ∨ LastNum ts)
  | [], q, q1, hq, _, _, h => by
    simp only [List.map_nil, tokFold, Option.some.injEq] at h
    exact ⟨q, rfl, hq, h, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  | (w, k) :: ts, q, q1, hq, hw, hv, h => by
    simp only [List.map_cons, tokFold] at h
    revert h
    cases h1 : tokNext (settle q) k with
    | none => intro h; cases h
    | some q2 =>
      intro h
      simp only [Option.bind_some] at h
      obtain ⟨q3, hf3, hc3, hs3, hn3⟩ := tok_fold1 hq (hw _ (List.mem_cons_self ..)) (hv _ (List.mem_cons_self ..)) h1
      rw [← hs3] at h
      obtain ⟨q', hf, hc, hs, hn⟩ := tok_fold ts hc3 (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun p hp => hv p (List.mem_cons_of_mem _ hp)) h
      refine ⟨q', ?_, hc, hs, fun ns hns => .inr ?_⟩
      · simp only [render]; rw [toList_append, afold_append, hf3, Option.bind_some, hf]
      · rcases hn ns hns with ⟨rfl, rfl⟩ | ⟨ts', w', x, hx, hnx⟩
        · rcases hn3 ns hns with ⟨x, v, rfl, hx⟩ | ⟨x, n, v, rfl, hx⟩
          · exact ⟨[], w, x, .inl ⟨v, rfl⟩, hx⟩
          · exact ⟨[], w, x, .inr ⟨n, v, rfl⟩, hx⟩
        · refine ⟨(w, k) :: ts', w', x, ?_, hnx⟩
          rcases hx with ⟨v, rfl⟩ | ⟨n, v, rfl⟩
          · exact .inl ⟨v, rfl⟩
          · exact .inr ⟨n, v, rfl⟩

/-- **What has been read, byte by byte**: if the tokens of a trace take the machine from the start to `qs`, the bytes after the
byte order mark take it to a calm state that is `qs` once a number is taken as ended; the machine is in a number only right after
an element or another member that is one. -/
theorem trace_mach [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {qs : Q} (ht : Trace o t r ts w) (h : tokFold (ts.map (·.2)) (.value, []) = some qs) :
    ∃ q', afold (render ts ++ w).data.toList (.value, []) = some q' ∧ Calm q' ∧ settle q' = qs ∧
      (∀ ns, q'.1 = .number ns → w = ByteArray.empty ∧ LastNum ts) := by
  obtain ⟨q1, hf1, hc1, hs1, hn1⟩ := tok_fold ts (q := (.value, [])) (by simp [Calm]) ht.ws ht.valid h
  obtain ⟨q', hf, hc, hs, hn⟩ := ws_fold hc1 _ (allWs_list ht.ws_end)
  refine ⟨q', by rw [toList_append, afold_append, hf1, Option.bind_some, hf], hc, by rw [hs, hs1], fun ns hns => ?_⟩
  obtain ⟨hw, rfl⟩ := hn ns hns
  refine ⟨?_, ?_⟩
  · apply ByteArray.ext; simpa using hw
  · rcases hn1 ns hns with ⟨-, rfl⟩ | h
    · cases hns
    · exact h

/-! ## The tokens of each phase -/

theorem fold_sep {P : Q → Prop} {A Z : Q} (hA : P A) (hc : tokNext Z (.punct 0x2C : Tok α) = some A) :
    ∀ (ls : List (List (Tok α))), (∀ l ∈ ls, ∀ q, P q → tokFold l q = some Z) →
      tokFold (ls.flatMap (fun l' => .punct 0x2C :: l')) Z = some Z
  | [], _ => rfl
  | l :: ls, hl => by
    rw [List.flatMap_cons, List.cons_append, tokFold, hc, Option.bind_some, tokFold_append,
      hl l (List.mem_cons_self ..) A hA, Option.bind_some]
    exact fold_sep hA hc ls (fun l' h => hl l' (List.mem_cons_of_mem _ h))

theorem fold_joinSep {P : Q → Prop} {A Z : Q} (hA : P A) (hc : tokNext Z (.punct 0x2C : Tok α) = some A)
    {ls : List (List (Tok α))} (hl : ∀ l ∈ ls, ∀ q, P q → tokFold l q = some Z) {q : Q} (hq : P q) (hne : ls ≠ []) :
    tokFold (joinSep ls) q = some Z := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons l ls =>
    rw [joinSep, tokFold_append, hl l (List.mem_cons_self ..) q hq, Option.bind_some]
    exact fold_sep hA hc ls (fun l' h => hl l' (List.mem_cons_of_mem _ h))

theorem elems_fold (S : List Bool) (es : List (ByteArray × α)) {c : Control} (hc : c = .value ∨ c = .valueOrClose) :
    tokFold (elemsTok es) (c, false :: S) = some (if es = [] then (c, false :: S) else (.after, false :: S)) := by
  by_cases he : es = []
  · subst he; rfl
  · simp only [he, ↓reduceIte, elemsTok]
    refine fold_joinSep (P := fun q => q = (.value, false :: S) ∨ q = (.valueOrClose, false :: S)) (.inl rfl) rfl ?_
      (by rcases hc with rfl | rfl <;> simp only [Prod.mk.injEq, reduceCtorEq, and_true, or_false, or_true]) (by simpa using he)
    intro l hl q hq
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hl
    rcases hq with rfl | rfl <;> rfl

theorem arrStart_fold (S : List Bool) (es : List (ByteArray × α)) :
    tokFold (arrStart es) (.valueOrClose, false :: S) =
      some (if es = [] then (.valueOrClose, false :: S) else (.value, false :: S)) := by
  by_cases he : es = []
  · subst he; rfl
  · simp only [arrStart, he, ↓reduceIte, tokFold_append, elems_fold S es (.inr rfl)]
    rfl

theorem member_fold (S : List Bool) (m : Member α) {c : Control} (hc : c = .name ∨ c = .nameOrClose) :
    tokFold m.toks (c, true :: S) = some (.after, true :: S) := by
  have hn : ∀ x n, tokNext (c, true :: S) (.name x n : Tok α) = some (.colon, true :: S) := by
    intro x n; simp [tokNext, hc]
  cases m with
  | other x n y v => simp only [Member.toks, tokFold, hn, Option.bind_some]; rfl
  | target x n es =>
    simp only [Member.toks, List.cons_append, tokFold, hn, Option.bind_some]
    have h1 : tokNext ((.colon, true :: S) : Q) (.punct 0x3A : Tok α) = some (.value, true :: S) := rfl
    have h2 : tokNext ((.value, true :: S) : Q) (.punct 0x5B : Tok α) = some (.valueOrClose, false :: true :: S) := rfl
    rw [h1, Option.bind_some, h2, Option.bind_some, List.nil_append, tokFold_append, elems_fold _ es (.inr rfl),
      Option.bind_some]
    by_cases he : es = [] <;> simp only [he, ↓reduceIte] <;> rfl

theorem objPre_fold (ms : List (Member α)) :
    tokFold (objPre ms) (.value, []) = some (if ms = [] then (.nameOrClose, [true]) else (.after, [true])) := by
  simp only [objPre, tokFold]
  rw [show tokNext ((.value, []) : Q) (.punct 0x7B : Tok α) = some (.nameOrClose, [true]) from rfl, Option.bind_some]
  by_cases hm : ms = []
  · subst hm; rfl
  · simp only [hm, ↓reduceIte]
    refine fold_joinSep (P := fun q => q = (.name, [true]) ∨ q = (.nameOrClose, [true])) (.inl rfl) rfl ?_ (.inr rfl)
      (by simpa using hm)
    intro l hl q hq
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hl
    rcases hq with rfl | rfl
    · exact member_fold [] m (.inl rfl)
    · exact member_fold [] m (.inr rfl)

theorem objStart_fold (ms : List (Member α)) :
    ∃ c, tokFold (objStart ms) (.value, []) = some (c, [true]) ∧ (c = .name ∨ c = .nameOrClose) ∧
      (ms = [] → c = .nameOrClose) ∧ (ms ≠ [] → c = .name) := by
  by_cases hm : ms = []
  · subst hm; exact ⟨.nameOrClose, rfl, .inr rfl, fun _ => rfl, fun h => absurd rfl h⟩
  · refine ⟨.name, ?_, .inl rfl, fun h => absurd h hm, fun _ => rfl⟩
    simp only [objStart, hm, ↓reduceIte, tokFold_append, objPre_fold]
    rfl

/-- Where the array stands: inside nothing at the root, inside the object at the root in a member. -/
@[expose] def outerSt (o : StreamOptions) : List Bool := match o.target with | .root => [] | .member _ => [true]

theorem head_fold {r : ArrayReader} {hd : List (Tok α)} (h : Head r hd) :
    tokFold hd (.value, []) = some (.valueOrClose, false :: outerSt r.options) := by
  unfold Head at h
  unfold outerSt
  split at h
  · rename_i hr; rw [hr]; subst h; rfl
  · rename_i hr; rw [hr]
    obtain ⟨-, ms, x, n, -, -, rfl⟩ := h
    obtain ⟨c, h1, hc, -⟩ := objStart_fold ms
    rw [tokFold_append, h1, Option.bind_some]
    simp only [tokFold]
    rw [show tokNext ((c, [true]) : Q) (.name x n : Tok α) = some (.colon, [true]) by simp only [tokNext, hc, List.head?_cons,
      and_self, ↓reduceIte]]
    rfl

/-- The state of the machine after the tokens of each phase. -/
@[expose] def PhaseQ (r : ArrayReader) (qs : Q) : Prop :=
  match r.phase with
  | .start | .bom _ => qs = (.value, [])
  | .objOpen => qs = (.nameOrClose, [true])
  | .objNext => qs = (.name, [true])
  | .name _ => ∃ c, qs = (c, [true]) ∧ (c = .name ∨ c = .nameOrClose)
  | .colon => qs = (.colon, [true])
  | .value | .other _ => qs = (.value, [true])
  | .objAfter => qs = (.after, [true])
  | .arrOpen => qs = (.valueOrClose, false :: outerSt r.options)
  | .arrNext => qs = (.value, false :: outerSt r.options)
  | .elem _ => ∃ c, qs = (c, false :: outerSt r.options) ∧ (c = .value ∨ c = .valueOrClose)
  | .arrAfter => qs = (.after, false :: outerSt r.options)
  | .after => qs = (.after, [])

/-- **The tokens of a shape**, from the start, take the machine to the state that `PhaseQ` gives for the phase. -/
theorem shape_fold {r : ArrayReader} {ks : List (Tok α)} (h : Shape r ks) :
    ∃ qs, tokFold ks (.value, []) = some qs ∧ PhaseQ r qs := by
  unfold Shape at h
  unfold PhaseQ
  have hname : ∀ (ms : List (Member α)) x n, tokFold (objStart ms ++ [.name x n]) (.value, []) = some (.colon, [true]) := by
    intro ms x n
    obtain ⟨c, h1, hc, -⟩ := objStart_fold ms
    rw [tokFold_append, h1, Option.bind_some]
    simp [tokFold, tokNext, hc]
  split at h <;> rename_i hp <;> simp only [hp]
  · exact ⟨_, by rw [h.1]; rfl, rfl⟩
  · exact ⟨_, by rw [h.1]; rfl, rfl⟩
  · exact ⟨_, by rw [h.2]; rfl, rfl⟩
  · obtain ⟨⟨-, ms, -, rfl⟩, hne⟩ := h
    obtain ⟨c, h1, -, -, hc⟩ := objStart_fold ms
    have hm : ms ≠ [] := by rintro rfl; exact hne rfl
    exact ⟨_, h1, by rw [hc hm]⟩
  · obtain ⟨-, ms, -, rfl⟩ := h
    obtain ⟨c, h1, hc, -⟩ := objStart_fold ms
    exact ⟨_, h1, c, rfl, hc⟩
  · obtain ⟨-, -, ms, x, -, rfl⟩ := h
    exact ⟨_, hname ms x _, rfl⟩
  · obtain ⟨-, -, ms, x, -, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    rw [show objStart ms ++ [.name x r.current, .punct 0x3A] = (objStart ms ++ [.name x r.current]) ++ [.punct 0x3A] by simp,
      tokFold_append, hname, Option.bind_some]
    rfl
  · obtain ⟨⟨-, -, ms, x, -, rfl⟩, -⟩ := h
    refine ⟨_, ?_, rfl⟩
    rw [show objStart ms ++ [.name x r.current, .punct 0x3A] = (objStart ms ++ [.name x r.current]) ++ [.punct 0x3A] by simp,
      tokFold_append, hname, Option.bind_some]
    rfl
  · obtain ⟨-, ms, hm, -, rfl⟩ := h
    exact ⟨_, by rw [objPre_fold]; simp only [hm, ↓reduceIte], rfl⟩
  · exact ⟨_, head_fold h, rfl⟩
  · obtain ⟨hd, es, hh, he, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    rw [tokFold_append, tokFold_append, head_fold hh, Option.bind_some, elems_fold _ es (.inr rfl)]
    simp only [he, ↓reduceIte, Option.bind_some]
    rfl
  · obtain ⟨hd, es, hh, rfl⟩ := h
    rw [tokFold_append, head_fold hh, Option.bind_some, arrStart_fold]
    by_cases he : es = []
    · exact ⟨_, by simp [he], .valueOrClose, rfl, .inr rfl⟩
    · exact ⟨_, by simp [he], .value, rfl, .inl rfl⟩
  · obtain ⟨hd, es, hh, he, rfl⟩ := h
    refine ⟨_, ?_, rfl⟩
    rw [tokFold_append, head_fold hh, Option.bind_some, elems_fold _ es (.inr rfl)]
    simp [he]
  · split at h
    · obtain ⟨es, rfl⟩ := h
      refine ⟨_, ?_, rfl⟩
      simp only [List.cons_append, tokFold]
      rw [show tokNext ((.value, []) : Q) (.punct 0x5B : Tok α) = some (.valueOrClose, [false]) from rfl,
        Option.bind_some, tokFold_append, elems_fold [] es (.inr rfl)]
      by_cases he : es = [] <;> simp only [he, ↓reduceIte, Option.bind_some] <;> rfl
    · obtain ⟨-, ms, -, rfl⟩ := h
      refine ⟨_, ?_, rfl⟩
      rw [tokFold_append, objPre_fold]
      by_cases hm : ms = [] <;> simp only [hm, ↓reduceIte, Option.bind_some] <;> rfl

/-! ## A byte outside a name, an element or another member -/

theorem aValue_none {b : UInt8} (st : List Bool) (h : isStart b = false) : aValue b st = none := by
  unfold isStart at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h0 : b ≠ 0x30 := by intro e; subst e; simp only [isDigit, Std.le_refl, decide_true, UInt8.reduceLE, Bool.and_self,
    Bool.true_eq_false] at h5
  simp [aValue, h1, h2, h3, h4, h5, h6, h7, h8, h0]

/-- **Where the reader refuses a byte outside a name, an element or another member**, with an unexpected byte, the machine
refuses it after the tokens. -/
theorem step_refuses {r : ArrayReader} {b : UInt8} {p pe : Position} {x : Expected} {y : Option UInt8} {qs : Q}
    (hb : r.phase.isBom = false) (hq : PhaseQ r qs) (hs : stepByte r b p = .error (.parse ⟨pe, .unexpected x y⟩)) :
    astep qs b = none := by
  unfold stepByte at hs
  unfold PhaseQ at hq
  cases hph : r.phase <;> simp only [hph] at hs hq hb
  case bom => simp only [Phase.isBom, Bool.true_eq_false] at hb
  all_goals first | (obtain ⟨c, rfl, hc⟩ := hq) | subst hq
  all_goals (repeat' split at hs) <;> (try simp only [reduceCtorEq, Except.error.injEq, StreamError.parse.injEq,
    ParseError.mk.injEq] at hs) <;> simp_all [astep, aAfter, aValue_none]

/-! ## The first byte of a name -/

theorem scanStep_deep {s s' : Scan} {b : UInt8} (hs : s.scalar = false) (hd : 1 ≤ s.depth) (h : scanStep s b = .go s') :
    s'.scalar = false ∧ 1 ≤ s'.depth := by
  refine ⟨by rw [scanStep_scalar h]; exact hs, ?_⟩
  unfold scanStep at h
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first | (cases h; simp only; omega) | (cases h) | (simp only at h; omega) | skip
  all_goals exact hd

theorem scanL_deep : ∀ (l : List UInt8) (s : Scan) (i : Nat), s.scalar = false → 1 ≤ s.depth →
    (scanL s l i).stop = .more → 1 ≤ (scanL s l i).depth
  | [], s, i, _, hd, _ => by simpa [scanL, Scan.out] using hd
  | b :: l, s, i, hs, hd, hm => by
    obtain ⟨s', hg, he⟩ := scanL_stop hm b l rfl
    rw [he] at hm ⊢
    obtain ⟨h1, h2⟩ := scanStep_deep hs hd hg
    exact scanL_deep l s' (i + 1) h1 h2 hm

/-- The bytes of a name so far start with `"`. -/
theorem name_head {x : ByteArray} {esc : Bool} (h : ScanOf x ⟨0, 0, true, esc, false⟩) : ∃ h0 : 0 < x.size, x[0] = 0x22 := by
  obtain ⟨h0, hm, hs⟩ := h
  refine ⟨h0, ?_⟩
  rw [norm_str] at hs
  rw [scanRef_eq_scanL] at hm hs
  by_cases h1 : x[0] = 0x22
  · exact h1
  exfalso
  by_cases h2 : x[0] = 0x5B ∨ x[0] = 0x7B
  · have hf : (firstScan x[0]).norm.scalar = false ∧ 1 ≤ (firstScan x[0]).norm.depth := by
      rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    have := scanL_deep _ _ 1 hf.1 hf.2 hm
    have hd := congrArg Scan.depth hs
    simp only [Scan.carry] at hd
    omega
  · have hf : (firstScan x[0]).norm.scalar = true := by
      simp only [firstScan, Scan.norm]
      simp only [not_or] at h2
      simp [h1, h2.1, h2.2]
    have hd := congrArg Scan.scalar hs
    simp only [Scan.carry] at hd
    rw [hf] at hd; cases hd

/-! ## The text that `Doc.parseBytes` accepts -/

/-- Where `Doc.parseBytes` accepts a text, the machine accepts its body, which is within the limit on the bytes. -/
theorem doc_run {t : ByteArray} {p : ReadOptions} {d : Doc} (h : Doc.parseBytes t p = .ok d) :
    arun (Doc.body t p).data.toList (.value, []) = true ∧ Doc.SizeOk (Doc.body t p) p := by
  have hc := Doc.parse_cases t p
  rw [h] at hc
  cases hc with
  | ok hs _ hb =>
    refine ⟨?_, hs⟩
    have e := run_ok_iff (Doc.body t p) 0 .init
    rw [← hb, Internal.Machine.run_doc d, List.drop_zero, init_proj] at e
    rw [← hb, ← e]; rfl

theorem bom_eq {t : ByteArray} (h3 : 3 ≤ t.size) (h0 : t[0] = 0xEF) (h1 : t[1] = 0xBB) (h2 : t[2] = 0xBF) :
    t.extract 0 3 = Internal.bom := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, Internal.bom]
  apply Array.ext
  · simp only [Array.size_extract, ByteArray.size_data, Nat.sub_zero, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd]; omega
  · intro i hi _
    simp only [Array.size_extract, ByteArray.size_data] at hi
    simp only [Array.getElem_extract, Nat.zero_add]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- **The body of the text**, as the reader sees it: what follows the byte order mark it skipped, once it is past the byte order
mark, or before the first byte that is not one. -/
theorem body_of_trace [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (hb : r.phase.isBom = false)
    (hs : r.phase = .start → r.pos = 0 → ¬ (o.read.skipBom = true ∧ ∃ h : 0 < t.size, t[0] = 0xEF)) :
    Doc.body t o.read = t.extract r.bomBytes t.size := by
  rcases ht.bom with hB | ⟨hB, hsk, h3, h0, h1, h2⟩
  · rw [hB, ByteArray.extract_zero_size]
    unfold Doc.body
    refine ite_eq_right_iff.2 fun hc => ?_
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rr, hr⟩ := Doc.extract_bom.1 hc.2
    have hl : 3 ≤ t.size := by
      have := congrArg List.length hr
      simp only [Array.length_toList, ByteArray.size_data, List.length_append, byteOrderMark_eq] at this
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at this; omega
    have hEF : t[0] = 0xEF := by
      rw [get_toList (by omega)]; simp only [hr, byteOrderMark_eq]; rfl
    by_cases hp : r.phase = .start ∧ r.pos = 0
    · exact hs hp.1 hp.2 ⟨hc.1, by omega, hEF⟩
    · have := ht.bom_skipped hb (fun h => by
        by_cases h0 : r.pos = 0
        · exact absurd ⟨h, h0⟩ hp
        · omega) (by omega) hEF
      omega
  · rw [hB]
    unfold Doc.body
    rw [ite_eq_left_iff.2 fun hc => absurd (by simp [hsk, bom_eq h3 h0 h1 h2]) hc]

/-! ## What the reader has read, and the byte after it -/

theorem calm_nonum {q : Q} (hq : Calm q) (hn : ∀ ns, q.1 ≠ .number ns) : settle q = q := by
  obtain ⟨c, st⟩ := q
  cases c <;> try rfl
  exact absurd rfl (hn _)

theorem afinish_settle {q : Q} (hq : Calm q) : afinish q = afinish (settle q) := by
  obtain ⟨c, st⟩ := q
  rcases hq with h | h | h | h | h | h | ⟨ns, h, hc⟩
  all_goals simp only at h; subst h
  all_goals try rfl
  rcases st with _ | ⟨_, _⟩ <;> simp [afinish, settle, hc]

/-- **The machine after what the reader has read**, outside a name, an element or another member: the bytes after the byte order
mark take it to a state that does with the next byte, and at the end, what the state of the phase does. -/
theorem trace_q [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (h0 : r.phase.rank = 0) :
    ∃ q' qs, afold (render ts ++ w).data.toList (.value, []) = some q' ∧ PhaseQ r qs ∧ afinish q' = afinish qs ∧
      ∀ b, t[r.pos]? = some b → astep q' b = astep qs b := by
  obtain ⟨qs, hf, hq⟩ := shape_fold ht.shape
  obtain ⟨q', hf', hc, hs, hn⟩ := trace_mach ht hf
  refine ⟨q', qs, hf', hq, by rw [afinish_settle hc, hs], fun b hb => ?_⟩
  by_cases hnum : ∃ ns, q'.1 = .number ns
  · obtain ⟨ns, hns⟩ := hnum
    obtain ⟨hw, ts', w', x, hx, hnx⟩ := hn ns hns
    obtain ⟨b', hb', hsc⟩ := ht.pend h0 hw ts' w' x hx hnx
    rw [hb] at hb'; cases hb'
    rw [astep_settle hc hsc, hs]
  · have := calm_nonum hc (fun ns h => hnum ⟨ns, h⟩)
    rw [← hs, this]

theorem list_split {L Y : List UInt8} {m B : Nat} (hB : B ≤ L.length) (h : L.take m = L.take B ++ Y) :
    L.drop B = Y ++ L.drop m := by
  have e := List.take_append_drop m L
  rw [h, List.append_assoc] at e
  conv => lhs; rw [← e]
  exact List.drop_left' (by simp only [List.length_take]; omega)

/-- **The body, cut where the reader stands**, outside a name, an element or another member. -/
theorem body_split [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (h0 : r.phase.rank = 0) (hb : r.phase.isBom = false)
    (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) :
    (Doc.body t o.read).data.toList = (render ts ++ w).data.toList ++ t.data.toList.drop r.pos := by
  have e := ht.text hb
  rw [mid_rank0 h0] at e
  have hB : r.bomBytes ≤ t.size := by
    rcases ht.bom with h | ⟨h, -, h3, -⟩ <;> omega
  have e2 := congrArg (fun x : ByteArray => x.data.toList) e
  simp only [toList_extract, List.drop_zero, Nat.sub_zero, ByteArray.append_assoc, toList_append] at e2
  rw [hbody, toList_extract, List.take_of_length_le (by simp)]
  rw [← toList_append] at e2
  exact list_split (by simpa using hB) e2

/-- The machine refuses a list when it refuses a byte after some prefix. -/
theorem arun_refuse {A R : List UInt8} {q q1 : Q} {b : UInt8} (hA : afold A q = some q1) (hb : astep q1 b = none) :
    arun (A ++ b :: R) q = false := by
  rw [arun, afold_append, hA, Option.bind_some, afold, hb]

/-- **A byte refused outside a name, an element or another member** is refused by the machine. -/
theorem rank0_refuses [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (h0 : r.phase.rank = 0) (hb : r.phase.isBom = false) (hp : r.pos < t.size)
    (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) {p pe : Position} {x : Expected} {y : Option UInt8}
    (hs : stepByte r t[r.pos] p = .error (.parse ⟨pe, .unexpected x y⟩)) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  obtain ⟨q', qs, hf, hq, -, hst⟩ := trace_q ht h0
  rw [body_split ht h0 hb hbody, List.drop_eq_getElem_cons (by simpa using hp)]
  refine arun_refuse hf ?_
  have hget : t.data.toList[r.pos]'(by simpa using hp) = t[r.pos] := (get_toList hp).symm
  rw [hget, hst _ (by simp [hp]), step_refuses hb hq hs]

/-- **The end of the text outside a name, an element or another member**, before the end of the value, is refused by the
machine. -/
theorem rank0_finish [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (h0 : r.phase.rank = 0) (hb : r.phase.isBom = false) (hp : r.pos = t.size)
    (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) (ha : r.phase ≠ .after) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  obtain ⟨q', qs, hf, hq, hfin, -⟩ := trace_q ht h0
  rw [body_split ht h0 hb hbody, List.drop_eq_nil_of_le (by simp only [Array.length_toList, ByteArray.size_data]; omega),
    List.append_nil, arun_of_afold hf, hfin]
  unfold PhaseQ at hq
  cases hph : r.phase <;> simp only [hph] at hq hb h0 ha <;> simp only [Phase.isBom, Phase.rank, ne_eq, reduceCtorEq,
    not_false_eq_true, Bool.true_eq_false, Nat.succ_ne_self, not_true_eq_false] at hb h0 ha
  all_goals first | (obtain ⟨c, rfl, hc⟩ := hq; rcases hc with rfl | rfl <;> rfl) | (subst hq; rfl)

/-! ## The kinds of errors -/

/-- The kinds of errors that the reader makes and that also say that a text is not JSON, or longer than `maxBytes`. -/
@[expose] def Covered (k : ParseError.Kind) : Prop :=
  (∃ x f, k = .unexpected x f) ∨ (∃ b, k = .controlCharacter b) ∨ k = .invalidUtf8 ∨ ∃ n, k = .overLimit .bytes n

theorem covered_rebase {at' : Position} {size : Nat} {next : Option UInt8} {inArray : Bool} {bump : Nat} {e : ParseError}
    (h : Covered (rebaseParse at' size next inArray bump e).kind) : Covered e.kind := by
  obtain ⟨p, k⟩ := e
  unfold rebaseParse at h
  simp only at h ⊢
  split at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases h
  · exact h

/-- **A value that `Doc.parseBytes` refuses with a covered kind**, read alone without a byte order mark or a limit on the bytes,
is refused by the machine. -/
theorem parse_refused {x : ByteArray} {p : ReadOptions} {e : ParseError} (hb : p.skipBom = false)
    (hm : p.limits.maxBytes = none) (hs : x.size < USize.size) (h : Doc.parseBytes x p = .error e) (hk : Covered e.kind) :
    arun x.data.toList (.value, []) = false := by
  have hbody : Doc.body x p = x := by unfold Doc.body; simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hc := Doc.parse_cases x p
  rw [h, hbody] at hc
  cases hc with
  | size h1 h2 =>
    rcases h2 with h2 | h2
    · rw [hm] at h2; cases h2
    · omega
  | notJson h1 h2 =>
    have e := run_ok_iff x 0 .init
    rw [h2, List.drop_zero, init_proj] at e
    rw [← e]; rfl
  | objection h1 h2 h3 =>
    exfalso
    obtain ⟨T, c, hT, -, he⟩ := Internal.index_describes h1.1 h2
    rcases Doc.objection?_eq_some h3 with h4 | h4
    · rcases Internal.overLimit?_eq_some h1.1 hT he h4 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases h
    · rcases Internal.refused?_kind h4 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases h

/-- **A refusal by `fromBytes?` of a covered kind**, with no byte order mark skipped and no `maxBytes`, is a refusal by the
machine. -/
theorem fromBytes_refused {β : Type} [FromJson β] {x : ByteArray} {p : ReadOptions} {e : ParseError} (hb : p.skipBom = false)
    (hm : p.limits.maxBytes = none) (hs : x.size < USize.size) (h : fromBytes? β x p = .error (.parse e))
    (hk : Covered e.kind) : arun x.data.toList (.value, []) = false := by
  unfold fromBytes? at h
  split at h
  · rename_i e' he; cases h; exact parse_refused hb hm hs he hk
  · split at h <;> cases h

/-! ## Inside a name, an element or another member -/

theorem lastNum_last {ts : List (ByteArray × Tok α)} (h : LastNum ts) :
    ∃ x, (ts.map (·.2)).getLast? = some x ∧ ∀ c, x ≠ .punct c := by
  obtain ⟨ts', w', x, hx, -⟩ := h
  rcases hx with ⟨v, rfl⟩ | ⟨n, v, rfl⟩
  · exact ⟨.elem x v, by simp, fun c h => by cases h⟩
  · exact ⟨.other x n v, by simp, fun c h => by cases h⟩

theorem objStart_last (ms : List (Member α)) : ∃ c, (objStart ms).getLast? = some (.punct c) := by
  unfold objStart
  by_cases h : ms = [] <;> simp [h]

theorem head_last {r : ArrayReader} {hd : List (Tok α)} (h : Head r hd) : hd.getLast? = some (.punct 0x5B) := by
  unfold Head at h
  split at h
  · subst h; rfl
  · obtain ⟨-, ms, x, n, -, -, rfl⟩ := h
    simp

/-- In a name, an element or another member, the tokens end with punctuation. -/
theorem shape_last {r : ArrayReader} {ks : List (Tok α)} (h : Shape r ks) (h1 : r.phase.rank = 1) :
    ∃ c, ks.getLast? = some (.punct c) := by
  unfold Shape at h
  rcases Phase.rank_cases h1 with ⟨esc, hp⟩ | ⟨sc, hp⟩ | ⟨sc, hp⟩ <;> simp only [hp] at h
  · obtain ⟨-, ms, -, rfl⟩ := h; exact objStart_last ms
  · obtain ⟨⟨-, -, ms, x, -, rfl⟩, -⟩ := h; exact ⟨0x3A, by simp⟩
  · obtain ⟨hd, es, hh, rfl⟩ := h
    unfold arrStart
    by_cases he : es = []
    · simp only [he, ↓reduceIte, List.append_nil]; exact ⟨_, head_last hh⟩
    · simp [he]

/-- **The machine after what the reader has read**, inside a name, an element or another member: the bytes before the value
so far take it to the state that `PhaseQ` gives. -/
theorem trace_q_rank1 [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} (ht : Trace o t r ts w) (h1 : r.phase.rank = 1) :
    ∃ qs, afold (render ts ++ w).data.toList (.value, []) = some qs ∧ PhaseQ r qs := by
  obtain ⟨qs, hf, hq⟩ := shape_fold ht.shape
  obtain ⟨q', hf', hc, hs, hn⟩ := trace_mach ht hf
  have : settle q' = q' := calm_nonum hc fun ns hns => by
    obtain ⟨-, hl⟩ := hn ns hns
    obtain ⟨x, hx, hxp⟩ := lastNum_last hl
    obtain ⟨c, hc⟩ := shape_last ht.shape h1
    rw [hc] at hx; cases hx
    exact hxp c rfl
  exact ⟨qs, by rw [hf', ← hs, this], hq⟩

/-- **The body, cut where the reader stands**, inside a name, an element or another member: its bytes so far are in `buf`. -/
theorem body_split_rank1 [FromJson α] {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {base : Nat} (ht : Trace o t r ts w) (hi : Inside t base r) (h1 : r.phase.rank = 1)
    (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) :
    (Doc.body t o.read).data.toList = (render ts ++ w).data.toList ++ r.buf.data.toList ++ t.data.toList.drop r.pos := by
  have hb : r.phase.isBom = false := by
    rcases Phase.rank_cases h1 with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;> rfl
  have e := ht.text hb
  rw [mid_rank1 h1] at e
  obtain ⟨hbuf, hB, hlt, -⟩ := hi.buf h1
  have hpos := hi.pos_le
  have e2 := congrArg (fun x : ByteArray => x.data.toList) e
  simp only [toList_extract, List.drop_zero, Nat.sub_zero, ByteArray.append_assoc, toList_append] at e2
  rw [hbody, toList_extract, List.take_of_length_le (by simp)]
  rw [← toList_append] at e2
  rw [list_split (by simp only [Array.length_toList, ByteArray.size_data]; omega) e2, hbuf, toList_extract, List.append_assoc]
  congr 1
  have := List.take_append_drop (r.pos - r.bufStart) (t.data.toList.drop r.bufStart)
  rw [List.drop_drop, show r.bufStart + (r.pos - r.bufStart) = r.pos by omega] at this
  exact this.symm

/-! ## Closing a value, generically -/

theorem scanStep_stop0 {s s' : Scan} {b : UInt8} {st : Stop} (h : scanStep s b = .stop 0 st s') :
    s.scalar = true ∧ isScalarByte b = false := by
  unfold scanStep at h
  by_cases hs : s.scalar = true
  · refine ⟨hs, ?_⟩
    simp only [hs, ↓reduceIte] at h
    by_cases hb : isScalarByte b = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      repeat' split at h
      all_goals simp_all
    · simpa using hb
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals simp_all

/-- The bytes of a nonempty array are its first byte and the rest. -/
theorem toList_head_cons {x : ByteArray} (h0 : 0 < x.size) : x.data.toList = x[0] :: x.data.toList.tail := by
  have hne : x.data.toList ≠ [] := by
    intro hl; have := congrArg List.length hl
    simp only [Array.length_toList, ByteArray.size_data, List.length_nil] at this; omega
  obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have : x[0] = y := by rw [get_toList h0]; simp only [hl, List.getElem_cons_zero]
  rw [this, hl]; rfl

/-- The scan of the bytes `x` of a value so far, as a scan of a list. -/
theorem scanOf_list {x : ByteArray} {sc : Scan} (h : ScanOf x sc) :
    ∃ h0 : 0 < x.size, x.data.toList = x[0] :: x.data.toList.tail ∧
      (scanL (firstScan x[0]).norm x.data.toList.tail 1).stop = .more ∧
      sc.norm = (firstScan x[0]).norm.carry (scanL (firstScan x[0]).norm x.data.toList.tail 1) := by
  obtain ⟨h0, hm, hs⟩ := h
  have e : (x.data.toList.drop 1).take (x.size - 1) = x.data.toList.tail := by
    rw [List.drop_one, List.take_of_length_le (by simp)]
  rw [scanRef_eq_scanL, e] at hm hs
  exact ⟨h0, toList_head_cons h0, hm, hs⟩

/-- The machine refuses a list when, after some prefix, it refuses a piece that ends with `b`. -/
theorem arun_refuse_append {A B R : List UInt8} {q q1 : Q} {b : UInt8} (hA : afold A q = some q1)
    (hB : afold (B ++ [b]) q1 = none) : arun (A ++ B ++ b :: R) q = false := by
  rw [arun, show A ++ B ++ b :: R = A ++ (B ++ [b]) ++ R by simp, afold_append, afold_append, hA, Option.bind_some, hB]
  rfl

/-- **A value whose bytes the machine refuses**, closed by the byte `b`. -/
theorem close_refuse {A R : List UInt8} {x : ByteArray} {sc : Scan} {c : Control} {S : List Bool} {b : UInt8} {n : Nat}
    {st : Stop} {s'' : Scan} (hA : afold A (.value, []) = some (c, S)) (hcv : c = .value ∨ c = .valueOrClose)
    (hx : ScanOf x sc) (hw : ∀ h : 0 < x.size, isWs x[0] = false) (h5 : ∀ h : 0 < x.size, c = .valueOrClose → x[0] ≠ 0x5D)
    (hstop : scanStep sc.norm b = .stop n st s'')
    (hbad : arun (x.data.toList ++ (if n = 1 then [b] else [])) (.value, []) = false) :
    arun (A ++ x.data.toList ++ b :: R) (.value, []) = false := by
  obtain ⟨h0, hl, hm, hs⟩ := scanOf_list hx
  rw [hs] at hstop
  rw [hl] at hbad ⊢
  refine arun_refuse_append hA ?_
  exact value_close hcv (hw h0) (h5 h0) hm hstop hbad

/-- **A value that the machine reads**, followed by a byte that cannot follow it. -/
theorem after_refuse {β : Type} [FromJson β] {A R : List UInt8} {x : ByteArray} {p : ReadOptions} {v : β} {c : Control}
    {S : List Bool} {b : UInt8} (hA : afold A (.value, []) = some (c, S)) (hcv : c = .value ∨ c = .valueOrClose)
    (hp : p.skipBom = false) (hv : fromBytes? β x p = .ok v) (ht : Tight x) (hb : isScalarByte b = false)
    (hn : aAfter b S = none) : arun (A ++ x.data.toList ++ b :: R) (.value, []) = false := by
  obtain ⟨q', hf, hc, hs, -⟩ := value_fold hp hv ht hcv S
  rw [arun, List.append_assoc, afold_append, hA, Option.bind_some, afold_append, hf, Option.bind_some, afold,
    astep_settle hc hb, hs]
  simp only [astep, hn]

/-! ## The last byte, in an element -/

theorem extract_one_list {a : ByteArray} (ha : a.size = 1) (n : Nat) (hn : n ≤ 1) :
    (a.extract 0 n).data.toList = if n = 1 then [a[0]'(by omega)] else [] := by
  rw [toList_extract, List.drop_zero, Nat.sub_zero]
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · simp
  · rw [toList_head_cons (by omega : 0 < a.size)]
    simp only [List.take_succ_cons, List.take_zero, ↓reduceIte]

/-- The first byte of an element is not `]`. -/
theorem elem_head {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray}
    [FromJson α] {sc : Scan} (ht : Trace o t r ts w) (hp : r.phase = .elem sc) (h0 : 0 < r.buf.size) : r.buf[0] ≠ 0x5D := by
  intro h5
  obtain ⟨_, _, hs⟩ := ht.scanOf sc (.inl hp)
  have hsc : sc.scalar = true := by
    have := congrArg Scan.scalar hs
    simp only [Scan.carry, norm_scalar] at this
    rw [this, h5]; rfl
  rcases ht.scalar sc hp hsc with ⟨-, ⟨_, hn⟩⟩ | ⟨-, ⟨_, hl⟩⟩
  · rw [h5] at hn; revert hn; decide
  · rw [h5] at hl; simp at hl

theorem elem_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {sc : Scan} {e : ParseError}
    (ht : Trace o t r ts w) (hi : Inside t r.pos r) (hpt : r.pos < t.size) (hts : t.size < USize.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) (hp : r.phase = .elem sc)
    (h : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  have h1 : r.phase.rank = 1 := by rw [hp]; rfl
  obtain ⟨qs, hA, hq⟩ := trace_q_rank1 ht h1
  unfold PhaseQ at hq; rw [hp] at hq; obtain ⟨c, rfl, hcv⟩ := hq
  rw [body_split_rank1 ht hi h1 hbody, List.drop_eq_getElem_cons (by simpa using hpt)]
  have hget : t.data.toList[r.pos]'(by simpa using hpt) = a[0]'(by omega) := by rw [hab]; exact (get_toList hpt).symm
  rw [hget]
  obtain ⟨hbuf, hB, hlt, -⟩ := hi.buf h1
  have hbs : r.buf.size < t.size := by rw [hbuf, ByteArray.size_extract]; omega
  obtain ⟨hv, hdp⟩ := hi.scan sc (.inl hp)
  have hx := ht.scanOf sc (.inl hp)
  have hw : ∀ h : 0 < r.buf.size, isWs r.buf[0] = false := fun h => by obtain ⟨_, h'⟩ := ht.first h1; exact h'
  have hscan := scan_eq_min (a := a) (by omega) (E := 0 + (r.options.maxElementBytes - r.buf.size) + 1) (sc := sc)
    (i := 0) (by omega) (by omega) hv (fun hs => by have := hdp hs; omega)
  rw [feedFrom_elem f (by omega) hp hscan rfl] at h
  cases hstep : scanStep sc.norm (a[0]'(by omega)) with
  | go s' =>
    rw [scanRef_go (by omega) (by omega) hstep, scanRef_end (by omega)] at h
    simp only [Scan.out] at h
    split at h
    · cases h
    · cases h
  | stop n st s'' =>
    rw [scanRef_stop (by omega) (by omega) hstep] at h
    have hn1 := scanStep_stop_le hstep
    have hst := scanStep_stop hstep
    simp only [Scan.out, Nat.zero_add, Nat.max_def, Nat.le_zero] at h
    have hj : (if n = 0 then 0 else n) = n := by split <;> omega
    rw [hj] at h
    split at h
    · cases h
    have hbt : (r.take a 0 n).buf = r.buf ++ a.extract 0 n := take_buf ..
    have hbsz : (r.take a 0 n).buf.size < USize.size := by
      rw [hbt, ByteArray.size_append, ByteArray.size_extract]; omega
    cases hel : (r.take a 0 n).element (α := α) (fun _ => r.bufAt a r.pos)
        (peek a sc 0 n { i := n, depth := s''.depth, kinds := s''.kinds, str := s''.str, esc := s''.esc, stop := st }) with
    | error e' =>
      simp only [hel] at h
      cases h
      unfold ArrayReader.element at hel
      dsimp only at hel
      split at hel
      · cases hel
      · rename_i e0 heq
        simp only [Except.error.injEq, StreamError.parse.injEq] at hel
        rw [← hel] at hk
        have hbad := fromBytes_refused rfl rfl hbsz heq (covered_rebase hk)
        rw [hbt, toList_append, extract_one_list ha n hn1] at hbad
        exact close_refuse hA hcv hx hw (fun h0 _ => elem_head ht hp h0) hstep hbad
      · cases hel
    | ok x =>
      simp only [hel] at h
      rw [Id.run_bind] at h
      generalize (f acc x).run = y at h
      cases y with
      | done _ => cases h
      | yield acc' =>
        simp only at h
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · obtain ⟨hsc, hbsc⟩ := scanStep_stop0 hstep
          rw [norm_scalar] at hsc
          have hc0 : (closeElem (r.take a 0 0)).phase.rank = 0 := rfl
          rw [feedFrom_byte f (by omega) hc0] at h
          have hsb : ∃ e', stepByte (closeElem (r.take a 0 0)) (a[0]'(by omega))
              ((closeElem (r.take a 0 0)).posIn a r.pos (closeElem (r.take a 0 0)).pos) = .error e' := by
            revert h
            cases stepByte (closeElem (r.take a 0 0)) (a[0]'(by omega))
              ((closeElem (r.take a 0 0)).posIn a r.pos (closeElem (r.take a 0 0)).pos) with
            | error e' => intro _; exact ⟨e', rfl⟩
            | ok r' => intro h; simp only at h; rw [feedFrom_end f (show ¬ 0 + 1 < a.size by omega)] at h; cases h
          obtain ⟨e', hsb⟩ := hsb
          simp only [stepByte, closeElem] at hsb
          have hb1 : isWs (a[0]'(by omega)) = false := by
            cases hh : isWs (a[0]'(by omega)) <;> simp_all
          have hb2 : a[0]'(by omega) ≠ 0x2C := by intro hh; simp_all
          have hb3 : a[0]'(by omega) ≠ 0x5D := by intro hh; simp_all
          unfold ArrayReader.element at hel
          dsimp only at hel
          split at hel
          · rename_i x' heq
            rw [hbt, ByteArray.extract_same, ByteArray.append_empty] at heq
            have h0 : 0 < r.buf.size := by rw [hbuf, ByteArray.size_extract]; omega
            obtain ⟨_, hlast⟩ := ht.last sc (.inl hp) hsc
            refine after_refuse hA hcv rfl heq ⟨h0, hw h0, hlast⟩ hbsc ?_
            simp [aAfter, hb1, hb2, hb3]
          · cases hel
          · cases hel
        · rw [feedFrom_end f (by omega)] at h; cases h

/-! ## The last byte, in another member -/

theorem closeOther_phase (r : ArrayReader) (v : Json) : (closeOther r v).phase = .objAfter := by
  simp only [closeOther, addOther]

theorem other_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {sc : Scan} {e : ParseError}
    (ht : Trace o t r ts w) (hi : Inside t r.pos r) (hpt : r.pos < t.size) (hts : t.size < USize.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) (hp : r.phase = .other sc)
    (h : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  have h1 : r.phase.rank = 1 := by rw [hp]; rfl
  obtain ⟨qs, hA, hq⟩ := trace_q_rank1 ht h1
  unfold PhaseQ at hq; rw [hp] at hq; subst hq
  rw [body_split_rank1 ht hi h1 hbody, List.drop_eq_getElem_cons (by simpa using hpt)]
  have hget : t.data.toList[r.pos]'(by simpa using hpt) = a[0]'(by omega) := by rw [hab]; exact (get_toList hpt).symm
  rw [hget]
  obtain ⟨hbuf, hB, hlt, -⟩ := hi.buf h1
  have hbs : r.buf.size < t.size := by rw [hbuf, ByteArray.size_extract]; omega
  obtain ⟨hv, hdp⟩ := hi.scan sc (.inr hp)
  have hx := ht.scanOf sc (.inr hp)
  have hw : ∀ h : 0 < r.buf.size, isWs r.buf[0] = false := fun h => by obtain ⟨_, h'⟩ := ht.first h1; exact h'
  have hscan := scan_eq_min (a := a) (by omega) (E := 0 + r.otherRoom + 1) (sc := sc)
    (i := 0) (by omega) (by omega) hv (fun hs => by have := hdp hs; omega)
  rw [feedFrom_other f (by omega) hp hscan rfl] at h
  cases hstep : scanStep sc.norm (a[0]'(by omega)) with
  | go s' =>
    rw [scanRef_go (by omega) (by omega) hstep, scanRef_end (by omega)] at h
    simp only [Scan.out] at h
    split at h
    · cases h
    · cases h
  | stop n st s'' =>
    rw [scanRef_stop (by omega) (by omega) hstep] at h
    have hn1 := scanStep_stop_le hstep
    have hst := scanStep_stop hstep
    simp only [Scan.out, Nat.zero_add, Nat.max_def, Nat.le_zero] at h
    have hj : (if n = 0 then 0 else n) = n := by split <;> omega
    rw [hj] at h
    split at h
    · cases h
    have hbt : (r.take a 0 n).buf = r.buf ++ a.extract 0 n := take_buf ..
    have hbsz : (r.take a 0 n).buf.size < USize.size := by
      rw [hbt, ByteArray.size_append, ByteArray.size_extract]; omega
    cases hel : (r.take a 0 n).otherValue (fun _ => r.bufAt a r.pos)
        (peek a sc 0 n { i := n, depth := s''.depth, kinds := s''.kinds, str := s''.str, esc := s''.esc, stop := st }) with
    | error e' =>
      simp only [hel] at h
      cases h
      unfold ArrayReader.otherValue at hel
      dsimp only at hel
      split at hel
      · cases hel
      · rename_i e0 heq
        simp only [Except.error.injEq, StreamError.parse.injEq] at hel
        rw [← hel] at hk
        have hbad := fromBytes_refused rfl rfl hbsz heq (covered_rebase hk)
        rw [hbt, toList_append, extract_one_list ha n hn1] at hbad
        exact close_refuse hA (.inl rfl) hx hw (fun _ h => by cases h) hstep hbad
      · cases hel
    | ok v =>
      simp only [hel] at h
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · obtain ⟨hsc, hbsc⟩ := scanStep_stop0 hstep
        rw [norm_scalar] at hsc
        have hc0 : (closeOther (r.take a 0 0) v).phase.rank = 0 := by rw [closeOther_phase]; rfl
        rw [feedFrom_byte f (by omega) hc0] at h
        have hsb : stepByte (closeOther (r.take a 0 0) v) (a[0]'(by omega))
            ((closeOther (r.take a 0 0) v).posIn a r.pos (closeOther (r.take a 0 0) v).pos) = .error (.parse e) := by
          revert h
          cases stepByte (closeOther (r.take a 0 0) v) (a[0]'(by omega))
            ((closeOther (r.take a 0 0) v).posIn a r.pos (closeOther (r.take a 0 0) v).pos) with
          | error e' => intro h; cases h; rfl
          | ok r' => intro h; simp only at h; rw [feedFrom_end f (show ¬ 0 + 1 < a.size by omega)] at h; cases h
        unfold stepByte at hsb
        rw [closeOther_phase] at hsb
        simp only at hsb
        have hb1 : isWs (a[0]'(by omega)) = false := by
          cases hh : isWs (a[0]'(by omega)) <;> simp_all
        have hb2 : a[0]'(by omega) ≠ 0x2C := by intro hh; simp_all
        have hb3 : a[0]'(by omega) ≠ 0x7D := by
          intro hh
          rw [hh] at hsb
          simp +decide only [↓reduceIte] at hsb
          split at hsb
          · split at hsb <;> cases hsb
          · cases hsb
        unfold ArrayReader.otherValue at hel
        dsimp only at hel
        split at hel
        · rename_i x' heq
          rw [hbt, ByteArray.extract_same, ByteArray.append_empty] at heq
          have h0 : 0 < r.buf.size := by rw [hbuf, ByteArray.size_extract]; omega
          obtain ⟨_, hlast⟩ := ht.last sc (.inr hp) hsc
          refine after_refuse hA (.inl rfl) rfl heq ⟨h0, hw h0, hlast⟩ hbsc ?_
          simp [aAfter, hb1, hb2, hb3]
        · cases hel
        · cases hel
      · rw [feedFrom_end f (by omega)] at h; cases h

/-! ## The last byte, in a name -/

theorem scanStep_name_stop {esc : Bool} {b : UInt8} {n : Nat} {st : Stop} {s'' : Scan}
    (h : scanStep ⟨0, 0, true, esc, false⟩ b = .stop n st s'') : esc = false ∧ b = 0x22 ∧ n = 1 ∧ st = .closed := by
  unfold scanStep at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases esc with
  | true => simp only [↓reduceIte, reduceCtorEq] at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : b = 0x5C
    · simp [h5] at h
    by_cases h2 : b = 0x22
    · subst h2
      simp only [show (0x22 : UInt8) ≠ 0x5C by decide, ↓reduceIte, Step.stop.injEq] at h
      exact ⟨rfl, rfl, h.1.symm, h.2.1.symm⟩
    · simp [h5, h2] at h

theorem named_parse {r : ArrayReader} {at' : Unit → Position} {n : String} {e : ParseError}
    (h : r.named at' n = .error (.parse e)) : e.kind = .repeatedName n := by
  unfold named at h
  dsimp only at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem name_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {esc : Bool} {e : ParseError}
    (ht : Trace o t r ts w) (hi : Inside t r.pos r) (hpt : r.pos < t.size) (hts : t.size < USize.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) (hp : r.phase = .name esc)
    (h : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  have h1 : r.phase.rank = 1 := by rw [hp]; rfl
  obtain ⟨qs, hA, hq⟩ := trace_q_rank1 ht h1
  unfold PhaseQ at hq; rw [hp] at hq; obtain ⟨c, rfl, hcn⟩ := hq
  rw [body_split_rank1 ht hi h1 hbody, List.drop_eq_getElem_cons (by simpa using hpt)]
  have hget : t.data.toList[r.pos]'(by simpa using hpt) = a[0]'(by omega) := by rw [hab]; exact (get_toList hpt).symm
  rw [hget]
  obtain ⟨hbuf, hB, hlt, -⟩ := hi.buf h1
  have hbs : r.buf.size < t.size := by rw [hbuf, ByteArray.size_extract]; omega
  have hx := ht.nameOf esc hp
  have ha' : a.size < USize.size := by omega
  obtain ⟨u, esc', closed, hs⟩ : ∃ u esc' closed,
      strScan a (min a.size (0 + r.nameRoom + 1)).toUSize (0 : Nat).toUSize esc = (u, esc', closed) := ⟨_, _, _, rfl⟩
  rw [feedFrom_name f (by omega) hp hs rfl] at h
  have hE : (min a.size (0 + r.nameRoom + 1)).toUSize.toNat = 1 := by rw [toNat_toUSize (by omega)]; omega
  have hI : (0 : Nat).toUSize.toNat = 0 := toNat_toUSize (by omega)
  rw [strScan_ref ha', hE, hI] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨hu, -, hcl⟩ := hs
  cases hstep : scanStep ⟨0, 0, true, esc, false⟩ (a[0]'(by omega)) with
  | go s' =>
    rw [scanRef_go (by omega) (by omega) hstep, scanRef_end (by omega)] at hu hcl
    simp only [Scan.out, reduceCtorEq, decide_false] at hu hcl
    subst hcl
    split at h
    · cases h
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · cases h
  | stop n st s'' =>
    obtain ⟨rfl, hb22, rfl, rfl⟩ := scanStep_name_stop hstep
    rw [scanRef_stop (by omega) (by omega) hstep] at hu hcl
    simp only [Scan.out, decide_true] at hu hcl
    subst hcl
    have hu1 : u.toNat = 1 := by rw [← hu, toNat_toUSize (by omega)]
    rw [hu1] at h
    simp only [Nat.zero_add, Nat.max_self, ↓reduceIte] at h
    split at h
    · cases h
    have hbt : (r.take a 0 1).buf = r.buf ++ a.extract 0 1 := take_buf ..
    have hbsz : (r.take a 0 1).buf.size < USize.size := by
      rw [hbt, ByteArray.size_append, ByteArray.size_extract]; omega
    cases hel : (r.take a 0 1).nameValue (fun _ => r.bufAt a r.pos) with
    | error e' =>
      simp only [hel] at h
      split at h
      · cases h
      cases h
      unfold ArrayReader.nameValue at hel
      dsimp only at hel
      split at hel
      · cases hel
      · rename_i e0 heq
        simp only [Except.error.injEq, StreamError.parse.injEq] at hel
        rw [← hel] at hk
        have hbad := fromBytes_refused rfl rfl hbsz heq (covered_rebase hk)
        rw [hbt, toList_append, extract_one_list ha 1 (Nat.le_refl _)] at hbad
        simp only [↓reduceIte] at hbad
        rw [hb22] at hbad ⊢
        obtain ⟨h0, h22⟩ := name_head hx
        obtain ⟨_, hl, hm, hsc⟩ := scanOf_list hx
        rw [norm_str] at hsc
        rw [hl] at hbad ⊢
        rw [h22] at hbad hm hsc ⊢
        exact arun_refuse_append hA (name_close hcn hm hsc.symm hbad)
      · cases hel
    | ok nm =>
      simp only [hel] at h
      cases hnd : (r.take a 0 1).named (fun _ => r.bufAt a r.pos) nm with
      | error e' =>
        simp only [hnd] at h
        cases h
        have := named_parse hnd
        rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> rw [this] at h <;> cases h
      | ok r'' =>
        simp only [hnd] at h
        split at h
        · cases h
        · rw [feedFrom_end f (by omega)] at h; cases h

/-! ## The last byte -/

theorem stepByte_kind {r : ArrayReader} {b : UInt8} {p : Position} {e : ParseError}
    (h : stepByte r b p = .error (.parse e)) : (∃ x y, e.kind = .unexpected x y) ∨ ∃ n, e.kind = .overLimit .depth n := by
  unfold stepByte at h
  dsimp only at h
  split at h
  all_goals (repeat' split at h)
  all_goals first
    | (cases h; done)
    | (simp only [Except.error.injEq, StreamError.parse.injEq] at h; subst h)
  all_goals first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩

theorem rank0_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {e : ParseError}
    (ht : Trace o t r ts w) (hpt : r.pos < t.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (hbody : Doc.body t o.read = t.extract r.bomBytes t.size) (h0 : r.phase.rank = 0)
    (hb : r.phase.isBom = false) (h : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  rw [feedFrom_byte f (by omega) h0] at h
  have hs : stepByte r (a[0]'(by omega)) (r.posIn a r.pos r.pos) = .error (.parse e) := by
    revert h
    cases stepByte r (a[0]'(by omega)) (r.posIn a r.pos r.pos) with
    | error e' => intro h; cases h; rfl
    | ok r' => intro h; simp only at h; rw [feedFrom_end f (show ¬ 0 + 1 < a.size by omega)] at h; cases h
  obtain ⟨pe, k⟩ := e
  rcases stepByte_kind hs with ⟨x, y, hx⟩ | ⟨n, hn⟩
  · simp only at hx; subst hx
    rw [hab] at hs
    exact rank0_refuses ht h0 hb hpt hbody hs
  · simp only at hn; subst hn
    rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases h

/-- **The last byte, read by `feedFrom`**, outside a byte order mark. -/
theorem feedFrom_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {e : ParseError}
    (ht : Trace o t r ts w) (hi : Inside t r.pos r) (hpt : r.pos < t.size) (hts : t.size < USize.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (hbody : Doc.body t o.read = t.extract r.bomBytes t.size)
    (hb : r.phase.isBom = false) (h : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  rcases Nat.lt_or_ge r.phase.rank 1 with h0 | h1
  · exact rank0_one f ht hpt ha hab hbody (Nat.lt_one_iff.1 h0) hb h hk
  · rcases Phase.rank_cases (p := r.phase) (by have := Phase.rank_le r.phase; omega) with ⟨esc, hp⟩ | ⟨sc, hp⟩ | ⟨sc, hp⟩
    · exact name_one f ht hi hpt hts ha hab hbody hp h hk
    · exact other_one f ht hi hpt hts ha hab hbody hp h hk
    · exact elem_one f ht hi hpt hts ha hab hbody hp h hk

/-! ## A byte order mark cut short -/

/-- **A byte order mark cut short**: a text that starts with `0xEF` but not with the byte order mark is refused by the
machine. -/
theorem bom_refuse {t : ByteArray} {p : ReadOptions} (h0 : 0 < t.size) (hEF : t[0] = 0xEF)
    (hn : t.extract 0 3 ≠ Internal.bom) : arun (Doc.body t p).data.toList (.value, []) = false := by
  have hb : Doc.body t p = t := by
    unfold Doc.body
    refine ite_eq_right_iff.2 fun hc => absurd ?_ hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  rw [hb, toList_head_cons h0, hEF]
  rfl

theorem bom_get {t : ByteArray} (h : t.extract 0 3 = Internal.bom) :
    ∃ h3 : 3 ≤ t.size, t[1] = 0xBB ∧ t[2] = 0xBF := by
  obtain ⟨rr, hr⟩ := Doc.extract_bom.1 h
  have hl : 3 ≤ t.size := by
    have := congrArg List.length hr
    simp only [Array.length_toList, ByteArray.size_data, List.length_append, byteOrderMark_eq] at this
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at this; omega
  refine ⟨hl, ?_, ?_⟩
  · rw [get_toList (by omega)]; simp only [hr, byteOrderMark_eq]; rfl
  · rw [get_toList (by omega)]; simp only [hr, byteOrderMark_eq]; rfl

theorem feed_size0 [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {r : ArrayReader} {piece : ByteArray} {acc : β}
    (h : piece.size = 0) : ∃ r', Id.run (feed f r piece acc) = .ok (.more r' acc) := by
  have hs : ¬ StartsBom r piece := fun hs => by have := hs.1; omega
  cases hm : r.options.read.limits.maxBytes with
  | none => rw [feed_none f hs hm, feedFrom_end f (by omega)]; exact ⟨_, rfl⟩
  | some n => rw [feed_fits f hs hm (by omega), feedFrom_end f (by omega)]; exact ⟨_, rfl⟩

/-- **The last byte, read by `feed`**: the machine refuses the body, or the body is over the limit. -/
theorem feed_one [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {r : ArrayReader} {ts : List (ByteArray × Tok α)} {w : ByteArray} {a : ByteArray} {acc : β} {e : ParseError}
    (ht : Trace o t r ts w) (hi : Inside t r.pos r) (hpt : r.pos < t.size) (hts : t.size < USize.size) (ha : a.size = 1)
    (hab : a[0]'(by omega) = t[r.pos]) (h : Id.run (feed f r a acc) = .error (.parse e)) (hk : Covered e.kind) :
    arun (Doc.body t o.read).data.toList (.value, []) = false ∨ ¬ Doc.SizeOk (Doc.body t o.read) o.read := by
  have hop := ht.options
  by_cases hsb : StartsBom r a
  · left
    rw [feed_bom f hsb] at h
    have h0 := startsBom_rank hsb
    have ha1 : (a.extract 0 1).size = 1 := by rw [ByteArray.size_extract]; omega
    have hab1 : (a.extract 0 1)[0]'(by omega) = a[0]'(by omega) := by
      simp only [ByteArray.getElem_extract, Nat.zero_add]
    rw [Id.run_bind, feedFrom_byte f (by omega) h0] at h
    have hs : ∃ e', stepByte r ((a.extract 0 1)[0]'(by omega)) (r.posIn (a.extract 0 1) r.pos r.pos) = .error e' := by
      revert h
      cases stepByte r ((a.extract 0 1)[0]'(by omega)) (r.posIn (a.extract 0 1) r.pos r.pos) with
      | error e' => intro _; exact ⟨e', rfl⟩
      | ok r' =>
        intro h
        simp only at h
        rw [feedFrom_end f (show ¬ 0 + 1 < (a.extract 0 1).size by omega)] at h
        simp only [Id.run_pure, andThen] at h
        obtain ⟨r'', hr''⟩ := feed_size0 f (r := (r'.leave (a.extract 0 1) r.pos)) (piece := a.extract 1 a.size) (acc := acc)
          (by rw [ByteArray.size_extract]; omega)
        rw [hr''] at h; cases h
    obtain ⟨e', hs⟩ := hs
    rw [hab1, hab] at hs
    obtain ⟨-, hsk, hc⟩ := hsb
    cases hph : r.phase with
    | bom rest =>
      obtain ⟨-, -, -, h0', hEF, h1'⟩ := ht.inBom rest hph
      obtain ⟨hpr, hr12⟩ := hi.bom rest hph
      refine bom_refuse h0' hEF fun heq => ?_
      obtain ⟨h3, hbb, hbf⟩ := bom_get heq
      unfold stepByte at hs
      rw [hph] at hs
      simp only at hs
      rcases hr12 with rfl | rfl
      · have : r.pos = 2 := by omega
        simp only [this, show (1 : Nat) ≠ 2 by decide, ↓reduceIte, hbf] at hs
        cases hs
      · have : r.pos = 1 := by omega
        simp only [this, ↓reduceIte, hbb] at hs
        cases hs
    | start =>
      rw [hph] at hc
      simp only [Phase.isBom, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, true_and] at hc
      obtain ⟨hp0, hEF⟩ := hc
      unfold stepByte at hs
      rw [hph] at hs
      have hEF' : t[r.pos] = 0xEF := by
        rw [← hab]; simpa [ha] using hEF
      have hEF0 : t[0]'(by omega) = 0xEF := by simpa [hp0] using hEF'
      simp only [hp0] at hs
      simp +decide only [isWs, hEF0, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_true, decide_false,
        Bool.false_and] at hs
      simp [hsk] at hs
    | _ => rw [hph] at hc; simp [Phase.isBom] at hc
  · -- no byte order mark is read
    have hb : r.phase.isBom = false := by
      cases hph : r.phase <;> simp only [Phase.isBom]
      rename_i rest
      obtain ⟨hsk, -⟩ := ht.inBom rest hph
      exact absurd ⟨by omega, hop ▸ hsk, by simp [hph, Phase.isBom]⟩ hsb
    have hst : r.phase = .start → r.pos = 0 → ¬ (o.read.skipBom = true ∧ ∃ h : 0 < t.size, t[0] = 0xEF) := by
      rintro hph hp0 ⟨hsk, h0, hEF⟩
      refine hsb ⟨by omega, hop ▸ hsk, ?_⟩
      have : a[0]? = some 0xEF := by
        rw [getElem?_pos a 0 (by omega), hab]; simp only [hp0]; rw [hEF]
      simp [hph, hp0, this]
    have hbody := body_of_trace ht hb hst
    have hfrom : Id.run (feedFrom f a r.pos 0 r acc) = .error (.parse e) →
        arun (Doc.body t o.read).data.toList (.value, []) = false ∨ ¬ Doc.SizeOk (Doc.body t o.read) o.read :=
      fun h => .inl (feedFrom_one f ht hi hpt hts ha hab hbody hb h hk)
    cases hm : r.options.read.limits.maxBytes with
    | none => rw [feed_none f hsb hm] at h; exact hfrom h
    | some n =>
      by_cases hle : a.size ≤ n + r.bomBytes - r.pos
      · rw [feed_fits f hsb hm hle] at h; exact hfrom h
      · right
        rintro ⟨-, hsz⟩
        have := hsz n (by rw [← hop]; exact hm)
        rw [hbody, ByteArray.size_extract] at this
        have := hi.bom_le; have := hi.mark_le
        omega

/-! ## The end of the text -/

theorem arun_append {A B : List UInt8} {q q1 : Q} (hA : afold A q = some q1) : arun (A ++ B) q = arun B q1 := by
  rw [arun, afold_append, hA, Option.bind_some]; rfl

/-- **Where `finish` refuses the text**, the machine refuses the body. -/
theorem finish_refuse [FromJson α] {β : Type} {o : StreamOptions} {t : ByteArray} {r : ArrayReader}
    {ts : List (ByteArray × Tok α)} {w : ByteArray} {acc : β} {e : ParseError} (ht : Trace o t r ts w)
    (hi : Inside t r.pos r) (hp : r.pos = t.size) (h : r.finish acc = .error (.parse e)) :
    arun (Doc.body t o.read).data.toList (.value, []) = false := by
  cases hbm : r.phase.isBom with
  | true =>
    obtain ⟨rest, hph⟩ : ∃ rest, r.phase = .bom rest := by
      cases hq : r.phase <;> simp_all [Phase.isBom]
    obtain ⟨-, -, -, h0', hEF, -⟩ := ht.inBom rest hph
    obtain ⟨hpr, hr12⟩ := hi.bom rest hph
    refine bom_refuse h0' hEF fun heq => ?_
    obtain ⟨h3, -⟩ := bom_get heq
    omega
  | false =>
  have hbody := body_of_trace ht hbm (fun _ hp0 hc => by
    obtain ⟨_, h0, _⟩ := hc; rw [hp0] at hp; rw [← hp] at h0; exact Nat.lt_irrefl 0 h0)
  rcases Nat.lt_or_ge r.phase.rank 1 with h0 | h1
  · have h0 : r.phase.rank = 0 := by omega
    refine rank0_finish ht h0 hbm hp hbody fun ha => ?_
    unfold ArrayReader.finish at h
    rw [ha] at h
    simp only at h
    split at h
    · split at h <;> cases h
    · cases h
  · have h1 : r.phase.rank = 1 := by have := Phase.rank_le r.phase; omega
    rw [body_split_rank1 ht hi h1 hbody, List.drop_eq_nil_of_le (by simp only [Array.length_toList, ByteArray.size_data]; omega),
      List.append_nil]
    obtain ⟨qs, hA, hq⟩ := trace_q_rank1 ht h1
    rw [arun_append hA]
    obtain ⟨hbuf, -, hlt, -⟩ := hi.buf h1
    have hw : ∀ h : 0 < r.buf.size, isWs r.buf[0] = false := fun h => by obtain ⟨_, h'⟩ := ht.first h1; exact h'
    unfold PhaseQ at hq
    rcases Phase.rank_cases h1 with ⟨esc, hph⟩ | ⟨sc, hph⟩ | ⟨sc, hph⟩ <;> rw [hph] at hq
    · obtain ⟨c, rfl, hcn⟩ := hq
      have hx := ht.nameOf esc hph
      obtain ⟨h0, h22⟩ := name_head hx
      obtain ⟨_, hl, hm, -⟩ := scanOf_list hx
      rw [hl]; rw [h22] at hm ⊢
      exact name_finish hcn hm
    · subst hq
      obtain ⟨h0, hl, hm, -⟩ := scanOf_list (ht.scanOf sc (.inr hph))
      rw [hl]
      exact value_finish (by simp) (.inl rfl) (hw h0) (fun h => by cases h) hm
    · obtain ⟨c, rfl, hcv⟩ := hq
      obtain ⟨h0, hl, hm, -⟩ := scanOf_list (ht.scanOf sc (.inl hph))
      rw [hl]
      exact value_finish (by simp) hcv (hw h0) (fun _ => elem_head ht hph h0) hm

/-! ## One piece -/

theorem feed_prefix_error [FromJson α] {β : Type} (f : β → α → Id (ForInStep β)) {o : StreamOptions} {t : ByteArray}
    {acc0 : β} (hts : t.size < USize.size) {k : Nat} (hk : k ≤ t.size) {x : Except StreamError (Fed β)}
    (hx : Id.run (feed f (start o) (t.extract 0 k) acc0) = x) (hne : ∀ r acc, x ≠ .ok (.more r acc)) :
    Id.run (feed f (start o) t acc0) = x := by
  have e := feed_append f (T := ByteArray.empty) (a := t.extract 0 k) (b := t.extract k t.size) (r := start o) acc0
    (by rw [ByteArray.empty_append, extract_whole t hk]; exact hts) (ready_start o) (fun h => by cases h)
  rw [extract_whole t hk] at e
  rw [e, Id.run_bind, hx]
  rcases x with e' | ⟨r', acc'⟩ | ⟨acc', n⟩
  · rfl
  · exact absurd rfl (hne r' acc')
  · rfl

/-- **One piece**: where the reader refuses the text in one piece with a covered kind, `Doc.parseBytes` does not accept it. -/
theorem errors_one [FromJson α] {o : StreamOptions} {t : ByteArray} (hts : t.size < USize.size) {e : ParseError}
    (h : ArrayReader.read α [t] o = .error (.parse e)) (hk : Covered e.kind) {d : Doc}
    (hd : Doc.parseBytes t o.read = .ok d) : False := by
  obtain ⟨hrun, hsize⟩ := doc_run hd
  let f : Array α → α → Id (ForInStep (Array α)) := fun xs x => pure (.yield (xs.push x))
  have hF : Id.run (foldPieces f (start o) #[] [t]) = .error (.parse e) := by
    unfold ArrayReader.read at h
    revert h
    generalize Id.run (foldPieces f (start o) #[] [t]) = y
    rcases y with e' | ⟨_, _, _⟩ | ⟨_, _⟩
    · intro h; cases h; rfl
    · intro h; cases h
    · intro h; cases h
  rw [foldPieces_one] at hF
  revert hF
  cases hfe : Id.run (feed f (start o) t #[]) with
  | ok y =>
    cases y with
    | stopped => intro h; cases h
    | more r acc =>
      intro hfin
      have hO := outcome_prefix (o := o) f #[] hts (Nat.le_refl t.size)
      rw [ByteArray.extract_zero_size, hfe] at hO
      obtain ⟨hp, hi, ts, w, ht, -⟩ := hO
      rw [finish_refuse ht (hp ▸ hi) hp hfin] at hrun
      cases hrun
  | error e' =>
    intro he; cases he
    -- the shortest prefix that is refused
    have hN : t.size ≤ t.size ∧ ∃ e'', Id.run (feed f (start o) (t.extract 0 t.size) #[]) = .error e'' :=
      ⟨Nat.le_refl _, _, by rw [ByteArray.extract_zero_size]; exact hfe⟩
    obtain ⟨K, -, ⟨hK, e'', hRK⟩, hmin⟩ := exists_min (fun k => k ≤ t.size ∧
      ∃ e'', Id.run (feed f (start o) (t.extract 0 k) #[]) = .error e'') _ hN
    have he'' : e'' = .parse e := by
      have := feed_prefix_error f hts hK hRK (fun _ _ h => by cases h)
      rw [hfe] at this; cases this; rfl
    subst he''
    have hK0 : 0 < K := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      obtain ⟨r', hr'⟩ := feed_size0 f (r := start o) (piece := t.extract 0 0) (acc := #[]) (by simp)
      rw [hRK] at hr'; cases hr'
    have hO1 := outcome_prefix (o := o) f #[] hts (k := K - 1) (by omega)
    revert hO1
    cases hR1 : Id.run (feed f (start o) (t.extract 0 (K - 1)) #[]) with
    | error e1 => intro _; exact hmin (K - 1) (by omega) ⟨by omega, e1, hR1⟩
    | ok y =>
    cases y with
    | stopped a1 n1 =>
      intro _
      have := feed_prefix_error f hts (k := K - 1) (by omega) hR1 (fun _ _ h => by cases h)
      rw [hfe] at this; cases this
    | more r1 acc1 =>
    intro hO1
    obtain ⟨hp1, hi1, ts1, w1, ht1, -⟩ := hO1
    have hb : (t.extract (K - 1) K).size = 1 := by rw [ByteArray.size_extract]; omega
    have hlast : Id.run (feed f r1 (t.extract (K - 1) K) acc1) = .error (.parse e) := by
      have e2 := feed_append f (T := ByteArray.empty) (a := t.extract 0 (K - 1)) (b := t.extract (K - 1) K)
        (r := start o) #[] (by rw [ByteArray.empty_append, extract_split t (Nat.zero_le _) (by omega),
          ByteArray.size_extract]; omega) (ready_start o) (fun h => by cases h)
      rw [extract_split t (Nat.zero_le _) (by omega)] at e2
      have e3 := congrArg Id.run e2
      rw [hRK, Id.run_bind, hR1] at e3
      exact e3.symm
    have hab : (t.extract (K - 1) K)[0]'(by omega) = t[r1.pos]'(by omega) := by
      simp only [ByteArray.getElem_extract, Nat.add_zero, hp1]
    rcases feed_one f ht1 (hp1 ▸ hi1) (by omega) hts hb hab hlast hk with h1 | h1
    · rw [h1] at hrun; cases hrun
    · exact h1 hsize

end JsonLib.StreamErrors
