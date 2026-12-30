/-
# One array, element by element: the array in a member, in the document

Where `read` reads one piece `t` with the array as the value of the member `nm` (`ArrayReader.read α [t] o = .ok (xs, others)`,
`o.target = .member nm`), the document that `Doc.parseBytes` reads from `t` has an object at the root; among all its members
(`allMembers?`) exactly one has the name `nm`, as `str?` reads it, and its value is an array whose elements give, read by
`fromBytes?` with the options of the elements, the values returned (`read_member_decode`).

The names: the root says the object that `object_text` puts together from the members that the reader read, so that each
name of the document says the code units that the reader read as its string, and `str?` gives that string
(`str?_of_name`, with `stringTreatment_of` for the treatment of lone surrogates). Only the member of the target has the name
`nm` (`name_ne`, from `Fits`). The value: the node of the member is found through the machine. `run_name` reads a name as
the machine reads the same bytes alone as a string (`nameState`, `runPiece_nameState`): the flag of a name changes only
where the string ends, which leads to `:`; `run_member` and `run_members` read the members of an object, given in the text
by `MembersIn`, as `run_elems` reads the elements of an array, and `object_index` reads off the index. At the root,
`root_members` gives the slots of the members (`placedSlots`), as `allMembers?` finds them (`memberStarts_slots`, with
`node_placed` for the size of each value), the state of the machine just before each value, from which `elems_placed` places
the elements of the array, and the source of each value. `members_bytes` puts the members that the reader read into the
bytes, and `target_doc` makes the array of the target, from its `[`, the text of a document, as `node_placed` asks.
`member_setup` puts these together, for the array here and for the other members (`StreamOthers.lean`).
-/
module

public import JsonLibVerif.StreamAccept

public section

namespace JsonLib.StreamMember
open Internal Internal.Machine

/-! ## A name, read as a string -/

/-- The state of the machine on a name, from the state on the same bytes read alone as a value: where the value alone is
still to begin, the name is (`c0`, `.name` or `.nameOrClose`); the string is read with the flag of a name; and where the
string alone has ended, the name is followed by `:`. -/
@[expose] def nameState (c0 : Control) (s : State) : State :=
  ⟨match s.control with
    | .value => c0
    | .string _ e ss => .string true e ss
    | .after => .colon
    | c => c, s.index, s.stack⟩

/-- The machine alone on the bytes `x` of a name, up to `j`: white space so far, or in the string, or after it. -/
@[expose] def OnString (x : ByteArray) (j : Nat) (s : State) : Prop :=
  s.stack = .nil ∧ ((s.control = .value ∧ s.index = #[] ∧ ∀ l (h : l < x.size), l < j → isWs x[l] = true) ∨
    (s.control = .after ∧ s.index.size = 2) ∨ (∃ e ss, s.control = .string false e ss) ∧ s.index.size = 1)

/-- The first byte of `x` that is not white space is `"`. -/
@[expose] def Lead (x : ByteArray) : Prop :=
  ∀ j (h : j < x.size), isWs x[j] = false → (∀ l (h' : l < x.size), l < j → isWs x[l] = true) → x[j] = 0x22

theorem stepString_nameState (c0 : Control) {i : Nat} {b : UInt8} {e : Bool} {ss : StringState} {t : Array Nat} {s' : State}
    (h : stepString i b false e ss t .nil = .ok s') :
    (s'.stack = .nil ∧ ((s'.control = .after ∧ s'.index.size = t.size + 1) ∨
      (∃ e' ss', s'.control = .string false e' ss') ∧ s'.index = t)) ∧
      stepString i b true e ss t .nil = .ok (nameState c0 s') := by
  cases ss with
  | plain =>
    simp only [stepString] at h ⊢
    split at h
    · cases h; exact ⟨⟨rfl, .inl ⟨rfl, Array.size_push ..⟩⟩, by simp_all [nameState]⟩
    · split at h
      · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
      · split at h
        · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
        · split at h
          · cases h
          · split at h
            · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
            · cases h
  | escape =>
    simp only [stepString] at h ⊢
    split at h
    · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
    · split at h
      · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
      · cases h
  | hex n =>
    simp only [stepString] at h ⊢
    split at h
    · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
    · cases h
  | utf8 n lo hi =>
    simp only [stepString] at h ⊢
    split at h
    · cases h; exact ⟨⟨rfl, .inr ⟨⟨_, _, rfl⟩, rfl⟩⟩, by simp_all [nameState]⟩
    · cases h

theorem step_nameState {x : ByteArray} {j : Nat} {s s' : State} {c0 : Control} (hc0 : c0 = .name ∨ c0 = .nameOrClose)
    (hL : Lead x) (hj : j < x.size) (hI : OnString x j s) (h : step j x[j] s = .ok s') :
    OnString x (j + 1) s' ∧ step j x[j] (nameState c0 s) = .ok (nameState c0 s') := by
  obtain ⟨c, t, st⟩ := s
  obtain ⟨hst, hI⟩ := hI
  simp only at hst hI
  subst hst
  rcases hI with ⟨rfl, rfl, hw⟩ | ⟨rfl, h2⟩ | ⟨⟨e, ss, rfl⟩, h1⟩
  · by_cases hb : isWs x[j] = true
    · simp only [step, hb, ite_true, Except.ok.injEq] at h
      subst h
      refine ⟨⟨rfl, .inl ⟨rfl, rfl, fun l hl hlj => ?_⟩⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hlj with hlj | rfl
        · exact hw l hl hlj
        · exact hb
      · rcases hc0 with rfl | rfl <;> simp only [nameState, step, hb, ite_true]
    · have hq := hL j hj (by simpa using hb) fun l hl hlj => hw l hl hlj
      have h34 : isWs 0x22 = false := by decide
      simp only [step, hq, h34, stepValue, Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at h
      subst h
      refine ⟨⟨rfl, .inr (.inr ⟨⟨_, _, rfl⟩, rfl⟩)⟩, ?_⟩
      rcases hc0 with rfl | rfl <;> simp only [nameState, step, hq, h34, Bool.false_eq_true, ite_false, ite_true] <;> rfl
  · simp only [step, stepAfter] at h
    split at h
    · next hb =>
      cases h
      exact ⟨⟨rfl, .inr (.inl ⟨rfl, h2⟩)⟩, by simp only [nameState, step, hb, ite_true]⟩
    · cases h
  · simp only [step] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := stepString_nameState c0 h
    refine ⟨⟨h3, .inr ?_⟩, h5⟩
    rcases h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact .inl ⟨h6, by rw [h7, h1]⟩
    · exact .inr ⟨h6, by rw [h7, h1]⟩

theorem runPiece_nameState {x : ByteArray} {c0 : Control} (hc0 : c0 = .name ∨ c0 = .nameOrClose) (hL : Lead x) {j : Nat}
    {s s' : State} (hI : OnString x j s) (h : runPiece x 0 j s = .ok s') :
    OnString x x.size s' ∧ runPiece x 0 j (nameState c0 s) = .ok (nameState c0 s') := by
  fun_induction runPiece x 0 j s with
  | case1 j s hj s1 hs ih =>
    rw [Nat.zero_add] at hs
    obtain ⟨h1, h2⟩ := step_nameState hc0 hL hj hI hs
    obtain ⟨h3, h4⟩ := ih h1 h
    refine ⟨h3, ?_⟩
    rw [runPiece, dite_eq_left_of_eq_true (eq_true hj), Nat.zero_add, h2]
    exact h4
  | case2 => cases h
  | case3 j s hj =>
    cases h
    refine ⟨?_, by rw [runPiece, dite_eq_right_of_eq_false (eq_false hj)]⟩
    obtain ⟨h1, h2⟩ := hI
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h3, h4, h5⟩ | h2 | h2
    · exact .inl ⟨h3, h4, fun l hl _ => h5 l hl (by omega)⟩
    · exact .inr (.inl h2)
    · exact .inr (.inr h2)

theorem wf_nameState {c0 : Control} (hc0 : c0 = .name ∨ c0 = .nameOrClose) : Wf ⟨c0, #[], .nil⟩ := by
  rcases hc0 with rfl | rfl <;> exact ⟨rfl, trivial, trivial⟩

/-- **A name inside a text**: where the machine accepts the bytes `x` alone, with a string as the first that is not white
space, it reads them inside a text, where a name is expected, as a name: it goes on after them, expecting `:`, with the index of
`x` alone, shifted, behind `T`. -/
theorem run_name {a : ByteArray} {N : Nat} {x : ByteArray} (hx : BytesAt a N x) {tx : Array Nat}
    (hr : run x 0 .init = .ok tx) (hL : Lead x) {c0 : Control} (hc0 : c0 = .name ∨ c0 = .nameOrClose) (T : Array Nat)
    (S : Stack) : tx.size = 2 ∧ run a N ⟨c0, T, S⟩ = run a (N + x.size) ⟨.colon, T ++ shiftIdx N T.size tx, S⟩ := by
  obtain ⟨A, R, rfl, rfl⟩ := hx
  rw [run_eq_runPiece x .init (Nat.zero_le _)] at hr
  split at hr
  · next s hs =>
    split at hr
    · next t' hf =>
      cases hr
      obtain ⟨hI, hn⟩ := runPiece_nameState hc0 hL (s := .init)
        ⟨rfl, .inl ⟨rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩⟩ hs
      obtain ⟨c, t, st⟩ := s
      obtain ⟨hst, hI⟩ := hI
      simp only at hst hI
      subst hst
      obtain ⟨rfl, h2⟩ : c = .after ∧ t.size = 2 := by
        rcases hI with ⟨rfl, _, _⟩ | ⟨h1, h2⟩ | ⟨⟨e, ss, rfl⟩, _⟩
        · simp only [finish, reduceCtorEq] at hf
        · exact ⟨h1, h2⟩
        · simp only [finish, reduceCtorEq] at hf
      simp only [finish, Except.ok.injEq] at hf
      subst hf
      have hl := (runPiece_lift A.size T S (wf_nameState hc0)
        (show runPiece x 0 0 ⟨c0, #[], .nil⟩ = .ok ⟨.colon, t, .nil⟩ from hn)).2
      simp only [lift, shiftIdx_empty, Array.append_empty, liftStack] at hl
      have e := runPiece_eq A x R 0 ⟨c0, T, S⟩ (Nat.zero_le _)
      rw [Nat.add_zero, hl] at e
      exact ⟨h2, by rw [e, ByteArray.size_append]⟩
    · cases hr
  · cases hr

/-- White space changes nothing where the machine expects a name, a name or the end of an object, or `:`. -/
theorem run_ws_name {a : ByteArray} {i j : Nat} (h : Blank a i j) {c : Control}
    (hc : c = .name ∨ c = .nameOrClose ∨ c = .colon) (T : Array Nat) (S : Stack) : run a i ⟨c, T, S⟩ = run a j ⟨c, T, S⟩ := by
  obtain ⟨hij, hw⟩ := h
  induction hn : j - i generalizing i with
  | zero => rw [show i = j by omega]
  | succ n ih =>
    obtain ⟨hk, hb⟩ := hw i (Nat.le_refl _) (by omega)
    have e : step i a[i] ⟨c, T, S⟩ = .ok ⟨c, T, S⟩ := by
      rcases hc with rfl | rfl | rfl <;> simp only [step, hb, ite_true]
    rw [run_lt hk, e]
    exact ih (by omega) (fun k h1 h2 => hw k (by omega) h2) (by omega)

/-- A member of an object in a text: from `i`, white space, the name `m.1.2` at `m.1.1`, white space, `:`, white space, the value
`m.2.2` at `m.2.1`, and white space up to `q`. -/
@[expose] def MemberAt (a : ByteArray) (i : Nat) (m : (Nat × ByteArray) × (Nat × ByteArray)) (q : Nat) : Prop :=
  ∃ c, Blank a i m.1.1 ∧ BytesAt a m.1.1 m.1.2 ∧ Blank a (m.1.1 + m.1.2.size) c ∧ a[c]? = some 0x3A ∧ Blank a (c + 1) m.2.1 ∧
    BytesAt a m.2.1 m.2.2 ∧ Blank a (m.2.1 + m.2.2.size) q

/-- From `i` on, `a` has the members `ms` of an object, separated by commas, and then the `}` that closes it, just before `E`. -/
inductive MembersIn (a : ByteArray) : Nat → List ((Nat × ByteArray) × (Nat × ByteArray)) → Nat → Prop
  | last {i q : Nat} {m : (Nat × ByteArray) × (Nat × ByteArray)} (h : MemberAt a i m q) (h' : a[q]? = some 0x7D) :
      MembersIn a i [m] (q + 1)
  | cons {i q E : Nat} {m : (Nat × ByteArray) × (Nat × ByteArray)} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))}
      (h : MemberAt a i m q) (h' : a[q]? = some 0x2C) (hs : MembersIn a (q + 1) ms E) : MembersIn a i (m :: ms) E

theorem MembersIn.bytesAt {a : ByteArray} {i E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))}
    (h : MembersIn a i ms E) : ∀ m ∈ ms, BytesAt a m.1.1 m.1.2 ∧ BytesAt a m.2.1 m.2.2 := by
  induction h with
  | last h _ =>
    intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    obtain ⟨_, _, h2, _, _, _, h6, _⟩ := h
    exact ⟨h2, h6⟩
  | cons h _ _ ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨_, _, h2, _, _, _, h6, _⟩ := h
      exact ⟨h2, h6⟩
    · exact ih m hm

/-- The names and values of the members, in their order. -/
@[expose] def parts (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) : List (Nat × ByteArray) :=
  ms.flatMap fun m => [m.1, m.2]

/-- What the machine needs of a member: it accepts the name alone, a string after white space, and the value alone. -/
@[expose] def PartOk (m : (Nat × ByteArray) × (Nat × ByteArray)) : Prop :=
  (∃ t, run m.1.2 0 .init = .ok t) ∧ Lead m.1.2 ∧ ∃ t, run m.2.2 0 .init = .ok t

theorem alone_name {m : (Nat × ByteArray) × (Nat × ByteArray)} (hm : PartOk m) : (alone m.1.2).size = 2 := by
  obtain ⟨⟨t, ht⟩, hL, -⟩ := hm
  rw [alone_eq ht]
  exact (run_name (a := ByteArray.empty ++ m.1.2 ++ ByteArray.empty) ⟨_, _, rfl, rfl⟩ ht hL (.inl rfl) #[] .nil).1

/-- **A member up to its value**: the machine reads the name of the member, `:` and the white space around them, and expects
the value, with the index of the name behind `T`. -/
theorem run_member_value {a : ByteArray} {i q : Nat} {m : (Nat × ByteArray) × (Nat × ByteArray)} (h : MemberAt a i m q)
    (hm : PartOk m) {c : Control} (hc : c = .name ∨ c = .nameOrClose) (T : Array Nat) (S : Stack) :
    run a i ⟨c, T, S⟩ = run a m.2.1 ⟨.value, placed T [m.1], S⟩ := by
  obtain ⟨k, h1, h2, h3, h4, h5, -, -⟩ := h
  obtain ⟨⟨t, ht⟩, hL, -⟩ := hm
  have hk : k < a.size := Nat.lt_of_not_le fun h => by rw [getElem?_neg a k (by omega)] at h4; cases h4
  have hb : a[k] = 0x3A := by rw [getElem?_pos a k hk] at h4; exact Option.some.inj h4
  rw [run_ws_name h1 (by rcases hc with rfl | rfl <;> simp) T S, (run_name h2 ht hL hc T S).2,
    run_ws_name h3 (.inr (.inr rfl)), run_lt hk, hb]
  simp only [step, show isWs 0x3A = false by decide, Bool.false_eq_true, ite_false, ite_true]
  rw [run_ws h5.1 h5.2 (.inl rfl), placed, placed, alone_eq ht]

theorem stepAfter_obj {b : UInt8} (hb : b = 0x2C ∨ b = 0x7D) (T : Array Nat) (o : Nat) (S : Stack) :
    stepAfter b T (.object o S) = .ok (if b = 0x2C then ⟨.name, T, .object o S⟩ else close o T S) := by
  rcases hb with rfl | rfl <;> rfl

/-- **A value in an object**: from its first byte, the machine reads the value `y` and the white space after it, and goes on
after the comma or the `}` that follows, with the index of `y`, shifted, behind `T`. -/
theorem run_mvalue {a : ByteArray} {V q : Nat} {y : ByteArray} (hy : BytesAt a V y) (hr : ∃ t, run y 0 .init = .ok t)
    (hq : Blank a (V + y.size) q) {b : UInt8} (hb : a[q]? = some b) (hb' : b = 0x2C ∨ b = 0x7D) (T : Array Nat) (o : Nat)
    (S : Stack) :
    run a V ⟨.value, T, .object o S⟩ = run a (q + 1) (if b = 0x2C then ⟨.name, placed T [(V, y)], .object o S⟩
      else close o (placed T [(V, y)]) S) := by
  obtain ⟨A, R, rfl, rfl⟩ := hy
  obtain ⟨t, ht⟩ := hr
  simp only [placed]
  rw [alone_eq ht]
  have hq1 : q < (A ++ y ++ R).size := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [getElem?_neg (A ++ y ++ R) q (by omega)] at hb
    cases hb
  have hb2 : (A ++ y ++ R)[q] = b := by rw [getElem?_pos (A ++ y ++ R) q hq1] at hb; exact Option.some.inj hb
  have hR : R[0]? = (A ++ y ++ R)[A.size + y.size]? := by
    have := hq.1
    rw [getElem?_pos (A ++ y ++ R) (A.size + y.size) (by omega)]
    have h0 : 0 < R.size := by simp only [ByteArray.size_append] at hq1; omega
    rw [getElem?_pos R 0 h0, ByteArray.getElem_append_right (by simp only [ByteArray.size_append]; omega)]
    simp only [ByteArray.size_append, Nat.sub_self]
  by_cases he : q = A.size + y.size
  · subst he
    rw [hb] at hR
    rw [run_append T (.object o S) ht (.inl rfl) (.inr (by rcases hb' with rfl | rfl <;> simp)) hR, stepAfter_obj hb']
  · obtain ⟨h0, hw0⟩ := hq.2 (A.size + y.size) (Nat.le_refl _) (by have := hq.1; omega)
    rw [getElem?_pos (A ++ y ++ R) _ h0] at hR
    rw [run_append T (.object o S) ht (.inl rfl) (.inl hw0) hR]
    simp only [stepAfter, hw0, ite_true]
    rw [run_ws (j := q) (by have := hq.1; omega) (fun k h1 h2 => hq.2 k (by omega) h2) (.inr (.inr rfl)), run_lt hq1, hb2]
    simp only [step]
    rw [stepAfter_obj hb']

/-- **A member**: the machine reads the member and goes on after the comma or the `}` after it. -/
theorem run_member {a : ByteArray} {i q : Nat} {m : (Nat × ByteArray) × (Nat × ByteArray)} (h : MemberAt a i m q)
    (hm : PartOk m) {b : UInt8} (hb : a[q]? = some b) (hb' : b = 0x2C ∨ b = 0x7D) {c : Control}
    (hc : c = .name ∨ c = .nameOrClose) (T : Array Nat) (o : Nat) (S : Stack) :
    run a i ⟨c, T, .object o S⟩ = run a (q + 1) (if b = 0x2C then ⟨.name, placed T [m.1, m.2], .object o S⟩
      else close o (placed T [m.1, m.2]) S) := by
  rw [run_member_value h hm hc]
  obtain ⟨k, -, -, -, -, -, h6, h7⟩ := h
  rw [run_mvalue h6 hm.2.2 h7 hb hb', ← placed_append]
  rfl

/-- **The members of an object**, from the byte after `{`: the machine reads them, and goes on after the `}` with the object
closed. -/
theorem run_members {a : ByteArray} {i E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))} (h : MembersIn a i ms E)
    (hr : ∀ m ∈ ms, PartOk m) {c : Control} (hc : c = .name ∨ c = .nameOrClose) (T : Array Nat) (o : Nat) (S : Stack) :
    run a i ⟨c, T, .object o S⟩ = run a E (close o (placed T (parts ms)) S) := by
  induction h generalizing c T with
  | last h1 h2 =>
    rw [run_member h1 (hr _ (List.mem_singleton_self _)) h2 (.inr rfl) hc]
    rfl
  | cons h1 h2 _ ih =>
    rw [run_member h1 (hr _ List.mem_cons_self) h2 (.inl rfl) hc]
    simp only [ite_true]
    rw [ih (fun m hm => hr m (List.mem_cons_of_mem _ hm)) (.inl rfl)]
    simp only [parts, List.flatMap_cons, placed_append]

theorem parts_take_value (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) {k : Nat} (hk : k < ms.length) :
    parts (ms.take k) ++ [ms[k].1] = (parts ms).take (2 * k + 1) := by
  induction ms generalizing k with
  | nil => cases hk
  | cons m ms ih =>
    cases k with
    | zero => simp [parts]
    | succ k =>
      have := ih (k := k) (by simpa using hk)
      simp only [parts, List.take_succ_cons, List.flatMap_cons, List.getElem_cons_succ] at this ⊢
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.append_assoc, this]
      simp

/-- **A member's value, from the beginning of the members**: the machine reaches the value of the member `k` with the index of
the names and values before it, and of its name, behind `T`. -/
theorem run_members_at {a : ByteArray} {i E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))}
    (h : MembersIn a i ms E) (hr : ∀ m ∈ ms, PartOk m) {c : Control} (hc : c = .name ∨ c = .nameOrClose) (T : Array Nat)
    (o : Nat) (S : Stack) : ∀ k (hk : k < ms.length),
      run a i ⟨c, T, .object o S⟩ = run a ms[k].2.1 ⟨.value, placed T (parts (ms.take k) ++ [ms[k].1]), .object o S⟩ := by
  induction h generalizing c T with
  | last h1 h2 =>
    intro k hk
    cases (show k = 0 by simpa using hk)
    rw [run_member_value h1 (hr _ (List.mem_singleton_self _)) hc]
    rfl
  | cons h1 h2 _ ih =>
    intro k hk
    cases k with
    | zero =>
      rw [run_member_value h1 (hr _ List.mem_cons_self) hc]
      rfl
    | succ k =>
      rw [run_member h1 (hr _ List.mem_cons_self) h2 (.inl rfl) hc]
      simp only [ite_true]
      rw [ih (fun m hm => hr m (List.mem_cons_of_mem _ hm)) (.inl rfl) _ k (by simpa using hk)]
      simp only [List.take_succ_cons, List.getElem_cons_succ, parts, List.flatMap_cons, placed_append]

theorem getElem_parts_value (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) {k : Nat} (hk : k < ms.length)
    (h : 2 * k + 1 < (parts ms).length) : (parts ms)[2 * k + 1] = ms[k].2 := by
  induction ms generalizing k with
  | nil => cases hk
  | cons m ms ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have e : parts (m :: ms) = m.1 :: m.2 :: parts ms := rfl
      simp only [e, show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, List.getElem_cons_succ, List.getElem_cons_succ]
      exact ih (k := k) (by simpa using hk) _

theorem length_parts (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) : (parts ms).length = 2 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have e : parts (m :: ms) = m.1 :: m.2 :: parts ms := rfl
    rw [e, List.length_cons, List.length_cons, ih, List.length_cons]; omega

theorem run_open_object {a : ByteArray} {P : Nat} (h0 : a[P]? = some 0x7B) {c : Control} (hc : c = .value ∨ c = .valueOrClose)
    (T : Array Nat) (S : Stack) :
    run a P ⟨c, T, S⟩ = run a (P + 1) ⟨.nameOrClose, (T.push (8 * P + kObject)).push 0, .object T.size S⟩ := by
  have hP : P < a.size := Nat.lt_of_not_le fun h => by rw [getElem?_neg a P (by omega)] at h0; cases h0
  have hb : a[P] = 0x7B := by rw [getElem?_pos a P hP] at h0; exact Option.some.inj h0
  rw [run_lt hP, hb]
  rcases hc with rfl | rfl <;> rfl

/-- **The index of an object**: in the index that the machine gives for the whole text, the object has its entry at `T.size`,
with the second number the size of the index after its members, and each name and value `k` has, from the size of the index
before it on, its index alone, shifted. -/
theorem object_index {a : ByteArray} {P E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))}
    (h0 : a[P]? = some 0x7B) (h : MembersIn a (P + 1) ms E) (hr : ∀ m ∈ ms, PartOk m) {c : Control}
    (hc : c = .value ∨ c = .valueOrClose) {T : Array Nat} {S : Stack} (hS : StackOk T S) {u : Array Nat}
    (hu : run a P ⟨c, T, S⟩ = .ok u) :
    u[T.size]? = some (8 * P + kObject) ∧ u[T.size + 1]? = some (placed ((T.push (8 * P + kObject)).push 0) (parts ms)).size ∧
      ∀ k (hk : k < (parts ms).length) j, j < (alone (parts ms)[k].2).size →
        u[(placed ((T.push (8 * P + kObject)).push 0) ((parts ms).take k)).size + j]? = some (shiftAt (parts ms)[k].1
          (placed ((T.push (8 * P + kObject)).push 0) ((parts ms).take k)).size (alone (parts ms)[k].2) j) := by
  rw [run_open_object h0 hc, run_members h hr (.inr rfl)] at hu
  generalize hT2 : (T.push (8 * P + kObject)).push 0 = T2 at hu ⊢
  have s2 : T2.size = T.size + 2 := by rw [← hT2]; simp only [Array.size_push]
  have hle := size_placed_le T2 (parts ms)
  have keep : ∀ j v, T.size ≤ j → j ≠ T.size + 1 → (placed T2 (parts ms))[j]? = some v → u[j]? = some v := by
    intro j v h1 h2 h3
    have hj : j < (placed T2 (parts ms)).size := by
      rcases Nat.lt_or_ge j (placed T2 (parts ms)).size with h | h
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
  · have := size_placed_le T2 ((parts ms).take k)
    exact keep _ _ (by omega) (by omega) (getElem?_placed_element T2 hk hj)

/-- The slots of the names of the members `ms`, where the index before them is `V`. -/
@[expose] def placedSlots (V : Array Nat) : List ((Nat × ByteArray) × (Nat × ByteArray)) → List Nat
  | [] => []
  | m :: ms => V.size / 2 :: placedSlots (placed V [m.1, m.2]) ms

theorem length_placedSlots : ∀ (V : Array Nat) (ms : List ((Nat × ByteArray) × (Nat × ByteArray))),
    (placedSlots V ms).length = ms.length
  | _, [] => rfl
  | V, m :: ms => by rw [placedSlots, List.length_cons, length_placedSlots, List.length_cons]

theorem getElem_placedSlots : ∀ (V : Array Nat) (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) (k : Nat)
    (hk : k < (placedSlots V ms).length), (placedSlots V ms)[k] = (placed V (parts (ms.take k))).size / 2
  | _, [], _, hk => by simp [placedSlots] at hk
  | V, m :: ms, 0, _ => rfl
  | V, m :: ms, k + 1, hk => by
    simp only [placedSlots, List.getElem_cons_succ, List.take_succ_cons, parts, List.flatMap_cons, placed_append]
    exact getElem_placedSlots _ ms k _

theorem memberStarts_slots {t : Array Nat} : ∀ {V : Array Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))},
    V.size % 2 = 0 → (∀ k (hk : k < ms.length), (placed V (parts (ms.take k))).size / 2 < t.size ∧
      (alone ms[k].1.2).size = 2 ∧ sizeAt t ((placed V (parts (ms.take k))).size / 2 + 1) = (alone ms[k].2.2).size / 2 ∧
        (alone ms[k].2.2).size % 2 = 0) →
    memberStarts t (V.size / 2) ((placed V (parts ms)).size / 2) = placedSlots V ms
  | V, [], _, _ => memberStarts_end
  | V, m :: ms, hV, H => by
    obtain ⟨h1, h2, h3, h4⟩ := H 0 (by simp)
    simp only [List.take_zero, parts, List.flatMap_nil, placed, List.getElem_cons_zero] at h1 h2 h3 h4
    have hs : (placed V [m.1, m.2]).size = V.size + 2 + (alone m.2.2).size := by
      simp only [placed, Array.size_append, size_shiftIdx, h2]
    have hV' : (placed V [m.1, m.2]).size % 2 = 0 := by omega
    have hle := size_placed_le (placed V [m.1, m.2]) (parts ms)
    have ha : after t (V.size / 2 + 1) = (placed V [m.1, m.2]).size / 2 := by rw [after, h3, hs]; omega
    have e : parts (m :: ms) = [m.1, m.2] ++ parts ms := rfl
    rw [memberStarts, e, placed_append, ite_eq_left (by omega), dite_eq_left ⟨by rw [ha]; omega, h1⟩, ha,
      memberStarts_slots hV' fun k hk => ?_, placedSlots]
    have := H (k + 1) (by simp only [List.length_cons]; omega)
    simpa only [List.take_succ_cons, parts, List.flatMap_cons, placed_append, List.getElem_cons_succ] using this

/-- **The members of an object at the root**: where the text of the document is white space, then an object whose names are
each accepted alone, strings after white space, and whose values are each, alone, the text of a document without white space
around it, the root has the members at the slots of `placedSlots`; the machine reaches the value of each member with the
index of the names and values before it, and of its name; and the value of each member, at the slot after that of its name,
has the bytes of the value as its source. -/
theorem root_members {d : Doc} {P E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))} (hw : Blank d.bytes 0 P)
    (h0 : d.bytes[P]? = some 0x7B) (h : MembersIn d.bytes (P + 1) ms E) (hr : ∀ m ∈ ms, PartOk m)
    (hd : ∀ m ∈ ms, ∃ d' : Doc, d'.bytes = m.2.2 ∧ Bare m.2.2) :
    d.root.allMembers? = .ok ((placedSlots #[8 * P + kObject, 0] ms).map fun p =>
        ((node d p, node d (p + 1)) : d.Node × d.Node)).toArray ∧
      (∀ k (hk : k < ms.length), run d.bytes ms[k].2.1
        ⟨.value, placed #[8 * P + kObject, 0] (parts (ms.take k) ++ [ms[k].1]), .object 0 .nil⟩ = .ok d.index) ∧
      (∀ k, (placed #[8 * P + kObject, 0] (parts (ms.take k))).size % 2 = 0) ∧
      ∀ k (hk : k < ms.length), (node d ((placedSlots #[8 * P + kObject, 0] ms)[k]'(by rw [length_placedSlots]; exact hk) +
        1)).source = ms[k].2.2 := by
  have hu := run_doc d
  rw [State.init, run_ws hw.1 hw.2 (.inl rfl)] at hu
  have hu' := hu
  rw [run_open_object h0 (.inl rfl)] at hu'
  obtain ⟨i0, i1, iel⟩ := object_index (T := #[]) (S := .nil) h0 h hr (.inl rfl) trivial hu
  generalize hT2 : ((#[] : Array Nat).push (8 * P + kObject)).push 0 = T2 at i1 iel hu'
  have eT2 : T2 = #[8 * P + kObject, 0] := hT2.symm
  subst eT2
  have heven : ∀ m ∈ ms, (alone m.1.2).size % 2 = 0 ∧ (alone m.2.2).size % 2 = 0 ∧ 0 < (alone m.2.2).size := fun m hm => by
    obtain ⟨d', h1, _⟩ := hd m hm
    rw [alone_name (hr m hm), alone_doc h1, Doc.index, size_unpack]
    have := (sizeAt_root d').2
    omega
  have hpe : ∀ k, (placed #[8 * P + kObject, 0] (parts (ms.take k))).size % 2 = 0 := fun k =>
    placed_even (by simp) fun e he => by
      obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 he
      have hm' := List.mem_of_mem_take hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (heven m hm').1
      · exact (heven m hm').2.1
  simp only [Array.size_empty, Nat.zero_add] at i0 i1
  rw [← Doc.index] at i0 i1 iel
  have e0 : entryAt d.index 0 = 8 * P + kObject := entryAt_of_getElem? i0
  have e1 : entryAt d.index 1 = (placed #[8 * P + kObject, 0] (parts ms)).size := entryAt_of_getElem? i1
  have hcode : d.root.code = kObject := by
    rw [Doc.Node.code_eq, Doc.root_entry, e0]; simp only [kObject]; omega
  have hle := size_placed_le #[8 * P + kObject, 0] (parts ms)
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hle
  have hstop : d.root.stopSlot = (placed #[8 * P + kObject, 0] (parts ms)).size / 2 := by
    have := stopAt_eq (t := d.packed) (p := 0) (by rw [← Doc.index, Nat.mul_zero, e0]; simp only [kObject]; omega)
      (by rw [← Doc.index, show 2 * 0 + 1 = 1 from rfl, e1]; omega)
    rw [← Doc.index, show 2 * 0 + 1 = 1 from rfl, e1] at this
    rw [Doc.Node.stopSlot, Doc.root, node_slot]; omega
  have hslot : ∀ k (hk : k < ms.length), (placed #[8 * P + kObject, 0] (parts (ms.take k))).size / 2 < d.packed.size ∧
      sizeAt d.packed ((placed #[8 * P + kObject, 0] (parts (ms.take k))).size / 2 + 1) = (alone ms[k].2.2).size / 2 ∧
      (node d ((placed #[8 * P + kObject, 0] (parts (ms.take k))).size / 2 + 1)).source = ms[k].2.2 := by
    intro k hk
    have hm := List.getElem_mem hk
    obtain ⟨d', h1, hb⟩ := hd _ hm
    have h2k : 2 * k + 1 < (parts ms).length := by rw [length_parts]; omega
    have hv := getElem_parts_value ms hk h2k
    have ht := parts_take_value ms hk
    have hW : (placed #[8 * P + kObject, 0] ((parts ms).take (2 * k + 1))).size =
        (placed #[8 * P + kObject, 0] (parts (ms.take k))).size + 2 := by
      rw [← ht, placed_append]
      simp only [placed, Array.size_append, size_shiftIdx, alone_name (hr _ hm)]
    have hq := hpe k
    have ha := alone_doc h1
    have hpos := (heven _ hm).2.2
    have j0 := iel (2 * k + 1) h2k 0 (by rw [hv]; omega)
    have j1 := iel (2 * k + 1) h2k 1 (by rw [hv]; have := (heven _ hm).2.1; omega)
    rw [hv, ha, hW, Nat.add_zero] at j0
    rw [hv, ha, hW] at j1
    have hx : BytesAt d.bytes ms[k].2.1 d'.bytes := h1 ▸ (h.bytesAt _ hm).2
    generalize hWk : (placed #[8 * P + kObject, 0] (parts (ms.take k))).size = W at j0 j1 hq ⊢
    obtain ⟨r1, r2, -, -, -, r6⟩ := node_placed (q := W / 2 + 1) hx (h1 ▸ hb)
      (by rw [show 2 * (W / 2 + 1) = W + 2 by omega]; exact j0)
      (by rw [show 2 * (W / 2 + 1) = W + 2 by omega]; exact j1)
    refine ⟨by omega, ?_, by rw [r6, h1]⟩
    rw [r2, ha, Doc.index, size_unpack]
    omega
  have hst : memberStarts d.packed (d.root.slot + 1) d.root.stopSlot = placedSlots #[8 * P + kObject, 0] ms := by
    rw [hstop, show d.root.slot + 1 = (#[8 * P + kObject, 0] : Array Nat).size / 2 by simp [Doc.root]]
    refine memberStarts_slots (by simp) fun k hk => ?_
    have hm := List.getElem_mem hk
    exact ⟨(hslot k hk).1, alone_name (hr _ hm), (hslot k hk).2.1, (heven _ hm).2.1⟩
  refine ⟨?_, fun k hk => (run_members_at h hr (.inr rfl) _ 0 .nil k hk).symm.trans hu', hpe, fun k hk => ?_⟩
  · rw [allMembers?_starts, ite_eq_left hcode, hst]
  · rw [getElem_placedSlots]
    exact (hslot k hk).2.2

/-! ## The members that the reader reads, in bytes -/

open JsonSpec ArrayReader Internal.Stream StreamTrace StreamAccept

variable {α : Type}

theorem ws_bytes : ∀ {W : List Char}, Ws W → ∀ b ∈ utf8String W, isWs b = true
  | [], _ => fun b hb => by simp [utf8String] at hb
  | c :: W, h => fun b hb => by
    rw [utf8String_cons] at hb
    obtain ⟨b', hb', hw⟩ := ws_char (h c List.mem_cons_self)
    rw [hb'] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hw
    · exact ws_bytes (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) b hb

theorem get_toList {y : ByteArray} {i : Nat} (h : i < y.size) : y[i] = y.data.toList[i]'(by simpa using h) := by
  rw [Array.getElem_toList]; rfl

/-- A name read by `fromBytes?`: its first byte that is not white space is `"`. -/
theorem lead_of {x : ByteArray} {W1 K W2 : List Char} {us : List UInt16} (hW : Ws W1)
    (hx : utf8String (W1 ++ K ++ W2) = x.data.toList) (hK : StringText K us) : Lead x := by
  obtain ⟨body, rfl, -⟩ := hK
  have e : x.data.toList = utf8String W1 ++ 0x22 :: utf8String (body ++ ['"'] ++ W2) := by
    rw [← hx]
    simp only [utf8String_append, List.cons_append, utf8String_cons, List.append_assoc]
    rfl
  have hw := ws_bytes hW
  intro j hj hnw hall
  have hg : ∀ l (h : l < x.size), x[l] = (utf8String W1 ++ 0x22 :: utf8String (body ++ ['"'] ++ W2))[l]'(by
      rw [← e]; simpa using h) := fun l h => by rw [get_toList h]; simp only [e]
  have hlen : (utf8String W1).length < x.size := by
    have := congrArg List.length e
    simp only [Array.length_toList, ByteArray.size_data, List.length_append, List.length_cons] at this
    omega
  have h22 : x[(utf8String W1).length] = 0x22 := by
    rw [hg _ hlen, List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  rcases Nat.lt_trichotomy j (utf8String W1).length with hl | rfl | hl
  · rw [hg j hj, List.getElem_append_left hl] at hnw
    rw [hw _ (List.getElem_mem hl)] at hnw
    cases hnw
  · exact h22
  · have := hall _ hlen hl
    rw [h22] at this
    cases this

/-- A name, as a string under the treatment of the text, is the string that `stringOf` gives. -/
theorem stringTreatment_of {p : ReadOptions} {us : List UInt16} {n : String}
    (h : p.treatment.string us = some (utf16String n.toList)) : p.stringTreatment.string us = some (utf16String n.toList) := by
  unfold ReadOptions.stringTreatment
  split
  · next hon =>
    simp only [Treatment.string, ReadOptions.treatment, hon, Option.some.injEq] at h
    simp only [Treatment.string, h, LoneSurrogates.apply_utf16String, Option.map_some]
  · exact h

theorem str?_of_name {d : Doc} {n : d.Node} {us : List UInt16} {nm : String} {o : StreamOptions} (hd : d.options = o.read)
    (hs : n.SaysString us) (h : NameOk o.read us nm) : n.str? = .ok nm := by
  rw [hs.str?, Doc.stringOf_treatment.2 (hd ▸ stringTreatment_of h.2)]

theorem filter_single {β : Type} : ∀ {L : List β} {p : β → Bool} {k : Nat} (hk : k < L.length),
    (∀ i (h : i < L.length), p L[i] = true ↔ i = k) → L.filter p = [L[k]]
  | [], _, _, hk, _ => by cases hk
  | a :: L, p, 0, _, hp => by
    have h0 := (hp 0 (by simp)).2 rfl
    rw [List.getElem_cons_zero] at h0
    rw [List.getElem_cons_zero, List.filter_cons_of_pos h0, List.filter_eq_nil_iff.2]
    intro b hb hpb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := (hp (i + 1) (by simp only [List.length_cons]; omega)).1 (by simpa using hpb)
    omega
  | a :: L, p, k + 1, hk, hp => by
    have h0 : ¬ p a = true := fun h => by have := (hp 0 (by simp)).1 (by simpa using h); omega
    rw [List.filter_cons_of_neg h0, List.getElem_cons_succ]
    refine filter_single (by simpa using hk) fun i h => ?_
    have := hp (i + 1) (by simp only [List.length_cons]; omega)
    rw [List.getElem_cons_succ] at this
    simpa using this

theorem goods_get {o : StreamOptions} {ms : List (StreamTrace.Member α)} {ps : List (List UInt16 × Content)}
    (h : Goods o ms ps) : ms.length = ps.length ∧
      ∀ i (h1 : i < ms.length) (h2 : i < ps.length), GoodParts o ms[i] ps[i] := by
  induction h with
  | nil => exact ⟨rfl, fun i h => absurd h (by simp)⟩
  | cons hg _ ih =>
    refine ⟨by simp only [List.length_cons, ih.1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hg
    | succ i => exact ih.2 i (by simpa using h1) (by simpa using h2)

/-- The bytes `y` begin and end with bytes that are not white space. -/
theorem bare_of_list {y : ByteArray} {b c : UInt8} {M : List UInt8} (h : y.data.toList = b :: M ++ [c])
    (hb : isWs b = false) (hc : isWs c = false) : Bare y := by
  have hs : y.size = M.length + 2 := by
    have := congrArg List.length h
    simp only [Array.length_toList, ByteArray.size_data, List.cons_append, List.length_cons, List.length_append] at this
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [get_toList]; simp only [h, List.cons_append, List.getElem_cons_zero, hb]
  · have e : ∀ (l : List UInt8) (hl : l = b :: M ++ [c]) (i : Nat) (hi : i = M.length + 1) (h' : i < l.length),
        l[i] = c := by
      rintro l rfl i rfl h'
      simp
    rw [get_toList, e _ h _ (by omega)]
    exact hc

/-- The array of the target, from its `[`, is the text of a document. -/
theorem target_doc [FromJson α] {o : StreamOptions} {nm : String} (hm : o.target = .member nm)
    (hdeep : tooDeep o 2 = false) (es : List (ByteArray × α)) (tsr : List (ByteArray × Tok α))
    (hts : tsr.map (·.2) = elemsTok es ++ [.punct 0x5D]) (hws : ∀ p ∈ tsr, AllWs p.1)
    (hes : ∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2)
    (hy : (render ((ByteArray.empty, .punct 0x5B) :: tsr)).size < USize.size) :
    ∃ d' : Doc, d'.bytes = render ((ByteArray.empty, .punct 0x5B) :: tsr) := by
  have hes' : ∀ e ∈ es, ∃ c, Val o.read.limits.maxDigits e.1.data.toList c ∧ Fine (elemOptions o) c := fun e he => by
    obtain ⟨d, hd, -⟩ := parse_of_fromBytes (hes e he)
    obtain ⟨c, hv, hf, -⟩ := part_of_parse rfl hd
    exact ⟨c, hv, hf⟩
  obtain ⟨W, R, cs, hW, hWR, hR, hdR, hQ⟩ := array_text _ _ es ((ByteArray.empty, .punct 0x5B) :: tsr)
    (by rw [List.map_cons, hts]; rfl) (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact allWs_empty
      · exact hws p hp) hes'
  have hf := array_fine hm hdeep hQ
  have hj : JsonText (W ++ R ++ []) (.array cs) := jsonText_iff.mpr ⟨W, R, [], hW, (fun _ h => nomatch h : Ws []), rfl, hR⟩
  have hT : utf8String (W ++ R ++ []) = (Doc.body (render ((ByteArray.empty, .punct 0x5B) :: tsr))
      (valueOptions o 1)).data.toList := by
    have hb : Doc.body (render ((ByteArray.empty, .punct 0x5B) :: tsr)) (valueOptions o 1) =
        render ((ByteArray.empty, .punct 0x5B) :: tsr) := by simp [Doc.body, valueOptions]
    rw [List.append_nil, hWR, hb]
  have hsize : Limits.within (valueOptions o 1).limit.size (utf8String (W ++ R ++ [])).length := by
    intro m hm'
    simp only [ReadOptions.limit, valueOptions, Option.some.injEq] at hm'
    subst hm'
    rw [hT]
    simp only [Doc.body, valueOptions, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Array.length_toList,
      ByteArray.size_data]
    omega
  have hnum : ∀ n ∈ numerals (W ++ R ++ []), ∀ d, Rfc8259.Matches .number n d → (valueOptions o 1).limit.number n d := by
    intro n hn
    rw [numerals_ws hW (fun _ h => nomatch h : Ws []) hR.numbered.closed] at hn
    exact hdR n hn
  obtain ⟨d, hd⟩ := (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨hsize, hf.1, hnum, hf.2.1⟩, hf.2.2⟩
  exact ⟨d, (run_of_parseBytes rfl hd).1⟩

theorem blank_of {a A w R : ByteArray} (e : a = A ++ w ++ R) (hw : AllWs w) {i j : Nat} (hi : i = A.size)
    (hj : j = A.size + w.size) : Blank a i j := by
  subst e hi hj
  exact blank_mid hw

theorem get_of {a A R : ByteArray} {b : UInt8} (e : a = A ++ ByteArray.empty.push b ++ R) {i : Nat} (hi : i = A.size) :
    a[i]? = some b := by
  subst e hi
  exact get_mid

/-- Where the name and the value of a member stand in the text `a`, as the reader read them: for the target, its value is
the array from its `[`, of which the elements stand as `ArrayIn` says. -/
@[expose] def Placed (a : ByteArray) : StreamTrace.Member α → (Nat × ByteArray) × (Nat × ByteArray) → Prop
  | .other x _ y _, pm => pm.1.2 = x ∧ pm.2.2 = y
  | .target x _ es, pm => pm.1.2 = x ∧ (∃ tsr : List (ByteArray × Tok α), tsr.map (·.2) = elemsTok es ++ [.punct 0x5D] ∧
      (∀ p ∈ tsr, AllWs p.1) ∧ pm.2.2 = render ((ByteArray.empty, .punct 0x5B) :: tsr)) ∧
      ∃ ps E, ps.map Prod.snd = es.map Prod.fst ∧ ArrayIn a pm.2.1 ps E

/-- A member, in bytes. -/
theorem member_bytes (m : StreamTrace.Member α) (A R wq : ByteArray) (tsm : List (ByteArray × Tok α))
    (hts : tsm.map (·.2) = m.toks) (hws : ∀ p ∈ tsm, AllWs p.1) (hwq : AllWs wq) :
    ∃ pm, MemberAt (A ++ render tsm ++ wq ++ R) A.size pm (A.size + (render tsm).size + wq.size) ∧
      Placed (A ++ render tsm ++ wq ++ R) m pm := by
  cases m with
  | other x n y v =>
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨wb, ts2, rfl, hts2⟩ := snd_cons hts1
    have ha := hws _ List.mem_cons_self
    have hb := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : ∀ p ∈ ts2, AllWs p.1 := fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    obtain ⟨wc, rfl⟩ := snd_one hts2
    have hc' := hc _ List.mem_cons_self
    have e : A ++ render ([(wa, .name x n), (wb, .punct 0x3A), (wc, .other y n v)] : List (ByteArray × Tok α)) ++ wq ++ R =
        A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc ++ y ++ wq ++ R := by
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    have hs : (render ([(wa, .name x n), (wb, .punct 0x3A), (wc, .other y n v)] : List (ByteArray × Tok α))).size =
        wa.size + x.size + wb.size + 1 + wc.size + y.size := by
      simp only [render, Tok.bytes, ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega
    rw [e, hs]
    refine ⟨((A.size + wa.size, x), (A.size + wa.size + x.size + wb.size + 1 + wc.size, y)),
      ⟨A.size + wa.size + x.size + wb.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · exact blank_of (A := A) (w := wa) (by simp only [ByteArray.append_assoc]; rfl) ha rfl rfl
    · exact ⟨A ++ wa, _, by simp only [ByteArray.append_assoc]; rfl, by simp only [ByteArray.size_append]⟩
    · exact blank_of (A := A ++ wa ++ x) (w := wb) (by simp only [ByteArray.append_assoc]; rfl) hb
        (by simp only [ByteArray.size_append]) (by simp only [ByteArray.size_append])
    · exact get_of (A := A ++ wa ++ x ++ wb) (by simp only [ByteArray.append_assoc]; rfl)
        (by simp only [ByteArray.size_append])
    · exact blank_of (A := A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A) (w := wc)
        (by simp only [ByteArray.append_assoc]; rfl) hc'
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
    · exact ⟨A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc, _, by simp only [ByteArray.append_assoc]; rfl,
        by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]⟩
    · exact blank_of (A := A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc ++ y) (w := wq)
        (by simp only [ByteArray.append_assoc]; rfl) hwq
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega)
  | target x n es =>
    replace hts : tsm.map (·.2) = .name x n :: .punct 0x3A :: .punct 0x5B :: (elemsTok es ++ [.punct 0x5D]) := hts
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨wb, ts2, rfl, hts2⟩ := snd_cons hts1
    have ha := hws _ List.mem_cons_self
    have hb := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : ∀ p ∈ ts2, AllWs p.1 := fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    obtain ⟨wc, tsr, rfl, htsr⟩ := snd_cons hts2
    have hc' := hc _ List.mem_cons_self
    have hr : ∀ p ∈ tsr, AllWs p.1 := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    have e : A ++ render ((wa, .name x n) :: (wb, .punct 0x3A) :: (wc, .punct 0x5B) :: tsr) ++ wq ++ R =
        A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc ++ render ((ByteArray.empty, .punct 0x5B) :: tsr) ++ wq ++ R := by
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.empty_append]
    have hy : (render ((ByteArray.empty, .punct 0x5B) :: tsr)).size = 1 + (render tsr).size := by
      simp only [render, Tok.bytes, ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]
    have hs : (render ((wa, .name x n) :: (wb, .punct 0x3A) :: (wc, .punct 0x5B) :: tsr)).size =
        wa.size + x.size + wb.size + 1 + wc.size + (render ((ByteArray.empty, .punct 0x5B) :: tsr)).size := by
      rw [hy]; simp only [render, Tok.bytes, ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega
    obtain ⟨ps, E, hps, hA⟩ := array_bytes es (A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A) (wq ++ R) wc tsr htsr hr
    rw [e, hs]
    refine ⟨((A.size + wa.size, x), (A.size + wa.size + x.size + wb.size + 1 + wc.size,
      render ((ByteArray.empty, .punct 0x5B) :: tsr))), ⟨A.size + wa.size + x.size + wb.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      rfl, ⟨tsr, htsr, hr, rfl⟩, ps, E, hps, ?_⟩
    · exact blank_of (A := A) (w := wa) (by simp only [ByteArray.append_assoc]; rfl) ha rfl rfl
    · exact ⟨A ++ wa, _, by simp only [ByteArray.append_assoc]; rfl, by simp only [ByteArray.size_append]⟩
    · exact blank_of (A := A ++ wa ++ x) (w := wb) (by simp only [ByteArray.append_assoc]; rfl) hb
        (by simp only [ByteArray.size_append]) (by simp only [ByteArray.size_append])
    · exact get_of (A := A ++ wa ++ x ++ wb) (by simp only [ByteArray.append_assoc]; rfl)
        (by simp only [ByteArray.size_append])
    · exact blank_of (A := A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A) (w := wc)
        (by simp only [ByteArray.append_assoc]; rfl) hc'
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
    · exact ⟨A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc, _, by simp only [ByteArray.append_assoc]; rfl,
        by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]⟩
    · exact blank_of (A := A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc ++
          render ((ByteArray.empty, .punct 0x5B) :: tsr)) (w := wq)
        (by simp only [ByteArray.append_assoc]; rfl) hwq
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty])
        (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega)
    · have ea : A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ wc ++ render ((ByteArray.empty, .punct 0x5B) :: tsr) ++
          wq ++ R = A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A ++ render ((wc, .punct 0x5B) :: tsr) ++ (wq ++ R) := by
        simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.empty_append]
      have hpos : A.size + wa.size + x.size + wb.size + 1 + wc.size =
          (A ++ wa ++ x ++ wb ++ ByteArray.empty.push 0x3A).size + wc.size := by
        simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]
      show ArrayIn _ (A.size + wa.size + x.size + wb.size + 1 + wc.size) ps E
      rw [ea, hpos]
      exact hA

/-- Each member placed in the text `a`. -/
inductive AllPlaced (a : ByteArray) : List (StreamTrace.Member α) → List ((Nat × ByteArray) × (Nat × ByteArray)) → Prop
  | nil : AllPlaced a [] []
  | cons {m : StreamTrace.Member α} {pm : (Nat × ByteArray) × (Nat × ByteArray)} {ms : List (StreamTrace.Member α)}
      {pms : List ((Nat × ByteArray) × (Nat × ByteArray))} (h : Placed a m pm) (hs : AllPlaced a ms pms) :
      AllPlaced a (m :: ms) (pm :: pms)

/-- The members, after `{`, and the `}` after them, in bytes. -/
theorem members_bytes : ∀ (ms : List (StreamTrace.Member α)) (m : StreamTrace.Member α) (A Rest a : ByteArray)
    (ts : List (ByteArray × Tok α)), a = A ++ render ts ++ Rest →
    ts.map (·.2) = m.toks ++ ms.flatMap (fun m => .punct 0x2C :: m.toks) ++ [.punct 0x7D] → (∀ p ∈ ts, AllWs p.1) →
    ∃ pms E, MembersIn a A.size pms E ∧ AllPlaced a (m :: ms) pms
  | [], m, A, Rest, a, ts, ha, hts, hws => by
    rw [List.flatMap_nil, List.append_nil] at hts
    obtain ⟨tsm, ts3, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hts
    obtain ⟨wq, rfl⟩ := snd_one h2
    have hwq := hws _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨pm, hM, hP⟩ := member_bytes m A (ByteArray.empty.push 0x7D ++ Rest) wq tsm h1
      (fun p hp => hws p (List.mem_append_left _ hp)) hwq
    have e : a = A ++ render tsm ++ wq ++ (ByteArray.empty.push 0x7D ++ Rest) := by
      rw [ha, render_append]
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    rw [← e] at hM hP
    exact ⟨[pm], _, .last hM (get_of (A := A ++ render tsm ++ wq) (by rw [e]; simp only [ByteArray.append_assoc]; rfl)
      (by simp only [ByteArray.size_append])), .cons hP .nil⟩
  | m' :: ms, m, A, Rest, a, ts, ha, hts, hws => by
    have hts' : ts.map (·.2) = m.toks ++
        (.punct 0x2C :: (m'.toks ++ ms.flatMap (fun m => .punct 0x2C :: m.toks) ++ [.punct 0x7D])) := by
      rw [hts, List.flatMap_cons]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨tsm, ts3, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hts'
    obtain ⟨wq, ts2, rfl, h3⟩ := snd_cons h2
    have hwq := hws _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨pm, hM, hP⟩ := member_bytes m A (ByteArray.empty.push 0x2C ++ render ts2 ++ Rest) wq tsm h1
      (fun p hp => hws p (List.mem_append_left _ hp)) hwq
    have e : a = A ++ render tsm ++ wq ++ (ByteArray.empty.push 0x2C ++ render ts2 ++ Rest) := by
      rw [ha, render_append]
      simp only [render, Tok.bytes, ByteArray.append_assoc]
    obtain ⟨pms, E, hMs, hF⟩ := members_bytes ms m' (A ++ render tsm ++ wq ++ ByteArray.empty.push 0x2C) Rest a ts2
      (by rw [e]; simp only [ByteArray.append_assoc]) h3
      (fun p hp => hws p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
    rw [← e] at hM hP
    have hsz : (A ++ render tsm ++ wq ++ ByteArray.empty.push 0x2C).size = A.size + (render tsm).size + wq.size + 1 := by
      simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]
    rw [hsz] at hMs
    exact ⟨pm :: pms, E, .cons hM (get_of (A := A ++ render tsm ++ wq) (by rw [e]; simp only [ByteArray.append_assoc]; rfl)
      (by simp only [ByteArray.size_append])) hMs, .cons hP hF⟩

theorem AllPlaced.get {a : ByteArray} : ∀ {l : List (StreamTrace.Member α)}
    {l' : List ((Nat × ByteArray) × (Nat × ByteArray))}, AllPlaced a l l' →
    l.length = l'.length ∧ ∀ i (h1 : i < l.length) (h2 : i < l'.length), Placed a l[i] l'[i]
  | [], [], .nil => ⟨rfl, fun i h => absurd h (by simp)⟩
  | _ :: _, _ :: _, .cons h hs => by
    obtain ⟨e, h'⟩ := AllPlaced.get hs
    refine ⟨by simp only [List.length_cons, e], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact h
    | succ i => exact h' i (by simpa using h1) (by simpa using h2)

/-- What the machine and `node_placed` need of a member placed in the text: its name is read alone as a string, its value
alone is the text of a document, without white space around it. -/
theorem placed_ok [FromJson α] {o : StreamOptions} {nm : String} (hm : o.target = .member nm)
    (hdeep : tooDeep o 2 = false) {a : ByteArray} (ha : a.size < USize.size) {m : StreamTrace.Member α}
    {pm : (Nat × ByteArray) × (Nat × ByteArray)} (hP : Placed a m pm) (hv : m.Valid o) (hy : BytesAt a pm.2.1 pm.2.2) :
    PartOk pm ∧ ∃ d' : Doc, d'.bytes = pm.2.2 ∧ Bare pm.2.2 := by
  have name : ∀ {x : ByteArray} {n : String}, fromBytes? String x (valueOptions o 1) = .ok n →
      (∃ t, run x 0 .init = .ok t) ∧ Lead x := fun {x n} hn => by
    obtain ⟨_, -, -, hrun⟩ := run_of_fromBytes rfl hn
    obtain ⟨us, ⟨W1, K, W2, hW1, -, hx, hK, -⟩, -⟩ := name_of_fromBytes rfl hn
    exact ⟨⟨_, hrun⟩, lead_of hW1 hx hK⟩
  obtain ⟨⟨N, x'⟩, ⟨V, y'⟩⟩ := pm
  cases m with
  | other x n y v =>
    obtain ⟨h1, h2⟩ := hP
    obtain ⟨hn, hyv, hb⟩ := hv
    obtain ⟨d', -, hd', hrun⟩ := run_of_fromBytes rfl hyv
    simp only at h1 h2
    subst h1 h2
    exact ⟨⟨(name hn).1, (name hn).2, _, hrun⟩, d', hd', hb⟩
  | target x n es =>
    obtain ⟨h1, ⟨tsr, htsr, hws, h2⟩, -⟩ := hP
    obtain ⟨hn, hes⟩ := hv
    simp only at h1 h2 hy
    subst h1 h2
    have hsz : (render ((ByteArray.empty, .punct 0x5B) :: tsr)).size < USize.size := by
      obtain ⟨A, R, e, -⟩ := hy
      have := congrArg ByteArray.size e
      simp only [ByteArray.size_append] at this
      omega
    obtain ⟨d', hd'⟩ := target_doc hm hdeep es tsr htsr hws (fun e he => (hes e he).1) hsz
    obtain ⟨tsr', tsk, rfl, -, hk⟩ := List.map_eq_append_iff.1 htsr
    obtain ⟨wk, rfl⟩ := snd_one hk
    have hb : Bare (render ((ByteArray.empty, .punct 0x5B) :: (tsr' ++ [(wk, .punct 0x5D)]))) := by
      refine bare_of_list (b := 0x5B) (c := 0x5D) (M := (render tsr').data.toList ++ wk.data.toList) ?_ (by decide) (by decide)
      have e0 : ByteArray.empty.data.toList = [] := rfl
      have e1 : (ByteArray.empty.push (0x5B : UInt8)).data.toList = [0x5B] := rfl
      have e2 : (ByteArray.empty.push (0x5D : UInt8)).data.toList = [0x5D] := rfl
      rw [render_cons, render_append']
      simp only [render, Tok.bytes, ByteArray.toList_data_append, e0, e1, e2, List.nil_append, List.append_nil,
        List.cons_append, List.append_assoc]
    exact ⟨⟨(name hn).1, (name hn).2, _, hd' ▸ run_doc d'⟩, d', hd', hb⟩

theorem name_ne {o : StreamOptions} {nm : String} (hm : o.target = .member nm) {m : StreamTrace.Member α}
    (h : m.isTarget = false ∧ m.Fits o) : m.name ≠ nm := by
  cases m with
  | other x n y v =>
    have h2 := h.2
    simp only [StreamTrace.Member.Fits, isTargetName, hm, beq_eq_false_iff_ne, ne_eq] at h2
    exact h2
  | target => cases h.1

/-- What the array of the member and the other members share: for a text in the form of `MemberForm`, the members `L`, the document `d` that `Doc.parseBytes` reads from `t`, and the
members `pms` in its bytes: the members of the root are at the slots of `placedSlots`, each name of the document is read by
`str?` as the string that the reader read, each member is placed in the bytes, the machine reaches the value of each, and the
value of each has as its source the bytes that the reader read. -/
theorem _root_.JsonLib.StreamAccept.MemberForm.setup [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {before after : List (StreamTrace.Member α)} {x : ByteArray} {nm : String} {es : List (ByteArray × α)}
    (F : MemberForm o t B ts w before x nm es after) (hs : t.size < USize.size) :
    ∃ (L : List (StreamTrace.Member α)) (d : Doc) (P : Nat) (ms : Array (d.Node × d.Node))
      (pms : List ((Nat × ByteArray) × (Nat × ByteArray))),
      L = before ++ .target x nm es :: after ∧ Doc.parseBytes t o.read = .ok d ∧ d.root.allMembers? = .ok ms ∧
      ms = ((placedSlots #[8 * P + kObject, 0] pms).map fun p => ((node d p, node d (p + 1)) : d.Node × d.Node)).toArray ∧
      L.length = pms.length ∧ (∀ i (h1 : i < L.length) (h2 : i < pms.length), Placed d.bytes L[i] pms[i]) ∧
      (∀ i (h1 : i < ms.size) (h2 : i < L.length), ms[i].1.str? = .ok L[i].name) ∧ (∀ pm ∈ pms, PartOk pm) ∧
      (∀ k (hk : k < pms.length), run d.bytes pms[k].2.1
        ⟨.value, placed #[8 * P + kObject, 0] (parts (pms.take k) ++ [pms[k].1]), .object 0 .nil⟩ = .ok d.index) ∧
      (∀ k, (placed #[8 * P + kObject, 0] (parts (pms.take k))).size % 2 = 0) ∧
      ∀ k (hk : k < pms.length), (node d ((placedSlots #[8 * P + kObject, 0] pms)[k]'(by rw [length_placedSlots]; exact hk) +
        1)).source = pms[k].2.2 := by
  have hm := F.target
  have hdeep := F.depth
  have hks := F.toks
  have hval := F.valid
  have htext := F.text
  obtain ⟨d, hd⟩ := F.accepted hs
  have hopt : d.options = o.read := (Doc.parse_says hd).1
  obtain ⟨m0, ms0, hms⟩ : ∃ m0 ms0, before ++ StreamTrace.Member.target x nm es :: after = m0 :: ms0 := by
    cases before with
    | nil => exact ⟨_, _, rfl⟩
    | cons m ms => exact ⟨m, _, rfl⟩
  rw [hms] at hks hval
  -- the text
  have hks' := hks
  simp only [objPre, List.map_cons, joinSep, List.flatMap_map, List.cons_append, List.append_assoc] at hks'
  obtain ⟨w0, ts1, rfl, hts1⟩ := snd_cons hks'
  rw [ByteArray.append_assoc] at htext
  obtain ⟨hX, hsz⟩ := body_eq (o := o.read) htext F.bom (head_ne (b := 0x7B) (ts := ts1) (w := w)
    (F.ws _ List.mem_cons_self) (by decide))
  have hbytes : d.bytes = w0 ++ ByteArray.empty.push 0x7B ++ render ts1 ++ w := by
    rw [(Doc.parse_says hd).2.1, hX]
    simp only [render, Tok.bytes, ByteArray.append_assoc]
  -- what the document says: the names
  obtain ⟨W, R, ps, hW, hWR, hR, -, hg⟩ := object_text hm hdeep m0 ms0 _ hks F.ws hval
  obtain ⟨hw1, hw2⟩ := wsChars_ok F.ws_end
  have hj : JsonText (W ++ R ++ wsChars w) (.object ps) := jsonText_iff.mpr ⟨W, R, wsChars w, hW, hw1, rfl, hR⟩
  have hT : utf8String (W ++ R ++ wsChars w) = (Doc.body t o.read).data.toList := by
    rw [hX, ByteArray.toList_data_append, utf8String_append, hWR, hw2]
  have hsays : d.root.Says (.object ps) := (Doc.parse_says hd).2.2.2 (Doc.declaration_says.2 ⟨hT, hj⟩)
  obtain ⟨msS, hmsS, hszS, hnS⟩ := hsays.allMembers?
  obtain ⟨hlen, hgood⟩ := goods_get hg
  have hstr : ∀ i (h1 : i < msS.size) (h2 : i < (m0 :: ms0).length), msS[i].1.str? = .ok (m0 :: ms0)[i].name :=
    fun i h1 h2 => str?_of_name hopt (hnS i h1 (by omega)).1 (hgood i h2 (by omega)).1
  -- the bytes
  have hts1' : ts1.map (·.2) = m0.toks ++ ms0.flatMap (fun m => .punct 0x2C :: m.toks) ++ [.punct 0x7D] := by
    rw [hts1, List.append_assoc]
  obtain ⟨pms, E, hM, hP⟩ := members_bytes ms0 m0 (w0 ++ ByteArray.empty.push 0x7B) w d.bytes ts1 hbytes hts1'
    (fun p hp => F.ws p (List.mem_cons_of_mem _ hp))
  obtain ⟨hlenP, hPl⟩ := hP.get
  have hdsz : d.bytes.size < USize.size := by rw [(Doc.parse_says hd).2.1, hX]; omega
  have hok : ∀ pm ∈ pms, PartOk pm ∧ ∃ d' : Doc, d'.bytes = pm.2.2 ∧ Bare pm.2.2 := fun pm hpm => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
    exact placed_ok hm hdeep hdsz (hPl i (by omega) hi) (hval _ (List.getElem_mem _)) (hM.bytesAt _ hpm).2
  have hw : Blank d.bytes 0 w0.size := blank_of (A := ByteArray.empty) (w := w0)
    (by rw [hbytes]; simp only [ByteArray.empty_append, ByteArray.append_assoc]; rfl) (F.ws _ List.mem_cons_self) rfl
    (by simp only [ByteArray.size_empty, Nat.zero_add])
  have h0 : d.bytes[w0.size]? = some 0x7B := get_of (A := w0) (by rw [hbytes]; simp only [ByteArray.append_assoc]; rfl) rfl
  rw [show (w0 ++ ByteArray.empty.push 0x7B).size = w0.size + 1 by
    simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]] at hM
  obtain ⟨hall, hrun, hpe, hsrc⟩ := root_members hw h0 hM (fun pm h => (hok pm h).1) (fun pm h => (hok pm h).2)
  have e := hmsS.symm.trans hall
  simp only [Except.ok.injEq] at e
  exact ⟨m0 :: ms0, d, w0.size, msS, pms, hms.symm, hd, hmsS, e, hlenP, hPl,
    hstr, fun pm h => (hok pm h).1, hrun, hpe, hsrc⟩

/-- `MemberForm.setup` where `read` reads one piece `t` with the array as the value of the member `nm`, with the values and the
other members returned. -/
theorem member_setup [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) {nm : String}
    (hm : o.target = .member nm) :
    ∃ (before after : List (StreamTrace.Member α)) (x : ByteArray) (es : List (ByteArray × α))
      (L : List (StreamTrace.Member α)) (d : Doc) (P : Nat) (ms : Array (d.Node × d.Node))
      (pms : List ((Nat × ByteArray) × (Nat × ByteArray))),
      L = before ++ .target x nm es :: after ∧ (∀ m ∈ before ++ after, m.isTarget = false ∧ m.Fits o) ∧
      (∀ m ∈ L, m.Valid o) ∧ xs.toList = es.map (·.2) ∧
      others = (keepOthers o.read.repeatedNames ((before ++ after).flatMap Member.pairs)).1.filterMap id ∧
      Doc.parseBytes t o.read = .ok d ∧ d.root.allMembers? = .ok ms ∧
      ms = ((placedSlots #[8 * P + kObject, 0] pms).map fun p => ((node d p, node d (p + 1)) : d.Node × d.Node)).toArray ∧
      L.length = pms.length ∧ (∀ i (h1 : i < L.length) (h2 : i < pms.length), Placed d.bytes L[i] pms[i]) ∧
      (∀ i (h1 : i < ms.size) (h2 : i < L.length), ms[i].1.str? = .ok L[i].name) ∧ (∀ pm ∈ pms, PartOk pm) ∧
      (∀ k (hk : k < pms.length), run d.bytes pms[k].2.1
        ⟨.value, placed #[8 * P + kObject, 0] (parts (pms.take k) ++ [pms[k].1]), .object 0 .nil⟩ = .ok d.index) ∧
      (∀ k, (placed #[8 * P + kObject, 0] (parts (pms.take k))).size % 2 = 0) ∧
      ∀ k (hk : k < pms.length), (node d ((placedSlots #[8 * P + kObject, 0] pms)[k]'(by rw [length_placedSlots]; exact hk) +
        1)).source = pms[k].2.2 := by
  obtain ⟨B, ts, w, before, x, es, after, F, hxs, ho⟩ := member_form hs h hm
  obtain ⟨L, d, P, ms, pms, hL, rest⟩ := F.setup hs
  have hL' := hL
  subst hL'
  exact ⟨before, after, x, es, _, d, P, ms, pms, rfl, F.fit, F.valid, hxs, ho, rest⟩

/-- **The array of the member, in the document**: for a text in the form of `MemberForm`, the root of the document that
`Doc.parseBytes` reads has, among all its members, exactly one named `nm`; its value is an array whose elements have, in their
order, the texts `es.map Prod.fst`. -/
theorem _root_.JsonLib.StreamAccept.MemberForm.sources [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {before after : List (StreamTrace.Member α)} {x : ByteArray} {nm : String} {es : List (ByteArray × α)}
    (F : MemberForm o t B ts w before x nm es after) (hs : t.size < USize.size) :
    ∃ (d : Doc) (ms : Array (d.Node × d.Node)) (arr : d.Node) (ns : Array d.Node), Doc.parseBytes t o.read = .ok d ∧
      d.root.allMembers? = .ok ms ∧ (ms.filter fun m => m.1.str?.toOption == some nm).map (·.2) = #[arr] ∧
      arr.elems? = .ok ns ∧ ns.map Doc.Node.source = (es.map Prod.fst).toArray := by
  have hm := F.target
  have hfit := F.fit
  have hval := F.valid
  obtain ⟨L, d, P, ms, pms, hL, hd, hmsS, e, hlenP, hPl, hstr, hok, hrun, hpe, -⟩ := F.setup hs
  subst e
  -- the target among the members
  have hk : before.length < L.length := by rw [hL]; simp
  have hnames : ∀ i (hi : i < L.length), L[i].name = nm ↔ i = before.length := by
    subst hL
    intro i hi
    rcases Nat.lt_trichotomy i before.length with hl | rfl | hl
    · rw [List.getElem_append_left hl]
      exact iff_of_false (name_ne hm (hfit _ (List.mem_append_left _ (List.getElem_mem hl)))) (by omega)
    · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
        StreamTrace.Member.name]
    · obtain ⟨j, rfl⟩ : ∃ j, i = before.length + 1 + j := ⟨i - before.length - 1, by omega⟩
      have hj : j < after.length := by simp only [List.length_append, List.length_cons] at hi; omega
      rw [List.getElem_append_right (by omega)]
      simp only [show before.length + 1 + j - before.length = j + 1 by omega, List.getElem_cons_succ]
      exact iff_of_false (name_ne hm (hfit _ (List.mem_append_right _ (List.getElem_mem hj)))) (by omega)
  have htarget : L[before.length] = .target x nm es := by
    subst hL
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hvt := hval _ (List.mem_append_right _ List.mem_cons_self)
  -- the target, in the bytes
  have hkP : before.length < pms.length := by omega
  have hPk := hPl before.length hk hkP
  rw [htarget] at hPk
  obtain ⟨-, -, ps', E', hps', hA⟩ := hPk
  have hdocs : ∀ e ∈ ps', ∃ d' : Doc, d'.bytes = e.2 ∧ Bare e.2 := fun e he => by
    have hm' : e.2 ∈ es.map Prod.fst := hps' ▸ List.mem_map_of_mem he
    obtain ⟨e', he', he2⟩ := List.mem_map.1 hm'
    rw [← he2]
    obtain ⟨d', hd'⟩ := doc_of_fromBytes rfl (hvt.2 e' he').1
    exact ⟨d', hd', tight_iff_bare.1 (hvt.2 e' he').2⟩
  have hq := hpe before.length
  have hW : (placed #[8 * P + kObject, 0] (parts (pms.take before.length) ++ [pms[before.length].1])).size =
      (placed #[8 * P + kObject, 0] (parts (pms.take before.length))).size + 2 := by
    rw [placed_append]
    simp only [placed, Array.size_append, size_shiftIdx, alone_name (hok _ (List.getElem_mem hkP))]
  have hS : StackOk (placed #[8 * P + kObject, 0] (parts (pms.take before.length) ++ [pms[before.length].1]))
      (.object 0 .nil) := by
    refine ⟨rfl, by rw [hW]; omega, ?_, trivial⟩
    rw [getElem?_placed (by simp)]
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.getD_some, kObject]
    omega
  obtain ⟨-, -, ns, hns, hnsz, hpl⟩ := elems_placed hA hdocs (.inl rfl) (by rw [hW]; omega) hS (hrun _ hkP)
  rw [hW] at hns
  refine ⟨d, _, _, ns, hd, hmsS, ?_, hns, ?_⟩
  · have hlenL : ((placedSlots #[8 * P + kObject, 0] pms).map fun p =>
        ((node d p, node d (p + 1)) : d.Node × d.Node)).length = L.length := by
      rw [List.length_map, length_placedSlots, ← hlenP]
    rw [List.filter_toArray, filter_single (k := before.length) (by omega) fun i hi => ?_]
    · simp only [List.map_toArray, List.map_cons, List.map_nil, List.getElem_map, getElem_placedSlots]
      rw [show (placed #[8 * P + kObject, 0] (parts (pms.take before.length))).size / 2 + 1 =
        ((placed #[8 * P + kObject, 0] (parts (pms.take before.length))).size + 2) / 2 by omega]
    · have := hstr i (by simpa using hi) (by omega)
      simp only [List.getElem_toArray] at this
      rw [this, ← hnames i (by omega)]
      simp only [Except.toOption, beq_iff_eq, Option.some.injEq]
  · rw [sources_eq hnsz hpl, hps']

/-- **The array of the member, read from the document**: where `read` reads one piece `t` with the array as the value of the
member `nm`, the root of the document that `Doc.parseBytes` reads from `t` has, among all its members, exactly one named
`nm`; its value is an array whose elements give, read by `fromBytes?` with the options of the elements, the values that
`read` returns. -/
theorem read_member_decode [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) {nm : String}
    (hm : o.target = .member nm) :
    ∃ (d : Doc) (ms : Array (d.Node × d.Node)) (arr : d.Node) (ns : Array d.Node), Doc.parseBytes t o.read = .ok d ∧
      d.root.allMembers? = .ok ms ∧ (ms.filter fun m => m.1.str?.toOption == some nm).map (·.2) = #[arr] ∧
      arr.elems? = .ok ns ∧ ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs := by
  obtain ⟨B, ts, w, before, x, es, after, F, hxs, -⟩ := member_form hs h hm
  obtain ⟨d, ms, arr, ns, hd, hms, harr, hns, hsrc⟩ := F.sources hs
  have hvt := F.valid _ (List.mem_append_right _ List.mem_cons_self)
  refine ⟨d, ms, arr, ns, hd, hms, harr, hns, ?_⟩
  rw [show (fun n : d.Node => fromBytes? α n.source (elemOptions o)) =
    (fun x => fromBytes? α x (elemOptions o)) ∘ Doc.Node.source from rfl, ← Array.mapM_map, hsrc,
    List.mapM_toArray, mapM_ok _ es fun e he => (hvt.2 e he).1, ← hxs]
  rfl

end JsonLib.StreamMember
