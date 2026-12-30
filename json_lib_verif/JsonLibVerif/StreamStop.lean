/-
# One array, element by element: where the function stops

Where the function given to the fold stops at an element (`StreamEnd.stopped`), the reader has looked at no byte after that
element but, for a number, the one byte that ends it; and the text up to the element begins a JSON text.

`stop_at` finds the place: the shortest prefix of the text on which the fold stops, of `K` bytes. Every text that begins with
these bytes stops in the same way, since the pieces `[t.extract 0 K, rest]` give what the text gives
(`ArrayReader.foldPieces_join`); and the trace of the last byte of the prefix, the only one fed after a reader that goes on,
says where the element ends (`StopAt`): at `K`, or at `K - 1` if the byte after it was read, which only a number does
(`litPart_zero`: a literal cut short is not read as a value).

`closed_root` and `closed_member` close the text at the end of the element: `]` at the root, `]}` in a member. The tokens of
the trace, with these, are in the form of `RootForm` or `MemberForm`, for the options of the text without a limit on the bytes,
and so make a document whose array has, in their order, the elements handed to the function (`RootForm.sources`,
`MemberForm.sources`). `stop` puts these together for any list of pieces.
-/
module

public import JsonLibVerif.StreamMember

public section

namespace JsonLib.StreamStop
open JsonSpec Internal Internal.Stream StreamTrace StreamAccept ArrayReader

variable {α β : Type}

/-! ## The shortest prefix that stops -/

theorem exists_min (P : Nat → Prop) : ∀ N, P N → ∃ K ≤ N, P K ∧ ∀ j < K, ¬ P j := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro h
    by_cases hj : ∃ j < N, P j
    · obtain ⟨j, hj, hp⟩ := hj
      obtain ⟨K, hK, h1, h2⟩ := ih j hj hp
      exact ⟨K, by omega, h1, h2⟩
    · exact ⟨N, Nat.le_refl _, h, fun j hj' hp => hj ⟨j, hj', hp⟩⟩

theorem extract_split (t : ByteArray) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    t.extract i j ++ t.extract j k = t.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

theorem extract_whole (t : ByteArray) {k : Nat} (hk : k ≤ t.size) : t.extract 0 k ++ t.extract k t.size = t := by
  rw [extract_split t (Nat.zero_le _) hk, ByteArray.extract_zero_size]

variable [FromJson α]

theorem foldPieces_two (f : β → α → Id (ForInStep β)) (r : ArrayReader) (acc : β) (a b : ByteArray) :
    Id.run (foldPieces f r acc [a, b]) =
      match Id.run (feed f r a acc) with
      | .error e => .error e
      | .ok (.stopped acc n) => .ok (.stopped acc n)
      | .ok (.more r acc) => Id.run (foldPieces f r acc [b]) := by
  rw [foldPieces, Id.run_bind]
  generalize Id.run (feed f r a acc) = x
  rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩ <;> rfl

theorem outcome_prefix (f : β → α → Id (ForInStep β)) (acc0 : β) {o : StreamOptions} {t : ByteArray}
    (hs : t.size < USize.size) {k : Nat} (hk : k ≤ t.size) :
    Outcome f o t acc0 0 k (Id.run (feed f (start o) (t.extract 0 k) acc0)) := by
  have hz : (t.extract 0 k).size = k := by rw [ByteArray.size_extract]; omega
  have := feed_trace (o := o) f acc0 hs _ (t.extract 0 k) (start o) acc0 [] .empty rfl
    (by simp only [start, Nat.zero_add, hz]) (by simp only [start, Nat.zero_add, hz]; exact hk)
    (inside_start o t) (trace_start o t) rfl
  simpa only [start, Nat.zero_add, hz] using this

/-- **The shortest prefix that stops**: where the fold of the one piece `t` stops, it stops in the same way on the first `K`
bytes of `t`; the reader is then after the element at which `f` stopped, with a trace whose values were handed to `f`, and it
stopped within the last of these bytes (`StopAt (K - 1) K`). -/
theorem stop_at (f : β → α → Id (ForInStep β)) (acc0 : β) {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size)
    {acc : β} {n : Nat} (h : Id.run (foldPieces f (start o) acc0 [t]) = .ok (.stopped acc n)) :
    ∃ K, K ≤ t.size ∧ Id.run (foldPieces f (start o) acc0 [t.extract 0 K]) = .ok (.stopped acc n) ∧
      ∃ r ts w, Trace o t r ts w ∧ r.phase = .arrAfter ∧ n = (vals ts).length ∧ Stops f acc0 (vals ts) acc ∧
        StopAt (K - 1) K r ts w := by
  -- the text in two pieces
  have hsplit : ∀ k ≤ t.size, Id.run (foldPieces f (start o) acc0 [t]) =
      match Id.run (feed f (start o) (t.extract 0 k) acc0) with
      | .error e => .error e
      | .ok (.stopped acc n) => .ok (.stopped acc n)
      | .ok (.more r acc) => Id.run (foldPieces f r acc [t.extract k t.size]) := by
    intro k hk
    have e := foldPieces_merge f o acc0 [] (p := t.extract 0 k) (q := t.extract k t.size)
      (by rw [extract_whole t hk]; exact hs)
    rw [extract_whole t hk] at e
    rw [← e, foldPieces_two]
  -- the shortest prefix
  have hN : t.size ≤ t.size ∧ ∃ a m, Id.run (feed f (start o) (t.extract 0 t.size) acc0) = .ok (.stopped a m) := by
    refine ⟨Nat.le_refl _, ?_⟩
    rw [ByteArray.extract_zero_size]
    rw [foldPieces_one] at h
    revert h
    generalize Id.run (feed f (start o) t acc0) = x
    rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
    · intro h; cases h
    · intro h; exact absurd h finish_ne_stopped
    · intro _; exact ⟨acc', k, rfl⟩
  obtain ⟨K, -, ⟨hK, a, m, hRK⟩, hmin⟩ := exists_min (fun k => k ≤ t.size ∧
    ∃ a m, Id.run (feed f (start o) (t.extract 0 k) acc0) = .ok (.stopped a m)) _ hN
  have hRK' : Id.run (feed f (start o) (t.extract 0 K) acc0) = .ok (.stopped acc n) := by
    have := hsplit K hK
    rw [hRK, h] at this
    cases this
    exact hRK
  have hstopK : Id.run (foldPieces f (start o) acc0 [t.extract 0 K]) = .ok (.stopped acc n) := by
    rw [foldPieces_one, hRK']
  refine ⟨K, hK, hstopK, ?_⟩
  -- the prefix is not empty
  have hK0 : 0 < K := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    have hO := outcome_prefix (o := o) f acc0 hs (Nat.zero_le t.size)
    rw [hRK'] at hO
    obtain ⟨r, ts, w, -, -, -, -, -, rn, -, -, -, -, -, h1, h2, -⟩ := hO
    cases rn <;> simp at h1 h2 <;> omega
  -- one byte less goes on
  have hO1 := outcome_prefix (o := o) f acc0 hs (k := K - 1) (by omega)
  have hs1 := hsplit (K - 1) (by omega)
  revert hO1 hs1
  cases hR1 : Id.run (feed f (start o) (t.extract 0 (K - 1)) acc0) with
  | error e => intro _ hs1; rw [h] at hs1; cases hs1
  | ok y =>
  cases y with
  | stopped a' m' => intro _ _; exact absurd ⟨by omega, a', m', hR1⟩ (hmin (K - 1) (by omega))
  | more r1 acc1 =>
  intro hO1 _
  obtain ⟨hp1, hi1, ts1, w1, ht1, hy1⟩ := hO1
  -- the last byte
  have hb : (t.extract (K - 1) K).size = 1 := by rw [ByteArray.size_extract]; omega
  have hlast : Id.run (feed f r1 (t.extract (K - 1) K) acc1) = .ok (.stopped acc n) := by
    have e := foldPieces_merge f o acc0 [] (p := t.extract 0 (K - 1)) (q := t.extract (K - 1) K)
      (by rw [extract_split t (Nat.zero_le _) (by omega), ByteArray.size_extract]; omega)
    rw [extract_split t (Nat.zero_le _) (by omega)] at e
    have e2 := congrArg Id.run e
    rw [hstopK, foldPieces_two, hR1] at e2
    simp only at e2
    rw [foldPieces_one] at e2
    revert e2
    generalize Id.run (feed f r1 (t.extract (K - 1) K) acc1) = x
    rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩
    · intro h; cases h
    · intro h; exact (finish_ne_stopped h).elim
    · intro h; cases h; rfl
  have hO2 := feed_trace (o := o) f acc0 hs _ (t.extract (K - 1) K) r1 acc1 ts1 w1 rfl
    (by rw [hb, hp1]; congr 1; omega) (by rw [hb]; omega) (by rw [hp1]; exact hi1) ht1 hy1
  rw [hlast, hb, hp1] at hO2
  obtain ⟨r, ts, w, ht, hph, hc, hst, hat⟩ := hO2
  refine ⟨r, ts, w, ht, hph, by rw [← hc, ht.count, vals, List.length_map], hst, hat.mono (Nat.le_refl _) (by omega)⟩

/-! ## A literal cut short is no value -/

/-- The first character of a value: a literal, or white space, a bracket, a quote, `-` or a digit. -/
theorem value_head {L : NumberLimits} {V : List Char} {c : Content} (h : ValueText L V c) :
    V = ['t', 'r', 'u', 'e'] ∨ V = ['f', 'a', 'l', 's', 'e'] ∨ V = ['n', 'u', 'l', 'l'] ∨
      ∃ c0 V', V = c0 :: V' ∧ (IsWs c0 ∨ c0 = '{' ∨ c0 = '[' ∨ c0 = '"' ∨ c0 = '-' ∨ IsDigit c0) := by
  have hs : ∀ {o : Char} {b : List Char} (x : List Char), Structural o b →
      ∃ c0 V', b ++ x = c0 :: V' ∧ (IsWs c0 ∨ c0 = o) := by
    intro o b x hb
    obtain ⟨w, w', rfl, hw, -⟩ := hb
    cases w with
    | nil => exact ⟨o, w' ++ x, by simp, .inr rfl⟩
    | cons c w => exact ⟨c, w ++ o :: (w' ++ x), by simp, .inl (hw c List.mem_cons_self)⟩
  cases h with
  | false_ => exact .inr (.inl rfl)
  | null_ => exact .inr (.inr (.inl rfl))
  | true_ => exact .inl rfl
  | object h =>
    refine .inr (.inr (.inr ?_))
    cases h with
    | empty hb _ =>
      obtain ⟨c0, V', e, hc⟩ := hs _ hb
      exact ⟨c0, V', e, by rcases hc with hc | rfl <;> simp_all⟩
    | members hb _ _ =>
      obtain ⟨c0, V', e, hc⟩ := hs _ hb
      exact ⟨c0, V', by rw [List.append_assoc]; exact e, by rcases hc with hc | rfl <;> simp_all⟩
  | array h =>
    refine .inr (.inr (.inr ?_))
    cases h with
    | empty hb _ =>
      obtain ⟨c0, V', e, hc⟩ := hs _ hb
      exact ⟨c0, V', e, by rcases hc with hc | rfl <;> simp_all⟩
    | elements hb _ _ =>
      obtain ⟨c0, V', e, hc⟩ := hs _ hb
      exact ⟨c0, V', by rw [List.append_assoc]; exact e, by rcases hc with hc | rfl <;> simp_all⟩
  | number hn =>
    obtain ⟨c0, cs, rfl, hc⟩ := hn.head
    exact .inr (.inr (.inr ⟨c0, cs, rfl, by rcases hc with rfl | hc <;> simp_all⟩))
  | string hs' =>
    obtain ⟨body, rfl, -⟩ := hs'
    exact .inr (.inr (.inr ⟨'"', _, rfl, by simp⟩))

theorem bytes_cons {x : ByteArray} {b : UInt8} {R : List UInt8} (h : x.data.toList = b :: R) :
    ∃ h0 : 0 < x.size, x[0] = b ∧ x.size = R.length + 1 := by
  have hl : x.size = R.length + 1 := by
    have := congrArg List.length h
    simpa using this
  refine ⟨by omega, ?_, hl⟩
  rw [StreamMember.get_toList (by omega)]
  simp only [h, List.getElem_cons_zero]

/-- A value read by `fromBytes?`, with no white space around it, is not a literal cut short: its bytes are not the first bytes
of `true`, `null` or `false` with some still to come. -/
theorem litPart_zero {x : ByteArray} {p : ReadOptions} {v : α} {d : Nat} (h : fromBytes? α x p = .ok v)
    (hb : p.skipBom = false) (ht : Tight x) (hl : LitPart x d) : d = 0 := by
  obtain ⟨dd, hd, -⟩ := parse_of_fromBytes h
  obtain ⟨c, ⟨W1, V, W2, hW1, -, hx, hV, -⟩, -, -⟩ := part_of_parse hb hd
  obtain ⟨h00, hws0, -⟩ := ht
  obtain ⟨h01, hl⟩ := hl
  cases W1 with
  | cons c1 W1 =>
    obtain ⟨b1, hb1, hw1⟩ := ws_char (hW1 c1 List.mem_cons_self)
    have e : x.data.toList = b1 :: utf8String (W1 ++ V ++ W2) := by
      rw [← hx]; simp only [List.cons_append, utf8String_cons, hb1]; rfl
    obtain ⟨h0, e0, -⟩ := bytes_cons e
    rw [e0] at hws0
    rw [hws0] at hw1
    cases hw1
  | nil =>
  rw [List.nil_append] at hx
  rcases value_head hV with rfl | rfl | rfl | ⟨c0, V', rfl, hc⟩
  · have e : x.data.toList = 0x74 :: (0x72 :: 0x75 :: 0x65 :: utf8String W2) := by rw [← hx]; rfl
    obtain ⟨h0, e0, hsz⟩ := bytes_cons e
    simp only [e0] at hl
    simp at hl hsz
    omega
  · have e : x.data.toList = 0x66 :: (0x61 :: 0x6C :: 0x73 :: 0x65 :: utf8String W2) := by rw [← hx]; rfl
    obtain ⟨h0, e0, hsz⟩ := bytes_cons e
    simp only [e0] at hl
    simp at hl hsz
    omega
  · have e : x.data.toList = 0x6E :: (0x75 :: 0x6C :: 0x6C :: utf8String W2) := by rw [← hx]; rfl
    obtain ⟨h0, e0, hsz⟩ := bytes_cons e
    simp only [e0] at hl
    simp at hl hsz
    omega
  · have key : ∃ b, utf8 c0 = [b] ∧ (isWs b = true ∨ (b ≠ 0x74 ∧ b ≠ 0x6E ∧ b ≠ 0x66)) := by
      rcases hc with hc | rfl | rfl | rfl | rfl | hc
      · obtain ⟨b, h1, h2⟩ := ws_char hc
        exact ⟨b, h1, .inl h2⟩
      · exact ⟨0x7B, rfl, .inr (by decide)⟩
      · exact ⟨0x5B, rfl, .inr (by decide)⟩
      · exact ⟨0x22, rfl, .inr (by decide)⟩
      · exact ⟨0x2D, rfl, .inr (by decide)⟩
      · obtain ⟨b, h1, h2, -⟩ := digit_char hc
        refine ⟨b, h1, .inr ?_⟩
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h2
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at h2
    obtain ⟨b, hb', hk⟩ := key
    have e : x.data.toList = b :: utf8String (V' ++ W2) := by
      rw [← hx]; simp only [List.cons_append, utf8String_cons, hb']; rfl
    obtain ⟨h0, e0, -⟩ := bytes_cons e
    rw [e0] at hws0 hl
    rcases hk with hk | ⟨k1, k2, k3⟩
    · rw [hws0] at hk; cases hk
    · rcases hl with ⟨hl | hl, -⟩ | ⟨hl, -⟩ <;> simp_all

/-! ## Where the function stopped -/

/-- **Where the fold stops**: the reader is after the element at which `f` stopped, the last token `x` of a trace whose values
were handed to `f`; the fold stops in the same way on the first `p` bytes of `t`, where `p` is the end of `x`, or one byte more
when `x` is a number. -/
theorem stop_core (f : β → α → Id (ForInStep β)) (acc0 : β) {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size)
    {acc : β} {n : Nat} (h : Id.run (foldPieces f (start o) acc0 [t]) = .ok (.stopped acc n)) :
    ∃ p r ts, Trace o t r ts .empty ∧ r.phase = .arrAfter ∧ r.pos ≤ p ∧ p ≤ t.size ∧
      Id.run (foldPieces f (start o) acc0 [t.extract 0 p]) = .ok (.stopped acc n) ∧
      n = (vals ts).length ∧ Stops f acc0 (vals ts) acc ∧
      t.extract 0 r.pos = t.extract 0 r.bomBytes ++ render ts ∧
      ∃ ts' w' x v, ts = ts' ++ [(w', .elem x v)] ∧ (p = r.pos ∨ (p = r.pos + 1 ∧ NumStart x)) := by
  obtain ⟨K, hK, hstop, r, ts, w, ht, hph, hn, hst, hw, rn, ts', w', x, v, hts, h1, h2, h3⟩ := stop_at f acc0 hs h
  subst hw
  have htext : t.extract 0 r.pos = t.extract 0 r.bomBytes ++ render ts := by
    have e := ht.text (by rw [hph]; rfl)
    rwa [mid_rank0 (by rw [hph]; rfl), ByteArray.append_empty] at e
  refine ⟨K, r, ts, ht, hph, by cases rn <;> simp at h2 <;> omega, hK, hstop, hn, hst, htext, ts', w', x, v, hts, ?_⟩
  cases rn
  · simp at h1 h2
    exact .inl (by omega)
  · simp at h1 h2
    refine .inr ⟨by omega, ?_⟩
    rcases h3 rfl with h3 | ⟨d, hd, hl⟩
    · exact h3
    · have hv := ht.valid_of (k := .elem x v) (by rw [hts]; simp)
      exact absurd (litPart_zero hv.1 rfl hv.2 hl) hd

/-- The options of the text without a limit on the bytes. -/
@[expose] def noLimit (o : StreamOptions) : StreamOptions :=
  { o with read := { o.read with limits := { o.read.limits with maxBytes := none } } }

theorem bom_close {o : StreamOptions} {t : ByteArray} {B : Nat}
    (hB : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF))
    (Y : ByteArray) :
    (t.extract 0 B ++ Y).extract 0 B = t.extract 0 B ∧
    (B = 0 ∨ (B = 3 ∧ (noLimit o).read.skipBom = true ∧ ∃ h : 3 ≤ (t.extract 0 B ++ Y).size,
      (t.extract 0 B ++ Y)[0] = 0xEF ∧ (t.extract 0 B ++ Y)[1] = 0xBB ∧ (t.extract 0 B ++ Y)[2] = 0xBF)) := by
  rcases hB with rfl | ⟨rfl, hs, h3, h0, h1, h2⟩
  · exact ⟨by simp, .inl rfl⟩
  · have hz : (t.extract 0 3).size = 3 := by rw [ByteArray.size_extract]; omega
    refine ⟨ByteArray.extract_append_eq_left hz.symm, .inr ⟨rfl, hs, by rw [ByteArray.size_append]; omega, ?_, ?_, ?_⟩⟩ <;>
      rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_extract] <;> assumption

omit [FromJson α] in
theorem close_text {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)} (us : List (ByteArray × Tok α))
    (hX : (t.extract 0 B ++ (render ts ++ render us)).extract 0 B = t.extract 0 B) :
    t.extract 0 B ++ render ts ++ render us =
      (t.extract 0 B ++ render ts ++ render us).extract 0 B ++ render (ts ++ us) ++ ByteArray.empty := by
  rw [ByteArray.append_assoc, hX, render_append, ByteArray.append_empty]

omit [FromJson α] in
theorem render_close : render ([(.empty, .punct 0x5D)] : List (ByteArray × Tok α)) = "]".toUTF8 := by
  simp only [render, Tok.bytes, ByteArray.empty_append, ByteArray.append_empty]; decide

omit [FromJson α] in
theorem render_close2 :
    render ([(.empty, .punct 0x5D), (.empty, .punct 0x7D)] : List (ByteArray × Tok α)) = "]}".toUTF8 := by
  simp only [render, Tok.bytes, ByteArray.empty_append, ByteArray.append_empty]; decide

/-- **The text up to the element, closed by `]`**: at the root, the text up to the element at which the fold stopped, with
`]`, is in the form of `RootForm` for the options without a limit on the bytes, with the elements handed over. -/
theorem closed_root {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    (ht : Trace o t r ts .empty) (hph : r.phase = .arrAfter) (hroot : o.target = .root) :
    ∃ es, elemsOf (ts.map (·.2)) = es ∧ RootForm (noLimit o) (t.extract 0 r.bomBytes ++ render ts ++ "]".toUTF8)
      r.bomBytes (ts ++ [(.empty, .punct 0x5D)]) .empty es := by
  have hS := ht.shape
  simp only [Shape, hph] at hS
  obtain ⟨hd, es, hH, -, hks⟩ := hS
  simp only [Head, ht.options, hroot] at hH
  subst hH
  have hel : elemsOf (ts.map (·.2)) = es := by
    rw [hks]; simp only [List.cons_append, List.nil_append, elemsOf, elemsOf_elemsTok]
  obtain ⟨hX, hbom⟩ := bom_close (o := o) ht.bom (render ts ++ render ([(.empty, .punct 0x5D)] : List (ByteArray × Tok α)))
  rw [render_close] at hX hbom
  refine ⟨es, hel, hroot, by simpa only [ByteArray.append_assoc] using hbom, mem_snoc ht.ws allWs_empty, allWs_empty, ?_, ?_, fun e he => ?_, ?_, fun m hm => ?_⟩
  · have := close_text (t := t) (B := r.bomBytes) (ts := ts) [(.empty, .punct 0x5D)] (by rw [render_close]; exact hX)
    rwa [render_close] at this
  · rw [List.map_append, hks]; simp
  · exact ht.valid_of (k := .elem e.1 e.2) (mem_elemsOf (by rw [hel]; exact he))
  · have := ht.depthArr (by rw [hks]; simp)
    rwa [outer_root hroot] at this
  · cases hm

/-- The members of the object, read in its tokens. -/
theorem member_valid_of {o : StreamOptions} {ks : List (Tok α)} (hv : ∀ k ∈ ks, k.Valid o)
    {ms : List (StreamTrace.Member α)} {ks' : List (Tok α)} (hks : ks = objPre ms ++ ks') {m : StreamTrace.Member α}
    (hm : m ∈ ms) : m.Valid o := by
  have hin : ∀ k ∈ m.toks, k.Valid o := fun k hk => hv k (by
    rw [hks, objPre]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (mem_joinSep (List.mem_map.2 ⟨m, hm, rfl⟩) hk)))
  cases m with
  | other x n y v =>
    exact ⟨hin (.name x n) (by simp [Member.toks]), hin (.other y n v) (by simp [Member.toks])⟩
  | target x n es =>
    refine ⟨hin (.name x n) (by simp [Member.toks]), fun e he => hin (.elem e.1 e.2) ?_⟩
    simp only [Member.toks, List.mem_append]
    exact .inl (.inr (mem_elemsTok he))

/-- **The text up to the element, closed by `]}`**: in a member, the text up to the element at which the fold stopped, with
`]}`, is in the form of `MemberForm` for the options without a limit on the bytes, with the members read before the array and
the elements handed over. -/
theorem closed_member {o : StreamOptions} {t : ByteArray} {r : ArrayReader} {ts : List (ByteArray × Tok α)}
    (ht : Trace o t r ts .empty) (hph : r.phase = .arrAfter) {nm : String} (hm : o.target = .member nm) :
    ∃ ms x es, elemsOf (ts.map (·.2)) = es ∧ MemberForm (noLimit o) (t.extract 0 r.bomBytes ++ render ts ++ "]}".toUTF8)
      r.bomBytes (ts ++ [(.empty, .punct 0x5D), (.empty, .punct 0x7D)]) .empty ms x nm es [] := by
  have hS := ht.shape
  simp only [Shape, hph] at hS
  obtain ⟨hd, es, hH, -, hks⟩ := hS
  simp only [Head, ht.options, hm] at hH
  obtain ⟨-, ms, x, n, ⟨hfit, hcount⟩, hn, rfl⟩ := hH
  have hn' : n = nm := by simpa [isTargetName, hm] using hn
  subst hn'
  have hnt : ∀ m ∈ ms, m.isTarget = false := fun m hm' => by
    have := List.countP_eq_zero.1 (by simpa using hcount) m hm'
    simpa using this
  have hos : elemsOf (objStart ms : List (Tok α)) = [] := by
    rw [objStart]
    split
    · rfl
    · rw [objPre, elemsOf_append]
      simp only [elemsOf, elemsOf_joinSep, elemsOf_others hnt, List.nil_append]
  have hel : elemsOf (ts.map (·.2)) = es := by
    rw [hks, elemsOf_append, elemsOf_append, hos, elemsOf_elemsTok]
    rfl
  have hks2 : (ts ++ [(ByteArray.empty, (Tok.punct 0x5D : Tok α)), (ByteArray.empty, Tok.punct 0x7D)]).map (·.2) =
      objPre (ms ++ .target x n es :: []) ++ [(.punct 0x7D : Tok α)] := by
    rw [← objStart_snoc, List.map_append, hks]
    simp [Member.toks]
  have hv2 : ∀ k ∈ (ts ++ [(ByteArray.empty, (Tok.punct 0x5D : Tok α)), (ByteArray.empty, Tok.punct 0x7D)]).map (·.2),
      k.Valid (noLimit o) := by
    intro k hk
    rw [List.map_append] at hk
    rcases List.mem_append.1 hk with hk | hk
    · exact ht.valid_of hk
    · simp at hk
      rcases hk with rfl | rfl <;> trivial
  have hpa : pairsOf (ts.map (·.2)) = ms.flatMap Member.pairs := by
    have e : pairsOf ((ts ++ [(ByteArray.empty, (Tok.punct 0x5D : Tok α)), (ByteArray.empty, Tok.punct 0x7D)]).map (·.2)) =
        pairsOf (ts.map (·.2)) := by
      rw [List.map_append, pairsOf_append]; simp [pairsOf]
    rw [← e, hks2, objPre]
    simp only [List.cons_append, pairsOf, pairsOf_append, pairsOf_joinSep, List.flatMap_map, pairsOf_toks,
      List.append_nil, List.flatMap_append, List.flatMap_cons]
    simp only [List.flatMap_nil, List.append_nil]
    rw [show (Member.target x n es).pairs = [] from rfl, List.append_nil]
  obtain ⟨hX, hbom⟩ := bom_close (o := o) ht.bom
    (render ts ++ render ([(.empty, .punct 0x5D), (.empty, .punct 0x7D)] : List (ByteArray × Tok α)))
  rw [render_close2] at hX hbom
  refine ⟨ms, x, es, hel, hm, by simpa only [ByteArray.append_assoc] using hbom, fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact ht.ws p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact allWs_empty, allWs_empty, ?_, hks2, ?_, ?_, ?_, ?_, fun m hm' => ?_⟩
  · have := close_text (t := t) (B := r.bomBytes) (ts := ts) [(.empty, .punct 0x5D), (.empty, .punct 0x7D)]
      (by rw [render_close2]; exact hX)
    rwa [render_close2] at this
  · intro m hm'
    simp only [List.append_nil] at hm'
    exact ⟨hnt m hm', hfit m hm'⟩
  · intro m hm'
    exact member_valid_of hv2 hks2 hm'
  · intro hr
    have h1 := (ht.distinct hr).1
    rw [otherNames, hpa, names_pairs hnt] at h1
    rw [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h1, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb e
    obtain ⟨m, hm', hmn⟩ := List.mem_map.1 ha
    have hf := hfit m hm'
    cases m with
    | other x' n' y' v' =>
      simp only [Member.Fits, Member.name] at hf hmn
      rw [hmn] at hf
      simp [isTargetName, hm] at hf
    | target => cases hnt _ hm'
  · have := ht.depthArr (by rw [hks]; simp)
    rwa [outer_member hm] at this
  · cases hm'

/-! ## The guarantee -/

omit [FromJson α] in
/-- `yields` as a fold in `Option`. -/
theorem foldlM_yields (f : β → α → Id (ForInStep β)) : ∀ (acc : β) (xs : List α),
    xs.foldlM (fun b y => match Id.run (f b y) with | .yield b' => some b' | .done _ => none) acc = yields f acc xs
  | acc, [] => rfl
  | acc, x :: xs => by
    rw [List.foldlM_cons, yields]
    cases Id.run (f acc x) with
    | yield a => exact foldlM_yields f a xs
    | done a => rfl

/-- What the document of the closed text says of the elements handed over: their values, read from the nodes, are those
that `f` had, the last node is the element `x` at the end of the prefix, and so on. -/
theorem tail_facts (f : β → α → Id (ForInStep β)) (init : β) {o : StreamOptions} {t : ByteArray} {d : Doc} {ns : Array d.Node}
    {ts ts' : List (ByteArray × Tok α)} {w' x : ByteArray} {v : α} {acc : β} {n p q B : Nat}
    (hns : ns.map Doc.Node.source = ((elemsOf (ts.map (·.2))).map Prod.fst).toArray)
    (hval : ∀ k ∈ ts.map (·.2), k.Valid o) (hn : n = (vals ts).length) (hst : Stops f init (vals ts) acc)
    (htext : t.extract 0 q = t.extract 0 B ++ render ts) (hts : ts = ts' ++ [(w', .elem x v)])
    (hpq : p = q ∨ (p = q + 1 ∧ NumStart x)) :
    ∃ (vs : Array α) (m : d.Node), ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok vs ∧ n = vs.size ∧
      (∃ (ys : Array α) (y : α) (a : β), vs = ys.push y ∧
        ys.toList.foldlM (fun b y => match Id.run (f b y) with | .yield b' => some b' | .done _ => none) init = some a ∧
        Id.run (f a y) = .done acc) ∧
      ns.back? = some m ∧ (∃ A, t.extract 0 q = A ++ m.source) ∧
      (p = q ∨ (p = q + 1 ∧ ∃ b, m.source[0]? = some b ∧ (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39)))) := by
  generalize hes : elemsOf (ts.map (·.2)) = es at hns
  have hvs : vals ts = es.map Prod.snd := by rw [vals, hes]
  have hval' : ∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2 := fun e he =>
    (hval (.elem e.1 e.2) (mem_elemsOf (by rw [hes]; exact he))).1
  have hlast : es = elemsOf (ts'.map (·.2)) ++ [(x, v)] := by
    rw [← hes, hts, List.map_append, elemsOf_append]; rfl
  have hback : (ns.map Doc.Node.source).back? = some x := by
    rw [hns, hlast]; simp
  rw [Array.back?_map] at hback
  obtain ⟨m, hm, hmx⟩ := Option.map_eq_some_iff.1 hback
  obtain ⟨ys, y, a, hys, hy, hf⟩ := hst
  refine ⟨(es.map Prod.snd).toArray, m, ?_, ?_, ⟨ys.toArray, y, a, ?_, ?_, hf⟩, hm, ?_, ?_⟩
  · rw [show (fun n : d.Node => fromBytes? α n.source (elemOptions o)) =
      (fun x => fromBytes? α x (elemOptions o)) ∘ Doc.Node.source from rfl, ← Array.mapM_map, hns,
      List.mapM_toArray, mapM_ok _ es hval']
    rfl
  · rw [hn, hvs]; simp
  · rw [← hvs, hys]; simp
  · rw [List.toList_toArray, foldlM_yields, hy]
  · refine ⟨t.extract 0 B ++ render ts' ++ w', ?_⟩
    rw [htext, hmx, hts, render_append]
    simp only [render, Tok.bytes, ByteArray.append_empty, ByteArray.append_assoc]
  · rcases hpq with hpq | ⟨hpq, h0, hb⟩
    · exact .inl hpq
    · refine .inr ⟨hpq, m.source[0]'(by rw [hmx]; exact h0), by rw [getElem?_pos], ?_⟩
      simp only [hmx]
      exact hb

/-- **Stop**: if the fold stops, at the element `n - 1`, the first `p` bytes of the text decide it, and the text up to the end
of that element, at `q`, begins a JSON text: closed by `]`, or `]}` for the array in a member, it is a document for the
options of the text without a limit on the bytes, whose target array has the elements handed to `f`. `p` is `q`, or `q + 1`
when the element is a number. -/
theorem stop (f : β → α → Id (ForInStep β)) (init : β) {ps : List ByteArray} {o : StreamOptions} {acc : β} {n : Nat}
    (hs : (join ps).size + 2 < USize.size)
    (h : Id.run (foldPieces f (start o) init ps) = .ok (.stopped acc n)) :
    ∃ q p, q ≤ p ∧ p ≤ (join ps).size ∧
      (∀ ps' : List ByteArray, (join ps').size < USize.size → (join ps').extract 0 p = (join ps).extract 0 p →
        Id.run (foldPieces f (start o) init ps') = .ok (.stopped acc n)) ∧
      ∃ d, Doc.parseBytes ((join ps).extract 0 q ++ (match o.target with | .root => "]" | .member _ => "]}").toUTF8)
          { o.read with limits := { o.read.limits with maxBytes := none } } = .ok d ∧
        ∃ (arr : d.Node) (ns : Array d.Node) (vs : Array α) (m : d.Node), arr.elems? = .ok ns ∧
          (match o.target with
            | .root => arr = d.root
            | .member name => ∃ ms, d.root.allMembers? = .ok ms ∧
                (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) ∧
          ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok vs ∧ n = vs.size ∧
          (∃ (ys : Array α) (y : α) (a : β), vs = ys.push y ∧
            ys.toList.foldlM (fun b y => match Id.run (f b y) with | .yield b' => some b' | .done _ => none) init =
              some a ∧ Id.run (f a y) = .done acc) ∧
          ns.back? = some m ∧ (∃ A, (join ps).extract 0 q = A ++ m.source) ∧
          (p = q ∨ (p = q + 1 ∧ ∃ b, m.source[0]? = some b ∧ (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39)))) := by
  have hs1 : (join ps).size < USize.size := by omega
  rw [foldPieces_join f o init ps hs1] at h
  obtain ⟨p, r, ts, ht, hph, hqp, hp, hstop, hn, hst, htext, ts', w', x, v, hts, hpq⟩ := stop_core f init hs1 h
  have hfeed : Id.run (feed f (start o) ((join ps).extract 0 p) init) = .ok (.stopped acc n) := by
    rw [foldPieces_one] at hstop
    revert hstop
    generalize Id.run (feed f (start o) ((join ps).extract 0 p) init) = y
    rcases y with e | ⟨r', acc'⟩ | ⟨acc', k⟩
    · intro h; cases h
    · intro h; exact (finish_ne_stopped h).elim
    · intro h; cases h; rfl
  refine ⟨r.pos, p, hqp, hp, fun ps' hs' he => ?_, ?_⟩
  · rw [foldPieces_join f o init ps' hs']
    have hp' : p ≤ (join ps').size := by
      have := congrArg ByteArray.size he
      simp only [ByteArray.size_extract] at this
      omega
    have e := foldPieces_merge f o init [] (p := (join ps').extract 0 p) (q := (join ps').extract p (join ps').size)
      (by rw [extract_whole _ hp']; exact hs')
    rw [extract_whole _ hp'] at e
    rw [← e, foldPieces_two, he, hfeed]
  · have hval := fun k hk => ht.valid_of (o := o) (k := k) hk
    have hq : r.pos ≤ (join ps).size := by omega
    have hsz : ((join ps).extract 0 r.pos).size = r.pos := by rw [ByteArray.size_extract]; omega
    rcases htg : o.target with _ | nm
    · obtain ⟨es, hel, F⟩ := closed_root ht hph htg
      rw [← htext] at F
      obtain ⟨d, ns, hd, hns, hsrc⟩ := F.sources (by
        rw [ByteArray.size_append, hsz]; have : "]".toUTF8.size = 1 := by decide
        omega)
      obtain ⟨vs, m, h1, h2, h3, h4, h5, h6⟩ := tail_facts f init (o := o) (by rw [hel]; exact hsrc) hval hn hst
        htext hts hpq
      simp only
      exact ⟨d, hd, d.root, ns, vs, m, hns, rfl, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨ms, x', es, hel, F⟩ := closed_member ht hph htg
      rw [← htext] at F
      obtain ⟨d, mems, arr, ns, hd, hmems, harr, hns, hsrc⟩ := F.sources (by
        rw [ByteArray.size_append, hsz]; have : "]}".toUTF8.size = 2 := by decide
        omega)
      obtain ⟨vs, m, h1, h2, h3, h4, h5, h6⟩ := tail_facts f init (o := o) (by rw [hel]; exact hsrc) hval hn hst
        htext hts hpq
      simp only
      exact ⟨d, hd, arr, ns, vs, m, hns, ⟨mems, hmems, harr⟩, h1, h2, h3, h4, h5, h6⟩

end JsonLib.StreamStop
