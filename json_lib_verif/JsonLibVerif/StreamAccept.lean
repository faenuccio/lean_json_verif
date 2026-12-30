/-
# One array, element by element: the text that the reader reads is a document

Where `read` reads one piece `t` (`ArrayReader.read α [t] o = .ok (xs, others)`), `Doc.parseBytes` accepts `t` with the
options of the reader, `o.read` (`read_root_accepted`, `read_member_accepted`): the limits, the treatment of repeated names
and of lone surrogates, and the byte order mark are those of the text. At the root, the root of the document is an array
whose elements are, in their order, the elements that the reader read, and `fromBytes?` reads from them the values returned
(`read_root_elems`, `read_root_decode`).

The proof goes through the specification. `read_root` and `read_member` give the tokens of `t`, each after its white space,
and each element, name and other member is read by `fromBytes?`, so that it is a JSON text within the limits of its options
that the treatment does not refuse (`part_of_parse`, `name_of_fromBytes`). The tokens put together are a JSON text
(`array_text`, `object_text`), whose bytes are `t` without the byte order mark (`body_eq`). Its depth is one more than that
of the elements or the values of the members, which the options of the parts leave room for (`tooDeep`); its numbers and
strings are those of the parts (`digits_sep`, `digits_bracket`); and the treatment refuses it only for repeated names, which
the reader refuses as well, comparing the strings that the names stand for (`treat_object`). `Doc.accepted_iff` then gives
the document. For the elements at the root, `array_bytes` puts the elements in the bytes as `root_elems` asks for them, and
the elements, which have no white space around them (`Tight`, which is `Bare`: `tight_iff_bare`), are texts of documents.

For an array in a member, `StreamMember` places the elements in the document (`read_member_decode`).
-/
module

public import JsonLibVerif.StreamTrace
public import JsonLibVerif.Placement
public import JsonLibVerif.Conforms

public section

namespace JsonLib.StreamAccept
open JsonSpec Internal Internal.Stream StreamTrace ArrayReader

/-- White space, as characters. -/
@[expose] def wsChars (x : ByteArray) : List Char := x.data.toList.map fun b => Char.ofNat b.toNat

theorem ws_list : ∀ l : List UInt8, (∀ b ∈ l, isWs b = true) →
    Ws (l.map fun b => Char.ofNat b.toNat) ∧ utf8String (l.map fun b => Char.ofNat b.toNat) = l
  | [], _ => ⟨fun _ h => (nomatch h), rfl⟩
  | b :: l, h => by
    obtain ⟨ih1, ih2⟩ := ws_list l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hb := h b List.mem_cons_self
    have key : ∀ b : UInt8, isWs b = true → IsWs (Char.ofNat b.toNat) ∧ utf8 (Char.ofNat b.toNat) = [b] := by decide
    obtain ⟨k1, k2⟩ := key b hb
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact k1
      · exact ih1 c hc
    · rw [List.map_cons, utf8String, List.flatMap_cons, k2, ← utf8String, ih2]; rfl

theorem wsChars_ok {x : ByteArray} (h : AllWs x) : Ws (wsChars x) ∧ utf8String (wsChars x) = x.data.toList :=
  ws_list _ fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hk' : k < x.size := by simpa using hk
    simpa [ByteArray.getElem_eq_getElem_data] using h k hk'

/-- The numbers of `V` have at most `md` digits. -/
@[expose] def DigitsIn (md : Option Nat) (V : List Char) : Prop :=
  ∀ n ∈ numerals V, ∀ d, Rfc8259.Matches .number n d → ∀ m, md = some m → digitCount n ≤ m

/-- The bytes `x` are a value `V`, which says `c`, with white space around it. -/
@[expose] def Val (md : Option Nat) (x : List UInt8) (c : Content) : Prop :=
  ∃ W1 V W2, Ws W1 ∧ Ws W2 ∧ utf8String (W1 ++ V ++ W2) = x ∧ ValueText .none V c ∧ DigitsIn md V

/-- The content is within the limits on the depth and the strings, and the treatment does not refuse it. -/
@[expose] def Fine (p : ReadOptions) (c : Content) : Prop :=
  Limits.within p.limits.maxDepth c.depth ∧
    (∀ us ∈ c.strings, ∀ m, p.limits.maxStringLength = some m → us.length ≤ m) ∧ (c.treat? p.treatment).isSome

theorem ws_sep {w : List Char} (h : Ws w) : (∀ c ∈ w, ¬ IsNumberChar c) ∧ ∀ c ∈ w, c ≠ '"' :=
  ⟨fun c hc => (h c hc).not_special.1, fun c hc => (h c hc).not_special.2⟩

theorem numerals_ws {w V w' : List Char} (hw : Ws w) (hw' : Ws w') (hV : Closed V) :
    numerals (w ++ V ++ w') = numerals V := by
  rw [numerals_append_separator_end ((Closed.of_forall (ws_sep hw).2).append hV) (ws_sep hw').1 (ws_sep hw').2,
    numerals_separator_append (ws_sep hw).1 (ws_sep hw).2]

theorem part_of_parse {x : ByteArray} {p : ReadOptions} {d : Doc} (hb : p.skipBom = false) (h : Doc.parseBytes x p = .ok d) :
    ∃ c, Val p.limits.maxDigits x.data.toList c ∧ Fine p c ∧ d.root.Says c := by
  obtain ⟨T, c, hS⟩ := Doc.parse_isJson h
  obtain ⟨hT, hj⟩ := Doc.declaration_says.1 hS
  obtain ⟨hl, ht⟩ := (Doc.accepted_iff hS).1 ⟨d, h⟩
  have hbody : Doc.body x p = x := by simp [Doc.body, hb]
  rw [hbody] at hT
  obtain ⟨w1, V, w2, hw1, hw2, rfl, hv⟩ := jsonText_iff.mp hj
  have e := numerals_ws hw1 hw2 hv.numbered.closed
  refine ⟨c, ⟨w1, V, w2, hw1, hw2, hT, hv, fun n hn d hd => hl.number n (e ▸ hn) d hd⟩, ⟨hl.depth, hl.string, ht⟩,
    (Doc.parse_says h).2.2.2 hS⟩

theorem parse_of_fromBytes {β : Type} [FromJson β] {x : ByteArray} {p : ReadOptions} {v : β}
    (h : fromBytes? β x p = .ok v) : ∃ d, Doc.parseBytes x p = .ok d ∧ FromJson.read d.root = .ok v := by
  unfold fromBytes? at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · cases h; exact ⟨d, hd, by assumption⟩
    · cases h

variable {α : Type}

/-- `,` and each element after the first. -/
@[expose] def sepTail (es : List (ByteArray × α)) : List (Tok α) := es.flatMap fun e => [.punct 0x2C, .elem e.1 e.2]

theorem sepTail_cons (e : ByteArray × α) (es : List (ByteArray × α)) :
    sepTail (e :: es) = .punct 0x2C :: .elem e.1 e.2 :: sepTail es := rfl

theorem elemsTok_cons (e : ByteArray × α) (es : List (ByteArray × α)) :
    elemsTok (e :: es) = .elem e.1 e.2 :: sepTail es := by
  simp only [elemsTok, List.map_cons, joinSep, List.flatMap_map, sepTail, List.singleton_append]

theorem snd_cons {ts : List (ByteArray × Tok α)} {k : Tok α} {ks : List (Tok α)} (h : ts.map (·.2) = k :: ks) :
    ∃ w ts', ts = (w, k) :: ts' ∧ ts'.map (·.2) = ks := by
  obtain ⟨⟨w, k'⟩, ts', rfl, rfl, h'⟩ := List.map_eq_cons_iff.1 h
  exact ⟨w, ts', rfl, h'⟩

theorem render_cons (w : ByteArray) (k : Tok α) (ts : List (ByteArray × Tok α)) :
    (render ((w, k) :: ts)).data.toList = w.data.toList ++ k.bytes.data.toList ++ (render ts).data.toList := by
  simp only [render, ByteArray.toList_data_append]

theorem punct_bytes (b : UInt8) : (Tok.punct b : Tok α).bytes.data.toList = [b] := rfl

theorem utf8String_cons (c : Char) (cs : List Char) : utf8String (c :: cs) = utf8 c ++ utf8String cs := List.flatMap_cons

/-- The numbers of two values with a separator between them. -/
theorem digits_sep {md : Option Nat} {a s b : List Char} {ch : Char} (ha : Closed a) (hs : Structural ch s)
    (hc : ¬ IsNumberChar ch) (hq : ch ≠ '"') (h1 : DigitsIn md a) (h2 : DigitsIn md b) : DigitsIn md (a ++ s ++ b) := by
  obtain ⟨hne, hs, hq⟩ := hs.separator hc hq
  intro n hn
  rw [numerals_append_separator ha hne hs hq] at hn
  rcases List.mem_append.1 hn with hn | hn
  · exact h1 n hn
  · exact h2 n hn

/-- The numbers of a value between two brackets. -/
theorem digits_bracket {md : Option Nat} {b cs e : List Char} {o c : Char} (h : Closed cs) (hb : Structural o b)
    (he : Structural c e) (ho : ¬ IsNumberChar o) (ho' : o ≠ '"') (hc : ¬ IsNumberChar c) (hc' : c ≠ '"')
    (h1 : DigitsIn md cs) : DigitsIn md (b ++ cs ++ e) := by
  obtain ⟨-, hb, hb'⟩ := hb.separator ho ho'
  obtain ⟨-, he, he'⟩ := he.separator hc hc'
  intro n hn
  rw [numerals_append_separator_end ((Closed.of_forall hb').append h) he he', numerals_separator_append hb hb'] at hn
  exact h1 n hn

theorem elems_tail (md : Option Nat) (Q : Content → Prop) : ∀ (es : List (ByteArray × α)) (ts : List (ByteArray × Tok α))
    (R0 W0 : List Char) (c0 : Content), ValueText .none R0 c0 → DigitsIn md R0 → Ws W0 → ts.map (·.2) = sepTail es →
    (∀ p ∈ ts, AllWs p.1) → (∀ e ∈ es, ∃ c, Val md e.1.data.toList c ∧ Q c) →
    ∃ R W cs, ElementsText .none R (c0 :: cs) ∧ DigitsIn md R ∧ (∀ c ∈ cs, Q c) ∧ Ws W ∧
      utf8String (R ++ W) = utf8String (R0 ++ W0) ++ (render ts).data.toList
  | [], ts, R0, W0, c0, hv, hd, hw, hts, _, _ => by
    have : ts = [] := List.map_eq_nil_iff.1 hts
    subst this
    exact ⟨R0, W0, [], .single hv, hd, fun _ h => (nomatch h), hw, by simp [render]⟩
  | e :: es, ts, R0, W0, c0, hv, hd, hw, hts, hws, hes => by
    rw [sepTail_cons] at hts
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨wb, ts2, rfl, hts2⟩ := snd_cons hts1
    obtain ⟨c, ⟨W1, V, W2, hW1, hW2, hx, hV, hdV⟩, hQ⟩ := hes e List.mem_cons_self
    obtain ⟨R', W', cs', hE, hdR, hQs, hW', heq⟩ := elems_tail md Q es ts2 V W2 c hV hdV hW2 hts2
      (fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      (fun e he => hes e (List.mem_cons_of_mem _ he))
    obtain ⟨ha1, ha2⟩ := wsChars_ok (hws _ List.mem_cons_self)
    obtain ⟨hb1, hb2⟩ := wsChars_ok (hws _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hs : Structural ',' (W0 ++ wsChars wa ++ ',' :: (wsChars wb ++ W1)) :=
      ⟨_, _, rfl, ws_append hw ha1, ws_append hb1 hW1⟩
    refine ⟨R0 ++ (W0 ++ wsChars wa ++ ',' :: (wsChars wb ++ W1)) ++ R', W', c :: cs', .cons hv hs hE,
      digits_sep hv.numbered.closed hs (by decide) (by decide) hd hdR, ?_, hW', ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hQ
      · exact hQs c' hc'
    · simp only [utf8String_append, List.append_assoc, utf8String_cons] at heq hx ⊢
      rw [heq, render_cons, render_cons, punct_bytes, ha2, hb2]
      simp only [Tok.bytes, ← hx, List.append_assoc]
      rfl

theorem render_append' (ts us : List (ByteArray × Tok α)) :
    (render (ts ++ us)).data.toList = (render ts).data.toList ++ (render us).data.toList := by
  rw [render_append, ByteArray.toList_data_append]

theorem render_nil : (render ([] : List (ByteArray × Tok α))).data.toList = [] := rfl

theorem snd_one {ts : List (ByteArray × Tok α)} {k : Tok α} (h : ts.map (·.2) = [k]) : ∃ w, ts = [(w, k)] := by
  obtain ⟨w, ts', rfl, h'⟩ := snd_cons h
  rw [List.map_eq_nil_iff.1 h']
  exact ⟨w, rfl⟩

theorem digitsIn_nil (md : Option Nat) : DigitsIn md [] := fun n hn => by
  rw [show numerals [] = [] by decide] at hn
  cases hn

/-- An array: its tokens, with white space before each, are white space and then the text of an array. -/
theorem array_text (md : Option Nat) (Q : Content → Prop) (es : List (ByteArray × α)) (ts : List (ByteArray × Tok α))
    (hts : ts.map (·.2) = .punct 0x5B :: elemsTok es ++ [.punct 0x5D]) (hws : ∀ p ∈ ts, AllWs p.1)
    (hes : ∀ e ∈ es, ∃ c, Val md e.1.data.toList c ∧ Q c) :
    ∃ W R cs, Ws W ∧ utf8String (W ++ R) = (render ts).data.toList ∧ ValueText .none R (.array cs) ∧ DigitsIn md R ∧
      ∀ c ∈ cs, Q c := by
  obtain ⟨w0, ts1, rfl, hts1⟩ := snd_cons hts
  obtain ⟨ts2, ts3, rfl, hts2, hts3⟩ := List.map_eq_append_iff.1 hts1
  obtain ⟨wk, rfl⟩ := snd_one hts3
  have hws' : ∀ p ∈ ts2, AllWs p.1 := fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
  obtain ⟨h01, h02⟩ := wsChars_ok (hws _ List.mem_cons_self)
  obtain ⟨hk1, hk2⟩ := wsChars_ok (hws (wk, .punct 0x5D) (List.mem_cons_of_mem _ (List.mem_append_right _
    List.mem_cons_self)))
  have he : ∀ W, Ws W → Structural ']' (W ++ wsChars wk ++ [']']) := fun W hW =>
    ⟨_, [], rfl, ws_append hW hk1, fun _ h => (nomatch h)⟩
  cases es with
  | nil =>
    rw [elemsTok, List.map_nil, joinSep] at hts2
    rw [List.map_eq_nil_iff.1 hts2]
    have hb : Structural '[' ['['] := ⟨[], [], rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    have hd := digits_bracket (md := md) (cs := []) (Closed.of_forall fun _ h => (nomatch h)) hb (he [] fun _ h => (nomatch h))
      (by decide) (by decide) (by decide) (by decide) (digitsIn_nil md)
    rw [List.append_nil] at hd
    refine ⟨wsChars w0, ['['] ++ ([] ++ wsChars wk ++ [']']), [], h01, ?_,
      .array (.empty hb (he [] fun _ h => (nomatch h))), hd, fun _ h => (nomatch h)⟩
    simp only [List.nil_append, List.append_nil, render_cons, render_nil, punct_bytes, h02, hk2,
      utf8String_append, utf8String_cons, List.append_assoc]
    rfl
  | cons e es =>
    rw [elemsTok_cons] at hts2
    obtain ⟨w1, ts4, rfl, hts4⟩ := snd_cons hts2
    obtain ⟨c, ⟨W1, V, W2, hW1, hW2, hx, hV, hdV⟩, hQ⟩ := hes e List.mem_cons_self
    obtain ⟨R', W', cs', hE, hdR, hQs, hW', heq⟩ := elems_tail md Q es ts4 V W2 c hV hdV hW2 hts4
      (fun p hp => hws' p (List.mem_cons_of_mem _ hp)) (fun e he => hes e (List.mem_cons_of_mem _ he))
    obtain ⟨h11, h12⟩ := wsChars_ok (hws' _ List.mem_cons_self)
    have hb : Structural '[' ('[' :: (wsChars w1 ++ W1)) := ⟨[], _, rfl, fun _ h => (nomatch h), ws_append h11 hW1⟩
    refine ⟨wsChars w0, '[' :: (wsChars w1 ++ W1) ++ R' ++ (W' ++ wsChars wk ++ [']']), c :: cs', h01, ?_,
      .array (.elements hb hE (he W' hW')),
      digits_bracket hE.numbered.closed hb (he W' hW') (by decide) (by decide) (by decide) (by decide) hdR, ?_⟩
    · simp only [utf8String_append, List.append_assoc, utf8String_cons] at heq hx ⊢
      rw [render_cons, render_append', render_cons, render_cons, render_nil, punct_bytes, punct_bytes, h02, h12, hk2]
      simp only [Tok.bytes, ← hx, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
      rw [← List.append_assoc (utf8String R'), heq]
      simp only [List.append_assoc]
      rfl
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hQ
      · exact hQs c' hc'

theorem treatElements_isSome {T : Treatment} : ∀ {cs : List Content}, (∀ c ∈ cs, (c.treat? T).isSome) →
    (Content.treatElements? T cs).isSome
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 (h c List.mem_cons_self)
    obtain ⟨cs', hcs⟩ := Option.isSome_iff_exists.1 (treatElements_isSome fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [Content.treatElements?, hc, hcs, Option.isSome_some]

theorem bytes_toList_inj {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, h]

theorem toList_extract (t : ByteArray) (i j : Nat) :
    (t.extract i j).data.toList = (t.data.toList.drop i).take (j - i) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- The text that `Doc.parseBytes` reads: `t` without the byte order mark that the reader skipped. -/
theorem body_eq {t X : ByteArray} {B : Nat} {o : ReadOptions} (ht : t = t.extract 0 B ++ X)
    (hB : B = 0 ∨ (B = 3 ∧ o.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF))
    (hX : X.data.toList.head? ≠ some 0xEF) : Doc.body t o = X ∧ t.size = B + X.size := by
  have hsz : t.size = (t.extract 0 B).size + X.size := by
    conv => lhs; rw [ht]
    rw [ByteArray.size_append]
  rcases hB with rfl | ⟨rfl, hs, h3, h0, h1, h2⟩
  · have e : t = X := by rw [ht]; simp
    subst e
    refine ⟨?_, by simp⟩
    unfold Doc.body
    refine ite_eq_right_iff.2 fun hc => ?_
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨r, hr⟩ := Doc.extract_bom.1 hc.2
    rw [hr, byteOrderMark_eq] at hX
    exact hX rfl
  · have hE : (t.extract 0 3).data.toList = [0xEF, 0xBB, 0xBF] := by
      rw [toList_extract, List.drop_zero]
      apply List.ext_getElem
      · simp only [List.length_take, Array.length_toList, ByteArray.size_data, Nat.sub_zero, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.reduceAdd]
        omega
      · intro n hn1 hn2
        simp only [List.getElem_take, Array.getElem_toList]
        have : n < 3 := by simpa using hn2
        rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
    have hb : t.extract 0 3 = bom := bytes_toList_inj (by rw [hE]; rfl)
    have hsz3 : (t.extract 0 3).size = 3 := by
      have := congrArg List.length hE
      simpa using this
    refine ⟨?_, by omega⟩
    unfold Doc.body
    rw [ite_eq_left_iff.2 fun hc => absurd (by simp [hs, hb]) hc]
    apply bytes_toList_inj
    rw [toList_extract]
    conv => lhs; rw [ht]
    rw [ByteArray.toList_data_append, hE]
    simp only [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left h3, Nat.sub_zero,
      Nat.add_sub_cancel_left, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    exact List.take_of_length_le (by simp)

theorem head_ne {w0 w : ByteArray} {b : UInt8} {ts : List (ByteArray × Tok α)} (hw : AllWs w0) (hb : b ≠ 0xEF) :
    (render ((w0, .punct b) :: ts) ++ w).data.toList.head? ≠ some 0xEF := by
  rw [ByteArray.toList_data_append, render_cons, punct_bytes]
  have key : ∀ l : List UInt8, (∀ x ∈ l, isWs x = true) → ∀ r : List UInt8, (l ++ b :: r).head? ≠ some 0xEF := by
    intro l hl r
    cases l with
    | nil => simpa using hb
    | cons x l =>
      have := hl x List.mem_cons_self
      intro h
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
      subst h
      exact absurd this (by decide)
  have := key w0.data.toList (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < w0.size := by simpa using hk
    simpa [ByteArray.getElem_eq_getElem_data] using hw k hk') ((render ts).data.toList ++ w.data.toList)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- The size of the body within the limits of the options. -/
theorem size_within {o : ReadOptions} {X : List Char} {n B : Nat} (hl : (utf8String X).length = n) (hs : B + n < USize.size)
    (hm : ∀ m, o.limits.maxBytes = some m → B + n ≤ m + B) : Limits.within o.limit.size (utf8String X).length := by
  intro m hm'
  simp only [ReadOptions.limit, Option.some.injEq] at hm'
  subst hm'
  split
  · omega
  · next k hk => have := hm k hk; omega

/-- A text with the array at the root, in the form in which `read_root` gives it: the byte order mark, of `B` bytes, the tokens
`ts`, each after its white space, and the white space `w`. The tokens are `[`, the elements `es` separated by `,`, and `]`; each
element is read as its value, and has no white space around it. The limit on the depth leaves room for the array, and the text
is within the limit `maxBytes`, the byte order mark not counted. -/
structure RootForm [FromJson α] (o : StreamOptions) (t : ByteArray) (B : Nat) (ts : List (ByteArray × Tok α)) (w : ByteArray)
    (es : List (ByteArray × α)) : Prop where
  root : o.target = .root
  bom : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)
  ws : ∀ p ∈ ts, AllWs p.1
  ws_end : AllWs w
  text : t = t.extract 0 B ++ render ts ++ w
  toks : ts.map (·.2) = .punct 0x5B :: elemsTok es ++ [.punct 0x5D]
  valid : ∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2 ∧ Tight e.1
  depth : tooDeep o 1 = false
  limit : ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B

/-- What `read` reads at the root is in this form, and the values returned are those of the elements. -/
theorem root_form [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) (hroot : o.target = .root) :
    ∃ B ts w es, RootForm o t B ts w es ∧ xs.toList = es.map (·.2) := by
  obtain ⟨r, ts, w, es, ht, htext, hks, hxs, hval, -, hdeep, hlim⟩ := read_root hs h hroot
  exact ⟨r.bomBytes, ts, w, es, ⟨hroot, ht.bom, ht.ws, ht.ws_end, htext, hks, hval, hdeep, hlim⟩, hxs⟩

/-- **A text with the array at the root, in this form, is a document**: `Doc.parseBytes` accepts it with the options of the
reader. -/
theorem RootForm.accepted [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {es : List (ByteArray × α)} (F : RootForm o t B ts w es) (hs : t.size < USize.size) :
    ∃ d, Doc.parseBytes t o.read = .ok d := by
  have hks := F.toks
  have htext := F.text
  obtain ⟨w0, ts1, rfl, -⟩ := snd_cons hks
  rw [ByteArray.append_assoc] at htext
  obtain ⟨hX, hsz⟩ := body_eq (o := o.read) htext F.bom (head_ne (b := 0x5B) (ts := ts1) (w := w)
    (F.ws _ List.mem_cons_self) (by decide))
  have hes : ∀ e ∈ es, ∃ c, Val o.read.limits.maxDigits e.1.data.toList c ∧ Fine (elemOptions o) c := fun e he => by
    obtain ⟨d, hd, -⟩ := parse_of_fromBytes (F.valid e he).1
    obtain ⟨c, hv, hf, -⟩ := part_of_parse rfl hd
    exact ⟨c, hv, hf⟩
  obtain ⟨W, R, cs, hW, hWR, hR, hdR, hQ⟩ := array_text _ _ es _ hks F.ws hes
  obtain ⟨hw1, hw2⟩ := wsChars_ok F.ws_end
  have hj : JsonText (W ++ R ++ wsChars w) (.array cs) := jsonText_iff.mpr ⟨W, R, wsChars w, hW, hw1, rfl, hR⟩
  have hT : utf8String (W ++ R ++ wsChars w) = (Doc.body t o.read).data.toList := by
    rw [hX, ByteArray.toList_data_append, utf8String_append, hWR, hw2]
  have hdm : (elemOptions o).limits.maxDepth = o.read.limits.maxDepth.map (· - 1) := by
    rw [elemOptions_eq, outer_root F.root]
  refine (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine size_within (n := (render ((w0, .punct 0x5B) :: ts1) ++ w).size) (B := B) ?_ (by omega)
      (fun m hm => by have := F.limit m hm; omega)
    rw [hT, hX]; simp
  · intro m hm
    replace hm : o.read.limits.maxDepth = some m := hm
    have h1 : ¬ m < 1 := by simpa [Stream.tooDeep, hm] using F.depth
    have : Content.depthElements cs ≤ m - 1 := Content.depthElements_le.2 fun c hc =>
      (hQ c hc).1 (m - 1) (by rw [hdm, hm]; rfl)
    simp only [Content.depth]
    omega
  · intro n hn
    rw [numerals_ws hW hw1 hR.numbered.closed] at hn
    exact hdR n hn
  · intro us hus
    obtain ⟨c, hc, hu⟩ := Content.mem_stringsElements.1 hus
    exact (hQ c hc).2.1 us hu
  · simp only [Content.treat?, Option.isSome_map]
    exact treatElements_isSome fun c hc => (hQ c hc).2.2

/-- **What the reader reads at the root, a document reads**: where `read` reads one piece `t` with the array at the root,
`Doc.parseBytes` accepts `t` with the same options. -/
theorem read_root_accepted [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) (hroot : o.target = .root) :
    ∃ d, Doc.parseBytes t o.read = .ok d := by
  obtain ⟨B, ts, w, es, F, -⟩ := root_form hs h hroot
  exact F.accepted hs

open Internal.Machine in
theorem blank_mid {A w R : ByteArray} (hw : AllWs w) : Blank (A ++ w ++ R) A.size (A.size + w.size) := by
  refine ⟨by omega, fun k h1 h2 => ⟨by simp only [ByteArray.size_append]; omega, ?_⟩⟩
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right h1]
  exact hw _ (by omega)

theorem get_mid {A R : ByteArray} {b : UInt8} : (A ++ ByteArray.empty.push b ++ R)[A.size]? = some b := by
  rw [getElem?_pos (h := by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega),
    ByteArray.getElem_append_left (by simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega),
    ByteArray.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self]
  rfl

open Internal.Machine in
/-- The elements and the `]` after them, in bytes. -/
theorem elems_bytes : ∀ (es : List (ByteArray × α)) (e : ByteArray × α) (A Rest : ByteArray) (ts : List (ByteArray × Tok α)),
    ts.map (·.2) = .elem e.1 e.2 :: sepTail es ++ [.punct 0x5D] → (∀ p ∈ ts, AllWs p.1) →
    ∃ ps E, ps.map Prod.snd = (e :: es).map Prod.fst ∧ Elems (A ++ render ts ++ Rest) A.size ps E
  | [], e, A, Rest, ts, hts, hws => by
    obtain ⟨w1, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨w2, rfl⟩ := snd_one hts1
    have hw1 := hws _ List.mem_cons_self
    have hw2 := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have ea : A ++ render [(w1, .elem e.1 e.2), (w2, .punct 0x5D)] ++ Rest =
        A ++ w1 ++ (e.1 ++ (w2 ++ ByteArray.empty.push 0x5D ++ Rest)) := by
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    refine ⟨[(A.size + w1.size, e.1)], A.size + w1.size + e.1.size + w2.size + 1, rfl, ?_⟩
    rw [ea]
    refine .last (blank_mid hw1) ⟨A ++ w1, w2 ++ ByteArray.empty.push 0x5D ++ Rest, by
      simp only [ByteArray.append_assoc], by simp⟩ ?_ ?_
    · have := blank_mid (A := A ++ w1 ++ e.1) (R := ByteArray.empty.push 0x5D ++ Rest) hw2
      simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at this ⊢
      exact this
    · have := get_mid (A := A ++ w1 ++ e.1 ++ w2) (R := Rest) (b := 0x5D)
      simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at this ⊢
      exact this
  | e' :: es, e, A, Rest, ts, hts, hws => by
    obtain ⟨w1, ts1, rfl, hts1⟩ := snd_cons hts
    rw [sepTail_cons] at hts1
    obtain ⟨w2, ts2, rfl, hts2⟩ := snd_cons hts1
    have hw1 := hws _ List.mem_cons_self
    have hw2 := hws _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨ps, E, hps, hE⟩ := elems_bytes es e' (A ++ w1 ++ e.1 ++ w2 ++ ByteArray.empty.push 0x2C) Rest ts2
      (by rw [hts2]; rfl) (fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
    have ea : A ++ render ((w1, .elem e.1 e.2) :: (w2, .punct 0x2C) :: ts2) ++ Rest =
        A ++ w1 ++ e.1 ++ w2 ++ ByteArray.empty.push 0x2C ++ render ts2 ++ Rest := by
      simp only [render, Tok.bytes, ByteArray.append_assoc]
    refine ⟨(A.size + w1.size, e.1) :: ps, E, by rw [List.map_cons, hps]; rfl, ?_⟩
    rw [ea]
    have hq : (A ++ w1 ++ e.1 ++ w2 ++ ByteArray.empty.push 0x2C).size = A.size + w1.size + e.1.size + w2.size + 1 := by
      simp
    refine .cons (q := A.size + w1.size + e.1.size + w2.size) ?_ ⟨A ++ w1,
      w2 ++ ByteArray.empty.push 0x2C ++ render ts2 ++ Rest, by simp only [ByteArray.append_assoc], by simp⟩ ?_ ?_
      (hq ▸ hE)
    · have := blank_mid (A := A) (R := e.1 ++ w2 ++ ByteArray.empty.push 0x2C ++ render ts2 ++ Rest) hw1
      simpa only [ByteArray.append_assoc] using this
    · have := blank_mid (A := A ++ w1 ++ e.1) (R := ByteArray.empty.push 0x2C ++ render ts2 ++ Rest) hw2
      simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at this ⊢
      exact this
    · have := get_mid (A := A ++ w1 ++ e.1 ++ w2) (R := render ts2 ++ Rest) (b := 0x2C)
      simp only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] at this ⊢
      exact this

open Internal.Machine in
/-- An array, in bytes. -/
theorem array_bytes (es : List (ByteArray × α)) (A Rest w0 : ByteArray) (ts1 : List (ByteArray × Tok α))
    (hts1 : ts1.map (·.2) = elemsTok es ++ [.punct 0x5D]) (hws : ∀ p ∈ ts1, AllWs p.1) :
    ∃ ps E, ps.map Prod.snd = es.map Prod.fst ∧
      ArrayIn (A ++ render ((w0, .punct 0x5B) :: ts1) ++ Rest) (A.size + w0.size) ps E := by
  have h0 : (A ++ render ((w0, .punct 0x5B) :: ts1) ++ Rest)[A.size + w0.size]? = some 0x5B := by
    have := get_mid (A := A ++ w0) (R := render ts1 ++ Rest) (b := 0x5B)
    simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_append] at this ⊢
    exact this
  cases es with
  | nil =>
    obtain ⟨wk, rfl⟩ := snd_one hts1
    have hw := hws _ List.mem_cons_self
    refine ⟨[], _, rfl, .empty (q := A.size + w0.size + 1 + wk.size) h0 ?_ ?_⟩
    · have := blank_mid (A := A ++ w0 ++ ByteArray.empty.push 0x5B) (R := ByteArray.empty.push 0x5D ++ Rest) hw
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_append, ByteArray.size_push,
        ByteArray.size_empty, ByteArray.append_empty, Nat.add_assoc, Nat.zero_add] at this ⊢
      exact this
    · have := get_mid (A := A ++ w0 ++ ByteArray.empty.push 0x5B ++ wk) (R := Rest) (b := 0x5D)
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_append, ByteArray.size_push,
        ByteArray.size_empty, ByteArray.append_empty, Nat.add_assoc, Nat.zero_add] at this ⊢
      exact this
  | cons e es =>
    rw [elemsTok_cons] at hts1
    obtain ⟨ps, E, hps, hE⟩ := elems_bytes es e (A ++ w0 ++ ByteArray.empty.push 0x5B) Rest ts1 hts1 hws
    refine ⟨ps, E, hps, .elems h0 ?_⟩
    simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_append, ByteArray.size_push,
      ByteArray.size_empty] at hE ⊢
    exact hE

theorem tight_iff_bare {x : ByteArray} : Tight x ↔ Internal.Machine.Bare x := Iff.rfl

open Internal.Machine in
/-- **A text with the array at the root, in this form, is a document with the same elements**: `Doc.parseBytes` accepts it
with the options of the reader, and the root is an array whose elements have, in their order, the texts `es.map Prod.fst`. -/
theorem RootForm.sources [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {es : List (ByteArray × α)} (F : RootForm o t B ts w es) (hs : t.size < USize.size) :
    ∃ (d : Doc) (ns : Array d.Node), Doc.parseBytes t o.read = .ok d ∧ d.root.elems? = .ok ns ∧
      ns.map Doc.Node.source = (es.map Prod.fst).toArray := by
  obtain ⟨d, hd⟩ := F.accepted hs
  have hks := F.toks
  have htext := F.text
  obtain ⟨w0, ts1, rfl, hts1⟩ := snd_cons hks
  rw [ByteArray.append_assoc] at htext
  obtain ⟨hX, -⟩ := body_eq (o := o.read) htext F.bom (head_ne (b := 0x5B) (ts := ts1) (w := w)
    (F.ws _ List.mem_cons_self) (by decide))
  have hb : d.bytes = ByteArray.empty ++ render ((w0, .punct 0x5B) :: ts1) ++ w := by
    rw [(Doc.parse_says hd).2.1, hX, ByteArray.empty_append]
  obtain ⟨ps, E, hps, hA⟩ := array_bytes es ByteArray.empty w w0 ts1 hts1
    (fun p hp => F.ws p (List.mem_cons_of_mem _ hp))
  have hw : Blank d.bytes 0 w0.size := by
    have := blank_mid (A := ByteArray.empty) (R := ByteArray.empty.push 0x5B ++ render ts1 ++ w)
      (F.ws _ List.mem_cons_self)
    rw [hb]
    simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_empty, Nat.zero_add] at this ⊢
    exact this
  rw [← hb, ByteArray.size_empty, Nat.zero_add] at hA
  have hdocs : ∀ p ∈ ps, ∃ d' : Doc, d'.bytes = p.2 ∧ Bare p.2 := fun p hp => by
    have hm : p.2 ∈ es.map Prod.fst := hps ▸ List.mem_map_of_mem hp
    obtain ⟨e, he, he2⟩ := List.mem_map.1 hm
    rw [← he2]
    exact ⟨(doc_of_fromBytes rfl (F.valid e he).1).choose, (doc_of_fromBytes rfl (F.valid e he).1).choose_spec,
      tight_iff_bare.1 (F.valid e he).2⟩
  obtain ⟨-, -, ns, hns, hsz, hpl⟩ := root_elems hw hA hdocs
  refine ⟨d, ns, hd, hns, ?_⟩
  rw [sources_eq hsz hpl, hps]

/-- **What the reader reads at the root, a document reads, with the same elements**: where `read` reads one piece `t` with
the array at the root, `Doc.parseBytes` accepts `t` with the same options; the root is an array whose elements have, in their
order, the texts `es.map Prod.fst`, from which `fromBytes?` reads the values returned. -/
theorem read_root_elems [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) (hroot : o.target = .root) :
    ∃ (d : Doc) (ns : Array d.Node) (es : List (ByteArray × α)), Doc.parseBytes t o.read = .ok d ∧ d.root.elems? = .ok ns ∧
      ns.map Doc.Node.source = (es.map Prod.fst).toArray ∧ xs.toList = es.map Prod.snd ∧
      ∀ e ∈ es, fromBytes? α e.1 (elemOptions o) = .ok e.2 := by
  obtain ⟨B, ts, w, es, F, hxs⟩ := root_form hs h hroot
  obtain ⟨d, ns, hd, hns, hsrc⟩ := F.sources hs
  exact ⟨d, ns, es, hd, hns, hsrc, hxs, fun e he => (F.valid e he).1⟩

/-- The bytes `x` are a name `K`, the string `us`, with white space around it. -/
@[expose] def NameB (md : Option Nat) (x : List UInt8) (us : List UInt16) : Prop :=
  ∃ W1 K W2, Ws W1 ∧ Ws W2 ∧ utf8String (W1 ++ K ++ W2) = x ∧ StringText K us ∧ DigitsIn md K

/-- A name, read as the string `n`: within the limit on strings, and treated as the code units of `n`. -/
@[expose] def NameOk (p : ReadOptions) (us : List UInt16) (n : String) : Prop :=
  (∀ m, p.limits.maxStringLength = some m → us.length ≤ m) ∧ p.treatment.string us = some (utf16String n.toList)

theorem name_of_fromBytes {x : ByteArray} {p : ReadOptions} {n : String} (hb : p.skipBom = false)
    (h : fromBytes? String x p = .ok n) : ∃ us, NameB p.limits.maxDigits x.data.toList us ∧ NameOk p us n := by
  obtain ⟨d, hd, hr⟩ := parse_of_fromBytes h
  obtain ⟨c, ⟨W1, K, W2, hW1, hW2, hx, hK, hdK⟩, ⟨-, hstr, -⟩, hs⟩ := part_of_parse hb hd
  obtain ⟨us, rfl, hus⟩ := hs.str?_ok.1 hr
  have ho : d.options = p := (Doc.parse_says hd).1
  have hst := Doc.stringOf_treatment.1 hus
  rw [ho] at hst
  have hK' : StringText K us := by cases hK with | string h => exact h
  refine ⟨us, ⟨W1, K, W2, hW1, hW2, hx, hK', hdK⟩, fun m hm => hstr us List.mem_cons_self m hm, ?_⟩
  unfold ReadOptions.stringTreatment at hst
  split at hst
  · next hon =>
    simp only [Treatment.string, Option.map_eq_some_iff] at hst
    obtain ⟨cs, h1, h2⟩ := hst
    rw [LoneSurrogates.reject_apply_iff] at h1
    rw [utf16String_inj] at h2
    simp only [Treatment.string, ReadOptions.treatment, hon, h1, h2]
  · exact hst

/-- What is known of a member of the object, given as its name and what it says. -/
@[expose] def GoodParts (o : StreamOptions) (m : StreamTrace.Member α) (p : List UInt16 × Content) : Prop :=
  NameOk o.read p.1 m.name ∧ Fine (valueOptions o 1) p.2

/-- Each member with what is known of it. -/
inductive Goods (o : StreamOptions) : List (StreamTrace.Member α) → List (List UInt16 × Content) → Prop
  | nil : Goods o [] []
  | cons {m : StreamTrace.Member α} {p : List UInt16 × Content} {ms : List (StreamTrace.Member α)}
      {ps : List (List UInt16 × Content)} (h : GoodParts o m p) (hs : Goods o ms ps) : Goods o (m :: ms) (p :: ps)

/-- The array as the value of a member is within the limits for such a value. -/
theorem array_fine {o : StreamOptions} {nm : String} (hm : o.target = .member nm) (hdeep : tooDeep o 2 = false)
    {cs : List Content} (h : ∀ c ∈ cs, Fine (elemOptions o) c) : Fine (valueOptions o 1) (.array cs) := by
  have hdm : (elemOptions o).limits.maxDepth = o.read.limits.maxDepth.map (· - 2) := by
    rw [elemOptions_eq, outer_member hm]
  refine ⟨fun m hm' => ?_, fun us hus => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hm'
    have h2 : ¬ k < 2 := by simpa [Stream.tooDeep, hk] using hdeep
    have : Content.depthElements cs ≤ k - 2 := Content.depthElements_le.2 fun c hc =>
      (h c hc).1 (k - 2) (by rw [hdm, hk]; rfl)
    simp only [Content.depth]
    omega
  · obtain ⟨c, hc, hu⟩ := Content.mem_stringsElements.1 hus
    exact (h c hc).2.1 us hu
  · simp only [Content.treat?, Option.isSome_map]
    exact treatElements_isSome fun c hc => (h c hc).2.2

theorem member_text [FromJson α] {o : StreamOptions} {nm : String} (hm : o.target = .member nm)
    (hdeep : tooDeep o 2 = false) (m : StreamTrace.Member α) (ts : List (ByteArray × Tok α)) (hts : ts.map (·.2) = m.toks)
    (hws : ∀ p ∈ ts, AllWs p.1) (hv : m.Valid o) :
    ∃ L M Tr p, Ws L ∧ Ws Tr ∧ utf8String (L ++ M ++ Tr) = (render ts).data.toList ∧ MemberText .none M p ∧
      DigitsIn o.read.limits.maxDigits M ∧ GoodParts o m p := by
  cases m with
  | other x n y v =>
    obtain ⟨hn, hy, -⟩ := hv
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨wb, ts2, rfl, hts2⟩ := snd_cons hts1
    obtain ⟨wc, rfl⟩ := snd_one hts2
    obtain ⟨us, ⟨W1, K, W2, hW1, hW2, hx, hK, hdK⟩, hok⟩ := name_of_fromBytes rfl hn
    obtain ⟨d, hd, -⟩ := parse_of_fromBytes hy
    obtain ⟨c, ⟨Y1, V, Y2, hY1, hY2, hyv, hV, hdV⟩, hf, -⟩ := part_of_parse rfl hd
    obtain ⟨ha1, ha2⟩ := wsChars_ok (hws _ List.mem_cons_self)
    obtain ⟨hb1, hb2⟩ := wsChars_ok (hws _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨hc1, hc2⟩ := wsChars_ok (hws _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hs : Structural ':' (W2 ++ wsChars wb ++ ':' :: (wsChars wc ++ Y1)) :=
      ⟨_, _, rfl, ws_append hW2 hb1, ws_append hc1 hY1⟩
    refine ⟨wsChars wa ++ W1, K ++ (W2 ++ wsChars wb ++ ':' :: (wsChars wc ++ Y1)) ++ V, Y2, (us, c), ws_append ha1 hW1,
      hY2, ?_, .mk hK hs hV, digits_sep hK.closed hs (by decide) (by decide) hdK hdV, hok, hf⟩
    simp only [utf8String_append, List.append_assoc, utf8String_cons] at hx hyv ⊢
    simp only [render_cons, render_nil, ha2, hb2, hc2, Tok.bytes, ← hx, ← hyv, List.append_assoc,
      List.append_nil]
    rfl
  | target x n es =>
    obtain ⟨hn, hes⟩ := hv
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons (ks := .punct 0x3A :: .punct 0x5B :: elemsTok es ++ [.punct 0x5D])
      (by rw [hts]; rfl)
    obtain ⟨wb, ts2, rfl, hts2⟩ := snd_cons hts1
    obtain ⟨us, ⟨W1, K, W2, hW1, hW2, hx, hK, hdK⟩, hok⟩ := name_of_fromBytes rfl hn
    have hes' : ∀ e ∈ es, ∃ c, Val o.read.limits.maxDigits e.1.data.toList c ∧ Fine (elemOptions o) c := fun e he => by
      obtain ⟨d, hd, -⟩ := parse_of_fromBytes (hes e he).1
      obtain ⟨c, hv, hf, -⟩ := part_of_parse rfl hd
      exact ⟨c, hv, hf⟩
    obtain ⟨W, R, cs, hW, hWR, hR, hdR, hQ⟩ := array_text _ _ es ts2 hts2
      (fun p hp => hws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) hes'
    obtain ⟨ha1, ha2⟩ := wsChars_ok (hws _ List.mem_cons_self)
    obtain ⟨hb1, hb2⟩ := wsChars_ok (hws _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hs : Structural ':' (W2 ++ wsChars wb ++ ':' :: W) := ⟨_, _, rfl, ws_append hW2 hb1, hW⟩
    refine ⟨wsChars wa ++ W1, K ++ (W2 ++ wsChars wb ++ ':' :: W) ++ R, [], (us, .array cs), ws_append ha1 hW1,
      fun _ h => (nomatch h), ?_, .mk hK hs hR, digits_sep hK.closed hs (by decide) (by decide) hdK hdR, hok,
      array_fine hm hdeep hQ⟩
    simp only [utf8String_append, List.append_assoc, utf8String_cons] at hx hWR ⊢
    simp only [render_cons, ha2, hb2, Tok.bytes, ← hx, ← hWR, List.append_assoc, List.append_nil,
      utf8String_nil]
    rfl

theorem members_tail [FromJson α] {o : StreamOptions} {nm : String} (hm : o.target = .member nm)
    (hdeep : tooDeep o 2 = false) : ∀ (ms : List (StreamTrace.Member α)) (ts : List (ByteArray × Tok α))
    (R0 W0 : List Char) (p0 : List UInt16 × Content), MemberText .none R0 p0 → DigitsIn o.read.limits.maxDigits R0 →
    Ws W0 → ts.map (·.2) = ms.flatMap (fun m => .punct 0x2C :: m.toks) → (∀ p ∈ ts, AllWs p.1) → (∀ m ∈ ms, m.Valid o) →
    ∃ R W ps, MembersText .none R (p0 :: ps) ∧ DigitsIn o.read.limits.maxDigits R ∧ Goods o ms ps ∧
      Ws W ∧ utf8String (R ++ W) = utf8String (R0 ++ W0) ++ (render ts).data.toList
  | [], ts, R0, W0, p0, hv, hd, hw, hts, _, _ => by
    have : ts = [] := List.map_eq_nil_iff.1 hts
    subst this
    exact ⟨R0, W0, [], .single hv, hd, .nil, hw, by simp [render]⟩
  | m :: ms, ts, R0, W0, p0, hv, hd, hw, hts, hws, hms => by
    rw [List.flatMap_cons, List.cons_append] at hts
    obtain ⟨wa, ts1, rfl, hts1⟩ := snd_cons hts
    obtain ⟨tsm, ts2, rfl, htsm, hts2⟩ := List.map_eq_append_iff.1 hts1
    obtain ⟨L, M, Tr, p, hL, hTr, hx, hM, hdM, hg⟩ := member_text hm hdeep m tsm htsm
      (fun q hq => hws q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))) (hms m List.mem_cons_self)
    obtain ⟨R', W', ps', hE, hdR, hgs, hW', heq⟩ := members_tail hm hdeep ms ts2 M Tr p hM hdM hTr hts2
      (fun q hq => hws q (List.mem_cons_of_mem _ (List.mem_append_right _ hq)))
      (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))
    obtain ⟨ha1, ha2⟩ := wsChars_ok (hws _ List.mem_cons_self)
    have hs : Structural ',' (W0 ++ wsChars wa ++ ',' :: L) := ⟨_, _, rfl, ws_append hw ha1, hL⟩
    refine ⟨R0 ++ (W0 ++ wsChars wa ++ ',' :: L) ++ R', W', p :: ps', .cons hv hs hE,
      digits_sep hv.numbered.closed hs (by decide) (by decide) hd hdR, .cons hg hgs, hW', ?_⟩
    simp only [utf8String_append, List.append_assoc, utf8String_cons] at heq hx ⊢
    rw [heq, render_cons, render_append', punct_bytes, ha2, ← hx]
    simp only [List.append_assoc]
    rfl

/-- An object: its tokens, with white space before each, are white space and then the text of an object. -/
theorem object_text [FromJson α] {o : StreamOptions} {nm : String} (hm : o.target = .member nm)
    (hdeep : tooDeep o 2 = false) (m : StreamTrace.Member α) (ms : List (StreamTrace.Member α))
    (ts : List (ByteArray × Tok α)) (hts : ts.map (·.2) = objPre (m :: ms) ++ [.punct 0x7D]) (hws : ∀ p ∈ ts, AllWs p.1)
    (hv : ∀ m' ∈ m :: ms, m'.Valid o) :
    ∃ W R ps, Ws W ∧ utf8String (W ++ R) = (render ts).data.toList ∧ ValueText .none R (.object ps) ∧
      DigitsIn o.read.limits.maxDigits R ∧ Goods o (m :: ms) ps := by
  simp only [objPre, List.map_cons, joinSep, List.flatMap_map, List.cons_append, List.append_assoc] at hts
  obtain ⟨w0, ts1, rfl, hts1⟩ := snd_cons hts
  obtain ⟨tsm, ts2, rfl, htsm, hts2⟩ := List.map_eq_append_iff.1 hts1
  obtain ⟨ts3, ts4, rfl, hts3, hts4⟩ := List.map_eq_append_iff.1 hts2
  obtain ⟨wk, rfl⟩ := snd_one hts4
  obtain ⟨L, M, Tr, p, hL, hTr, hx, hM, hdM, hg⟩ := member_text hm hdeep m tsm htsm
    (fun q hq => hws q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))) (hv m List.mem_cons_self)
  obtain ⟨R', W', ps', hE, hdR, hgs, hW', heq⟩ := members_tail hm hdeep ms ts3 M Tr p hM hdM hTr hts3
    (fun q hq => hws q (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hq))))
    (fun m' hm' => hv m' (List.mem_cons_of_mem _ hm'))
  obtain ⟨h01, h02⟩ := wsChars_ok (hws _ List.mem_cons_self)
  obtain ⟨hk1, hk2⟩ := wsChars_ok (hws (wk, .punct 0x7D) (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ List.mem_cons_self))))
  have hb : Structural '{' ('{' :: L) := ⟨[], _, rfl, fun _ h => (nomatch h), hL⟩
  have he : Structural '}' (W' ++ wsChars wk ++ ['}']) := ⟨_, [], rfl, ws_append hW' hk1, fun _ h => (nomatch h)⟩
  refine ⟨wsChars w0, '{' :: L ++ R' ++ (W' ++ wsChars wk ++ ['}']), p :: ps', h01, ?_, .object (.members hb hE he),
    digits_bracket hE.numbered.closed hb he (by decide) (by decide) (by decide) (by decide) hdR, .cons hg hgs⟩
  simp only [utf8String_append, List.append_assoc, utf8String_cons] at heq hx ⊢
  rw [render_cons, render_append', render_append', render_cons, render_nil, punct_bytes, punct_bytes, h02, hk2, ← hx]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  rw [← List.append_assoc (utf8String R'), heq]
  simp only [List.append_assoc]
  rfl

theorem Goods.mem {o : StreamOptions} {ms : List (StreamTrace.Member α)} {ps : List (List UInt16 × Content)}
    (h : Goods o ms ps) : ∀ p ∈ ps, ∃ m ∈ ms, GoodParts o m p := by
  induction h with
  | nil => intro p hp; cases hp
  | cons hg _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, List.mem_cons_self, hg⟩
    · obtain ⟨m, hm, h⟩ := ih p hp
      exact ⟨m, List.mem_cons_of_mem _ hm, h⟩

theorem treatMembers_eq {o : StreamOptions} {ms : List (StreamTrace.Member α)} {ps : List (List UInt16 × Content)}
    (h : Goods o ms ps) : ∃ ps', Content.treatMembers? o.read.treatment ps = some ps' ∧
      ps'.map (·.1) = ms.map fun m => utf16String m.name.toList := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons m p ms ps hg _ ih =>
    obtain ⟨ps', h1, h2⟩ := ih
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 hg.2.2.2
    obtain ⟨k, c⟩ := p
    refine ⟨(utf16String m.name.toList, c') :: ps', ?_, by rw [List.map_cons, List.map_cons, h2]⟩
    have hk : o.read.treatment.string k = some (utf16String m.name.toList) := hg.1.2
    have hc' : c.treat? o.read.treatment = some c' := hc
    simp only [Content.treatMembers?, hk, hc', h1]

/-- The object is not refused by the treatment: with `reject`, the names, as the strings that the reader compares, are
distinct, and so are their code units after the treatment of lone surrogates. -/
theorem treat_object {o : StreamOptions} {ms : List (StreamTrace.Member α)} {ps : List (List UInt16 × Content)}
    (h : Goods o ms ps) (hnd : o.read.repeatedNames = .reject → (ms.map StreamTrace.Member.name).Nodup) :
    ((Content.object ps).treat? o.read.treatment).isSome := by
  obtain ⟨ps', h1, h2⟩ := treatMembers_eq h
  have hr : o.read.treatment.repeatedNames = if o.read.repeatedNames == .reject then some .reject else none := rfl
  simp only [Content.treat?, h1, Option.bind_some, Option.isSome_map, Treatment.members, hr]
  by_cases hrej : o.read.repeatedNames = .reject
  · have : (names ps').Nodup := by
      rw [names, h2, show (fun m : StreamTrace.Member α => utf16String m.name.toList) =
        (fun s : String => utf16String s.toList) ∘ StreamTrace.Member.name from rfl, ← List.map_map]
      exact List.Pairwise.map _ (fun a b hab e => hab (String.toList_inj.1 (utf16String_inj.1 e))) (hnd hrej)
    simp [hrej, RepeatedNames.apply, this]
  · simp [hrej]

/-- A text with the array in a member, in the form in which `read_member` gives it: the byte order mark, of `B` bytes, the tokens
`ts`, each after its white space, and the white space `w`. The tokens are `{`, the members separated by `,`, and `}`; one member
is that with the array, named `nm`, with the elements `es`; the others have other names. Each name is read as its string, each
other member as its tree and each element as its value, with no white space around them. With `repeatedNames := .reject` the
names are distinct; the limit on the depth leaves room for the object and the array, and the text is within the limit
`maxBytes`, the byte order mark not counted. -/
structure MemberForm [FromJson α] (o : StreamOptions) (t : ByteArray) (B : Nat) (ts : List (ByteArray × Tok α)) (w : ByteArray)
    (before : List (StreamTrace.Member α)) (x : ByteArray) (nm : String) (es : List (ByteArray × α))
    (after : List (StreamTrace.Member α)) : Prop where
  target : o.target = .member nm
  bom : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)
  ws : ∀ p ∈ ts, AllWs p.1
  ws_end : AllWs w
  text : t = t.extract 0 B ++ render ts ++ w
  toks : ts.map (·.2) = objPre (before ++ .target x nm es :: after) ++ [.punct 0x7D]
  fit : ∀ m ∈ before ++ after, m.isTarget = false ∧ m.Fits o
  valid : ∀ m ∈ before ++ .target x nm es :: after, m.Valid o
  distinct : o.read.repeatedNames = .reject → ((before ++ .target x nm es :: after).map StreamTrace.Member.name).Nodup
  depth : tooDeep o 2 = false
  limit : ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B

/-- What `read` reads in a member is in this form; the values returned are those of the elements, and the other members
returned are those kept. -/
theorem member_form [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) {nm : String}
    (hm : o.target = .member nm) :
    ∃ B ts w before x es after, MemberForm o t B ts w before x nm es after ∧ xs.toList = es.map (·.2) ∧
      others = (keepOthers o.read.repeatedNames ((before ++ after).flatMap Member.pairs)).1.filterMap id := by
  obtain ⟨r, ts, w, before, x, es, after, ht, htext, hks, hfit, hval, hxs, ho, hnd, hdeep, hlim⟩ := read_member hs h hm
  exact ⟨r.bomBytes, ts, w, before, x, es, after,
    ⟨hm, ht.bom, ht.ws, ht.ws_end, htext, hks, hfit, hval, hnd, hdeep, hlim⟩, hxs, ho⟩

/-- **A text with the array in a member, in this form, is a document**: `Doc.parseBytes` accepts it with the options of the
reader. -/
theorem MemberForm.accepted [FromJson α] {o : StreamOptions} {t : ByteArray} {B : Nat} {ts : List (ByteArray × Tok α)}
    {w : ByteArray} {before after : List (StreamTrace.Member α)} {x : ByteArray} {nm : String} {es : List (ByteArray × α)}
    (F : MemberForm o t B ts w before x nm es after) (hs : t.size < USize.size) : ∃ d, Doc.parseBytes t o.read = .ok d := by
  have hm := F.target
  have hdeep := F.depth
  have hks := F.toks
  have hval := F.valid
  have hnd := F.distinct
  have htext := F.text
  obtain ⟨m0, ms0, hms⟩ : ∃ m0 ms0, before ++ StreamTrace.Member.target x nm es :: after = m0 :: ms0 := by
    cases before with
    | nil => exact ⟨_, _, rfl⟩
    | cons m ms => exact ⟨m, _, rfl⟩
  rw [hms] at hks hval hnd
  have hks' := hks
  simp only [objPre, List.cons_append] at hks'
  obtain ⟨w0, ts1, rfl, -⟩ := snd_cons hks'
  rw [ByteArray.append_assoc] at htext
  obtain ⟨hX, hsz⟩ := body_eq (o := o.read) htext F.bom (head_ne (b := 0x7B) (ts := ts1) (w := w)
    (F.ws _ List.mem_cons_self) (by decide))
  obtain ⟨W, R, ps, hW, hWR, hR, hdR, hg⟩ := object_text hm hdeep m0 ms0 _ hks F.ws hval
  obtain ⟨hw1, hw2⟩ := wsChars_ok F.ws_end
  have hj : JsonText (W ++ R ++ wsChars w) (.object ps) := jsonText_iff.mpr ⟨W, R, wsChars w, hW, hw1, rfl, hR⟩
  have hT : utf8String (W ++ R ++ wsChars w) = (Doc.body t o.read).data.toList := by
    rw [hX, ByteArray.toList_data_append, utf8String_append, hWR, hw2]
  refine (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨?_, ?_, ?_, ?_⟩, treat_object hg hnd⟩
  · refine size_within (n := (render ((w0, .punct 0x7B) :: ts1) ++ w).size) (B := B) ?_ (by omega)
      (fun m hm => by have := F.limit m hm; omega)
    rw [hT, hX]; simp
  · intro m hm'
    replace hm' : o.read.limits.maxDepth = some m := hm'
    have h1 : ¬ m < 2 := by simpa [Stream.tooDeep, hm'] using hdeep
    have : Content.depthMembers ps ≤ m - 1 := Content.depthMembers_le.2 fun p hp => by
      obtain ⟨_, _, hgp⟩ := hg.mem p hp
      exact hgp.2.1 (m - 1) (by simp only [valueOptions, hm', Option.map_some])
    simp only [Content.depth]
    omega
  · intro n hn
    rw [numerals_ws hW hw1 hR.numbered.closed] at hn
    exact hdR n hn
  · intro us hus
    obtain ⟨p, hp, hu⟩ := Content.mem_stringsMembers.1 hus
    obtain ⟨_, _, hgp⟩ := hg.mem p hp
    rcases hu with rfl | hu
    · exact hgp.1.1
    · exact hgp.2.2.1 us hu

/-- **What the reader reads in a member, a document reads**: where `read` reads one piece `t` with the array as the value of a
member, `Doc.parseBytes` accepts `t` with the same options. -/
theorem read_member_accepted [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) {nm : String}
    (hm : o.target = .member nm) : ∃ d, Doc.parseBytes t o.read = .ok d := by
  obtain ⟨B, ts, w, before, x, es, after, F, -, -⟩ := member_form hs h hm
  exact F.accepted hs

theorem mapM_ok {β γ ε : Type} (g : β → Except ε γ) : ∀ es : List (β × γ), (∀ e ∈ es, g e.1 = .ok e.2) →
    (es.map Prod.fst).mapM g = .ok (es.map Prod.snd)
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.mapM_cons, h e List.mem_cons_self,
      mapM_ok g es fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    rfl

/-- **The values returned, read from the document**: where `read` reads one piece `t` with the array at the root, the
elements of the root of the document that `Doc.parseBytes` reads from `t` give, read by `fromBytes?` with the options of the
elements, the values that `read` returns. -/
theorem read_root_decode [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) (hroot : o.target = .root) :
    ∃ (d : Doc) (ns : Array d.Node), Doc.parseBytes t o.read = .ok d ∧ d.root.elems? = .ok ns ∧
      ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs := by
  obtain ⟨d, ns, es, hd, hns, hsrc, hxs, hval⟩ := read_root_elems hs h hroot
  refine ⟨d, ns, hd, hns, ?_⟩
  rw [show (fun n : d.Node => fromBytes? α n.source (elemOptions o)) =
    (fun x => fromBytes? α x (elemOptions o)) ∘ Doc.Node.source from rfl, ← Array.mapM_map, hsrc,
    List.mapM_toArray, mapM_ok _ es hval, ← hxs]
  rfl

end JsonLib.StreamAccept
