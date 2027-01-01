/-
# One array, element by element: a document with an array at the root is read by the reader

The converse of `StreamAccept` at the root. Where `Doc.parseBytes` accepts a text `t` with the options of the reader and the
root is an array, `t` is in the form that `read_of_form` reads: the byte order mark that is skipped, the tokens of the array,
each after its white space, and white space (`form_of_doc`). The elements are then those of the document (`root_elems`), so
that where each of them is within `maxElementBytes` and is read by `fromBytes?` as a value, `read` returns these values
(`read_of_doc_root`).

The form comes from the grammar. The text of the document is white space, an array and white space (`jsonText_iff`); the
array is `[`, the elements separated by `,`, and `]`, with white space around each of them (`ArrayText`, `ElementsText`). The
text that the grammar gives for an element that is an array or an object takes the white space around it, which is cut off
(`trim`): what is left begins and ends with a character below 128 that is not white space (`Ends`), so that its bytes have no
white space at either end (`tight_bytesOf`). The element is by itself a JSON text, so a document (`elem_doc`), which the
machine accepts (`elem_arun`). The tokens are laid out by `arrToks`, from the white space and the elements (`Item`), first
without the values (`elems_items`, `array_items`), then with the values that `fromBytes?` reads from the elements of the
document.
-/
module

public import JsonLibVerif.StreamRun
public import JsonLibVerif.StreamMember

public section

namespace JsonLib.StreamConverse
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun

/-! ## Texts as bytes -/

/-- The bytes of a text, in UTF-8. -/
@[expose] def bytesOf (V : List Char) : ByteArray := ⟨⟨utf8String V⟩⟩

theorem bytesOf_toList (V : List Char) : (bytesOf V).data.toList = utf8String V := rfl

theorem bytesOf_append (V W : List Char) : bytesOf (V ++ W) = bytesOf V ++ bytesOf W :=
  bytes_toList_inj (by rw [ByteArray.toList_data_append, bytesOf_toList, bytesOf_toList, bytesOf_toList, utf8String_append])

theorem bytesOf_size (V : List Char) : (bytesOf V).size = (utf8String V).length := rfl

theorem allWs_bytesOf {W : List Char} (h : Ws W) : AllWs (bytesOf W) := fun k hk =>
  StreamMember.ws_bytes h _ (List.getElem_mem (l := utf8String W) (by rw [← bytesOf_size]; exact hk))

/-- A character below 128 that is not white space. -/
@[expose] def Plain (c : Char) : Prop := c.toNat < 128 ∧ ¬ IsWs c

instance : DecidablePred Plain := fun c =>
  inferInstanceAs (Decidable (c.toNat < 128 ∧ ¬ (c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\x0d')))

theorem plain_byte {c : Char} (h : Plain c) : utf8 c = [UInt8.ofNat c.toNat] ∧ isWs (UInt8.ofNat c.toNat) = false := by
  refine ⟨utf8_of_lt h.1, ?_⟩
  cases hw : isWs (UInt8.ofNat c.toNat)
  · rfl
  · exfalso
    have e := isWs_toNat.1 hw
    rw [toNat_ofNat_char h.1] at e
    exact h.2 (isWs_iff.2 e)

/-- A text that begins and ends with a character below 128 that is not white space. -/
@[expose] def Ends (V : List Char) : Prop := ∃ a z, V.head? = some a ∧ V.getLast? = some z ∧ Plain a ∧ Plain z

theorem ends_of {a z : Char} (M : List Char) (ha : Plain a) (hz : Plain z) : Ends (a :: (M ++ [z])) :=
  ⟨a, z, rfl, by rw [← List.cons_append, List.getLast?_concat], ha, hz⟩

theorem ends_all {V : List Char} (hne : V ≠ []) (h : ∀ c ∈ V, Plain c) : Ends V := by
  have ha := List.head?_eq_some_head hne
  have hz := List.getLast?_eq_some_getLast hne
  exact ⟨_, _, ha, hz, h _ (List.mem_of_mem_head? ha), h _ (List.mem_of_getLast? hz)⟩

theorem tight_of_list {x : ByteArray} {b z : UInt8} {M : List UInt8} (h : x.data.toList = b :: M)
    (hz : (b :: M).getLast? = some z) (hb : isWs b = false) (hz' : isWs z = false) : Tight x := by
  have hs : 0 < x.size := by
    have := congrArg List.length h
    simp only [Array.length_toList, ByteArray.size_data, List.length_cons] at this
    omega
  refine ⟨hs, ?_, ?_⟩
  · have e := toList_cons hs
    rw [h] at e
    rw [← (List.cons.inj e).1]
    exact hb
  · have e := getLast_toList hs
    rw [h, hz] at e
    rw [← Option.some.inj e]
    exact hz'

theorem tight_bytesOf {V : List Char} (h : Ends V) : Tight (bytesOf V) := by
  obtain ⟨a, z, ha, hz, pa, pz⟩ := h
  obtain ⟨R, rfl⟩ : ∃ R, V = a :: R := by
    cases V with
    | nil => cases ha
    | cons a' R => cases ha; exact ⟨R, rfl⟩
  have e1 : (bytesOf (a :: R)).data.toList = UInt8.ofNat a.toNat :: utf8String R := by
    rw [bytesOf_toList, utf8String_cons, (plain_byte pa).1]
    rfl
  refine tight_of_list e1 ?_ (plain_byte pa).2 (plain_byte pz).2
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.1 hz
  rw [← e1, bytesOf_toList, hL, utf8String_snoc, (plain_byte pz).1, List.getLast?_concat]

/-! ## The text of a value, without the white space around it -/

theorem number_plain {c : Char} (h : IsNumberChar c) : Plain c := by
  refine ⟨(numberChar_other h).1, fun hw => ?_⟩
  rcases hw with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem bracket_ends {V : List Char} {a z : Char} (ha : Plain a) (hz : Plain z) (h1 : V.head? = some a)
    (h2 : V.getLast? = some z) : Ends V := ⟨a, z, h1, h2, ha, hz⟩

/-- **The text of a value, without the white space around it**: the grammar gives white space around an array or an object to
its text; what is left without it is a text of the same value that begins and ends with a character below 128 that is not white
space. -/
theorem trim {V : List Char} {c : Content} (h : ValueText .none V c) :
    ∃ l V' r, V = l ++ V' ++ r ∧ Ws l ∧ Ws r ∧ ValueText .none V' c ∧ Ends V' := by
  cases h with
  | false_ => exact ⟨[], _, [], rfl, ws_nil, ws_nil, .false_, ends_of ['a', 'l', 's'] (by decide) (by decide)⟩
  | null_ => exact ⟨[], _, [], rfl, ws_nil, ws_nil, .null_, ends_of ['u', 'l'] (by decide) (by decide)⟩
  | true_ => exact ⟨[], _, [], rfl, ws_nil, ws_nil, .true_, ends_of ['r', 'u'] (by decide) (by decide)⟩
  | number hn =>
    obtain ⟨hc, d, hd, -⟩ := hn.numberChars
    exact ⟨[], _, [], by simp only [List.nil_append, List.append_nil], ws_nil, ws_nil, .number hn,
      ends_all (List.ne_nil_of_mem hd) fun c h => number_plain (hc c h)⟩
  | string hs =>
    obtain ⟨body, rfl, -⟩ := id hs
    exact ⟨[], _, [], by simp only [List.nil_append, List.append_nil], ws_nil, ws_nil, .string hs,
      ends_of body (by decide) (by decide)⟩
  | array ha =>
    cases ha with
    | empty hb he =>
      obtain ⟨u, u', rfl, hu, hu'⟩ := hb
      obtain ⟨v, v', rfl, hv, hv'⟩ := he
      have hx := ValueText.array (ArrayText.empty (L := .none) ⟨[], u', rfl, ws_nil, hu'⟩ ⟨v, [], rfl, hv, ws_nil⟩)
      refine ⟨u, _, v', ?_, hu, hv', hx, ?_⟩
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
      · exact bracket_ends (a := '[') (z := ']') (by decide) (by decide) (by simp only [List.nil_append, List.cons_append, List.head?_cons])
          (by simp only [← List.append_assoc, List.getLast?_concat])
    | elements hb hE he =>
      obtain ⟨u, u', rfl, hu, hu'⟩ := hb
      obtain ⟨v, v', rfl, hv, hv'⟩ := he
      have hx := ValueText.array (ArrayText.elements (L := .none) ⟨[], u', rfl, ws_nil, hu'⟩ hE ⟨v, [], rfl, hv, ws_nil⟩)
      refine ⟨u, _, v', ?_, hu, hv', hx, ?_⟩
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
      · exact bracket_ends (a := '[') (z := ']') (by decide) (by decide) (by simp only [List.nil_append, List.cons_append, List.head?_cons])
          (by simp only [← List.append_assoc, List.getLast?_concat])
  | object ho =>
    cases ho with
    | empty hb he =>
      obtain ⟨u, u', rfl, hu, hu'⟩ := hb
      obtain ⟨v, v', rfl, hv, hv'⟩ := he
      have hx := ValueText.object (ObjectText.empty (L := .none) ⟨[], u', rfl, ws_nil, hu'⟩ ⟨v, [], rfl, hv, ws_nil⟩)
      refine ⟨u, _, v', ?_, hu, hv', hx, ?_⟩
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
      · exact bracket_ends (a := '{') (z := '}') (by decide) (by decide) (by simp only [List.nil_append, List.cons_append, List.head?_cons])
          (by simp only [← List.append_assoc, List.getLast?_concat])
    | members hb hM he =>
      obtain ⟨u, u', rfl, hu, hu'⟩ := hb
      obtain ⟨v, v', rfl, hv, hv'⟩ := he
      have hx := ValueText.object (ObjectText.members (L := .none) ⟨[], u', rfl, ws_nil, hu'⟩ hM ⟨v, [], rfl, hv, ws_nil⟩)
      refine ⟨u, _, v', ?_, hu, hv', hx, ?_⟩
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
      · exact bracket_ends (a := '{') (z := '}') (by decide) (by decide) (by simp only [List.nil_append, List.cons_append, List.head?_cons])
          (by simp only [← List.append_assoc, List.getLast?_concat])

/-! ## The tokens of an array -/

/-- An element, with the white space before it and the white space after it, before the `,` or `]` that follows, and its
value. -/
structure Item (α : Type) where
  pre : ByteArray
  x : ByteArray
  post : ByteArray
  v : α

variable {α β : Type}

/-- The tokens of the elements `i :: is`, each after its white space, separated by `,` and closed by `]`. -/
@[expose] def itemToks (i : Item α) : List (Item α) → List (ByteArray × Tok α)
  | [] => [(i.pre, .elem i.x i.v), (i.post, .punct 0x5D)]
  | j :: js => (i.pre, .elem i.x i.v) :: (i.post, .punct 0x2C) :: itemToks j js

/-- The tokens of an array: `[` after `w0`, then the elements, or `]` after `wk` if there are none. -/
@[expose] def arrToks (w0 wk : ByteArray) : List (Item α) → List (ByteArray × Tok α)
  | [] => [(w0, .punct 0x5B), (wk, .punct 0x5D)]
  | i :: is => (w0, .punct 0x5B) :: itemToks i is

/-- The element of an item, with its value. -/
@[expose] def Item.elem (i : Item α) : ByteArray × α := (i.x, i.v)

/-- An item without its value. -/
@[expose] def Item.strip (i : Item α) : ByteArray × ByteArray × ByteArray := (i.pre, i.x, i.post)

theorem itemToks_snd (i : Item α) : ∀ is : List (Item α),
    (itemToks i is).map (·.2) = .elem i.x i.v :: sepTail (is.map Item.elem) ++ [.punct 0x5D]
  | [] => rfl
  | j :: js => by
    rw [itemToks, List.map_cons, List.map_cons, itemToks_snd j js, List.map_cons, sepTail_cons]
    rfl

theorem arrToks_snd (w0 wk : ByteArray) (is : List (Item α)) :
    (arrToks w0 wk is).map (·.2) = .punct 0x5B :: elemsTok (is.map Item.elem) ++ [.punct 0x5D] := by
  cases is with
  | nil => rfl
  | cons i is =>
    rw [arrToks, List.map_cons, itemToks_snd, List.map_cons, elemsTok_cons]
    rfl

theorem itemToks_ws (i : Item α) : ∀ is : List (Item α), (∀ j ∈ i :: is, AllWs j.pre ∧ AllWs j.post) →
    ∀ p ∈ itemToks i is, AllWs p.1
  | [], h, p, hp => by
    have hi := h i List.mem_cons_self
    simp only [itemToks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hi.1
    · exact hi.2
  | j :: js, h, p, hp => by
    have hi := h i List.mem_cons_self
    simp only [itemToks, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hi.1
    · exact hi.2
    · exact itemToks_ws j js (fun k hk => h k (List.mem_cons_of_mem _ hk)) p hp

theorem arrToks_ws {w0 wk : ByteArray} {is : List (Item α)} (h0 : AllWs w0) (hk : AllWs wk)
    (h : ∀ j ∈ is, AllWs j.pre ∧ AllWs j.post) : ∀ p ∈ arrToks w0 wk is, AllWs p.1 := by
  cases is with
  | nil =>
    intro p hp
    simp only [arrToks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h0
    · exact hk
  | cons i is =>
    intro p hp
    simp only [arrToks, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h0
    · exact itemToks_ws i is h p hp

theorem render_itemToks : ∀ (i : Item α) (i' : Item β) (is : List (Item α)) (is' : List (Item β)), i.strip = i'.strip →
    is.map Item.strip = is'.map Item.strip → render (itemToks i is) = render (itemToks i' is')
  | i, i', [], [], h, _ => by
    simp only [Item.strip, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [itemToks, render, Tok.bytes, h1, h2, h3]
  | i, i', j :: js, j' :: js', h, hs => by
    simp only [List.map_cons, List.cons.injEq] at hs
    have ih := render_itemToks j j' js js' hs.1 hs.2
    simp only [Item.strip, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [itemToks, render, Tok.bytes, h1, h2, h3] at ih ⊢
    rw [ih]
  | _, _, [], _ :: _, _, hs => by simp only [List.map_nil, List.map_cons] at hs; cases hs
  | _, _, _ :: _, [], _, hs => by simp only [List.map_nil, List.map_cons] at hs; cases hs

theorem render_arrToks (w0 wk : ByteArray) {is : List (Item α)} {is' : List (Item β)}
    (hs : is.map Item.strip = is'.map Item.strip) : render (arrToks w0 wk is) = render (arrToks w0 wk is') := by
  cases is with
  | nil =>
    cases is' with
    | nil => rfl
    | cons _ _ => simp only [List.map_nil, List.map_cons] at hs; cases hs
  | cons i is =>
    cases is' with
    | nil => simp only [List.map_nil, List.map_cons] at hs; cases hs
    | cons i' is' =>
      simp only [List.map_cons, List.cons.injEq] at hs
      simp only [arrToks, render]
      rw [render_itemToks i i' is is' hs.1 hs.2]
      rfl

/-- The items `is` with the values `vs`. -/
@[expose] def withValues : List (Item β) → List α → List (Item α)
  | i :: is, v :: vs => { i with v } :: withValues is vs
  | _, _ => []

theorem withValues_strip : ∀ (is : List (Item β)) (vs : List α), is.length = vs.length →
    (withValues is vs).map Item.strip = is.map Item.strip
  | [], [], _ => rfl
  | i :: is, v :: vs, h => by
    simp only [withValues, List.map_cons, withValues_strip is vs (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h)]
    rfl
  | [], _ :: _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by simp only [List.length_nil, List.length_cons] at h; omega

theorem withValues_elem : ∀ (is : List (Item β)) (vs : List α), is.length = vs.length →
    (withValues is vs).map Item.elem = List.zip (is.map Item.x) vs
  | [], [], _ => rfl
  | i :: is, v :: vs, h => by
    simp only [withValues, List.map_cons, List.zip_cons_cons, withValues_elem is vs (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h)]
    rfl
  | [], _ :: _, h => by simp only [List.length_nil, List.length_cons] at h; omega
  | _ :: _, [], h => by simp only [List.length_nil, List.length_cons] at h; omega

/-! ## The elements of an array, from the grammar -/

/-- The bytes of a value, without white space around it. -/
@[expose] def ElemText (x : ByteArray) : Prop := ∃ V c, x = bytesOf V ∧ ValueText .none V c ∧ Ends V

theorem elem_bytes (x : ByteArray) (v : α) : (Tok.elem x v).bytes = x := rfl

theorem utf8String_close : utf8String [']'] = [0x5D] := rfl


/-- **The elements, from the grammar**: white space, the elements separated by `,`, white space, and `]` are the tokens of
`itemToks`, whose elements have no white space around them. -/
theorem elems_items {cs : List Char} {es : List Content} : ElementsText .none cs es → ∀ (pre post : List Char), Ws pre →
    Ws post → ∃ (i : Item Unit) (is : List (Item Unit)), render (itemToks i is) = bytesOf (pre ++ cs ++ post ++ [']']) ∧
      ∀ j ∈ i :: is, AllWs j.pre ∧ AllWs j.post ∧ ElemText j.x
  | .single hv, pre, post, hpre, hpost => by
    obtain ⟨l, V, r, rfl, hl, hr, hV, he⟩ := trim hv
    refine ⟨⟨bytesOf (pre ++ l), bytesOf V, bytesOf (r ++ post), ()⟩, [], ?_, ?_⟩
    · apply bytes_toList_inj
      simp only [itemToks, render_cons, render_nil, punct_bytes, elem_bytes, bytesOf_toList, utf8String_append,
        utf8String_close, List.append_assoc, List.append_nil]
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact ⟨allWs_bytesOf (ws_append hpre hl), allWs_bytesOf (ws_append hr hpost), V, _, rfl, hV, he⟩
  | .cons (cs := V0) (s := s) (cs' := cs') hv hs h', pre, post, hpre, hpost => by
    obtain ⟨l, V, r, rfl, hl, hr, hV, he⟩ := trim hv
    obtain ⟨sa, sb, rfl, hsa, hsb⟩ := hs
    obtain ⟨i, is, hr', hall⟩ := elems_items h' sb post hsb hpost
    refine ⟨⟨bytesOf (pre ++ l), bytesOf V, bytesOf (r ++ sa), ()⟩, i :: is, ?_, ?_⟩
    · apply bytes_toList_inj
      have e := congrArg (fun x : ByteArray => x.data.toList) hr'
      simp only [bytesOf_toList, utf8String_append, utf8String_close, List.append_assoc] at e
      simp only [itemToks, render_cons, punct_bytes, elem_bytes, bytesOf_toList, utf8String_append, utf8String_close,
        List.append_assoc, e]
      simp only [utf8String_cons, List.cons_append, List.nil_append, List.append_assoc]
      rfl
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨allWs_bytesOf (ws_append hpre hl), allWs_bytesOf (ws_append hr hsa), V, _, rfl, hV, he⟩
      · exact hall j hj

/-- **An array, from the grammar**: with white space around it, it is the tokens of `arrToks`, then white space. -/
theorem array_items {V : List Char} {cs : List Content} (h : ArrayText .none V cs) {w1 w2 : List Char} (hw1 : Ws w1)
    (hw2 : Ws w2) : ∃ (w0 wk w : ByteArray) (is : List (Item Unit)), AllWs w0 ∧ AllWs wk ∧ AllWs w ∧
      (∀ j ∈ is, AllWs j.pre ∧ AllWs j.post ∧ ElemText j.x) ∧ bytesOf (w1 ++ V ++ w2) = render (arrToks w0 wk is) ++ w := by
  cases h with
  | empty hb he =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := hb
    obtain ⟨v, v', rfl, hv, hv'⟩ := he
    refine ⟨bytesOf (w1 ++ u), bytesOf (u' ++ v), bytesOf (v' ++ w2), [], allWs_bytesOf (ws_append hw1 hu),
      allWs_bytesOf (ws_append hu' hv), allWs_bytesOf (ws_append hv' hw2), fun _ h => (nomatch h), ?_⟩
    apply bytes_toList_inj
    simp only [arrToks, ByteArray.toList_data_append, render_cons, render_nil, punct_bytes, bytesOf_toList,
      utf8String_append, utf8String_cons, List.append_assoc, List.append_nil,
      List.cons_append, List.nil_append]
    rfl
  | elements hb hE he =>
    obtain ⟨u, u', rfl, hu, hu'⟩ := hb
    obtain ⟨v, v', rfl, hv, hv'⟩ := he
    obtain ⟨i, is, hr, hall⟩ := elems_items hE u' v hu' hv
    refine ⟨bytesOf (w1 ++ u), ByteArray.empty, bytesOf (v' ++ w2), i :: is, allWs_bytesOf (ws_append hw1 hu),
      fun k hk => absurd hk (Nat.not_lt_zero _), allWs_bytesOf (ws_append hv' hw2), hall, ?_⟩
    apply bytes_toList_inj
    have e := congrArg (fun x : ByteArray => x.data.toList) hr
    simp only [bytesOf_toList, utf8String_append, utf8String_close, List.append_assoc] at e
    simp only [arrToks, ByteArray.toList_data_append, render_cons, punct_bytes, bytesOf_toList, e,
      utf8String_append, utf8String_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

/-! ## The elements are documents -/

/-- An element is by itself a JSON text, so the text of a document. -/
theorem elem_doc {x : ByteArray} (h : ElemText x) (hs : x.size < USize.size) : ∃ d : Doc, d.bytes = x := by
  obtain ⟨V, c, rfl, hV, -⟩ := h
  have hj : JsonText V c := jsonText_iff.2 ⟨[], V, [], ws_nil, ws_nil, by simp only [List.nil_append, List.append_nil], hV⟩
  have hT : utf8String V = (Doc.body (bytesOf V) { repeatedNames := .keepLast }).data.toList := rfl
  have hsize : Limits.within ({ repeatedNames := .keepLast } : ReadOptions).limit.size (utf8String V).length := by
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    show (bytesOf V).size ≤ _
    omega
  have htreat : (c.treat? ({ repeatedNames := .keepLast } : ReadOptions).treatment).isSome := by
    show (c.treat? .keepAll).isSome
    rw [Content.treat?_keepAll]
    rfl
  obtain ⟨d, hd⟩ := (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨hsize, fun _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, htreat⟩
  exact ⟨d, (Doc.parse_says hd).2.1⟩

/-- The machine accepts the text of a document. -/
theorem elem_arun (d : Doc) : arun d.bytes.data.toList (.value, []) = true := by
  have e := run_ok_iff d.bytes 0 .init
  rw [run_doc d, init_proj, List.drop_zero] at e
  exact e.symm

/-! ## A document with an array at the root, in the form of `RootForm` -/

theorem split_extract (t : ByteArray) {B : Nat} (_h : B ≤ t.size) : t = t.extract 0 B ++ t.extract B t.size := by
  apply bytes_toList_inj
  rw [ByteArray.toList_data_append, toList_extract, toList_extract, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (l := t.data.toList.drop B)
      (by simp only [List.length_drop, Array.length_toList, ByteArray.size_data]; omega), List.take_append_drop]

theorem get_of_toList {t : ByteArray} {k : Nat} {b : UInt8} (h : t.data.toList[k]? = some b) (hk : k < t.size) :
    t[k] = b := by
  rw [StreamMember.get_toList hk]
  rw [List.getElem?_eq_getElem (by simpa only [Array.length_toList, ByteArray.size_data] using hk)] at h
  exact Option.some.inj h

/-- The byte order mark that `Doc.parseBytes` skips, of `B` bytes, and the text after it. -/
theorem bom_split (t : ByteArray) (o : ReadOptions) : ∃ B, (B = 0 ∨ (B = 3 ∧ o.skipBom = true ∧
    ∃ _h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)) ∧ t = t.extract 0 B ++ Doc.body t o ∧
    t.size = B + (Doc.body t o).size := by
  by_cases hb : (o.skipBom && t.extract 0 3 == bom) = true
  · have hbody : Doc.body t o = t.extract 3 t.size := by unfold Doc.body; simp only [hb, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨r, hr⟩ := Doc.extract_bom.1 hb.2
    rw [byteOrderMark_eq] at hr
    have hsz : t.size = r.length + 3 := by
      have := congrArg List.length hr
      simp only [Array.length_toList, ByteArray.size_data, List.cons_append, List.nil_append, List.length_cons] at this
      omega
    refine ⟨3, .inr ⟨rfl, hb.1, by omega, get_of_toList (by rw [hr]; rfl) (by omega),
      get_of_toList (by rw [hr]; rfl) (by omega), get_of_toList (by rw [hr]; rfl) (by omega)⟩, ?_, ?_⟩
    · rw [hbody]; exact split_extract t (by omega)
    · rw [hbody, ByteArray.size_extract]; omega
  · have hbody : Doc.body t o = t := by unfold Doc.body; simp only [Bool.not_eq_true] at hb; simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have e : t.extract 0 0 = ByteArray.empty := bytes_toList_inj (by rw [toList_extract]; rfl)
    exact ⟨0, .inl rfl, by rw [hbody, e, ByteArray.empty_append], by rw [hbody]; omega⟩

theorem arrToks_cons (w0 wk : ByteArray) (is : List (Item α)) :
    ∃ ts1, arrToks w0 wk is = (w0, .punct 0x5B) :: ts1 ∧ ts1.map (·.2) = elemsTok (is.map Item.elem) ++ [.punct 0x5D] := by
  have e := arrToks_snd w0 wk is
  cases is with
  | nil => exact ⟨_, rfl, by rw [arrToks, List.map_cons] at e; exact (List.cons.inj e).2⟩
  | cons i is => exact ⟨_, rfl, by rw [arrToks, List.map_cons] at e; exact (List.cons.inj e).2⟩

theorem code_array {c : Content} (h : codeOf c = kArray) : ∃ cs, c = .array cs := by
  cases c with
  | array cs => exact ⟨cs, rfl⟩
  | bool b => cases b <;> exact absurd h (by decide)
  | _ => simp only [codeOf] at h; exact absurd h (by decide)

/-- **A document with an array at the root is in the form of `RootForm`**: where `Doc.parseBytes` accepts `t` with the options
of the reader and the root is an array, `t` is the byte order mark that is skipped, the tokens of an array, each after its white
space, and white space; the elements have no white space around them and are JSON texts, and they are, in their order, the
elements of the root. The limit on the depth leaves room for the array, and `t` is within the limit `maxBytes`, the byte order
mark not counted. -/
theorem form_of_doc {o : StreamOptions} {t : ByteArray} {d : Doc} (hd : Doc.parseBytes t o.read = .ok d)
    {ns : Array d.Node} (hns : d.root.elems? = .ok ns) :
    ∃ (B : Nat) (w0 wk w : ByteArray) (is : List (Item Unit)),
      (B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)) ∧
      AllWs w0 ∧ AllWs wk ∧ AllWs w ∧ (∀ j ∈ is, AllWs j.pre ∧ AllWs j.post ∧ ElemText j.x) ∧
      t = t.extract 0 B ++ render (arrToks w0 wk is) ++ w ∧ tooDeep o 1 = false ∧
      (∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B) ∧ ns.map Doc.Node.source = (is.map Item.x).toArray := by
  obtain ⟨T, c, hS⟩ := Doc.parse_isJson hd
  obtain ⟨hT, hj⟩ := Doc.declaration_says.1 hS
  obtain ⟨hl, -⟩ := (Doc.accepted_iff hS).1 ⟨d, hd⟩
  obtain ⟨cs, rfl⟩ := code_array (((Doc.parse_says hd).2.2.2 hS).code.symm.trans (Doc.Node.elems?_code hns).1)
  obtain ⟨w1, V, w2, hw1, hw2, rfl, hv⟩ := jsonText_iff.mp hj
  cases hv with
  | array ha =>
  obtain ⟨w0, wk, w, is, h0, hk, hw, hall, hbytes⟩ := array_items ha hw1 hw2
  have hbody : Doc.body t o.read = render (arrToks w0 wk is) ++ w := by
    rw [← hbytes]
    exact bytes_toList_inj hT.symm
  obtain ⟨B, hbom, htB, hsz⟩ := bom_split t o.read
  refine ⟨B, w0, wk, w, is, hbom, h0, hk, hw, hall, by rw [ByteArray.append_assoc, ← hbody]; exact htB, ?_, ?_, ?_⟩
  · unfold Stream.tooDeep
    cases hm : o.read.limits.maxDepth with
    | none => rfl
    | some m =>
      have := hl.depth m hm
      simp only [Content.depth] at this
      simp only [decide_eq_false_iff_not]
      omega
  · intro m hm
    have := hl.size _ rfl
    have hlen : (utf8String (w1 ++ V ++ w2)).length = (Doc.body t o.read).size := by
      rw [hT, Array.length_toList]; rfl
    rw [hlen] at this
    simp only [hm] at this
    omega
  · have hb : d.bytes = ByteArray.empty ++ render (arrToks w0 wk is) ++ w := by
      rw [(Doc.parse_says hd).2.1, hbody, ByteArray.empty_append]
    obtain ⟨ts1, hts, hts1⟩ := arrToks_cons w0 wk is
    have hws := arrToks_ws h0 hk fun j hj => ⟨(hall j hj).1, (hall j hj).2.1⟩
    rw [hts] at hws hb
    obtain ⟨ps, E, hps, hA⟩ := array_bytes (is.map Item.elem) ByteArray.empty w w0 ts1 hts1
      (fun p hp => hws p (List.mem_cons_of_mem _ hp))
    have hw0 : Blank d.bytes 0 w0.size := by
      have := blank_mid (A := ByteArray.empty) (R := ByteArray.empty.push 0x5B ++ render ts1 ++ w)
        (hws _ List.mem_cons_self)
      rw [hb]
      simp only [render, Tok.bytes, ByteArray.append_assoc, ByteArray.size_empty, Nat.zero_add] at this ⊢
      exact this
    rw [← hb, ByteArray.size_empty, Nat.zero_add] at hA
    have hdocs : ∀ p ∈ ps, ∃ d' : Doc, d'.bytes = p.2 ∧ Bare p.2 := fun p hp => by
      have hm : p.2 ∈ (is.map Item.elem).map Prod.fst := hps ▸ List.mem_map_of_mem hp
      rw [List.map_map] at hm
      obtain ⟨j, hj, hj2⟩ := List.mem_map.1 hm
      have hx : (hall j hj).2.2 = (hall j hj).2.2 := rfl
      obtain ⟨P', R', hPR, -⟩ := hA.bytesAt p hp
      have hsz' : p.2.size < USize.size := by
        have := d.small
        rw [hPR] at this
        simp only [ByteArray.size_append] at this
        omega
      rw [← hj2] at hsz' ⊢
      refine ⟨(elem_doc (hall j hj).2.2 hsz').choose, (elem_doc (hall j hj).2.2 hsz').choose_spec, ?_⟩
      obtain ⟨V, c, hV, -, he⟩ := (hall j hj).2.2
      show Bare j.x
      rw [hV]
      exact tight_iff_bare.1 (tight_bytesOf he)
    obtain ⟨-, -, ns', hns', hsz, hpl⟩ := root_elems hw0 hA hdocs
    rw [hns] at hns'
    cases hns'
    rw [sources_eq hsz hpl, hps, List.map_map]
    rfl

/-! ## The reader reads the document -/

theorem mapM_zip {β γ ε : Type} (g : β → Except ε γ) : ∀ (l : List β) (vs : List γ), l.mapM g = .ok vs →
    l.length = vs.length ∧ ∀ e ∈ l.zip vs, g e.1 = .ok e.2
  | [], vs, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun _ h => (nomatch h)⟩
  | b :: l, vs, h => by
    rw [List.mapM_cons] at h
    cases hb : g b with
    | error e => rw [hb] at h; cases h
    | ok v =>
      cases hl : l.mapM g with
      | error e => rw [hb, hl] at h; cases h
      | ok vs' =>
        rw [hb, hl] at h
        cases h
        obtain ⟨ih1, ih2⟩ := mapM_zip g l vs' hl
        refine ⟨by simp only [List.length_cons, ih1], fun e he => ?_⟩
        rw [List.zip_cons_cons] at he
        rcases List.mem_cons.1 he with rfl | he
        · exact hb
        · exact ih2 e he

theorem mapM_array {β γ ε : Type} {g : β → Except ε γ} {l : List β} {xs : Array γ} (h : l.toArray.mapM g = .ok xs) :
    l.mapM g = .ok xs.toList := by
  rw [List.mapM_toArray] at h
  cases hl : l.mapM g with
  | error e => rw [hl] at h; cases h
  | ok vs => rw [hl] at h; cases h; rfl

/-- **The reader reads a document with an array at the root**: where `Doc.parseBytes` accepts `t` with the options of the
reader, the root is an array, each of its elements is within `maxElementBytes`, and `fromBytes?` reads the values `xs` from the
elements, with the options of the elements, `read` reads `t` in one piece and returns `xs`. -/
theorem read_of_doc_root [FromJson α] {o : StreamOptions} {t : ByteArray} {d : Doc} {ns : Array d.Node} {xs : Array α}
    (hs : t.size < USize.size) (hroot : o.target = .root) (hd : Doc.parseBytes t o.read = .ok d)
    (hns : d.root.elems? = .ok ns) (hsz : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs) :
    read α [t] o = .ok (xs, #[]) := by
  obtain ⟨B, w0, wk, w, is, hbom, h0, hk, hw, hall, htext, hdeep, hlim, hsrc⟩ := form_of_doc hd hns
  rw [show (fun n : d.Node => fromBytes? α n.source (elemOptions o)) =
    (fun x => fromBytes? α x (elemOptions o)) ∘ Doc.Node.source from rfl, ← Array.mapM_map, hsrc] at hx
  obtain ⟨hlen, hval⟩ := mapM_zip _ _ _ (mapM_array hx)
  rw [List.length_map] at hlen
  have hstrip := withValues_strip is xs.toList hlen
  have helem := withValues_elem is xs.toList hlen
  have hmem : ∀ x ∈ is.map Item.x, ∃ n ∈ ns, n.source = x := fun x hx' => by
    have : x ∈ (ns.map Doc.Node.source).toList := by rw [hsrc]; exact hx'
    rw [Array.toList_map] at this
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 this
    exact ⟨n, Array.mem_toList_iff.1 hn, rfl⟩
  have hws : ∀ j ∈ withValues is xs.toList, AllWs j.pre ∧ AllWs j.post := fun j hj => by
    have : j.strip ∈ is.map Item.strip := hstrip ▸ List.mem_map_of_mem hj
    obtain ⟨j0, hj0, he⟩ := List.mem_map.1 this
    simp only [Item.strip, Prod.mk.injEq] at he
    rw [← he.1, ← he.2.2]
    exact ⟨(hall j0 hj0).1, (hall j0 hj0).2.1⟩
  have hok : ∀ e ∈ (withValues is xs.toList).map Item.elem, ElemOk o e := fun e he => by
    rw [helem] at he
    have hv := hval e he
    obtain ⟨hx1, -⟩ := List.of_mem_zip (a := e.1) (b := e.2) he
    obtain ⟨j, hj, hjx⟩ := List.mem_map.1 hx1
    obtain ⟨n, hn, hne⟩ := hmem e.1 hx1
    obtain ⟨V, c, hV, -, hend⟩ := (hall j hj).2.2
    refine ⟨?_, ?_, hne ▸ hsz n hn, hv⟩
    · rw [← hjx, hV]
      exact tight_bytesOf hend
    · obtain ⟨d', hd'⟩ := doc_of_fromBytes rfl hv
      rw [← hd']
      exact elem_arun d'
  have h := read_of_form hs hroot hbom (arrToks_ws h0 hk hws) hw
    (by rw [render_arrToks w0 wk hstrip]; exact htext) (arrToks_snd w0 wk _) hok hdeep hlim
  rw [h, helem, List.map_snd_zip (by rw [List.length_map]; exact Nat.le_of_eq hlen.symm)]

end JsonLib.StreamConverse
