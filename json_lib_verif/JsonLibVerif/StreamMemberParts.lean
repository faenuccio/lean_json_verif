/-
# Parts of the converse in a member

Lemmas for `objform_of_doc`, each about one member or about the names, and independent of one another:

* `nameText_of`: the text of a name, from the grammar, is a name as `NameText` says.
* `other_ok`: a member whose value is not the target is as `MItem.Ok` asks.
* `target_item`: the value of the target member, at its slot, is an array laid out as `arrToks` says, whose elements are as
  `ElemOk` asks, with the values that their instance gives.
* `names_distinct`: under `repeatedNames := .reject`, the names of an object that the treatment does not refuse are read as
  different strings.
-/
module

public import JsonLibVerif.StreamObjForm
public import JsonLibVerif.StreamNameSlot

public section

namespace JsonLib.StreamMemberParts
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse StreamObject StreamMember StreamNameSlot

variable {α : Type}

/-- A member, from the grammar: white space, the name, white space, `:`, white space, the value without white space around
it, and white space; with the code units of the name and the content of the value. -/
structure GItem where
  pre : List Char
  ks : List Char
  mid : List Char
  vpre : List Char
  V : List Char
  post : List Char
  us : List UInt16
  c : Content

/-- The text of a member. -/
@[expose] def GItem.text (g : GItem) : List Char := g.pre ++ g.ks ++ g.mid ++ [':'] ++ g.vpre ++ g.V ++ g.post

/-- What the grammar says of a member. -/
@[expose] def GItem.Ok (g : GItem) : Prop :=
  Ws g.pre ∧ StringText g.ks g.us ∧ Ws g.mid ∧ Ws g.vpre ∧ ValueText .none g.V g.c ∧ Ends g.V ∧ Ws g.post

/-- The text of a name, from the grammar, is a name. -/
theorem nameText_of {ks : List Char} {us : List UInt16} (h : StringText ks us) : NameText (bytesOf ks) := by
  obtain ⟨body, rfl, hb⟩ := h
  refine ⟨body, us, hb, ?_⟩
  rw [bytesOf_toList, List.cons_append, ← List.cons_append, utf8String_append]
  rfl

/-- **Another member**: a member whose name is read as `n`, which is not the target, and whose value is read as a tree, is
as `MItem.Ok` asks, laid out with the white space of the grammar. -/
theorem mp_allWs_of {W : List Char} (h : Ws W) : AllWs (bytesOf W) := allWs_bytesOf h

theorem other_ok [FromJson α] {o : StreamOptions} {g : GItem} {n : String} (hg : g.Ok)
    (hn : fromBytes? String (bytesOf g.ks) (valueOptions o 1) = .ok n) (ht : isTargetName o n = false)
    (hj : (fromBytes? Json (bytesOf g.V) (valueOptions o 1)).isOk) (hsz : (bytesOf g.V).size < USize.size) :
    MItem.Ok o (⟨bytesOf g.pre, bytesOf g.ks, bytesOf g.mid, bytesOf g.vpre, .other (bytesOf g.V), bytesOf g.post⟩ :
      MItem α) n := by
  obtain ⟨hpre, hk, hmid, hvpre, hV, he, hpost⟩ := hg
  obtain ⟨dv, hdv⟩ := elem_doc ⟨g.V, _, rfl, hV, he⟩ hsz
  obtain ⟨v, hv⟩ : ∃ v, fromBytes? Json (bytesOf g.V) (valueOptions o 1) = .ok v := by
    revert hj
    cases fromBytes? Json (bytesOf g.V) (valueOptions o 1) with
    | ok v => exact fun _ => ⟨v, rfl⟩
    | error e => exact fun h => nomatch h
  refine ⟨mp_allWs_of hpre, mp_allWs_of hmid, mp_allWs_of hvpre, mp_allWs_of hpost, nameText_of hk, hn, ht, ?_⟩
  exact ⟨tight_bytesOf he, hdv ▸ elem_arun dv, v, hv⟩

theorem ti_allWs_append {a b : ByteArray} (ha : AllWs a) (hb : AllWs b) : AllWs (a ++ b) := by
  intro k hk
  by_cases h : k < a.size
  · rw [ByteArray.getElem_append_left h]; exact ha k h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hb _ (by simp only [ByteArray.size_append] at hk; omega)

theorem ti_render_arrToks (v w0 wk : ByteArray) (is : List (Item α)) :
    render (arrToks (v ++ w0) wk is) = v ++ render (arrToks w0 wk is) := by
  cases is <;> simp only [arrToks, render, ByteArray.append_assoc]

/-- **The target member**: where the value of the member `k` of the root is an array whose elements are within
`maxElementBytes` and decoded by their instance as `xs`, the value with the white space around it is laid out as `arrToks`
says, and its elements are as `ElemOk` asks, with the values `xs`. -/
theorem target_item [FromJson α] {o : StreamOptions} {d : Doc} {P E : Nat}
    {ms : List ((Nat × ByteArray) × (Nat × ByteArray))} (hw : Blank d.bytes 0 P) (h0 : d.bytes[P]? = some 0x7B)
    (h : MembersIn d.bytes (P + 1) ms E) (hr : ∀ m ∈ ms, PartOk m) (hd : ∀ m ∈ ms, ∃ d' : Doc, d'.bytes = m.2.2 ∧ Bare m.2.2)
    {k : Nat} (hk : k < ms.length) {g : GItem} (hg : g.Ok) (hc : ∃ es, g.c = .array es) (hV : ms[k].2.2 = bytesOf g.V)
    {ns : Array d.Node}
    (hns : (node d ((placedSlots #[8 * P + kObject, 0] ms)[k]'(by rw [length_placedSlots]; exact hk) + 1)).elems? = .ok ns)
    {xs : Array α} (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs) :
    ∃ (w0 wk w : ByteArray) (is : List (Item α)), AllWs w0 ∧ AllWs wk ∧ AllWs w ∧
      (∀ j ∈ is, AllWs j.pre ∧ AllWs j.post) ∧ (∀ e ∈ is.map Item.elem, ElemOk o e) ∧
      bytesOf g.vpre ++ bytesOf g.V ++ bytesOf g.post = render (arrToks w0 wk is) ++ w ∧ is.map Item.v = xs.toList := by
  obtain ⟨es, hces⟩ := hc
  obtain ⟨-, -, -, hvpre, hvt, -, hpost⟩ := hg
  rw [hces] at hvt
  generalize g.V = V at hvt hV ⊢
  cases hvt with
  | array ha =>
  obtain ⟨w0', wk, w', is', h0', hk', hw', hall, hbytes⟩ := array_items ha ws_nil ws_nil
  rw [List.nil_append, List.append_nil] at hbytes
  have hm := List.getElem_mem hk
  obtain ⟨A0, R0, hAR, hA0⟩ := (h.bytesAt _ hm).2
  rw [hV, hbytes] at hAR
  obtain ⟨ts1, hts, hts1⟩ := arrToks_cons w0' wk is'
  have hws := arrToks_ws h0' hk' fun j hj => ⟨(hall j hj).1, (hall j hj).2.1⟩
  rw [hts] at hws hAR
  have hb : d.bytes = A0 ++ render ((w0', .punct 0x5B) :: ts1) ++ (w' ++ R0) := by
    rw [hAR]; simp only [ByteArray.append_assoc]
  obtain ⟨ps, E', hps, hA⟩ := array_bytes (is'.map Item.elem) A0 (w' ++ R0) w0' ts1 hts1
    (fun p hp => hws p (List.mem_cons_of_mem _ hp))
  rw [← hb] at hA
  have hblank : Blank d.bytes A0.size (A0.size + w0'.size) := by
    have := blank_mid (A := A0) (R := ByteArray.empty.push 0x5B ++ render ts1 ++ (w' ++ R0)) (hws _ List.mem_cons_self)
    rw [hb]
    simp only [render, Tok.bytes, ByteArray.append_assoc] at this ⊢
    exact this
  have hdocs : ∀ p ∈ ps, ∃ d' : Doc, d'.bytes = p.2 ∧ Bare p.2 := fun p hp => by
    have hm' : p.2 ∈ (is'.map Item.elem).map Prod.fst := hps ▸ List.mem_map_of_mem hp
    rw [List.map_map] at hm'
    obtain ⟨j, hj, hj2⟩ := List.mem_map.1 hm'
    obtain ⟨P', R', hPR, -⟩ := hA.bytesAt p hp
    have hsz' : p.2.size < USize.size := by
      have := d.small
      rw [hPR] at this
      simp only [ByteArray.size_append] at this
      omega
    rw [← hj2] at hsz' ⊢
    refine ⟨(elem_doc (hall j hj).2.2 hsz').choose, (elem_doc (hall j hj).2.2 hsz').choose_spec, ?_⟩
    obtain ⟨V, c, hV', -, he⟩ := (hall j hj).2.2
    show Bare j.x
    rw [hV']
    exact tight_iff_bare.1 (tight_bytesOf he)
  obtain ⟨-, hrun, hpe, -⟩ := root_members hw h0 h hr hd
  have hu := hrun k hk
  rw [← hA0, run_ws hblank.1 hblank.2 (.inl rfl)] at hu
  have hq := hpe k
  have hW : (placed #[8 * P + kObject, 0] (parts (ms.take k) ++ [ms[k].1])).size =
      (placed #[8 * P + kObject, 0] (parts (ms.take k))).size + 2 := by
    rw [placed_append]
    simp only [placed, Array.size_append, size_shiftIdx, alone_name (hr _ hm)]
  have hS : StackOk (placed #[8 * P + kObject, 0] (parts (ms.take k) ++ [ms[k].1])) (.object 0 .nil) := by
    refine ⟨rfl, by rw [hW]; omega, ?_, trivial⟩
    rw [getElem?_placed (by simp)]
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.getD_some, kObject]
    omega
  obtain ⟨-, -, ns', hns', hnsz, hpl⟩ := elems_placed hA hdocs (.inl rfl) (by rw [hW]; omega) hS hu
  have hslot : (placedSlots #[8 * P + kObject, 0] ms)[k]'(by rw [length_placedSlots]; exact hk) + 1 =
      (placed #[8 * P + kObject, 0] (parts (ms.take k) ++ [ms[k].1])).size / 2 := by
    rw [getElem_placedSlots, hW]; omega
  rw [hslot, hns'] at hns
  have e : ns = ns' := (Except.ok.inj hns).symm
  subst e
  have hsrc : ns.map Doc.Node.source = (is'.map Item.x).toArray := by
    rw [sources_eq hnsz hpl, hps, List.map_map]; rfl
  rw [show (fun n : d.Node => fromBytes? α n.source (elemOptions o)) =
    (fun x => fromBytes? α x (elemOptions o)) ∘ Doc.Node.source from rfl, ← Array.mapM_map, hsrc] at hx
  obtain ⟨hlen, hval⟩ := mapM_zip _ _ _ (mapM_array hx)
  rw [List.length_map] at hlen
  have hstrip := withValues_strip is' xs.toList hlen
  have helem := withValues_elem is' xs.toList hlen
  have hmem : ∀ x ∈ is'.map Item.x, ∃ n ∈ ns, n.source = x := fun x hx' => by
    have : x ∈ (ns.map Doc.Node.source).toList := by rw [hsrc]; exact hx'
    rw [Array.toList_map] at this
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 this
    exact ⟨n, Array.mem_toList_iff.1 hn, rfl⟩
  have hws' : ∀ j ∈ withValues is' xs.toList, AllWs j.pre ∧ AllWs j.post := fun j hj => by
    have : j.strip ∈ is'.map Item.strip := hstrip ▸ List.mem_map_of_mem hj
    obtain ⟨j0, hj0, he⟩ := List.mem_map.1 this
    simp only [Item.strip, Prod.mk.injEq] at he
    rw [← he.1, ← he.2.2]
    exact ⟨(hall j0 hj0).1, (hall j0 hj0).2.1⟩
  have hok : ∀ e ∈ (withValues is' xs.toList).map Item.elem, ElemOk o e := fun e he => by
    rw [helem] at he
    have hv := hval e he
    obtain ⟨hx1, -⟩ := List.of_mem_zip (a := e.1) (b := e.2) he
    obtain ⟨j, hj, hjx⟩ := List.mem_map.1 hx1
    obtain ⟨n, hn, hne⟩ := hmem e.1 hx1
    obtain ⟨V, c, hV', -, hend⟩ := (hall j hj).2.2
    refine ⟨?_, ?_, hne ▸ hsize n hn, hv⟩
    · rw [← hjx, hV']
      exact tight_bytesOf hend
    · obtain ⟨d', hd'⟩ := doc_of_fromBytes rfl hv
      rw [← hd']
      exact elem_arun d'
  refine ⟨bytesOf g.vpre ++ w0', wk, w' ++ bytesOf g.post, withValues is' xs.toList,
    ti_allWs_append (allWs_bytesOf hvpre) h0', hk', ti_allWs_append hw' (allWs_bytesOf hpost), hws', hok, ?_, ?_⟩
  · rw [render_arrToks _ wk hstrip, ti_render_arrToks, hbytes]
    simp only [ByteArray.append_assoc]
  · rw [show (withValues is' xs.toList).map Item.v = ((withValues is' xs.toList).map Item.elem).map Prod.snd by
      rw [List.map_map]; rfl, helem, List.map_snd_zip (by rw [List.length_map]; exact Nat.le_of_eq hlen.symm)]

/-- **The names are different**: under `repeatedNames := .reject`, where the treatment does not refuse an object, the
strings that its names are treated as are different. -/
theorem mp_treatMembers_names {t : Treatment} {f : String → List UInt16} :
    ∀ {ps ps' : List (List UInt16 × Content)} {ns : List String}, Content.treatMembers? t ps = some ps' →
      ps.length = ns.length → (∀ q ∈ ps.zip ns, t.string q.1.1 = some (f q.2)) → names ps' = ns.map f
  | [], ps', [], h, _, _ => by
    simp only [Content.treatMembers?, Option.some.injEq] at h
    subst h; rfl
  | [], _, _ :: _, _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, _, [], _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | (k, c) :: ps, ps', n :: ns, h, hl, hn => by
    have hk : t.string k = some (f n) := hn ((k, c), n) List.mem_cons_self
    simp only [Content.treatMembers?, hk] at h
    split at h
    · next k' c' ms' hk' _ hm =>
      simp only [Option.some.injEq] at h hk'
      subst h hk'
      have ih := mp_treatMembers_names hm (by simp only [List.length_cons] at hl; omega)
        (fun q hq => hn q (List.mem_cons_of_mem _ hq))
      rw [names, List.map_cons, List.map_cons, ← names, ih]
    · cases h

theorem names_distinct {p : ReadOptions} {ps : List (List UInt16 × Content)} {ns : List String}
    (htr : ((Content.object ps).treat? p.treatment).isSome) (hrej : p.repeatedNames = .reject)
    (hl : ps.length = ns.length)
    (hn : ∀ q ∈ ps.zip ns, p.treatment.string q.1.1 = some (utf16String q.2.toList)) : ns.Nodup := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 htr
  have hr : p.treatment.repeatedNames = some .reject := by
    simp only [ReadOptions.treatment, hrej]; rfl
  simp only [Content.treat?, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hc
  obtain ⟨ms'', ⟨ms', h1, h2⟩, -⟩ := hc
  simp only [Treatment.members, hr] at h2
  have hnd := (RepeatedNames.apply_nodup h2).1
  rw [RepeatedNames.reject_apply_iff] at h2
  obtain ⟨rfl, -⟩ := h2
  rw [mp_treatMembers_names (f := fun s => utf16String s.toList) h1 hl hn] at hnd
  exact List.Pairwise.of_map _ (fun _ _ h e => h (congrArg (fun s : String => utf16String s.toList) e)) hnd

end JsonLib.StreamMemberParts
