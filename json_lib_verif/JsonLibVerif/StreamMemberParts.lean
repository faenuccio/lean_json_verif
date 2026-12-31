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
  sorry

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
