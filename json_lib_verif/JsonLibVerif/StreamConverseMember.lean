/-
# The converse of agreement for the array in a member: the side of the document

A text that `Doc.parseBytes` accepts, whose root has the target name exactly once with an array as its value, whose names are
read by `str?`, whose other values are read as trees, within `maxOtherBytes` together, and whose elements are within
`maxElementBytes` and decoded by their instance, is in the form of `ObjForm`, with the values that the elements give
(`objform_of_doc`).
-/
module

public import JsonLibVerif.StreamObjForm
public import JsonLibVerif.StreamNameSlot

public section

namespace JsonLib.StreamConverseMember
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse StreamObject StreamMember StreamNameSlot

variable {α : Type}


/-! ## The members, from the grammar -/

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

/-- The text of members, each followed by `,`, and the last by `}`. -/
@[expose] def gtext : GItem → List GItem → List Char
  | g, [] => g.text ++ ['}']
  | g, h :: hs => g.text ++ [','] ++ gtext h hs

/-- **The members, from the grammar**: with white space before and after them, and `}`, they are members as `GItem` says. -/
theorem members_g {cs : List Char} {ps : List (List UInt16 × Content)} : MembersText .none cs ps →
    ∀ (pre post : List Char), Ws pre → Ws post → ∃ (g : GItem) (gs : List GItem),
      gtext g gs = pre ++ cs ++ post ++ ['}'] ∧ (∀ x ∈ g :: gs, x.Ok) ∧ (g :: gs).map (fun x => (x.us, x.c)) = ps
  | .single (.mk (ks := ks) (k := k) hk hs hv), pre, post, hpre, hpost => by
    obtain ⟨sa, sb, rfl, hsa, hsb⟩ := hs
    obtain ⟨l, V, r, rfl, hl, hr, hV, he⟩ := trim hv
    refine ⟨⟨pre, ks, sa, sb ++ l, V, r ++ post, k, _⟩, [], ?_, ?_, rfl⟩
    · simp only [gtext, GItem.text, List.append_assoc, List.cons_append, List.nil_append]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨hpre, hk, hsa, ws_append hsb hl, hV, he, ws_append hr hpost⟩
  | .cons (.mk (ks := ks) (k := k) hk hs hv) hsep h', pre, post, hpre, hpost => by
    obtain ⟨sa, sb, rfl, hsa, hsb⟩ := hs
    obtain ⟨l, V, r, rfl, hl, hr, hV, he⟩ := trim hv
    obtain ⟨ta, tb, rfl, hta, htb⟩ := hsep
    obtain ⟨g, gs, hg, hall, hmap⟩ := members_g h' tb post htb hpost
    refine ⟨⟨pre, ks, sa, sb ++ l, V, r ++ ta, k, _⟩, g :: gs, ?_, ?_, by rw [List.map_cons, hmap]⟩
    · simp only [gtext, GItem.text, hg, List.append_assoc, List.cons_append, List.nil_append]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hpre, hk, hsa, ws_append hsb hl, hV, he, ws_append hr hta⟩
      · exact hall x hx

/-- **A document with members at the root, from the grammar**: the text is the byte order mark that is skipped, white space,
`{`, the members as `GItem` says, and white space; the root says the object of their names and values, which is within the
limits and treated. -/
theorem doc_layout {o : StreamOptions} {t : ByteArray} {d : Doc} (hd : Doc.parseBytes t o.read = .ok d)
    {ms : Array (d.Node × d.Node)} (hms : d.root.allMembers? = .ok ms) (hne : 0 < ms.size) :
    ∃ (B : Nat) (W0 Wz : List Char) (g : GItem) (gs : List GItem),
      (B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ _h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)) ∧
      Ws W0 ∧ Ws Wz ∧ (∀ x ∈ g :: gs, x.Ok) ∧
      t = t.extract 0 B ++ bytesOf (W0 ++ ['{'] ++ gtext g gs ++ Wz) ∧
      t.size = B + (bytesOf (W0 ++ ['{'] ++ gtext g gs ++ Wz)).size ∧
      d.bytes = bytesOf (W0 ++ ['{'] ++ gtext g gs ++ Wz) ∧
      d.root.Says (.object ((g :: gs).map fun x => (x.us, x.c))) ∧
      o.read.limit.Admits (W0 ++ ['{'] ++ gtext g gs ++ Wz) (.object ((g :: gs).map fun x => (x.us, x.c))) ∧
      ((Content.object ((g :: gs).map fun x => (x.us, x.c))).treat? o.read.treatment).isSome := by
  obtain ⟨T, c, hS⟩ := Doc.parse_isJson hd
  obtain ⟨hT, hj⟩ := Doc.declaration_says.1 hS
  obtain ⟨hl, htr⟩ := (Doc.accepted_iff hS).1 ⟨d, hd⟩
  have hsays : d.root.Says c := (Doc.parse_says hd).2.2.2 hS
  have hk := (Doc.Node.allMembers?_code hms).1
  rw [hsays.code] at hk
  obtain ⟨ps, rfl⟩ : ∃ ps, c = .object ps := by
    cases c with
    | object ps => exact ⟨ps, rfl⟩
    | bool b => cases b <;> cases hk
    | _ => cases hk
  obtain ⟨w1, V, w2, hw1, hw2, rfl, hv⟩ := jsonText_iff.mp hj
  cases hv with
  | object ho =>
  cases ho with
  | empty hb he =>
    obtain ⟨ns, hns, hsz, -⟩ := hsays.allMembers?
    rw [hms] at hns
    cases hns
    simp only [List.length_nil] at hsz
    omega
  | members hb hM he =>
    rename_i b cs e
    obtain ⟨u, u', rfl, hu, hu'⟩ := hb
    obtain ⟨v, v', rfl, hv, hv'⟩ := he
    obtain ⟨g, gs, hg, hall, hmap⟩ := members_g hM u' v hu' hv
    have hTe : w1 ++ (u ++ '{' :: u' ++ cs ++ (v ++ '}' :: v')) ++ w2 = (w1 ++ u) ++ ['{'] ++ gtext g gs ++ (v' ++ w2) := by
      rw [hg]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hbody : Doc.body t o.read = bytesOf ((w1 ++ u) ++ ['{'] ++ gtext g gs ++ (v' ++ w2)) :=
      bytes_toList_inj (by rw [bytesOf_toList, ← hTe]; exact hT.symm)
    obtain ⟨B, hbom, htB, hsz⟩ := bom_split t o.read
    subst hmap
    refine ⟨B, w1 ++ u, v' ++ w2, g, gs, hbom, ws_append hw1 hu, ws_append hv' hw2, hall, by rw [← hbody]; exact htB,
      by rw [← hbody]; exact hsz, by rw [(Doc.parse_says hd).2.1, hbody], hsays, hTe ▸ hl, htr⟩

/-! ## The members, in bytes -/

theorem bytesOf_colon : bytesOf [':'] = ByteArray.empty.push 0x3A := rfl
theorem bytesOf_comma : bytesOf [','] = ByteArray.empty.push 0x2C := rfl
theorem bytesOf_close : bytesOf ['}'] = ByteArray.empty.push 0x7D := rfl
theorem bytesOf_open : bytesOf ['{'] = ByteArray.empty.push 0x7B := rfl

theorem text_bytes (g : GItem) : bytesOf g.text = bytesOf g.pre ++ bytesOf g.ks ++ bytesOf g.mid ++
    ByteArray.empty.push 0x3A ++ bytesOf g.vpre ++ bytesOf g.V ++ bytesOf g.post := by
  simp only [GItem.text, bytesOf_append, bytesOf_colon]

/-- Where the name and the value of a member stand, from `i`. -/
@[expose] def gpm (i : Nat) (g : GItem) : (Nat × ByteArray) × (Nat × ByteArray) :=
  ((i + (bytesOf g.pre).size, bytesOf g.ks),
    (i + (bytesOf g.pre).size + (bytesOf g.ks).size + (bytesOf g.mid).size + 1 + (bytesOf g.vpre).size, bytesOf g.V))

/-- Where the names and values of members stand, from `i`. -/
@[expose] def gpms : Nat → GItem → List GItem → List ((Nat × ByteArray) × (Nat × ByteArray))
  | i, g, [] => [gpm i g]
  | i, g, h :: hs => gpm i g :: gpms (i + (bytesOf g.text).size + 1) h hs

theorem allWs_of {W : List Char} (h : Ws W) : AllWs (bytesOf W) := allWs_bytesOf h

/-- A member, in bytes, as `MemberAt` says. -/
theorem member_at {a A R : ByteArray} {g : GItem} (hg : g.Ok) (ha : a = A ++ bytesOf g.text ++ R) :
    MemberAt a A.size (gpm A.size g) (A.size + (bytesOf g.text).size) := by
  obtain ⟨hpre, -, hmid, hvpre, -, -, hpost⟩ := hg
  rw [text_bytes] at ha ⊢
  simp only [gpm]
  have hP := allWs_of hpre
  have hM := allWs_of hmid
  have hW := allWs_of hvpre
  have hQ := allWs_of hpost
  generalize bytesOf g.pre = P at ha hP ⊢
  generalize bytesOf g.ks = K at ha ⊢
  generalize bytesOf g.mid = M at ha hM ⊢
  generalize bytesOf g.vpre = W at ha hW ⊢
  generalize bytesOf g.V = Y at ha ⊢
  generalize bytesOf g.post = Q at ha hQ ⊢
  subst ha
  refine ⟨A.size + P.size + K.size + M.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blank_of (A := A) (w := P) (R := K ++ M ++ ByteArray.empty.push 0x3A ++ W ++ Y ++ Q ++ R)
      (by simp only [ByteArray.append_assoc]) hP rfl rfl
  · exact ⟨A ++ P, M ++ ByteArray.empty.push 0x3A ++ W ++ Y ++ Q ++ R, by simp only [ByteArray.append_assoc], by sizes⟩
  · exact blank_of (A := A ++ P ++ K) (w := M) (R := ByteArray.empty.push 0x3A ++ W ++ Y ++ Q ++ R)
      (by simp only [ByteArray.append_assoc]) hM (by sizes) (by sizes)
  · exact get_of (A := A ++ P ++ K ++ M) (R := W ++ Y ++ Q ++ R) (by simp only [ByteArray.append_assoc]) (by sizes)
  · exact blank_of (A := A ++ P ++ K ++ M ++ ByteArray.empty.push 0x3A) (w := W) (R := Y ++ Q ++ R)
      (by simp only [ByteArray.append_assoc]) hW (by sizes) (by sizes)
  · exact ⟨A ++ P ++ K ++ M ++ ByteArray.empty.push 0x3A ++ W, Q ++ R, by simp only [ByteArray.append_assoc], by sizes⟩
  · exact blank_of (A := A ++ P ++ K ++ M ++ ByteArray.empty.push 0x3A ++ W ++ Y) (w := Q) (R := R)
      (by simp only [ByteArray.append_assoc]) hQ (by sizes) (by sizes)

/-- **The members, in bytes**, as `MembersIn` says. -/
theorem members_in : ∀ (g : GItem) (gs : List GItem) {a A R : ByteArray}, (∀ x ∈ g :: gs, x.Ok) →
    a = A ++ bytesOf (gtext g gs) ++ R → MembersIn a A.size (gpms A.size g gs) (A.size + (bytesOf (gtext g gs)).size)
  | g, [], a, A, R, hok, ha => by
    have ha' : a = A ++ bytesOf g.text ++ (ByteArray.empty.push 0x7D ++ R) := by
      rw [ha]; simp only [gtext, bytesOf_append, bytesOf_close, ByteArray.append_assoc]
    have h := MembersIn.last (member_at (hok g List.mem_cons_self) ha')
      (get_of (A := A ++ bytesOf g.text) (R := R) (by rw [ha']; simp only [ByteArray.append_assoc]) (by sizes))
    rw [show A.size + (bytesOf (gtext g [])).size = A.size + (bytesOf g.text).size + 1 by
      simp only [gtext, bytesOf_append, bytesOf_close]; sizes]
    exact h
  | g, h :: hs, a, A, R, hok, ha => by
    have ha' : a = A ++ bytesOf g.text ++ (ByteArray.empty.push 0x2C ++ bytesOf (gtext h hs) ++ R) := by
      rw [ha]; simp only [gtext, bytesOf_append, bytesOf_comma, ByteArray.append_assoc]
    have ih := members_in h hs (a := a) (A := A ++ bytesOf g.text ++ ByteArray.empty.push 0x2C) (R := R)
      (fun x hx => hok x (List.mem_cons_of_mem _ hx)) (by rw [ha']; simp only [ByteArray.append_assoc])
    rw [show (A ++ bytesOf g.text ++ ByteArray.empty.push 0x2C).size = A.size + (bytesOf g.text).size + 1 by sizes] at ih
    rw [show A.size + (bytesOf (gtext g (h :: hs))).size = A.size + (bytesOf g.text).size + 1 + (bytesOf (gtext h hs)).size by
      simp only [gtext, bytesOf_append, bytesOf_comma]; sizes]
    exact MembersIn.cons (member_at (hok g List.mem_cons_self) ha')
      (get_of (A := A ++ bytesOf g.text) (R := bytesOf (gtext h hs) ++ R) (by rw [ha']; simp only [ByteArray.append_assoc])
        (by sizes)) ih

theorem gpms_length : ∀ (i : Nat) (g : GItem) (gs : List GItem), (gpms i g gs).length = (g :: gs).length
  | _, _, [] => rfl
  | i, g, h :: hs => by
    simp only [gpms, List.length_cons, gpms_length _ h hs]

theorem gpms_get : ∀ (i : Nat) (g : GItem) (gs : List GItem) (k : Nat) (hk : k < (g :: gs).length),
    ((gpms i g gs)[k]'(by rw [gpms_length]; exact hk)).1.2 = bytesOf (g :: gs)[k].ks ∧
      ((gpms i g gs)[k]'(by rw [gpms_length]; exact hk)).2.2 = bytesOf (g :: gs)[k].V
  | i, g, [], 0, _ => ⟨rfl, rfl⟩
  | i, g, h :: hs, 0, _ => ⟨rfl, rfl⟩
  | i, g, [], k + 1, hk => by simp only [List.length_cons, List.length_nil] at hk; omega
  | i, g, h :: hs, k + 1, hk => by
    simp only [gpms, List.getElem_cons_succ]
    exact gpms_get _ h hs k (by simp only [List.length_cons] at hk ⊢; omega)

theorem gpms_mem : ∀ (i : Nat) (g : GItem) (gs : List GItem), ∀ pm ∈ gpms i g gs,
    ∃ x ∈ g :: gs, pm.1.2 = bytesOf x.ks ∧ pm.2.2 = bytesOf x.V
  | i, g, [], pm, h => by
    simp only [gpms, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨g, List.mem_cons_self, by rw [h]; rfl, by rw [h]; rfl⟩
  | i, g, h :: hs, pm, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨g, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨x, hx, e⟩ := gpms_mem _ h hs pm hm
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem ends_string {ks : List Char} {us : List UInt16} (h : StringText ks us) : Ends ks := by
  obtain ⟨body, rfl, -⟩ := h
  exact ends_of body (by decide) (by decide)

/-- The name and the value of a member are each, alone, the text of a document, without white space around it. -/
theorem part_ok {g : GItem} (hg : g.Ok) (h1 : (bytesOf g.ks).size < USize.size) (h2 : (bytesOf g.V).size < USize.size)
    {pm : (Nat × ByteArray) × (Nat × ByteArray)} (e1 : pm.1.2 = bytesOf g.ks) (e2 : pm.2.2 = bytesOf g.V) :
    PartOk pm ∧ (∃ d' : Doc, d'.bytes = pm.2.2 ∧ Bare pm.2.2) ∧ Bare pm.1.2 := by
  obtain ⟨-, hk, -, -, hV, he, -⟩ := hg
  obtain ⟨⟨N, x⟩, ⟨M, y⟩⟩ := pm
  simp only at e1 e2
  subst e1 e2
  have hke := ends_string hk
  obtain ⟨dk, hdk⟩ := elem_doc ⟨g.ks, _, rfl, .string hk, hke⟩ h1
  obtain ⟨dv, hdv⟩ := elem_doc ⟨g.V, _, rfl, hV, he⟩ h2
  refine ⟨⟨⟨_, hdk ▸ run_doc dk⟩, lead_of (W1 := []) (W2 := []) (fun _ h => nomatch h)
    (by simp only [List.nil_append, List.append_nil]; rfl) hk, ⟨_, hdv ▸ run_doc dv⟩⟩, ⟨dv, hdv, ?_⟩, ?_⟩
  · exact tight_iff_bare.1 (tight_bytesOf he)
  · exact tight_iff_bare.1 (tight_bytesOf hke)

/-- **A document with the array in a member is in the form of `ObjForm`**, under the hypotheses of `stream_agree_member`,
with the values of the elements of the array. -/
theorem objform_of_doc [FromJson α] {o : StreamOptions} {t : ByteArray} {name : String} {d : Doc}
    {ms : Array (d.Node × d.Node)} {arr : d.Node} {ns : Array d.Node} {xs : Array α}
    (hs : t.size < USize.size) (ht : o.target = .member name) (hd : Doc.parseBytes t o.read = .ok d)
    (hms : d.root.allMembers? = .ok ms) (hnames : ∀ m ∈ ms, m.1.str?.isOk)
    (harr : (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) (hns : arr.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs)
    (hothers : ∀ m ∈ ms, m.1.str?.toOption != some name → (fromBytes? Json m.2.source (valueOptions o 1)).isOk)
    (hroom : ((ms.toList.filter fun m => m.1.str?.toOption != some name).map
      fun m => m.1.source.size + m.2.source.size).sum ≤ o.maxOtherBytes) :
    ∃ (B : Nat) (w0 w : ByteArray) (p : MItem α × String) (ps : List (MItem α × String)),
      ObjForm o t B w0 w p ps ∧ mvalues p ps = xs.toList := by
  have hopt : d.options = o.read := (Doc.parse_says hd).1
  have hne : 0 < ms.size := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have : ms = #[] := Array.eq_empty_of_size_eq_zero h0
    subst this
    have h2 : (Array.filter (fun m : d.Node × d.Node => m.1.str?.toOption == some name) #[]) = #[] := rfl
    rw [h2] at harr
    have := congrArg Array.size harr
    rw [Array.size_map] at this
    simp only [Array.size_empty, List.size_toArray, List.length_cons, List.length_nil] at this
    omega
  obtain ⟨B, W0, Wz, g, gs, hbom, hW0, hWz, hok, htext, htsz, hbytes, hsays, hadm, htr⟩ := doc_layout hd hms hne
  -- the members of the root, at their slots
  have hM := members_in g gs (a := d.bytes) (A := bytesOf (W0 ++ ['{'])) (R := bytesOf Wz) hok
    (by rw [hbytes]; simp only [bytesOf_append, ByteArray.append_assoc])
  have hP1 : (bytesOf (W0 ++ ['{'])).size = (bytesOf W0).size + 1 := by
    simp only [bytesOf_append, bytesOf_open]; sizes
  rw [hP1] at hM
  have hw : Blank d.bytes 0 (bytesOf W0).size := blank_of (A := ByteArray.empty) (w := bytesOf W0)
    (R := ByteArray.empty.push 0x7B ++ bytesOf (gtext g gs) ++ bytesOf Wz)
    (by rw [hbytes]; simp only [bytesOf_append, bytesOf_open, ByteArray.empty_append, ByteArray.append_assoc])
    (allWs_of hW0) rfl (by simp only [ByteArray.size_empty, Nat.zero_add])
  have h0 : d.bytes[(bytesOf W0).size]? = some 0x7B := get_of (A := bytesOf W0) (R := bytesOf (gtext g gs) ++ bytesOf Wz)
    (by rw [hbytes]; simp only [bytesOf_append, bytesOf_open, ByteArray.append_assoc]) rfl
  have hparts : ∀ pm ∈ gpms ((bytesOf W0).size + 1) g gs,
      PartOk pm ∧ (∃ d' : Doc, d'.bytes = pm.2.2 ∧ Bare pm.2.2) ∧ Bare pm.1.2 := fun pm hpm => by
    obtain ⟨x, hx, e1, e2⟩ := gpms_mem _ g gs pm hpm
    obtain ⟨⟨A1, R1, ha1, -⟩, ⟨A2, R2, ha2, -⟩⟩ := hM.bytesAt pm hpm
    have hs := d.small
    refine part_ok (hok x hx) ?_ ?_ e1 e2
    · rw [← e1]; rw [ha1] at hs; simp only [ByteArray.size_append] at hs; omega
    · rw [← e2]; rw [ha2] at hs; simp only [ByteArray.size_append] at hs; omega
  obtain ⟨hall, hrun, hpe, hsrc⟩ := root_members hw h0 hM (fun pm h => (hparts pm h).1) (fun pm h => (hparts pm h).2.1)
  rw [hms] at hall
  obtain ⟨msS, hmsS, hszS, hnS⟩ := hsays.allMembers?
  rw [hms] at hmsS
  cases hmsS
  sorry

end JsonLib.StreamConverseMember
