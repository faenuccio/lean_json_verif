/-
# The converse of agreement for the array in a member: the side of the document

A text that `Doc.parseBytes` accepts, whose root has the target name exactly once with an array as its value, whose names are
read by `str?`, whose other values are read as trees, within `maxOtherBytes` together, and whose elements are within
`maxElementBytes` and decoded by their instance, is in the form of `ObjForm`, with the values that the elements give
(`objform_of_doc`).
-/
module

public import JsonLibVerif.StreamObjForm
public import JsonLibVerif.StreamMemberParts

public section

namespace JsonLib.StreamConverseMember
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse StreamObject StreamMember StreamNameSlot StreamMemberParts

variable {α : Type}


/-! ## The members, from the grammar -/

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

/-! ## Lists built member by member -/

theorem list_build {γ : Type} (n : Nat) (Q : Nat → γ → Prop) (h : ∀ k, k < n → ∃ c, Q k c) :
    ∃ C : List γ, C.length = n ∧ ∀ k (hk : k < C.length), Q k C[k] := by
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2), List.length_ofFn, fun k hk => ?_⟩
  rw [List.getElem_ofFn]
  exact Classical.choose_spec (h k (by rw [List.length_ofFn] at hk; exact hk))

theorem mbytes_eq : ∀ (p : MItem α × String) (ps : List (MItem α × String)) (g : GItem) (gs : List GItem),
    ps.length = gs.length → (∀ k (h1 : k < (p :: ps).length) (h2 : k < (g :: gs).length),
      (p :: ps)[k].1.bytes = bytesOf (g :: gs)[k].text) → mbytes p ps = bytesOf (gtext g gs)
  | p, [], g, [], _, h => by
    have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    rw [mbytes, gtext, bytesOf_append, h0, bytesOf_close]
  | p, q :: qs, g, x :: xs, hl, h => by
    have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [mbytes, gtext, bytesOf_append, bytesOf_append, h0, bytesOf_comma,
      mbytes_eq q qs x xs hl fun k h1 h2 => h (k + 1) (by simp only [List.length_cons] at h1 ⊢; omega)
        (by simp only [List.length_cons] at h2 ⊢; omega)]
  | _, [], _, _ :: _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _, _ :: _, _, [], hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega

theorem countP_idx {β γ : Type} (f : β → Bool) (q : γ → Bool) : ∀ (A : List β) (Bs : List γ), A.length = Bs.length →
    (∀ k (h1 : k < A.length) (h2 : k < Bs.length), f A[k] = q Bs[k]) → A.countP f = (Bs.filter q).length
  | [], [], _, _ => rfl
  | a :: A, b :: Bs, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h0 : f a = q b := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ih := countP_idx f q A Bs hl fun k h1 h2 => h (k + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
    rw [List.countP_cons, List.filter_cons, h0, ih]
    cases q b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, List.length_cons]
  | [], _ :: _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega

theorem sum_idx {β γ : Type} (F : β → Nat) (q : γ → Bool) (s : γ → Nat) : ∀ (A : List β) (Bs : List γ),
    A.length = Bs.length → (∀ k (h1 : k < A.length) (h2 : k < Bs.length), F A[k] = if q Bs[k] then s Bs[k] else 0) →
    (A.map F).sum = ((Bs.filter q).map s).sum
  | [], [], _, _ => rfl
  | a :: A, b :: Bs, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h0 : F a = if q b then s b else 0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ih := sum_idx F q s A Bs hl fun k h1 h2 => h (k + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
    rw [List.map_cons, List.sum_cons, List.filter_cons, h0, ih]
    cases q b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, List.map_cons, List.sum_cons]
  | [], _ :: _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega

theorem flatten_none {β γ : Type} (T : β → Bool) (V : β → List γ) (X : List γ) : ∀ A : List β,
    (∀ b ∈ A, T b = false) → (∀ b ∈ A, V b = if T b then X else []) → (A.map V).flatten = []
  | [], _, _ => rfl
  | b :: A, hT, hV => by
    rw [List.map_cons, List.flatten_cons, hV b List.mem_cons_self, hT b List.mem_cons_self,
      flatten_none T V X A (fun c hc => hT c (List.mem_cons_of_mem _ hc)) (fun c hc => hV c (List.mem_cons_of_mem _ hc))]
    rfl

theorem flatten_one {β γ : Type} (T : β → Bool) (V : β → List γ) (X : List γ) : ∀ A : List β, A.countP T = 1 →
    (∀ b ∈ A, V b = if T b then X else []) → (A.map V).flatten = X
  | [], h, _ => by simp only [List.countP_nil] at h; omega
  | b :: A, h, hV => by
    have hA : ∀ c ∈ A, V c = if T c then X else [] := fun c hc => hV c (List.mem_cons_of_mem _ hc)
    rw [List.map_cons, List.flatten_cons, hV b List.mem_cons_self]
    rw [List.countP_cons] at h
    cases hb : T b with
    | true =>
      rw [hb] at h
      simp only [ite_true] at h ⊢
      have h0 : A.countP T = 0 := by omega
      rw [flatten_none T V X A (fun c hc => by
        have := List.countP_eq_zero.1 h0 c hc
        simpa only [Bool.not_eq_true] using this) hA, List.append_nil]
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h ⊢
      rw [List.nil_append]
      exact flatten_one T V X A h hA

theorem mem_stringsMembers : ∀ (ms : List (List UInt16 × Content)), ∀ q ∈ ms, q.1 ∈ Content.stringsMembers ms
  | [], _, h => nomatch h
  | (k, c) :: ms, q, h => by
    rw [Content.stringsMembers]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_stringsMembers ms q h))

theorem depth_le_members : ∀ (ms : List (List UInt16 × Content)), ∀ q ∈ ms, q.2.depth ≤ Content.depthMembers ms
  | [], _, h => nomatch h
  | (k, c) :: ms, q, h => by
    rw [Content.depthMembers]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_le_members ms q h) (Nat.le_max_right _ _)

/-- **A document with the array in a member is in the form of `ObjForm`**, under the hypotheses of `stream_agree_member`,
with the values of the elements of the array. -/
theorem objform_of_doc [FromJson α] {o : StreamOptions} {t : ByteArray} {name : String} {d : Doc}
    {ms : Array (d.Node × d.Node)} {arr : d.Node} {ns : Array d.Node} {xs : Array α}
    (ht : o.target = .member name) (hd : Doc.parseBytes t o.read = .ok d)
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
    simp only [List.size_toArray, List.length_cons, List.length_nil] at this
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
  obtain ⟨hall, -, -, hsrc⟩ := root_members hw h0 hM (fun pm h => (hparts pm h).1) (fun pm h => (hparts pm h).2.1)
  have hnm := root_names hw h0 hM (fun pm h => (hparts pm h).1) (fun pm h => (hparts pm h).2.1)
    (fun pm h => (hparts pm h).2.2)
  rw [hms] at hall
  obtain ⟨msS, hmsS, hszS, hnS⟩ := hsays.allMembers?
  rw [hms] at hmsS
  cases hmsS
  injection hall with hmsE
  have hGl : (gpms ((bytesOf W0).size + 1) g gs).length = (g :: gs).length := gpms_length _ g gs
  have hmsz : ms.size = (g :: gs).length := by rw [hszS, List.length_map]
  -- each member: its nodes, their sources, and what they say
  have hget : ∀ k (h1 : k < ms.size) (h2 : k < (gpms ((bytesOf W0).size + 1) g gs).length),
      ms[k] = (node d ((placedSlots #[8 * (bytesOf W0).size + kObject, 0] (gpms ((bytesOf W0).size + 1) g gs))[k]'(by
        rw [length_placedSlots]; exact h2)), node d ((placedSlots #[8 * (bytesOf W0).size + kObject, 0]
          (gpms ((bytesOf W0).size + 1) g gs))[k]'(by rw [length_placedSlots]; exact h2) + 1)) := by
    intro k h1 h2
    subst hmsE
    simp only [List.getElem_toArray, List.getElem_map]
  have hfacts : ∀ k (h1 : k < ms.size) (h2 : k < (g :: gs).length),
      ms[k].1.source = bytesOf (g :: gs)[k].ks ∧ ms[k].2.source = bytesOf (g :: gs)[k].V ∧
      ms[k].1.SaysString (g :: gs)[k].us ∧ ms[k].2.Says (g :: gs)[k].c := by
    intro k h1 h2
    have h3 : k < (gpms ((bytesOf W0).size + 1) g gs).length := by rw [hGl]; exact h2
    have hg := gpms_get ((bytesOf W0).size + 1) g gs k h2
    have hn := hnS k h1 (by rw [List.length_map]; exact h2)
    simp only [List.getElem_map] at hn
    rw [hget k h1 h3] at hn ⊢
    exact ⟨(hnm k h3).trans hg.1, (hsrc k h3).trans hg.2, hn.1, hn.2⟩
  have hsmall : ∀ k (h2 : k < (g :: gs).length),
      (bytesOf (g :: gs)[k].ks).size < USize.size ∧ (bytesOf (g :: gs)[k].V).size < USize.size := by
    intro k h2
    have h3 : k < (gpms ((bytesOf W0).size + 1) g gs).length := by rw [hGl]; exact h2
    have hg := gpms_get ((bytesOf W0).size + 1) g gs k h2
    obtain ⟨⟨A1, R1, ha1, -⟩, ⟨A2, R2, ha2, -⟩⟩ := hM.bytesAt _ (List.getElem_mem h3)
    have hs1 := d.small
    have hs2 := d.small
    rw [ha1, hg.1] at hs1
    rw [ha2, hg.2] at hs2
    simp only [ByteArray.size_append] at hs1 hs2
    omega
  -- each member, as `MItem`
  have hQ : ∀ k, k < (g :: gs).length → ∃ c : MItem α × String, ∀ (h1 : k < ms.size) (h2 : k < (g :: gs).length),
      ms[k].1.str? = .ok c.2 ∧ c.1.Ok o c.2 ∧ c.1.bytes = bytesOf (g :: gs)[k].text ∧ c.1.isT = (c.2 == name) ∧
      c.1.otherSize = (if c.2 != name then ms[k].1.source.size + ms[k].2.source.size else 0) ∧
      c.1.values = (if c.1.isT then xs.toList else []) ∧
      o.read.treatment.string (g :: gs)[k].us = some (utf16String c.2.toList) ∧
      (c.1.isT = true → ∃ es, (g :: gs)[k].c = .array es) := by
    intro k h2
    have h1 : k < ms.size := by rw [hmsz]; exact h2
    have h3 : k < (gpms ((bytesOf W0).size + 1) g gs).length := by rw [hGl]; exact h2
    obtain ⟨hs1, hs2, hSS, hSV⟩ := hfacts k h1 h2
    have hgk := hok _ (List.getElem_mem h2)
    obtain ⟨s, hs⟩ : ∃ s, ms[k].1.str? = .ok s := by
      have := hnames _ (Array.getElem_mem h1)
      cases h : ms[k].1.str? with
      | error e => rw [h] at this; cases this
      | ok s => exact ⟨s, rfl⟩
    have hmem : (g :: gs)[k].us ∈ (Content.object ((g :: gs).map fun x => (x.us, x.c))).strings := by
      rw [Content.strings]
      exact mem_stringsMembers _ ((g :: gs)[k].us, (g :: gs)[k].c)
        (List.mem_map.2 ⟨(g :: gs)[k], List.getElem_mem h2, rfl⟩)
    have hN : NameOk o.read (g :: gs)[k].us s := by
      rw [← hopt]
      exact nameOk_of_str? hSS hs (fun m hm => by rw [hopt] at hm; exact hadm.string _ hmem m hm)
    have hfb : fromBytes? String (bytesOf (g :: gs)[k].ks) (valueOptions o 1) = .ok s :=
      fromBytes_name hgk.2.1 hN rfl (hsmall k h2).1 (fun _ h => nomatch h)
    by_cases hsn : s = name
    · -- the target
      subst hsn
      have harr' : ms[k].2 = arr := by
        have : ms[k].2 ∈ (ms.filter fun m => m.1.str?.toOption == some s).map (·.2) :=
          Array.mem_map.2 ⟨ms[k], Array.mem_filter.2 ⟨Array.getElem_mem h1, by
            simp only [hs, Except.toOption]; exact beq_self_eq_true _⟩, rfl⟩
        rw [harr] at this
        simpa only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] using this
      have hns' : ms[k].2.elems? = .ok ns := by rw [harr']; exact hns
      have hc := code_array (hSV.code.symm.trans (Doc.Node.elems?_code hns').1)
      rw [hget k h1 h3] at hns'
      obtain ⟨w0, wk, w, is, hw0, hwk, hww, hj, he, hb, hv⟩ := target_item hw h0 hM (fun pm h => (hparts pm h).1)
        (fun pm h => (hparts pm h).2.1) h3 hgk hc (gpms_get _ g gs k h2).2 hns' hsize hx
      refine ⟨(⟨bytesOf (g :: gs)[k].pre, bytesOf (g :: gs)[k].ks, bytesOf (g :: gs)[k].mid, w0, .target wk is, w⟩, s),
        fun _ _ => ⟨hs, ?_, ?_, ?_, ?_, ?_, hN.2, fun _ => hc⟩⟩
      · refine ⟨allWs_of hgk.1, allWs_of hgk.2.2.1, hw0, hww, nameText_of hgk.2.1, hfb, ?_, hwk, hj, he, ?_⟩
        · simp only [isTargetName, ht, MItem.isT, beq_self_eq_true]
        · simp only [targetSlack, ht]
          rw [bytesOf_size]
          exact name_slack hgk.2.1 hN.2
      · simp only [MItem.bytes, MVal.bytes, text_bytes, ByteArray.append_assoc] at hb ⊢
        rw [hb]
      · simp only [MItem.isT, beq_self_eq_true]
      · simp only [MItem.otherSize, bne_self_eq_false, Bool.false_eq_true, ite_false]
      · simp only [MItem.values, MItem.isT, ite_true, hv]
    · -- another member
      have hne' : (s == name) = false := by simpa only [beq_eq_false_iff_ne, ne_eq] using hsn
      have hj : (fromBytes? Json (bytesOf (g :: gs)[k].V) (valueOptions o 1)).isOk := by
        rw [← hs2]
        exact hothers _ (Array.getElem_mem h1) (by
          simp only [hs, Except.toOption]
          show (!(some s == some name)) = true
          rw [show (some s == some name) = (s == name) from rfl, hne']; rfl)
      have hOk := other_ok (α := α) hgk hfb (by simp only [isTargetName, ht, hne']) hj (hsmall k h2).2
      refine ⟨(⟨bytesOf (g :: gs)[k].pre, bytesOf (g :: gs)[k].ks, bytesOf (g :: gs)[k].mid, bytesOf (g :: gs)[k].vpre,
        .other (bytesOf (g :: gs)[k].V), bytesOf (g :: gs)[k].post⟩, s),
        fun _ _ => ⟨hs, hOk, ?_, ?_, ?_, ?_, hN.2, fun h => nomatch h⟩⟩
      · simp only [MItem.bytes, MVal.bytes, text_bytes, ByteArray.append_assoc]
      · simp only [MItem.isT, hne']
      · simp only [MItem.otherSize, hs1, hs2, bne, hne', Bool.not_false, ↓reduceIte]
      · simp only [MItem.values, MItem.isT, Bool.false_eq_true, ite_false]
  -- the members, in a list
  obtain ⟨C, hCl, hC⟩ := list_build _ _ hQ
  obtain ⟨p, ps, rfl⟩ : ∃ p ps, C = p :: ps := by
    cases C with
    | nil => simp only [List.length_nil, List.length_cons] at hCl; omega
    | cons p ps => exact ⟨p, ps, rfl⟩
  have hl1 : ∀ k, k < (p :: ps).length → k < ms.size := fun k hk => by rw [hmsz, ← hCl]; exact hk
  have hl2 : ∀ k, k < (p :: ps).length → k < (g :: gs).length := fun k hk => by rw [← hCl]; exact hk
  have hmsl : ms.toList.length = (p :: ps).length := by rw [Array.length_toList, hmsz, hCl]
  have hcount : (p :: ps).countP (fun q => q.1.isT) = 1 := by
    rw [countP_idx (fun q => q.1.isT) (fun m => m.1.str?.toOption == some name) (p :: ps) ms.toList hmsl.symm
      (fun k h1 h2 => by
        obtain ⟨hs, -, -, hT, -⟩ := hC k h1 (hl1 k h1) (hl2 k h1)
        simp only [Array.getElem_toList, hs, Except.toOption, hT]; rfl)]
    have := congrArg Array.size harr
    rw [Array.size_map, ← Array.length_toList, Array.toList_filter] at this
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add] at this
    exact this
  have hdeep : ∀ m, o.read.limits.maxDepth = some m → 2 ≤ m := by
    intro m hm
    obtain ⟨q, hq, hqT⟩ := List.countP_pos_iff.1 (show 0 < (p :: ps).countP (fun q => q.1.isT) by omega)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    obtain ⟨es, hes⟩ := (hC k hk (hl1 k hk) (hl2 k hk)).2.2.2.2.2.2.2 hqT
    have h1 := hadm.depth m hm
    have h2 := depth_le_members ((g :: gs).map fun x => (x.us, x.c)) ((g :: gs)[k].us, (g :: gs)[k].c)
      (List.mem_map.2 ⟨(g :: gs)[k], List.getElem_mem (hl2 k hk), rfl⟩)
    simp only [hes, Content.depth] at h1 h2
    omega
  have hTD : ∀ n, n ≤ 2 → tooDeep o n = false := by
    intro n hn
    unfold Stream.tooDeep
    cases hm : o.read.limits.maxDepth with
    | none => rfl
    | some m =>
      have := hdeep m hm
      simp only [decide_eq_false_iff_not]
      omega
  have hmb : mbytes p ps = bytesOf (gtext g gs) := by
    have hl := hCl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    exact mbytes_eq p ps g gs hl fun k h1 h2 => (hC k h1 (hl1 k h1) h2).2.2.1
  refine ⟨B, bytesOf W0, bytesOf Wz, p, ps, ⟨hbom, ?_, allWs_of hW0, allWs_of hWz, ?_, hcount, ?_, ?_,
    hTD 1 (by omega), hTD 2 (by omega), ?_⟩, ?_⟩
  · rw [hmb]
    refine htext.trans ?_
    simp only [bytesOf_append, bytesOf_open, ByteArray.append_assoc]
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    exact (hC k hk (hl1 k hk) (hl2 k hk)).2.1
  · intro hrej
    refine names_distinct htr hrej (by rw [List.length_map, List.length_map, hCl]) fun q hq => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.length_zip, List.length_map] at hk
    have hk' : k < (p :: ps).length := by omega
    simp only [List.getElem_zip, List.getElem_map]
    exact (hC k hk' (hl1 k hk') (hl2 k hk')).2.2.2.2.2.2.1
  · rw [sum_idx (fun q => q.1.otherSize) (fun m => m.1.str?.toOption != some name)
      (fun m => m.1.source.size + m.2.source.size) (p :: ps) ms.toList hmsl.symm (fun k h1 h2 => by
        obtain ⟨hs, -, -, -, hO, -⟩ := hC k h1 (hl1 k h1) (hl2 k h1)
        simp only [Array.getElem_toList, hs, Except.toOption, hO]; rfl)]
    exact hroom
  · intro m hm
    have := hadm.size _ rfl
    rw [htsz, bytesOf_size]
    simp only [hm] at this
    omega
  · exact flatten_one (fun q => q.1.isT) (fun q => q.1.values) xs.toList (p :: ps) hcount fun b hb => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
      exact (hC k hk (hl1 k hk) (hl2 k hk)).2.2.2.2.2.1

end JsonLib.StreamConverseMember
