/-
# The names of the members at the root, for the converse in a member

Lemmas on the names of the members, for `objform_of_doc`, each about one name and independent of the reader:

* `root_names`: the name of each member, at the slot of `placedSlots`, has the bytes of the name as its source, as
  `root_members` says for the values.
* `name_slack`: the text of a name is at most 6 bytes for each byte of the string it is read as, and 2 for the quotation marks,
  so the name of the target fits in `targetSlack`.
* `nameOk_of_str?`: a name of a document that `str?` reads is within `maxStringLength` and treated as that string.
* `fromBytes_name`: a name, read alone by `fromBytes?` as a `String`, gives the string it is treated as.
-/
module

public import JsonLibVerif.StreamConverse

public section

namespace JsonLib.StreamNameSlot
open Internal Internal.Machine JsonSpec StreamMember StreamAccept StreamConverse

/-- The name of the member `k` is the part `2 * k`. -/
theorem getElem_parts_name (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) {k : Nat} (hk : k < ms.length)
    (h : 2 * k < (parts ms).length) : (parts ms)[2 * k] = ms[k].1 := by
  induction ms generalizing k with
  | nil => cases hk
  | cons m ms ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have e : parts (m :: ms) = m.1 :: m.2 :: parts ms := rfl
      simp only [e, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.getElem_cons_succ]
      exact ih (k := k) (by simpa using hk) _

/-- The parts before the name of the member `k` are those of the members before it. -/
theorem parts_take_name : ∀ (ms : List ((Nat × ByteArray) × (Nat × ByteArray))) (k : Nat),
    (parts ms).take (2 * k) = parts (ms.take k)
  | [], _ => by simp only [parts, List.take_nil, List.flatMap_nil]
  | m :: ms, 0 => by simp only [Nat.mul_zero, List.take_zero, parts, List.flatMap_nil]
  | m :: ms, k + 1 => by
    have e : parts (m :: ms) = m.1 :: m.2 :: parts ms := rfl
    have e' : parts (m :: ms.take k) = m.1 :: m.2 :: parts (ms.take k) := rfl
    rw [e, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.take_succ_cons, List.take_succ_cons, parts_take_name ms k,
      List.take_succ_cons, e']

/-- The bytes that the machine accepts alone, and that a machine can address, are the text of a document. -/
theorem doc_of_run {x : ByteArray} {t : Array Nat} (h : run x 0 .init = .ok t) (hs : x.size < USize.size) :
    ∃ d' : Doc, d'.bytes = x := by
  have e := index_eq hs
  rw [h] at e
  cases hi : index x with
  | none => rw [hi] at e; cases e
  | some p => exact ⟨⟨x, p, {}, 0, 0, hs, hi⟩, rfl⟩

/-- **The names of the members of an object at the root**: under the hypotheses of `root_members`, the name of each member, at
the slot of `placedSlots`, has the bytes of the name as its source. -/
theorem root_names {d : Doc} {P E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))} (hw : Blank d.bytes 0 P)
    (h0 : d.bytes[P]? = some 0x7B) (h : MembersIn d.bytes (P + 1) ms E) (hr : ∀ m ∈ ms, PartOk m)
    (hd : ∀ m ∈ ms, ∃ d' : Doc, d'.bytes = m.2.2 ∧ Bare m.2.2) (hb : ∀ m ∈ ms, Bare m.1.2) :
    ∀ k (hk : k < ms.length),
      (node d ((placedSlots #[8 * P + kObject, 0] ms)[k]'(by rw [length_placedSlots]; exact hk))).source = ms[k].1.2 := by
  intro k hk
  have hu := run_doc d
  rw [State.init, run_ws hw.1 hw.2 (.inl rfl)] at hu
  obtain ⟨-, -, iel⟩ := object_index (T := #[]) (S := .nil) h0 h hr (.inl rfl) trivial hu
  generalize hT2 : ((#[] : Array Nat).push (8 * P + kObject)).push 0 = T2 at iel
  have eT2 : T2 = #[8 * P + kObject, 0] := hT2.symm
  subst eT2
  rw [← Doc.index] at iel
  have heven : ∀ m ∈ ms, (alone m.1.2).size % 2 = 0 ∧ (alone m.2.2).size % 2 = 0 := fun m hm => by
    obtain ⟨d', h1, _⟩ := hd m hm
    rw [alone_name (hr m hm), alone_doc h1, Doc.index, size_unpack]
    omega
  have hq : (placed #[8 * P + kObject, 0] (parts (ms.take k))).size % 2 = 0 :=
    placed_even (by simp) fun e he => by
      obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 he
      have hm' := List.mem_of_mem_take hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (heven m hm').1
      · exact (heven m hm').2
  have hm := List.getElem_mem hk
  obtain ⟨tn, htn⟩ := (hr _ hm).1
  have hx0 := (h.bytesAt _ hm).1
  have hsz : ms[k].1.2.size < USize.size := by
    obtain ⟨A, R, hA, -⟩ := hx0
    have := d.small
    rw [hA] at this
    simp only [ByteArray.size_append] at this
    omega
  obtain ⟨d', h1⟩ := doc_of_run htn hsz
  have h2k : 2 * k < (parts ms).length := by rw [length_parts]; omega
  have hv := getElem_parts_name ms hk h2k
  have ht := parts_take_name ms k
  have ha := alone_doc h1
  have h2 := alone_name (hr _ hm)
  have j0 := iel (2 * k) h2k 0 (by rw [hv]; omega)
  have j1 := iel (2 * k) h2k 1 (by rw [hv]; omega)
  rw [hv, ha, ht, Nat.add_zero] at j0
  rw [hv, ha, ht] at j1
  have hx : BytesAt d.bytes ms[k].1.1 d'.bytes := h1 ▸ hx0
  rw [getElem_placedSlots]
  generalize hWk : (placed #[8 * P + kObject, 0] (parts (ms.take k))).size = W at j0 j1 hq ⊢
  obtain ⟨-, -, -, -, -, r6⟩ := node_placed (q := W / 2) hx (by rw [h1]; exact hb _ hm)
    (by rw [show 2 * (W / 2) = W by omega]; exact j0)
    (by rw [show 2 * (W / 2) = W by omega]; exact j1)
  rw [r6, h1]

theorem utf8_length_pos (c : Char) : 1 ≤ (utf8 c).length := by
  dsimp only [utf8]
  repeat' split
  all_goals simp only [List.length_cons, List.length_nil]
  all_goals omega

theorem utf8_length_le (c : Char) : (utf8 c).length ≤ 4 := by
  dsimp only [utf8]
  repeat' split
  all_goals simp only [List.length_cons, List.length_nil]
  all_goals omega

theorem utf8_length_ascii {c : Char} (h : c.toNat ≤ 0x7F) : (utf8 c).length = 1 := by
  unfold utf8; simp only [h, ite_true, List.length_cons, List.length_nil]

theorem utf8_length_big {c : Char} (h : 0xFFFF < c.toNat) : (utf8 c).length = 4 := by
  unfold utf8
  simp only [show ¬ c.toNat ≤ 0x7F by omega, show ¬ c.toNat ≤ 0x7FF by omega, show ¬ c.toNat ≤ 0xFFFF by omega,
    ite_false, List.length_cons, List.length_nil]

theorem utf16_length_pos (c : Char) : 1 ≤ (utf16 c).length := by
  unfold utf16; split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem utf16_length_le (c : Char) : (utf16 c).length ≤ (utf8 c).length := by
  unfold utf16; split
  · simpa only [List.length_cons, List.length_nil] using utf8_length_pos c
  · rw [utf8_length_big (by omega)]; simp only [List.length_cons, List.length_nil]; omega

theorem utf16String_length_le (s : List Char) : (utf16String s).length ≤ (utf8String s).length := by
  induction s with
  | nil => simp only [utf16String, utf8String, List.flatMap_nil, List.length_nil, Nat.le_refl]
  | cons c s ih =>
    simp only [utf16String, utf8String, List.flatMap_cons, List.length_append] at ih ⊢
    have := utf16_length_le c
    omega

theorem length_le_utf8String_getD (r : Char) :
    ∀ us : List UInt16, us.length ≤ (utf8String ((characters us).map (·.getD r))).length
  | [] => by simp only [characters, List.map_nil, utf8String, List.flatMap_nil, List.length_nil, Nat.le_refl]
  | [u] => by
    simp only [characters, List.map_cons, List.map_nil, utf8String, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_cons, List.length_nil]
    exact utf8_length_pos _
  | u :: v :: us => by
    by_cases h : IsHighSurrogate u.toNat ∧ IsLowSurrogate v.toNat
    · have ih := length_le_utf8String_getD r us
      rw [characters_pair h.1 h.2]
      rw [List.map_cons, Option.getD_some, utf8String, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_cons]
      rw [utf8String] at ih
      have := (toNat_ofNat_surrogateVal h.1 h.2).2.1
      rw [utf8_length_big (by rw [(toNat_ofNat_surrogateVal h.1 h.2).1]; omega)]
      omega
    · have ih := length_le_utf8String_getD r (v :: us)
      rw [characters_cons fun h1 w hw h2 => h ⟨h1, by cases hw; exact h2⟩]
      rw [List.map_cons, utf8String, List.flatMap_cons, List.length_append, List.length_cons]
      rw [utf8String] at ih
      have := utf8_length_pos ((character u).getD r)
      omega

theorem charText_length {cs : List Char} {us : List UInt16} (h : CharText cs us) :
    (utf8String cs).length ≤ 6 * us.length := by
  cases h with
  | @unescaped c _ =>
    simp only [utf8String, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := utf8_length_le c; have := utf16_length_pos c; omega
  | @escape e c he =>
    have : e.toNat ≤ 0x7F := by
      unfold SimpleEscape at he
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    simp only [utf8String, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      utf8_length_ascii this, utf8_length_ascii (c := '\\') (by decide)]
    have := utf16_length_pos c; omega
  | unicode hu =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, -⟩ := hu
    have hx : ∀ x, IsHexDig x → x.toNat ≤ 0x7F := by
      intro x hx
      unfold IsHexDig IsDigit at hx
      rcases hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact Nat.le_trans (Char.le_def.1 h) (by decide)
    simp only [utf8String, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      utf8_length_ascii (hx a ha), utf8_length_ascii (hx b hb), utf8_length_ascii (hx c hc), utf8_length_ascii (hx d hd),
      utf8_length_ascii (c := '\\') (by decide), utf8_length_ascii (c := 'u') (by decide), List.length_cons, List.length_nil]
    omega

theorem charsText_length {cs : List Char} {us : List UInt16} (h : CharsText cs us) :
    (utf8String cs).length ≤ 6 * us.length := by
  induction h with
  | nil => simp only [utf8String, List.flatMap_nil, List.length_nil, Nat.le_refl]
  | cons hx _ ih =>
    rw [utf8String_append, List.length_append, List.length_append]
    have := charText_length hx
    omega

/-- **The text of a name is within 6 bytes for each byte of its string, and 2**: an escape of 6 bytes gives at least one
code unit, and so at least one byte; any other character of the text, a byte or an escape of 2 bytes, gives at least one. -/
theorem name_slack {cs : List Char} {us : List UInt16} {p : ReadOptions} {n : String} (hs : StringText cs us)
    (hn : p.treatment.string us = some (utf16String n.toList)) : (utf8String cs).length ≤ 6 * n.utf8ByteSize + 2 := by
  obtain ⟨body, rfl, hb⟩ := hs
  have hlen : (utf8String ('"' :: body ++ ['"'])).length = (utf8String body).length + 2 := by
    rw [List.cons_append, ← List.cons_append, utf8String_append]
    simp only [utf8String, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      utf8_length_ascii (c := '"') (by decide)]
    omega
  have hn8 : (utf8String n.toList).length = n.utf8ByteSize := by rw [utf8String_toList]; simp
  have hus : us.length ≤ n.utf8ByteSize := by
    rw [← hn8]
    cases hl : p.loneSurrogates with
    | onAccess =>
      simp only [Treatment.string, ReadOptions.treatment, hl, Option.some.injEq] at hn
      rw [hn]; exact utf16String_length_le _
    | reject =>
      simp only [Treatment.string, ReadOptions.treatment, hl] at hn
      obtain ⟨s, h1, h2⟩ := Option.map_eq_some_iff.1 hn
      rw [utf16String_inj] at h2
      rw [LoneSurrogates.reject_apply_iff] at h1
      rw [h1, ← h2]; exact utf16String_length_le s
    | replace =>
      simp only [Treatment.string, ReadOptions.treatment, hl] at hn
      obtain ⟨s, h1, h2⟩ := Option.map_eq_some_iff.1 hn
      rw [utf16String_inj] at h2
      simp only [LoneSurrogates.apply, Option.some.injEq] at h1
      rw [← h2, ← h1]; exact length_le_utf8String_getD _ us
  have := charsText_length hb
  omega

/-- **A name that `str?` reads** is within `maxStringLength` and treated, with the options of the document, as the string
that `str?` gives. -/
theorem nameOk_of_str? {d : Doc} {k : d.Node} {us : List UInt16} {s : String} (hk : k.SaysString us) (h : k.str? = .ok s)
    (hl : ∀ m, d.options.limits.maxStringLength = some m → us.length ≤ m) :
    NameOk d.options us s := by
  refine ⟨hl, ?_⟩
  rw [hk.str?] at h
  split at h
  · next s' hs =>
    cases h
    have hst := Doc.stringOf_treatment.1 hs
    unfold ReadOptions.stringTreatment at hst
    split at hst
    · next hon =>
      simp only [Treatment.string, Option.map_eq_some_iff] at hst
      obtain ⟨cs, h1, h2⟩ := hst
      rw [LoneSurrogates.reject_apply_iff] at h1
      rw [utf16String_inj] at h2
      simp only [Treatment.string, ReadOptions.treatment, hon, h1, h2]
    · exact hst
  · cases h

/-- **A name, read alone**: the text of a string whose code units are within `maxStringLength` and treated as `n`, read by
`fromBytes?` as a `String` with options that skip no byte order mark and whose `maxBytes` it is within, gives `n`. -/
theorem fromBytes_name {cs : List Char} {us : List UInt16} {p : ReadOptions} {n : String} (hs : StringText cs us)
    (hn : NameOk p us n) (hb : p.skipBom = false) (hsz : (utf8String cs).length < USize.size)
    (hm : ∀ m, p.limits.maxBytes = some m → (utf8String cs).length ≤ m) :
    fromBytes? String (bytesOf cs) p = .ok n := by
  have hbody : Doc.body (bytesOf cs) p = bytesOf cs := by
    simp only [Doc.body, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hj : JsonText cs (.string us) :=
    jsonText_iff.2 ⟨[], cs, [], ws_nil, ws_nil, by simp only [List.nil_append, List.append_nil], .string hs⟩
  have hS : (Doc.declaration p).Says (bytesOf cs) cs (.string us) :=
    Doc.declaration_says.2 ⟨by rw [hbody]; rfl, hj⟩
  have hsize : JsonSpec.Limits.within p.limit.size (utf8String cs).length :=
    Doc.sizeOk_iff (a := bytesOf cs).1 ⟨hsz, hm⟩
  have hnum : numerals cs = [] := by rw [numerals_eq, hs.outsideStrings_self]; rfl
  have htreat : ((Content.string us).treat? p.treatment).isSome := by
    simp only [Content.treat?, hn.2, Option.map_some, Option.isSome_some]
  obtain ⟨d, hd⟩ := (Doc.accepted_iff hS).2 ⟨⟨hsize, fun _ _ => Nat.zero_le _,
    fun x hx => by rw [hnum] at hx; exact absurd hx List.not_mem_nil,
    fun x hx => by rw [Content.strings, List.mem_singleton] at hx; rw [hx]; exact hn.1⟩, htreat⟩
  obtain ⟨ho, -, -, hsays⟩ := Doc.parse_says hd
  have hroot := hsays hS
  have hst : d.root.str? = .ok n := by
    refine hroot.str?_ok.2 ⟨us, rfl, Doc.stringOf_treatment.2 ?_⟩
    rw [ho]
    unfold ReadOptions.stringTreatment
    split
    · next hon =>
      have hus := hn.2
      simp only [Treatment.string, ReadOptions.treatment, hon, Option.some.injEq] at hus
      simp only [Treatment.string]
      rw [hus, LoneSurrogates.apply_utf16String, Option.map_some]
    · exact hn.2
  unfold fromBytes?
  rw [hd]
  dsimp only
  rw [show FromJson.read d.root = d.root.str? from rfl, hst]

end JsonLib.StreamNameSlot
