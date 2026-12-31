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

/-- **The text of a name is within 6 bytes for each byte of its string, and 2**: an escape of 6 bytes gives at least one
code unit, and so at least one byte; any other character of the text, a byte or an escape of 2 bytes, gives at least one. -/
theorem name_slack {cs : List Char} {us : List UInt16} {p : ReadOptions} {n : String} (hs : StringText cs us)
    (hn : p.treatment.string us = some (utf16String n.toList)) : (utf8String cs).length ≤ 6 * n.utf8ByteSize + 2 := by
  sorry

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
  sorry

end JsonLib.StreamNameSlot
