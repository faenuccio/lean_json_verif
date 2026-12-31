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

/-- **The names of the members of an object at the root**: under the hypotheses of `root_members`, the name of each member, at
the slot of `placedSlots`, has the bytes of the name as its source. -/
theorem root_names {d : Doc} {P E : Nat} {ms : List ((Nat × ByteArray) × (Nat × ByteArray))} (hw : Blank d.bytes 0 P)
    (h0 : d.bytes[P]? = some 0x7B) (h : MembersIn d.bytes (P + 1) ms E) (hr : ∀ m ∈ ms, PartOk m)
    (hd : ∀ m ∈ ms, ∃ d' : Doc, d'.bytes = m.2.2 ∧ Bare m.2.2) :
    ∀ k (hk : k < ms.length),
      (node d ((placedSlots #[8 * P + kObject, 0] ms)[k]'(by rw [length_placedSlots]; exact hk))).source = ms[k].1.2 := by
  sorry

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
theorem nameOk_of_str? {d : Doc} {k : d.Node} {us : List UInt16} {s : String} (hk : k.SaysString us) (h : k.str? = .ok s) :
    NameOk d.options us s := by
  sorry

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
