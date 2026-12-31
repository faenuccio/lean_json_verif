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

/-- **The text of a name is within 6 bytes for each byte of its string, and 2**: an escape of 6 bytes gives at least one
code unit, and so at least one byte; any other character of the text, a byte or an escape of 2 bytes, gives at least one. -/
theorem name_slack {cs : List Char} {us : List UInt16} {p : ReadOptions} {n : String} (hs : StringText cs us)
    (hn : p.treatment.string us = some (utf16String n.toList)) : (utf8String cs).length ≤ 6 * n.utf8ByteSize + 2 := by
  sorry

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
  sorry

end JsonLib.StreamNameSlot
