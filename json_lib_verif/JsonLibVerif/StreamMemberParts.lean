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
  sorry

/-- **Another member**: a member whose name is read as `n`, which is not the target, and whose value is read as a tree, is
as `MItem.Ok` asks, laid out with the white space of the grammar. -/
theorem other_ok [FromJson α] {o : StreamOptions} {g : GItem} {n : String} (hg : g.Ok)
    (hn : fromBytes? String (bytesOf g.ks) (valueOptions o 1) = .ok n) (ht : isTargetName o n = false)
    (hj : (fromBytes? Json (bytesOf g.V) (valueOptions o 1)).isOk) (hsz : (bytesOf g.V).size < USize.size) :
    MItem.Ok o (⟨bytesOf g.pre, bytesOf g.ks, bytesOf g.mid, bytesOf g.vpre, .other (bytesOf g.V), bytesOf g.post⟩ :
      MItem α) n := by
  sorry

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
theorem names_distinct {p : ReadOptions} {ps : List (List UInt16 × Content)} {ns : List String}
    (htr : ((Content.object ps).treat? p.treatment).isSome) (hrej : p.repeatedNames = .reject)
    (hl : ps.length = ns.length)
    (hn : ∀ q ∈ ps.zip ns, p.treatment.string q.1.1 = some (utf16String q.2.toList)) : ns.Nodup := by
  sorry

end JsonLib.StreamMemberParts
