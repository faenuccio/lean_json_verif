/-
# The converse of agreement for the array in a member

The two halves meet at `ObjForm`: the document is in that form (`objform_of_doc`), and the reader reads a text in that form
(`read_of_objform`).
-/
module

public import JsonLibVerif.StreamObject
public import JsonLibVerif.StreamConverseMember

public section

namespace JsonLib.StreamAgreeMember
open Internal Internal.Stream StreamTrace ArrayReader StreamObject StreamConverseMember

/-- **The reader reads a document with the array in a member**, under the hypotheses of `stream_agree_member`, and returns
the values of its elements. -/
theorem read_of_doc_member {α : Type} [FromJson α] {o : StreamOptions} {t : ByteArray} {name : String} {d : Doc}
    {ms : Array (d.Node × d.Node)} {arr : d.Node} {ns : Array d.Node} {xs : Array α}
    (hs : t.size < USize.size) (ht : o.target = .member name) (hd : Doc.parseBytes t o.read = .ok d)
    (hms : d.root.allMembers? = .ok ms) (hnames : ∀ m ∈ ms, m.1.str?.isOk)
    (harr : (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) (hns : arr.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source (elemOptions o)) = .ok xs)
    (hothers : ∀ m ∈ ms, m.1.str?.toOption != some name → (fromBytes? Json m.2.source (valueOptions o 1)).isOk)
    (hroom : ((ms.toList.filter fun m => m.1.str?.toOption != some name).map
      fun m => m.1.source.size + m.2.source.size).sum ≤ o.maxOtherBytes) :
    ∃ others, ArrayReader.read α [t] o = .ok (xs, others) := by
  obtain ⟨B, w0, w, p, ps, F, hv⟩ := objform_of_doc hs ht hd hms hnames harr hns hsize hx hothers hroom
  obtain ⟨others, h⟩ := read_of_objform hs ht F
  refine ⟨others, ?_⟩
  rw [h, hv, Array.toArray_toList]

end JsonLib.StreamAgreeMember
