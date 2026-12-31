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
  StreamConverse StreamObject

variable {α : Type}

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
  sorry

end JsonLib.StreamConverseMember
