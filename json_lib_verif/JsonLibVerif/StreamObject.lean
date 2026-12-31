/-
# One array, element by element: the reader on an object whose member holds the array

The side of the reader in the converse of `StreamMember`: on a text in the form of `ObjForm`, the reader reads the object to
its end without an error, and hands over the elements of the array in the member with the target name (`read_of_objform`).
-/
module

public import JsonLibVerif.StreamObjForm

public section

namespace JsonLib.StreamObject
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse

variable {α : Type}

/-- **The reader on a text in the form of `ObjForm`** reads it to its end and returns the values of the elements of the array
in the member with the target name. -/
theorem read_of_objform [FromJson α] {o : StreamOptions} {t : ByteArray} {name : String} {B : Nat} {w0 w : ByteArray}
    {p : MItem α × String} {ps : List (MItem α × String)} (hs : t.size < USize.size) (ht : o.target = .member name)
    (F : ObjForm o t B w0 w p ps) :
    ∃ others, ArrayReader.read α [t] o = .ok ((mvalues p ps).toArray, others) := by
  sorry

end JsonLib.StreamObject
