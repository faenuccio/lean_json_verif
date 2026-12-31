/-
# The object around the array in a member: the form that the two halves of the converse share

The converse of `stream_agree` for the array in a member, `read_of_doc_member`, goes through `ObjForm`: a text in one piece
that is a byte order mark that is skipped, white space, `{`, the members, each laid out as `MItem` says, and white space.

* `StreamObject.read_of_objform`: the reader reads a text in this form to its end, and returns the elements of the array in
  the member with the target name.
* `StreamConverseMember.objform_of_doc`: a text that `Doc.parseBytes` accepts, with the hypotheses of `stream_agree_member`,
  is in this form, with the values that the elements of the array give.
-/
module

public import JsonLibVerif.StreamConverse

public section

namespace JsonLib.StreamObject
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse

/-- The value of a member: another value, or the array. -/
inductive MVal (α : Type) where
  | other (y : ByteArray)
  | target (wk : ByteArray) (is : List (Item α))

/-- A member, laid out: white space, the name, white space, `:`, white space, the value, and white space. -/
structure MItem (α : Type) where
  pre : ByteArray
  x : ByteArray
  mid : ByteArray
  vpre : ByteArray
  val : MVal α
  post : ByteArray

variable {α : Type}

/-- The bytes of a value, after the white space `vpre`. -/
@[expose] def MVal.bytes (vpre : ByteArray) : MVal α → ByteArray
  | .other y => vpre ++ y
  | .target wk is => render (arrToks vpre wk is)

/-- The bytes of a member. -/
@[expose] def MItem.bytes (m : MItem α) : ByteArray :=
  m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post

@[expose] def MItem.isT (m : MItem α) : Bool := match m.val with | .other _ => false | .target _ _ => true

/-- The bytes of the other members that count toward `maxOtherBytes`: the name and the value. -/
@[expose] def MItem.otherSize (m : MItem α) : Nat := match m.val with | .other y => m.x.size + y.size | .target _ _ => 0

/-- The values of the elements of the array. -/
@[expose] def MItem.values (m : MItem α) : List α := match m.val with | .other _ => [] | .target _ is => is.map Item.v

/-- A name, with its quotation marks. -/
@[expose] def NameText (x : ByteArray) : Prop :=
  ∃ B us, CharsText B us ∧ x.data.toList = 0x22 :: (utf8String B ++ [0x22])

/-- What a member asks for, read as `n`: white space where it is laid out, its name read as `n`; another value read as a tree,
accepted alone by the machine, without white space around it; or the array, with its elements as `ElemOk` says. -/
@[expose] def MItem.Ok [FromJson α] (o : StreamOptions) (m : MItem α) (n : String) : Prop :=
  AllWs m.pre ∧ AllWs m.mid ∧ AllWs m.vpre ∧ AllWs m.post ∧ NameText m.x ∧
    fromBytes? String m.x (valueOptions o 1) = .ok n ∧ isTargetName o n = m.isT ∧
    match m.val with
    | .other y => Tight y ∧ arun y.data.toList (.value, []) = true ∧ ∃ v, fromBytes? Json y (valueOptions o 1) = .ok v
    | .target wk is => AllWs wk ∧ (∀ j ∈ is, AllWs j.pre ∧ AllWs j.post) ∧ (∀ e ∈ is.map Item.elem, ElemOk o e) ∧
        m.x.size ≤ targetSlack o

/-- The bytes of members with their names, each followed by `,`, and the last by `}`. -/
@[expose] def mbytes : MItem α × String → List (MItem α × String) → ByteArray
  | p, [] => p.1.bytes ++ ByteArray.empty.push 0x7D
  | p, q :: qs => p.1.bytes ++ ByteArray.empty.push 0x2C ++ mbytes q qs

/-- How many members have the target name. -/
@[expose] def countT (ps : List (MItem α × String)) : Nat := ps.countP fun p => p.1.isT

/-- **The form of a text with the array in a member.** The text `t` is the byte order mark that is skipped, of `B` bytes,
white space `w0`, `{`, the members `p :: ps`, each with the string that its name is read as, and `}`, and white space `w`.
Each member is as `MItem.Ok` says; exactly one has the target name; with `reject` the names are distinct; the names and values
of the other members are within `maxOtherBytes` together; the limit on the depth leaves room for the object and the array; and
`t` is within `maxBytes`, the byte order mark not counted. -/
structure ObjForm [FromJson α] (o : StreamOptions) (t : ByteArray) (B : Nat) (w0 w : ByteArray) (p : MItem α × String)
    (ps : List (MItem α × String)) : Prop where
  bom : B = 0 ∨ (B = 3 ∧ o.read.skipBom = true ∧ ∃ h : 3 ≤ t.size, t[0] = 0xEF ∧ t[1] = 0xBB ∧ t[2] = 0xBF)
  text : t = t.extract 0 B ++ w0 ++ ByteArray.empty.push 0x7B ++ mbytes p ps ++ w
  ws0 : AllWs w0
  ws : AllWs w
  ok : ∀ q ∈ p :: ps, q.1.Ok o q.2
  once : countT (p :: ps) = 1
  distinct : o.read.repeatedNames = .reject → ((p :: ps).map (·.2)).Nodup
  room : ((p :: ps).map (·.1.otherSize)).sum ≤ o.maxOtherBytes
  depth1 : tooDeep o 1 = false
  depth2 : tooDeep o 2 = false
  limit : ∀ m, o.read.limits.maxBytes = some m → t.size ≤ m + B

/-- The values of the elements of the array in the members. -/
@[expose] def mvalues (p : MItem α × String) (ps : List (MItem α × String)) : List α := ((p :: ps).map (·.1.values)).flatten

end JsonLib.StreamObject
