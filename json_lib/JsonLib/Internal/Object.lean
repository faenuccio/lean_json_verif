/-
# The parts of derived writers

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

What `deriving ToJson` composes. `object names h values` is the tree of an object in which some fields may be left out
(`none`); `appendMember` and its companions write the same text without the tree. The theorems, one for each member, give the
proof that the two agree.
-/
module

public import JsonLib.ToJson

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

universe u

/-! ## Objects -/

/-- The members that are there. -/
def present (names : List String) (values : List (Option Json)) : List (String × Json) :=
  (names.zip values).filterMap fun m => m.2.map (m.1, ·)

theorem present_sublist : ∀ (names : List String) (values : List (Option Json)),
    ((present names values).map (·.1)).Sublist names
  | [], _ => by simp [present]
  | _ :: _, [] => by simp [present]
  | k :: ks, none :: vs => (present_sublist ks vs).cons k
  | k :: ks, some _ :: vs => (present_sublist ks vs).cons_cons k

/-- The object with these members; `none`: the member is left out. -/
def object (names : List String) (h : names.Nodup) (values : List (Option Json)) : Json :=
  let ms := present names values
  .obj ⟨(ms.map (·.1)).toArray, by simpa using h.sublist (present_sublist names values)⟩ (ms.map (·.2)).toArray

/-! That the names of a type are distinct is checked by the kernel when a writer is derived. To compare two strings costs it about 0.4 ms,
which for 100 names would be 2 s; to compare two natural numbers is one step for it. So each name becomes a number. -/

/-- A number for the characters of a name, after those in `n`: in base 2^21, so different names have different numbers. -/
def nameNumber : List Char → (n : Nat) → Nat
  | [], n => n
  | c :: cs, n => nameNumber cs (n * 2097152 + c.toNat)

def keyAbsent (k : Nat) : List Nat → Bool
  | [] => true
  | l :: ls => !Nat.beq k l && keyAbsent k ls

def distinctNats : List Nat → Bool
  | [] => true
  | k :: ks => keyAbsent k ks && distinctNats ks

theorem keyAbsent_spec {k : Nat} : ∀ {ls}, keyAbsent k ls = true → k ∉ ls
  | [], _ => List.not_mem_nil
  | l :: ls, h => by
    simp only [keyAbsent, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.mem_cons, not_or]
    exact ⟨fun e => by subst e; simp at h, keyAbsent_spec h.2⟩

theorem distinctNats_spec : ∀ {ks}, distinctNats ks = true → ks.Nodup
  | [], _ => List.nodup_nil
  | k :: ks, h => by
    simp only [distinctNats, Bool.and_eq_true] at h
    exact List.nodup_cons.2 ⟨keyAbsent_spec h.1, distinctNats_spec h.2⟩

/-- For the kernel a string that is written out is `String.ofList` of its characters. -/
theorem nodup_names (names : List (List Char)) (h : distinctNats (names.map (nameNumber · 1)) = true) :
    (names.map String.ofList).Nodup := by
  have h := distinctNats_spec h
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp fun h e => h (by rw [String.ofList_injective e])

theorem pushUnit_append (out : String) (n : Nat) : pushUnit out n = out ++ pushUnit "" n := by
  simp only [pushUnit, String.push_eq_append, String.append_assoc, String.empty_append]

theorem pushEscaped_append (ascii : Bool) (out : String) (c : Char) :
    pushEscaped ascii out c = out ++ pushEscaped ascii "" c := by
  simp only [pushEscaped]
  repeat' split
  all_goals first
    | exact pushUnit_append _ _
    | (rw [pushUnit_append, pushUnit_append out, pushUnit_append (pushUnit "" _)]; simp only [String.append_assoc])
    | simp only [String.push_eq_append, String.empty_append]

theorem pushString_append (ascii : Bool) (out s : String) : pushString ascii out s = out ++ pushString ascii "" s := by
  have e : ∀ (cs : List Char) (out : String), cs.foldl (pushEscaped ascii) out = out ++ cs.foldl (pushEscaped ascii) "" := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro out
      rw [List.foldl_cons, List.foldl_cons, ih, ih (pushEscaped ascii "" c), pushEscaped_append, String.append_assoc]
  simp only [pushString, String.foldl_eq_foldl_toList]
  split
  · simp only [String.push_eq_append, String.append_assoc, String.empty_append]
  · rw [e, e _ ("".push '"')]; simp only [String.push_eq_append, String.append_assoc, String.empty_append]

/-! The names of members and constructors are constants of the program. It computes each of these texts once and then copies it.
The functions are not inlined, so that `lake exe arithmetic` can count their calls. -/

/-- `s` with its quotation marks. -/
@[noinline] def quoted (s : String) : String := pushString false "" s

/-- `"name":` -/
@[noinline] def nameText (name : String) : String := (quoted name).push ':'

/-- `,"name":` -/
@[noinline] def nextNameText (name : String) : String := "," ++ nameText name

/-- Write a string that is a constant of the program. -/
@[inline] def appendConstant (s out : String) : String := out ++ quoted s

theorem appendConstant_eq (s out : String) : appendConstant s out = (Json.str s).appendTo out :=
  (pushString_append false out s).symm

/-- Write a member; `first`: nothing stands before it. The name is given as a function, so that it stands as a constant in both
branches, also where `first` is known only at run time; otherwise the compiler makes it a parameter and the texts are computed each time. -/
@[inline] def appendMember (first : Bool) (name : Unit → String) (value : String → String) (out : String) : String :=
  value (if first then out ++ nameText (name ()) else out ++ nextNameText (name ()))

theorem appendMember_eq (first : Bool) (name : Unit → String) (value : String → String) (out : String) :
    appendMember first name value out = value ((pushString false (if first then out else out.push ',') (name ())).push ':') := by
  rw [appendMember, pushString_append]
  cases first <;> simp [nextNameText, nameText, quoted, String.push_eq_append, String.append_assoc, -String.append_singleton]

/-- The value of a member that is left out for `none`. -/
@[inline] def optionMap {α : Type} (x : Option α) (f : (a : α) → x = some a → Json) : Option Json :=
  match x with
  | none => none
  | some a => some (f a rfl)

/-- Write a member that is left out for `none`. -/
@[inline] def appendMember? {α : Type} (first : Bool) (name : Unit → String) (x : Option α)
    (value : (a : α) → x = some a → String → String) (out : String) : String :=
  match x with
  | none => out
  | some a => appendMember first name (value a rfl) out

/-- The text of the members and the closing brace. -/
def membersFrom (first : Bool) : List String → List (Option Json) → String → String
  | _ :: ks, none :: vs, out => membersFrom first ks vs out
  | k :: ks, some j :: vs, out => membersFrom false ks vs (appendMember first (fun _ => k) j.appendTo out)
  | _, _, out => out.push '}'

theorem appendRest_members (names : Array String) (values : Array Json) : ∀ (ks : List String) (vs : List (Option Json))
    (pre : List (String × Json)) (out : String), names.toList = (pre ++ present ks vs).map Prod.fst →
      values.toList = (pre ++ present ks vs).map Prod.snd →
      appendRest true names values pre.length out = membersFrom (pre.length == 0) ks vs out := by
  have last : ∀ (pre : List (String × Json)) (out : String), values.toList = (pre ++ []).map Prod.snd →
      appendRest true names values pre.length out = out.push '}' := by
    intro pre out h
    have h := congrArg List.length h
    simp at h
    rw [appendRest_end (by omega)]; rfl
  intro ks
  induction ks with
  | nil => exact fun vs pre out _ h => by rw [last pre out h, membersFrom] <;> simp
  | cons k ks ih =>
    intro vs pre out h1 h2
    match vs with
    | [] => rw [last pre out h2, membersFrom] <;> simp
    | none :: vs => exact ih vs pre out h1 h2
    | some j :: vs =>
      have e : present (k :: ks) (some j :: vs) = (k, j) :: present ks vs := rfl
      rw [e] at h1 h2
      have hv : pre.length < values.size := by
        have := congrArg List.length h2; simp at this; omega
      have hk : pre.length < names.size := by
        have := congrArg List.length h1; simp at this; omega
      have ev : values[pre.length] = j := by
        rw [← Array.getElem_toList, List.getElem_of_eq h2 (by simpa using hv)]; simp
      have ek : names.getD pre.length "" = k := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some, ← Array.getElem_toList,
          List.getElem_of_eq h1 (by simpa using hk)]
        simp
      rw [appendRest_step hv (.inr hk), ev, ek]
      have := ih vs (pre ++ [(k, j)]) (j.appendTo (appendHead true k pre.length out)) (by simpa using h1)
        (by simpa using h2)
      rw [List.length_append, List.length_singleton] at this
      have e0 : (pre.length + 1 == 0) = false := by simp
      rw [this, e0, membersFrom]
      congr 1
      simp only [appendMember_eq, appendHead, beq_iff_eq, ite_true]

/-- **The text of an object**, member by member. -/
theorem object_appendTo {names : List String} {h : names.Nodup} {values : List (Option Json)} (out : String) :
    (object names h values).appendTo out = membersFrom true names values (out.push '{') := by
  rw [object, appendTo_obj]
  exact appendRest_members _ _ names values [] _ (by simp) (by simp)

theorem member_step {first : Bool} {k : String} {ks : List String} {j : Json} {vs : List (Option Json)}
    {value rest : String → String} (hv : ∀ out, value out = j.appendTo out)
    (hr : ∀ out, rest out = membersFrom false ks vs out) (out : String) :
    rest (appendMember first (fun _ => k) value out) = membersFrom first (k :: ks) (some j :: vs) out := by
  rw [hr, membersFrom]
  simp only [appendMember, hv]

theorem member?_step {α : Type} {first : Bool} {k : String} {ks : List String} {x : Option α} {g : (a : α) → x = some a → Json}
    {vs : List (Option Json)} {value : (a : α) → x = some a → String → String} {rest : String → String}
    (hv : ∀ a h out, value a h out = (g a h).appendTo out)
    (hr : ∀ out, rest out = membersFrom (first && x.isNone) ks vs out) (out : String) :
    rest (appendMember? first (fun _ => k) x value out) = membersFrom first (k :: ks) (optionMap x g :: vs) out := by
  rw [hr]
  cases x with
  | none => simp [appendMember?, membersFrom, optionMap]
  | some a => simp [appendMember?, membersFrom, appendMember, optionMap, hv]

theorem members_end {first : Bool} (out : String) : out.push '}' = membersFrom first [] [] out := rfl

/-! ## Arrays of a known length -/

/-- Write an element; `first`: nothing stands before it. -/
@[inline] def appendItem (first : Bool) (value : String → String) (out : String) : String :=
  value (if first then out else out.push ',')

/-- The text of the elements and the closing bracket. -/
def itemsFrom (first : Bool) : List Json → String → String
  | [], out => out.push ']'
  | j :: js, out => itemsFrom false js (appendItem first j.appendTo out)

theorem appendRest_items (values : Array Json) : ∀ (js pre : List Json) (out : String), values.toList = pre ++ js →
    appendRest false #[] values pre.length out = itemsFrom (pre.length == 0) js out
  | [], pre, out, h => by
    have h := congrArg List.length h
    simp at h
    rw [appendRest_end (by omega)]; rfl
  | j :: js, pre, out, h => by
    have hv : pre.length < values.size := by
      have := congrArg List.length h; simp at this; omega
    have ev : values[pre.length] = j := by
      rw [← Array.getElem_toList, List.getElem_of_eq h (by simpa using hv)]; simp
    rw [appendRest_step hv (.inl rfl), ev]
    have := appendRest_items values js (pre ++ [j]) (j.appendTo (appendHead false "" pre.length out)) (by simpa using h)
    rw [List.length_append, List.length_singleton] at this
    have e0 : (pre.length + 1 == 0) = false := by simp
    rw [show (#[] : Array String).getD pre.length "" = "" by simp, this, e0, itemsFrom]
    congr 1
    simp only [appendItem, appendHead, beq_iff_eq, Bool.false_eq_true, ite_false]

theorem items_appendTo {js : List Json} (out : String) :
    (Json.arr js.toArray).appendTo out = itemsFrom true js (out.push '[') := by
  rw [appendTo_arr]; exact appendRest_items _ js [] _ (by simp)

theorem item_step {first : Bool} {j : Json} {js : List Json} {value rest : String → String}
    (hv : ∀ out, value out = j.appendTo out) (hr : ∀ out, rest out = itemsFrom false js out) (out : String) :
    rest (appendItem first value out) = itemsFrom first (j :: js) out := by
  rw [hr, itemsFrom]
  simp only [appendItem, hv]

theorem items_end {first : Bool} (out : String) : out.push ']' = itemsFrom first [] out := rfl

/-! ## Arrays, lists, options in recursive types

Here the function for the elements is given each element with the proof that it is one, so that Lean sees that a recursive
function comes to an end. -/

def arrayTree {α : Type} (xs : Array α) (f : (x : α) → x ∈ xs → Json) : Json := .arr (xs.attach.map fun x => f x.1 x.2)

/-- Write the elements from `i` on and the closing bracket. -/
@[specialize] def appendArray {α : Type} (xs : Array α) (f : (x : α) → x ∈ xs → String → String) (i : Nat) (out : String) :
    String :=
  if h : i < xs.size then
    appendArray xs f (i + 1) (f xs[i] (Array.getElem_mem h) (if i = 0 then out else out.push ','))
  else out.push ']'
termination_by xs.size - i

theorem appendArray_eq {α : Type} {xs : Array α} {f : (x : α) → x ∈ xs → String → String}
    {g : (x : α) → x ∈ xs → Json} (h : ∀ x hx out, f x hx out = (g x hx).appendTo out) (out : String) :
    appendArray xs f 0 (out.push '[') = (arrayTree xs g).appendTo out := by
  rw [arrayTree, appendTo_arr]
  generalize out.push '[' = out
  fun_induction appendArray xs f 0 out with
  | case1 i out hi ih =>
    refine Eq.trans ih ?_
    rw [appendRest_step (i := i) (by simpa using hi) (.inl rfl), h]; simp [appendHead]
  | case2 i out hi => rw [appendRest_end (by simpa using hi)]; rfl

/-- The tree is that of the instance for arrays. -/
theorem arrayTree_eq {α : Type} [ToJson α] {xs : Array α} {f : (x : α) → x ∈ xs → Json}
    (h : ∀ x hx, f x hx = toJson x) : arrayTree xs f = toJson xs := by
  simp only [arrayTree, h]
  show Json.arr _ = Json.arr _
  congr 1
  exact Array.attach_map_val (xs := xs) (f := fun x => toJson x)

/-- `none` is `null`. -/
@[inline] def optionTree {α : Type} (x : Option α) (f : (a : α) → x = some a → Json) : Json :=
  match x with
  | none => .null
  | some a => f a rfl

@[inline] def appendOption {α : Type} (x : Option α) (f : (a : α) → x = some a → String → String) (out : String) : String :=
  match x with
  | none => out ++ "null"
  | some a => f a rfl out

theorem appendOption_eq {α : Type} {x : Option α} {f : (a : α) → x = some a → String → String}
    {g : (a : α) → x = some a → Json} (h : ∀ a ha out, f a ha out = (g a ha).appendTo out) (out : String) :
    appendOption x f out = (optionTree x g).appendTo out := by
  cases x with
  | none => rfl
  | some a => exact h a rfl out

theorem optionTree_eq {α : Type} [ToJson α] {x : Option α} {f : (a : α) → x = some a → Json}
    (h : ∀ a ha, f a ha = toJson a) : optionTree x f = toJson x := by
  cases x with
  | none => rfl
  | some a => exact h a rfl

theorem optionMap_eq {α : Type} [ToJson α] {x : Option α} {f : (a : α) → x = some a → Json}
    (h : ∀ a ha, f a ha = toJson a) : optionMap x f = optionMap x fun a _ => toJson a := by
  rw [show f = fun a _ => toJson a from funext fun a => funext (h a)]

theorem object_congr {names : List String} {h : names.Nodup} {vs vs' : List (Option Json)} (hv : vs = vs') :
    object names h vs = object names h vs' := by rw [hv]

theorem cons_congr {α : Type} {a a' : α} {l l' : List α} (h : a = a') (hl : l = l') : a :: l = a' :: l' := by rw [h, hl]

theorem items_congr {l l' : List Json} (h : l = l') : Json.arr l.toArray = Json.arr l'.toArray := by rw [h]

/-- Use a recursive function for `y`, which is smaller than the whole. -/
@[reducible, inline] def smaller {α : Type} [SizeOf α] {β : α → Sort u} {n : Nat} (y : α) (h : sizeOf y < n)
    (f : (y : α) → sizeOf y < n → β y) : β y := f y h

theorem sizeOf_some {α : Type} [SizeOf α] {x : Option α} {a : α} (h : x = some a) : sizeOf a < sizeOf x := by
  rw [h, Option.some.sizeOf_spec]; omega

theorem sizeOf_fst {α β : Type} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.1 < sizeOf x := by
  cases x; simp only [Prod.mk.sizeOf_spec]; omega

theorem sizeOf_snd {α β : Type} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.2 < sizeOf x := by
  cases x; simp only [Prod.mk.sizeOf_spec]; omega

theorem sizeOf_list {α : Type} [SizeOf α] {xs : List α} {a : α} (h : a ∈ xs.toArray) : sizeOf a < sizeOf xs :=
  List.sizeOf_lt_of_mem (List.mem_toArray.1 h)

end JsonLib.Internal
