/-
# JSON Pointer (RFC 6901)

* `Pointer.parse?_toString`, `Pointer.toString_parse?`: reading and writing a pointer are inverse, so a pointer has exactly one
  text, and a text that is read gives back this text.
* `Pointer.toString_push`: the text of a pointer, token by token, with the escapes `~0` and `~1`.
* `Json.atPointer?_step`, `Doc.Node.atPointer?_step`: what a pointer finds in a tree and in a document, token by token, as
  RFC 6901 says; `Doc.Node.atPointer?_error`: in a document an error comes only from a name repeated under `.keepAll`.
* `Json.atPointer?_ofPath`, `Doc.Node.atPointer?_ofPath`: the pointer of a path finds what `find?` finds with the path, in a
  tree and in a document. (The converse fails: in an array the token `0` is an index, while the path `#["0"]` looks up a name.)

The statements use only `Pointer`, its `toString`, `parse?` and `ofPath`, and the functions `atPointer?` and `find?`. On the
way: `Internal.pointerIndex?_eq_some`, a token is an index exactly if it is the decimal digits of a number, without a zero in front;
`Internal.digitsValue_eq`, the conversion by halves gives the value of the digits.
-/
module

import all JsonLib.Doc
public import JsonLib.Pointer
public import JsonLibVerif.Lookup
public import JsonLibVerif.Edit

public section

namespace JsonLib

open Internal

namespace Internal

/-! ## Escapes -/

theorem not_slash_escapeToken : ∀ {cs : List Char}, '/' ∉ escapeToken cs
  | [] => by simp [escapeToken]
  | c :: cs => by
    have := not_slash_escapeToken (cs := cs)
    unfold escapeToken
    by_cases h1 : c = '~' <;> by_cases h2 : c = '/' <;> simp_all [eq_comm]

theorem unescapeToken_cons {c : Char} (hc : c ≠ '~') (r : List Char) :
    unescapeToken (c :: r) = (unescapeToken r).map (c :: ·) := by
  cases r with
  | nil => simp [unescapeToken, hc]
  | cons c' r => simp [unescapeToken, hc]

theorem unescapeToken_escapeToken : ∀ (cs : List Char), unescapeToken (escapeToken cs) = some cs
  | [] => rfl
  | c :: cs => by
    unfold escapeToken
    have ih := unescapeToken_escapeToken cs
    split
    · next h => subst h; simp [unescapeToken, ih]
    · next h =>
      split
      · next h' => subst h'; simp [unescapeToken, ih]
      · rw [unescapeToken_cons h, ih]; rfl

theorem escapeToken_unescapeToken : ∀ {cs u : List Char}, '/' ∉ cs → unescapeToken cs = some u → escapeToken u = cs
  | [], u, _, h => by simp [unescapeToken] at h; subst h; rfl
  | [c], u, hs, h => by
    simp only [unescapeToken] at h
    split at h
    · cases h
    · next hc =>
      cases h
      have : c ≠ '/' := fun e => hs (by simp [e])
      simp [escapeToken, hc, this]
  | c :: c' :: cs, u, hs, h => by
    simp only [List.mem_cons, not_or] at hs
    obtain ⟨hc, hc', hs⟩ := hs
    simp only [unescapeToken] at h
    split at h
    · next e =>
      subst e
      split at h
      · next e' =>
        subst e'
        obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.1 h
        simp [escapeToken, escapeToken_unescapeToken hs hu]
      · split at h
        · next e' =>
          subst e'
          obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.1 h
          simp [escapeToken, escapeToken_unescapeToken hs hu]
        · cases h
    · next e =>
      obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.1 h
      have : escapeToken u' = c' :: cs := escapeToken_unescapeToken (by simp [hc', hs]) hu
      simp [escapeToken, e, Ne.symm hc, this]

/-! ## The tokens of a text -/

theorem splitTokens_ne_nil : ∀ (cs : List Char), splitTokens cs ≠ []
  | [] => by simp [splitTokens]
  | c :: cs => by
    unfold splitTokens
    split
    · simp
    · split <;> simp

theorem splitTokens_of_no_slash : ∀ {cs : List Char}, '/' ∉ cs → splitTokens cs = [cs]
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [splitTokens.eq_2, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h.1)), splitTokens_of_no_slash h.2]

theorem splitTokens_append_slash : ∀ {e : List Char} (r : List Char), '/' ∉ e →
    splitTokens (e ++ '/' :: r) = e :: splitTokens r
  | [], r, _ => by simp [splitTokens]
  | c :: e, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append]
    rw [splitTokens.eq_2, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h.1)), splitTokens_append_slash r h.2]

theorem splitTokens_pointerChars : ∀ (ts : List String) {e : List Char}, '/' ∉ e →
    splitTokens (e ++ pointerChars ts) = e :: ts.map fun t => escapeToken t.toList
  | [], e, h => by simp [pointerChars, splitTokens_of_no_slash h]
  | t :: ts, e, h => by
    have : pointerChars (t :: ts) = '/' :: (escapeToken t.toList ++ pointerChars ts) := by simp [pointerChars]
    rw [this, splitTokens_append_slash _ h, splitTokens_pointerChars ts not_slash_escapeToken]
    rfl

theorem not_slash_splitTokens : ∀ {cs s : List Char}, s ∈ splitTokens cs → '/' ∉ s
  | [], s, h => by simp [splitTokens] at h; subst h; simp
  | c :: cs, s, h => by
    unfold splitTokens at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact not_slash_splitTokens h
    · next hc =>
      have ih : ∀ s ∈ splitTokens cs, '/' ∉ s := fun s h => not_slash_splitTokens h
      split at h
      · next e => exact absurd e (splitTokens_ne_nil cs)
      · next t ts e =>
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · have := ih t (by rw [e]; simp)
          simp [Ne.symm hc, this]
        · exact ih s (by rw [e]; simp [h])

theorem flatMap_splitTokens : ∀ (cs : List Char), (splitTokens cs).flatMap (fun s => '/' :: s) = '/' :: cs
  | [] => rfl
  | c :: cs => by
    unfold splitTokens
    split
    · next h => subst h; simp [flatMap_splitTokens cs]
    · have ih := flatMap_splitTokens cs
      split
      · next e => exact absurd e (splitTokens_ne_nil cs)
      · next t ts e =>
        rw [e] at ih
        simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at ih ⊢
        rw [ih]

theorem map_escapeToken_of_mapM : ∀ {l : List (List Char)} {us : List (List Char)}, (∀ s ∈ l, '/' ∉ s) →
    l.mapM unescapeToken = some us → us.map escapeToken = l
  | [], us, _, h => by simp at h; subst h; rfl
  | s :: l, us, hs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, us', hus, rfl⟩ := h
    simp only [List.map_cons, escapeToken_unescapeToken (hs s (by simp)) hu,
      map_escapeToken_of_mapM (fun s h => hs s (by simp [h])) hus]

theorem mapM_unescapeToken : ∀ (ts : List String),
    (ts.map fun t => escapeToken t.toList).mapM unescapeToken = some (ts.map String.toList)
  | [] => rfl
  | t :: ts => by simp [unescapeToken_escapeToken, mapM_unescapeToken ts]

theorem ofDigitChars_init : ∀ (l : List Char) (init : Nat),
    Nat.ofDigitChars 10 l init = init * 10 ^ l.length + Nat.ofDigitChars 10 l 0
  | [], init => by simp [Nat.ofDigitChars_eq_foldl]
  | c :: l, init => by
    rw [Nat.ofDigitChars_cons, Nat.ofDigitChars_cons, ofDigitChars_init l, ofDigitChars_init l (10 * 0 + _),
      List.length_cons, Nat.pow_succ]
    have e : init * (10 ^ l.length * 10) = 10 * init * 10 ^ l.length := by
      rw [Nat.mul_comm (10 ^ l.length) 10, ← Nat.mul_assoc, Nat.mul_comm init 10]
    rw [e, Nat.add_mul, Nat.mul_zero, Nat.zero_add]
    omega

/-- Converting the halves apart gives the value of the digits. -/
theorem digitsValue_eq (l : List Char) : digitsValue l = Nat.ofDigitChars 10 l 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    rw [digitsValue]
    split
    · rfl
    · next h =>
      dsimp only
      have h1 : (l.take (l.length / 2)).length < l.length := by simp only [List.length_take]; omega
      have h2 : (l.drop (l.length / 2)).length < l.length := by simp only [List.length_drop]; omega
      rw [ih _ h1, ih _ h2]
      conv => rhs; rw [← List.take_append_drop (l.length / 2) l]
      rw [Nat.ofDigitChars_append, ofDigitChars_init (l.drop (l.length / 2)) (Nat.ofDigitChars 10 (l.take (l.length / 2)) 0),
        List.length_drop]

/-- A token is an index exactly if it is the digits of the number, without a zero in front. -/
theorem pointerIndex?_eq_some {t : String} {i : Nat} : pointerIndex? t = some i ↔ t = toString i := by
  have hv : ∀ k : Nat, digitsValue (toString k).toList = k := by
    intro k; rw [digitsValue_eq]; simp [Nat.toString_eq_repr, Nat.toList_repr]
  unfold pointerIndex?
  constructor
  · intro h
    split at h
    · next hn =>
      obtain ⟨k, rfl⟩ := isNumeral_iff.1 hn
      cases h
      rw [hv]
    · cases h
  · rintro rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true (isNumeral_iff.2 ⟨i, rfl⟩)), hv]

theorem pointerIndex?_toString (i : Nat) : pointerIndex? (toString i) = some i := pointerIndex?_eq_some.2 rfl

end Internal

/-! ## Reading and writing -/

namespace Pointer

/-- `escapeToken`, in public terms. -/
theorem escapeToken_eq : ∀ l : List Char,
    escapeToken l = l.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]
  | [] => rfl
  | c :: l => by
    rw [escapeToken, List.flatMap_cons, escapeToken_eq l]
    by_cases h1 : c = '~' <;> by_cases h2 : c = '/' <;> simp [h1, h2]

/-- **The text of a pointer**, token by token: the empty pointer has the empty text, and each token adds `/` and the token
with `~` written as `~0` and `/` as `~1`. -/
theorem toString_push (ts : Array String) (t : String) :
    toString root = "" ∧ toString (⟨ts.push t⟩ : Pointer) = toString (⟨ts⟩ : Pointer) ++ "/" ++
      String.ofList (t.toList.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]) := by
  refine ⟨rfl, ?_⟩
  show String.ofList (pointerChars (ts.push t).toList) = String.ofList (pointerChars ts.toList) ++ "/" ++ _
  rw [Array.toList_push, pointerChars, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← escapeToken_eq, ← pointerChars]
  simp [String.ofList_append, String.append_assoc]

/-- **The text of a pointer is read back as the pointer.** -/
theorem parse?_toString (p : Pointer) : parse? (toString p) = some p := by
  obtain ⟨⟨ts⟩⟩ := p
  show parse? (String.ofList (pointerChars ts)) = _
  unfold parse?
  rw [String.toList_ofList]
  cases ts with
  | nil => rfl
  | cons t ts =>
    have : pointerChars (t :: ts) = '/' :: (escapeToken t.toList ++ pointerChars ts) := by simp [pointerChars]
    rw [this]
    simp only [↓reduceIte]
    rw [splitTokens_pointerChars ts not_slash_escapeToken]
    have e := mapM_unescapeToken (t :: ts)
    simp only [List.map_cons] at e
    rw [e]
    simp [String.ofList_toList]

/-- **A pointer that is read is written as the text it was read from.** -/
theorem toString_parse? {s : String} {p : Pointer} (h : parse? s = some p) : toString p = s := by
  unfold parse? at h
  split at h
  · next e =>
    cases h
    rw [← String.ofList_toList (s := s), e]
    rfl
  · next c cs e =>
    split at h
    · next hc =>
      subst hc
      obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.1 h
      have hm := map_escapeToken_of_mapM (fun s h => not_slash_splitTokens h) hus
      rw [← String.ofList_toList (s := s), e]
      show String.ofList (pointerChars (us.map String.ofList).toArray.toList) = _
      congr 1
      rw [← flatMap_splitTokens cs, ← hm]
      simp [pointerChars, List.flatMap_map, String.toList_ofList]
    · cases h

end Pointer

/-! ## What a pointer finds -/

namespace Json

private theorem foldl_none (l : List String) :
    l.foldl (fun (j? : Option Json) t => j?.bind (treeStep · t)) none = none := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

theorem atPointer?_cons (j : Json) (t : String) (ts : List String) :
    j.atPointer? ⟨(t :: ts).toArray⟩ = (treeStep j t).bind (·.atPointer? ⟨ts.toArray⟩) := by
  unfold atPointer?
  dsimp only
  rw [← Array.foldl_toList, List.foldl_cons, Option.bind_some]
  cases treeStep j t with
  | none => exact foldl_none ts
  | some v => rw [Option.bind_some, ← Array.foldl_toList]

/-- One token more. -/
theorem atPointer?_push (j : Json) (ts : Array String) (t : String) :
    j.atPointer? ⟨ts.push t⟩ = (j.atPointer? ⟨ts⟩).bind (treeStep · t) := by
  unfold atPointer?
  dsimp only
  rw [Array.foldl_push]

/-- **What a pointer finds, token by token** (RFC 6901, section 4): the empty pointer finds the whole value; then a token is
an index in an array if it is the digits of a number without a zero in front (and else finds nothing), a name in an object, and
finds nothing in anything else. -/
theorem atPointer?_step (j : Json) (ts : Array String) (t : String) :
    j.atPointer? ⟨#[]⟩ = some j ∧
    (j.atPointer? ⟨ts⟩ = none → j.atPointer? ⟨ts.push t⟩ = none) ∧
    ∀ v, j.atPointer? ⟨ts⟩ = some v →
      (∀ es, v = .arr es → (∀ i : Nat, t = toString i → j.atPointer? ⟨ts.push t⟩ = v.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → j.atPointer? ⟨ts.push t⟩ = none)) ∧
      (∀ ns vs, v = .obj ns vs → j.atPointer? ⟨ts.push t⟩ = v.get? t) ∧
      ((∀ es, v ≠ .arr es) → (∀ ns vs, v ≠ .obj ns vs) → j.atPointer? ⟨ts.push t⟩ = none) := by
  refine ⟨rfl, fun h => by rw [atPointer?_push, h]; rfl, fun v hv => ?_⟩
  rw [atPointer?_push, hv, Option.bind_some]
  refine ⟨fun es he => ⟨fun i hi => ?_, fun hi => ?_⟩, fun ns vs he => ?_, fun ha ho => ?_⟩
  · subst he hi
    simp only [treeStep, pointerIndex?_toString, Option.bind_some]
  · subst he
    have : pointerIndex? t = none := by
      cases h : pointerIndex? t with
      | none => rfl
      | some i => exact absurd (pointerIndex?_eq_some.1 h) (hi i)
    simp only [treeStep, this, Option.bind_none]
  · subst he; rfl
  · cases v with
    | arr es => exact absurd rfl (ha es)
    | obj ns vs => exact absurd rfl (ho ns vs)
    | _ => rfl

theorem treeStep_child {j v : Json} {s : PathSegment} (h : (Internal.Json.child? j) s = some v) :
    treeStep j (match s with | .name k => k | .index i => toString i) = some v := by
  cases s with
  | name k =>
    cases j with
    | obj names values => exact h
    | _ => cases h
  | index i =>
    cases j with
    | arr elems => simp only [treeStep, pointerIndex?_toString, Option.bind_some]; exact h
    | _ => cases h

/-- **The pointer of a path finds what `find?` finds with the path.** -/
theorem atPointer?_ofPath {j v : Json} {path : Array PathSegment} (h : j.find? path = some v) :
    j.atPointer? (Pointer.ofPath path) = some v := by
  obtain ⟨l⟩ := path
  induction l generalizing j with
  | nil =>
    have h : some j = some v := h
    cases h
    simp [atPointer?, Pointer.ofPath]
  | cons s l ih =>
    rw [find?_cons] at h
    cases hc : (Internal.Json.child? j) s with
    | none => rw [hc] at h; cases h
    | some w =>
      rw [hc, Option.bind_some] at h
      have e : Pointer.ofPath ⟨s :: l⟩ =
          ⟨((match s with | .name k => k | .index i => toString i) :: (Pointer.ofPath ⟨l⟩).tokens.toList).toArray⟩ := by
        simp only [Pointer.ofPath, List.map_toArray, List.map_cons]
        cases s <;> rfl
      rw [e, atPointer?_cons, treeStep_child hc, Option.bind_some]
      exact ih h

end Json

namespace Doc.Node

variable {d : Doc} {n m : d.Node}

private theorem find?_list (n : d.Node) (l : List PathSegment) : n.find? ⟨l⟩ = l.foldlM go (some n) := by
  rw [Node.find?, ← Array.foldlM_toList]
  rfl

private theorem atPointer?_list (n : d.Node) (l : List String) :
    n.atPointer? ⟨l.toArray⟩ = l.foldlM (fun (x : Option d.Node) t => match x with
      | none => .ok none
      | some m => nodeStep m t) (some n) := by
  rw [Node.atPointer?, ← Array.foldlM_toList]
  congr 1
  funext x t
  cases x <;> rfl

theorem nodeStep_go {s : PathSegment} (h : go (some n) s = .ok (some m)) :
    nodeStep n (match (generalizing := false) s with | .name k => k | .index i => toString i) = .ok (some m) := by
  cases s with
  | name k =>
    have h : n.get? k = .ok (some m) := h
    have hk : n.code = kObject := by
      apply Classical.byContradiction; intro hk
      rw [Node.get?, Node.foldMembers, ite_eq_right hk] at h; cases h
    unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hk]; decide)), ite_eq_left_of_eq_true _ _ (eq_true hk)]
    exact h
  | index i =>
    have h : n.at? i = .ok (some m) := h
    have hk : n.code = kArray := by
      apply Classical.byContradiction; intro hk
      rw [Node.at?, ite_eq_right hk] at h; cases h
    unfold nodeStep
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), pointerIndex?_toString]
    exact h

/-- **In a document too, the pointer of a path finds what `find?` finds with the path.** -/
theorem atPointer?_ofPath {path : Array PathSegment} (h : n.find? path = .ok (some m)) :
    n.atPointer? (Pointer.ofPath path) = .ok (some m) := by
  obtain ⟨l⟩ := path
  have e : Pointer.ofPath ⟨l⟩ = ⟨(l.map fun | .name k => k | .index i => toString i).toArray⟩ := by
    simp only [Pointer.ofPath, Pointer.mk.injEq, List.map_toArray]
    congr
  rw [e, atPointer?_list]
  clear e
  rw [find?_list] at h
  induction l generalizing n with
  | nil => exact h
  | cons s l ih =>
    rw [List.foldlM_cons] at h
    cases hs : go (some n) s with
    | error e => rw [hs] at h; cases h
    | ok x =>
      rw [hs] at h
      cases x with
      | none =>
        have : l.foldlM go none = (Except.ok none : Except d.Error (Option d.Node)) := by
          clear ih h hs; induction l with
          | nil => rfl
          | cons t l ih => rw [List.foldlM_cons]; exact ih
        have h : l.foldlM go none = .ok (some m) := h
        rw [this] at h; cases h
      | some w =>
        have h' : l.foldlM go (some w) = .ok (some m) := h
        rw [List.map_cons, List.foldlM_cons]
        show Except.bind (nodeStep n _) _ = _
        rw [nodeStep_go hs]
        exact ih h'

theorem kind_array_iff {n : d.Node} : n.kind = .array ↔ n.code = kArray := by
  unfold kind kindOf
  generalize n.code = c
  simp only [kNumber, kString, kArray, kObject, kNull]
  by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> by_cases h2 : c = 2 <;> by_cases h3 : c = 3 <;>
    by_cases h4 : c = 4 <;> simp_all

theorem kind_object_iff {n : d.Node} : n.kind = .object ↔ n.code = kObject := by
  unfold kind kindOf
  generalize n.code = c
  simp only [kNumber, kString, kArray, kObject, kNull]
  by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> by_cases h2 : c = 2 <;> by_cases h3 : c = 3 <;>
    by_cases h4 : c = 4 <;> simp_all

theorem atPointer?_push (n : d.Node) (ts : Array String) (t : String) :
    n.atPointer? ⟨ts.push t⟩ = (n.atPointer? ⟨ts⟩).bind fun
      | none => .ok none
      | some m => nodeStep m t := by
  unfold atPointer?
  rw [Array.foldlM_push]
  generalize Array.foldlM (m := Except d.Error) _ (some n) ts = r
  cases r with
  | error => rfl
  | ok x => cases x <;> rfl

private theorem foldMembersFrom_error {β ε : Type} {t : Array Nat} {f : β → Nat → Except ε β} {P : ε → Prop}
    (hf : ∀ x p e, f x p = .error e → P e) :
    ∀ (p left : Nat) (x : β) (e : ε), foldMembersFrom t f p left x = .error e → P e := by
  suffices H : ∀ n p, t.size - p = n → ∀ left x e, foldMembersFrom t f p left x = .error e → P e from
    fun p => H _ p rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro p hn left x e h
    rw [foldMembersFrom] at h
    dsimp only at h
    split at h
    · split at h
      · split at h
        · next x' hx => exact ih _ (by omega) _ rfl _ _ _ h
        · next e' hx => cases h; exact hf _ _ _ hx
      · cases h
    · cases h

theorem get?_error {n : d.Node} {k : String} {e : d.Error} (h : n.get? k = .error e) :
    n.code ≠ kObject ∨ d.options.repeatedNames = .keepAll := by
  by_cases hk : n.code = kObject
  · right
    have h' : ∃ e', n.foldMembers (fun old k' v => if k'.isString k then choose old k' v else .ok old) 0 = .error e' := by
      unfold get? at h
      cases hf : n.foldMembers (fun old k' v => if k'.isString k then choose old k' v else .ok old) 0 with
      | error e' => exact ⟨e', rfl⟩
      | ok p => rw [hf] at h; cases h
    obtain ⟨e', h'⟩ := h'
    unfold foldMembers at h'
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at h'
    refine foldMembersFrom_error (P := fun _ => d.options.repeatedNames = .keepAll) ?_ _ _ _ _ h'
    intro x p e2 h2
    dsimp only at h2
    split at h2
    · unfold choose at h2
      split at h2
      · cases h2
      · split at h2 <;> first | assumption | cases h2
    · cases h2
  · exact .inl hk

theorem atPointer?_push_some {n m : d.Node} {ts : Array String} (t : String) (h : n.atPointer? ⟨ts⟩ = .ok (some m)) :
    n.atPointer? ⟨ts.push t⟩ = nodeStep m t := by
  rw [atPointer?_push, h]; rfl

/-- Errors of `atPointer?` come only from a repeated name under `keepAll`. -/
theorem atPointer?_error {n : d.Node} {p : Pointer} {e : d.Error} (h : n.atPointer? p = .error e) :
    d.options.repeatedNames = .keepAll := by
  obtain ⟨⟨l⟩⟩ := p
  rw [← List.reverse_reverse l] at h
  generalize l.reverse = r at h
  induction r generalizing e with
  | nil => cases h
  | cons t r ih =>
    have e1 : (⟨⟨r.reverse ++ [t]⟩⟩ : Pointer) = ⟨(Array.mk r.reverse).push t⟩ := by
      simp [Array.push, List.concat_eq_append]
    rw [List.reverse_cons, e1, atPointer?_push] at h
    cases hp : n.atPointer? ⟨⟨r.reverse⟩⟩ with
    | error e' => exact ih hp
    | ok x =>
      rw [hp] at h
      cases x with
      | none => cases h
      | some m =>
        have h : nodeStep m t = .error e := h
        unfold nodeStep at h
        split at h
        · split at h
          · rw [at?, ite_eq_left_of_eq_true _ _ (eq_true ‹_›)] at h; cases h
          · cases h
        · split at h
          · exact (get?_error h).resolve_left (fun hn => hn ‹_›)
          · cases h

/-- **What a pointer finds in a document**, token by token, in public terms (the counterpart of `pointer_step`). -/
theorem atPointer?_step (n : d.Node) (ts : Array String) (t : String) :
    n.atPointer? ⟨#[]⟩ = .ok (some n) ∧
    (∀ e, n.atPointer? ⟨ts⟩ = .error e → n.atPointer? ⟨ts.push t⟩ = .error e) ∧
    (n.atPointer? ⟨ts⟩ = .ok none → n.atPointer? ⟨ts.push t⟩ = .ok none) ∧
    ∀ m, n.atPointer? ⟨ts⟩ = .ok (some m) →
      (m.kind = .array → (∀ i : Nat, t = toString i → n.atPointer? ⟨ts.push t⟩ = m.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → n.atPointer? ⟨ts.push t⟩ = .ok none)) ∧
      (m.kind = .object → n.atPointer? ⟨ts.push t⟩ = m.get? t) ∧
      (m.kind ≠ .array → m.kind ≠ .object → n.atPointer? ⟨ts.push t⟩ = .ok none) := by
  refine ⟨rfl, fun e h => by rw [atPointer?_push, h]; rfl, fun h => by rw [atPointer?_push, h]; rfl, ?_⟩
  intro m hm
  rw [atPointer?_push_some t hm]
  refine ⟨fun ha => ⟨fun i hi => ?_, fun hn => ?_⟩, fun ho => ?_, fun ha ho => ?_⟩
  · subst hi; unfold nodeStep; rw [ite_eq_left_of_eq_true _ _ (eq_true (kind_array_iff.1 ha)), pointerIndex?_toString]
  · unfold nodeStep; rw [ite_eq_left_of_eq_true _ _ (eq_true (kind_array_iff.1 ha))]
    cases hp : pointerIndex? t with
    | none => rfl
    | some i => exact absurd (pointerIndex?_eq_some.1 hp) (hn i)
  · have : m.code ≠ kArray := by rw [kind_object_iff.1 ho]; decide
    unfold nodeStep; rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_left_of_eq_true _ _ (eq_true (kind_object_iff.1 ho))]
  · unfold nodeStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha (kind_array_iff.2 h))), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ho (kind_object_iff.2 h)))]

end Doc.Node

end JsonLib
