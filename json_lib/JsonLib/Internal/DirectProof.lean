/-
# The tree straight from the text is the tree of the index

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`parseBytes_of_directOf`: where `direct` reads the text `a` to the end with a tree, `Json.parseBytes` gives the same tree.

The proof (`direct_go`) follows `direct` step by step, beside the indexer `go`. At each step the index is not yet complete; what
`buildFrom` will give from there on in the final index (`Goal`) is stated with the entries that `go` has written so far, which stay
(`go_kept`), and with the ends of the open arrays and objects, which are written later.

Only the case that `direct` gives a tree is proved: where it gives `none`, the tree is read in the ordinary way. A `direct` that
reports errors itself would need a second theorem, for its errors, beside this one.
-/
module

public import JsonLib.Internal.Direct
public import JsonLib.Internal.Entries
import all JsonLib.Doc

public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Strings -/

/-- `equalFrom` compares byte by byte. -/
theorem equalFrom_get {a : ByteArray} {s : String} {i : USize} {j : Nat} (h : equalFrom a i s j = true)
    (hs : a.size < USize.size) :
    ∀ k, j ≤ k → k < s.utf8ByteSize → i.toNat + (k - j) < a.size → a[i.toNat + (k - j)]? = s.toByteArray[k]? := by
  fun_induction equalFrom a i s j with
  | case1 i j hj ih =>
    rw [Bool.and_eq_true, beq_iff_eq] at h
    intro k hjk hk hk'
    have hiu : i < a.usize := by
      rw [USize.lt_iff_toNat_lt, ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs]; omega
    by_cases e : k = j
    · subst e
      have := h.1
      simp only [byteAt, dite_eq_left hiu, ByteArray.uget, String.getUTF8Byte] at this
      have h1 : i.toNat < a.size := by omega
      have h2 : k < s.toByteArray.size := hk
      simp only [Nat.sub_self, Nat.add_zero, getElem?_pos a i.toNat h1, getElem?_pos s.toByteArray k h2]
      exact congrArg some this
    · have := ih h.2 k (by omega) hk (by rw [toNat_succ hiu]; omega)
      rwa [toNat_succ hiu, show i.toNat + 1 + (k - (j + 1)) = i.toNat + (k - j) by omega] at this
  | case2 i j hj => intro k hjk hk; omega

theorem ofBytes_toByteArray (s : String) : ofBytes s.toByteArray = s := by
  have hv : isUTF8 s.toByteArray = true := ByteArray.validateUTF8_eq_true_iff.2 s.isValidUTF8
  rw [ofBytes, dite_eq_left hv]; rfl

/-- What `stringIs` says yes to is the string. -/
theorem string?_of_stringIs {a : ByteArray} {r : Bool} {i : USize} {v : Nat} {s : String} (h : stringIs a r i v s = true)
    (hv : v / 2 ≤ a.size) (hs : a.size < USize.size) : string? a r i v = some s := by
  unfold stringIs at h
  unfold string?
  split
  · next hv2 =>
    rw [ite_eq_left hv2, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, he⟩ := h
    have hE : (v / 2 - 1).toUSize.toNat = v / 2 - 1 := USize.toNat_ofNat_of_lt' (by omega)
    have hsz : s.toByteArray.size = s.utf8ByteSize := rfl
    have get := equalFrom_get he hs
    refine congrArg some ?_
    rw [slice, ← ofBytes_toByteArray s]
    congr 1
    apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.size_data, ByteArray.size_extract, hE]; omega
    · intro k hk hk'
      simp only [ByteArray.size_data] at hk hk'
      have e := ByteArray.getElem_extract (b := a) (start := i.toNat) (stop := (v / 2 - 1).toUSize.toNat) hk
      have hk2 : i.toNat + k < a.size := by simp [ByteArray.size_extract, hE] at hk; omega
      have g := get k (Nat.zero_le _) (by simp [ByteArray.size_extract, hE] at hk; omega) hk2
      simp only [Nat.sub_zero] at g
      rw [getElem?_pos a (i.toNat + k) hk2, getElem?_pos s.toByteArray k (by simp at hk'; omega)] at g
      change (a.extract _ _)[k] = s.toByteArray[k]
      rw [e]; exact Option.some.inj g
  · next hv2 =>
    rw [ite_eq_right hv2, beq_iff_eq] at h
    exact h

/-! ## The steps of `buildFrom` -/

section
/-- The value at entry `q`, and what comes after it. -/
@[expose] def valueStep (d : Doc) (q : Nat) (isObject : Bool) (entry stop : Nat) (names : Array String)
    (values : Array Json) (rest : Frames) (strings : Array String) (shared : Array Names) : Except d.Error Json :=
  let k := kindAt d.packed q
  if k = kArray ∨ k = kObject then
    buildFrom d (q + 1) (k == kObject) q (stopAt d.packed q) #[] #[]
      (.cons isObject entry stop names values rest) strings shared
  else match scalar d q k with
    | .ok v => buildFrom d (q + 1) isObject entry stop names (values.push v) rest strings shared
    | .error e => .error e

/-- A finished array or object is put into the one around it. -/
@[expose] def putBack (d : Doc) (p : Nat) (v : Json) (rest : Frames) (strings : Array String)
    (shared : Array Names) : Except d.Error Json :=
  match rest with
  | .nil => .ok v
  | .cons o e s ks vs r => buildFrom d p o e s ks (vs.push v) r strings shared

variable {d : Doc} {p q entry stop : Nat} {names : Array String} {values : Array Json} {rest : Frames}
  {strings : Array String} {shared : Array Names} {isObject : Bool}

theorem buildFrom_element (h : p < stop) (h' : p < d.packed.size) :
    buildFrom d p false entry stop names values rest strings shared =
      valueStep d p false entry stop names values rest strings shared := by
  rw [buildFrom.eq_def, dite_eq_left ⟨h, h'⟩]; rfl

theorem buildFrom_array_end : buildFrom d stop false entry stop names values rest strings shared =
    putBack d stop (.arr values) rest strings shared := by
  rw [buildFrom.eq_def, dite_eq_right (fun h => Nat.lt_irrefl _ h.1)]
  cases rest <;> rfl

theorem buildFrom_object_end : ∃ (guess : Names) (shared' : Json → Array Names), buildFrom d stop true entry stop names values rest strings shared =
    match mkObject d entry stop guess names values with
    | .error e => .error e
    | .ok v => putBack d stop v rest strings (shared' v) := by
  refine ⟨shared.getD (names.size % 16) default, fun v => match v with
      | .obj names _ => shared.setIfInBounds (names.keys.size % 16) names
      | _ => shared, ?_⟩
  rw [buildFrom.eq_def, dite_eq_right (fun h => Nat.lt_irrefl _ h.1)]
  simp only [ite_true]
  cases mkObject d entry stop (shared.getD (names.size % 16) default) names values <;> cases rest <;> rfl

end

/-! ## Objects -/

theorem ofKeysLike?_ofKeys? (g : Names) (ks : Array String) : Internal.Names.ofKeysLike? g ks = Names.ofKeys? ks := by
  unfold Internal.Names.ofKeysLike?
  split
  · next h =>
    have e : g.keys = ks := by simpa using h
    obtain ⟨gk, gd⟩ := g
    subst e
    rw [Names.ofKeys?, dite_eq_left (Internal.Names.distinctKeys_iff.2 gd)]
  · rfl

/-- The guess does not change the object. -/
theorem mkObject_guess (d : Doc) (entry stop : Nat) (g g' : Names) (ks : Array String) (vs : Array Json) :
    mkObject d entry stop g ks vs = mkObject d entry stop g' ks vs := by
  unfold mkObject; rw [ofKeysLike?_ofKeys?, ofKeysLike?_ofKeys?]

/-- The rule of `direct` for repeated names. -/
@[expose] def ruleOf (r : RepeatedNames) : UInt8 := if r = .keepLast then 0 else if r = .keepFirst then 1 else 2

theorem distinct_names (ks : Array String) (h : ks.size ≤ 16 ∧ Internal.Names.distinctPairs ks ks.size (Nat.le_refl _)) :
    Names.ofKeys? ks = some ⟨ks, Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)⟩ := by
  rw [Names.ofKeys?, dite_eq_left (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)]

/-- `mkObj` makes the object that `mkObject` makes. -/
theorem mkObject_of_mkObj {d : Doc} {entry stop : Nat} {g : Names} {ks : Array String} {vs : Array Json} {x : Json}
    (hl : ks.size = vs.size) (h : mkObj (ruleOf d.options.repeatedNames) ks vs = some x) :
    mkObject d entry stop g ks vs = .ok x := by
  rw [mkObject_guess d entry stop g default]
  unfold mkObj at h
  split at h
  · next hd =>
    cases h
    rw [mkObject, ofKeysLike?_ofKeys?, distinct_names ks hd]
  · next hd =>
    split at h
    · next h2 =>
      cases e : Names.ofKeys? ks with
      | none => rw [e] at h; cases h
      | some n =>
        rw [e] at h; cases h
        rw [mkObject, ofKeysLike?_ofKeys?, e]
    · next h2 =>
      have ho : d.options.repeatedNames = .keepLast ∨ d.options.repeatedNames = .keepFirst := by
        unfold ruleOf at h2; split at h2
        · exact .inl ‹_›
        · split at h2
          · exact .inr ‹_›
          · exact absurd rfl h2
      have hlast : (ruleOf d.options.repeatedNames == 0) = (d.options.repeatedNames == .keepLast) := by
        rcases ho with e | e <;> simp [ruleOf, e]
      cases h
      rw [mkObject_fast, mkObjectFast]
      have h1 : ¬ ((default : Names).keys == ks) = true := by
        intro e
        have : ks = #[] := (beq_iff_eq.1 e).symm
        exact hd ⟨by simp [this], by subst this; rfl⟩
      rw [ite_eq_right h1, dite_eq_right hd, ite_eq_left ⟨hl, ho⟩]
      simp only [hlast]

/-- The object with the names expected. -/
theorem mkObject_guessed {d : Doc} {entry stop : Nat} {g g' : Names} {vs : Array Json} (hl : vs.size = g.keys.size) :
    mkObject d entry stop g' g.keys vs = .ok (.obj g vs) := by
  rw [mkObject, ofKeysLike?_ofKeys?]
  obtain ⟨gk, gd⟩ := g
  rw [Names.ofKeys?, dite_eq_left (Internal.Names.distinctKeys_iff.2 gd)]

/-- The object without members. -/
theorem mkObject_empty {d : Doc} {entry stop : Nat} {g : Names} : mkObject d entry stop g #[] #[] = .ok (.obj default #[]) :=
  mkObject_guessed (g := default) rfl

/-! ## Entries -/

theorem decode_string {T : Array Nat} {p : Nat} {j e : USize} {v : Nat} (h : entryAt T p = stringEntry j e v)
    (hv : e.toNat = v / 2) (hje : j.toNat ≤ e.toNat) :
    kindAt T p = kString ∧ startAt T p = j.toNat ∧ stringAt T p = v := by
  obtain ⟨hf, hr⟩ := stringEntry_parts hv hje
  simp only [kindAt, startAt, stringAt, h, kind_eq, hf, hr, Nat.shiftRight_eq_div_pow, kString]
  omega

theorem decode_scalar {T : Array Nat} {p : Nat} {j e k : USize} (h : entryAt T p = scalarEntry j e k) (hk : k.toNat < 8)
    (hje : j.toNat ≤ e.toNat) : kindAt T p = k.toNat ∧ startAt T p = j.toNat ∧ endAt T p = e.toNat := by
  obtain ⟨hf, hr⟩ := scalarEntry_parts hk hje
  simp only [kindAt, startAt, endAt, h, kind_eq, hf, hr, Nat.shiftRight_eq_div_pow]
  omega

theorem decode_open {T : Array Nat} {p : Nat} {j k : USize} (h : firstOf (entryAt T p) = firstOf (openEntry j k))
    (hk : k.toNat < 8) : kindAt T p = k.toNat := by
  rw [kindAt, kind_eq, h, (openEntry_parts hk).1]; omega

theorem toUSize_succ (j : USize) : (j.toNat + 1).toUSize = j + 1 := by simp [Nat.toUSize, USize.ofNat_add]
theorem toUSize_toNat (j : USize) : j.toNat.toUSize = j := by simp [Nat.toUSize]

/-! ## Values that are not arrays or objects -/

section
variable {d : Doc} {p : Nat}

theorem scalar_string {j : USize} {v : Nat} {x : Json} (hs : startAt d.packed p = j.toNat)
    (hv : stringAt d.packed p = v) (h : stringValue d.bytes d.replaces j v = some x) : scalar d p kString = .ok x := by
  unfold scalar
  simp only [ite_true, Doc.Node.second, Doc.Node.start, node, checkedString?_eq, hv, hs, toUSize_succ]
  unfold stringValue at h
  by_cases e : v = 2 * (j.toNat + 2)
  · rw [ite_eq_left e] at h ⊢; cases h; rfl
  · rw [ite_eq_right e] at h ⊢
    cases hs' : string? d.bytes d.replaces (j + 1) v <;> rw [hs'] at h <;> cases h; rfl

theorem scalar_number {j e : USize} (hs : startAt d.packed p = j.toNat)
    (he : endAt d.packed p = e.toNat) : scalar d p kNumber = .ok (numberJson d.bytes j e) := by
  unfold scalar
  simp only [Doc.Node.start, Doc.Node.endOf, node, hs, he, toUSize_toNat]
  rfl

theorem scalar_null : scalar d p kNull = .ok .null := rfl
theorem scalar_true : scalar d p kTrue = .ok jsonTrue := rfl
theorem scalar_false : scalar d p kFalse = .ok jsonFalse := rfl

end

/-! ## The rest of the tree -/

/-- The names of an object as `direct` holds them: while they agree with those expected, `ks` is empty. -/
@[expose] def NamesOk (agree : Bool) (g : Names) (ks : Array String) (n : Nat) : Prop :=
  if agree then n ≤ g.keys.size ∧ ks = #[] else ks.size = n

/-- The arrays and objects around the innermost one: `st` gives their entries, `fr` what they contain. An object around has one
name more than values, that of the value that is open. -/
@[expose] def Enclosing : Stack → Open → Prop
  | .nil, .nil => True
  | .array _ st, .arr _ fr => Enclosing st fr
  | .object _ st, .obj ks vs g ag _ fr => NamesOk ag g ks (vs.size + 1) ∧ Enclosing st fr
  | _, _ => False

/-- The frames of `buildFrom` for them, with the ends from the final index `T`. -/
@[expose] def framesOf (T : Array Nat) : Stack → Open → Frames
  | .array o st, .arr vs fr => .cons false o (stopAt T o) #[] vs (framesOf T st fr)
  | .object o st, .obj ks vs g ag _ fr => .cons true o (stopAt T o) (namesOf ag g ks (vs.size + 1)) vs (framesOf T st fr)
  | _, _ => .nil

/-- The kind of the innermost array or object, as `direct` numbers it. -/
@[expose] def stackKind : Stack → UInt8
  | .nil => 0
  | .array .. => 1
  | .object .. => 2

/-- The arrays and objects around the innermost one fit. -/
@[expose] def Outer : Stack → Open → Prop
  | .nil, fr => fr = .nil
  | .array _ st, fr => Enclosing st fr
  | .object _ st, fr => Enclosing st fr

/-- What the innermost array or object contains, at the entry `p`, fits the mode `m`. At the top the value is read at the first
entry, and then it is all. -/
@[expose] def Inner (m : Mode) (p : Nat) : Stack → Array String → Array Json → Names → Bool → Prop
  | .nil, _, vs, _, _ => match m with
    | .value => p = 0 ∧ vs = #[]
    | .after => vs.size = 1
    | .name => False
  | .array .., _, _, _, _ => match m with
    | .name => False
    | _ => True
  | .object .., ks, vs, g, ag => NamesOk ag g ks (match m with | .value => vs.size + 1 | _ => vs.size)

/-- The tree `j` is what `buildFrom` gives from the entry `p` on, where `direct` is in mode `m` with the innermost array or object,
and with the arrays and objects around it; whatever names `buildFrom` has read lately. -/
@[expose] def Goal (d : Doc) (j : Json) (m : Mode) (p : Nat) (st : Stack) (ks : Array String) (vs : Array Json) (g : Names)
    (ag : Bool) (fr : Open) : Prop :=
  match st with
  | .nil => match m with
    | .value => d.root.toJson = .ok j
    | _ => vs[0]? = some j
  | .array o st' => ∀ strings shared,
    buildFrom d p false o (stopAt d.packed o) #[] vs (framesOf d.packed st' fr) strings shared = .ok j
  | .object o st' => match m with
    | .value => ∀ strings shared,
      valueStep d p true o (stopAt d.packed o) (namesOf ag g ks (vs.size + 1)) vs (framesOf d.packed st' fr) strings shared = .ok j
    | _ => ∀ strings shared,
      buildFrom d p true o (stopAt d.packed o) (namesOf ag g ks vs.size) vs (framesOf d.packed st' fr) strings shared = .ok j

theorem roomy_eq (n : Nat) : roomy n = #[] := by unfold roomy; split <;> rfl

private theorem root_toJson {d : Doc} : d.root.toJson =
    let k := kindAt d.packed 0
    if k = kArray ∨ k = kObject then
      buildFrom d 1 (k == kObject) 0 (stopAt d.packed 0) #[] #[] .nil (Cache.new d).strings (Cache.new d).names
    else scalar d 0 k := rfl

section
variable {d : Doc} {j : Json} {p : Nat} {st : Stack} {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {fr : Open}

/-- A value that is not an array or object. -/
theorem goal_scalar {x : Json} (hk : ¬ (kindAt d.packed p = kArray ∨ kindAt d.packed p = kObject))
    (hx : scalar d p (kindAt d.packed p) = .ok x) (hp : p < d.packed.size) (hstop : ∀ o, st.Has o → p < stopAt d.packed o)
    (hin : Inner .value p st ks vs g ag) (hG : Goal d j .after (p + 1) st ks (vs.push x) g ag fr) :
    Goal d j .value p st ks vs g ag fr := by
  cases st with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hin
    simp only [Goal] at hG ⊢
    have : x = j := by simpa using hG
    subst this
    rw [root_toJson]; simp only [hk, ite_false]; exact hx
  | array o st' =>
    intro strings shared
    rw [buildFrom_element (hstop o (Or.inl rfl)) hp, valueStep]
    simp only [hk, ite_false, hx]
    exact hG strings shared
  | object o st' =>
    intro strings shared
    rw [valueStep]
    simp only [hk, ite_false, hx]
    have := hG strings shared
    simpa using this

/-- An array or object that opens and has elements or members. -/
theorem goal_open {isObject : Bool} (hk : kindAt d.packed p = if isObject then kObject else kArray)
    (hp : p < d.packed.size) (hstop : ∀ o, st.Has o → p < stopAt d.packed o) (hin : Inner .value p st ks vs g ag) (sl : Nat)
    (hG : Goal d j (if isObject then .name else .value) (p + 1) (if isObject then .object p st else .array p st) #[] #[] default false
      (Open.enter (stackKind st) ks vs g ag sl fr)) :
    Goal d j .value p st ks vs g ag fr := by
  have hc : kindAt d.packed p = kArray ∨ kindAt d.packed p = kObject := by cases isObject <;> simp [hk]
  have hb : (kindAt d.packed p == kObject) = isObject := by cases isObject <;> simp [hk, kArray, kObject]
  cases st with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hin
    rw [Goal, root_toJson]; simp only [hc, ite_true, hb]
    cases isObject <;> simp only [Goal, ite_true, ite_false, Bool.false_eq_true] at hG <;> exact hG _ _
  | array o st' =>
    intro strings shared
    rw [buildFrom_element (hstop o (Or.inl rfl)) hp, valueStep]
    simp only [hc, ite_true, hb]
    cases isObject <;> simp only [Goal, ite_true, ite_false, Bool.false_eq_true] at hG <;> exact hG _ _
  | object o st' =>
    intro strings shared
    rw [valueStep]
    simp only [hc, ite_true, hb]
    cases isObject <;> simp only [Goal, ite_true, ite_false, Bool.false_eq_true] at hG <;> exact hG _ _

/-- An array or object without elements or members. -/
theorem goal_empty {isObject : Bool} (hk : kindAt d.packed p = if isObject then kObject else kArray)
    (he : stopAt d.packed p = p + 1) (hp : p < d.packed.size) (hstop : ∀ o, st.Has o → p < stopAt d.packed o)
    (hin : Inner .value p st ks vs g ag)
    (hG : Goal d j .after (p + 1) st ks (vs.push (if isObject then .obj default #[] else .arr #[])) g ag fr) :
    Goal d j .value p st ks vs g ag fr := by
  have hc : kindAt d.packed p = kArray ∨ kindAt d.packed p = kObject := by cases isObject <;> simp [hk]
  have hb : (kindAt d.packed p == kObject) = isObject := by cases isObject <;> simp [hk, kArray, kObject]
  -- the empty array or object, and then what follows
  have empty : ∀ rest strings shared, ∃ shared', buildFrom d (p + 1) isObject p (p + 1) #[] #[] rest strings shared =
      putBack d (p + 1) (if isObject then .obj default #[] else .arr #[]) rest strings shared' := by
    intro rest strings shared
    cases isObject with
    | false => exact ⟨shared, buildFrom_array_end⟩
    | true =>
      obtain ⟨guess, shared', e⟩ := buildFrom_object_end (d := d) (entry := p) (stop := p + 1) (names := #[]) (values := #[])
        (rest := rest) (strings := strings) (shared := shared)
      rw [e, mkObject_empty]
      exact ⟨_, rfl⟩
  cases st with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hin
    simp only [Goal] at hG ⊢
    have : (if isObject then Json.obj default #[] else .arr #[]) = j := by simpa using hG
    rw [root_toJson]; simp only [hc, ite_true, hb, he]
    obtain ⟨_, e⟩ := empty .nil (Cache.new d).strings (Cache.new d).names
    rw [e, putBack, this]
  | array o st' =>
    intro strings shared
    rw [buildFrom_element (hstop o (Or.inl rfl)) hp, valueStep]
    simp only [hc, ite_true, hb, he]
    obtain ⟨_, e⟩ := empty (framesOf d.packed (.array o st') fr |> fun _ => .cons false o (stopAt d.packed o) #[] vs
      (framesOf d.packed st' fr)) strings shared
    rw [e, putBack]
    exact hG _ _
  | object o st' =>
    intro strings shared
    rw [valueStep]
    simp only [hc, ite_true, hb, he]
    obtain ⟨_, e⟩ := empty (.cons true o (stopAt d.packed o) (namesOf ag g ks (vs.size + 1)) vs (framesOf d.packed st' fr))
      strings shared
    rw [e, putBack]
    have := hG strings ‹_›
    simpa using this

/-- An array or object ends: what it is goes to the one around it. -/
theorem putBack_nil {x : Json} (hG : Goal d j .after p .nil #[] #[x] default false .nil) (strings : Array String)
    (shared : Array Names) : putBack d p x (framesOf d.packed .nil .nil) strings shared = .ok j := by
  simp only [Goal] at hG
  have : x = j := by simpa using hG
  show putBack d p x .nil strings shared = .ok j
  rw [putBack, this]

theorem putBack_arr {x : Json} {o : Nat} {st : Stack} {pvs : Array Json} {r : Open}
    (hG : Goal d j .after p (.array o st) #[] (pvs.push x) default false r) (strings : Array String) (shared : Array Names) :
    putBack d p x (framesOf d.packed (.array o st) (.arr pvs r)) strings shared = .ok j := by
  rw [framesOf, putBack]; exact hG strings shared

theorem putBack_obj {x : Json} {o : Nat} {st : Stack} {pks : Array String} {pvs : Array Json} {pg : Names} {pa : Bool}
    {ps : Nat} {r : Open} (hG : Goal d j .after p (.object o st) pks (pvs.push x) pg pa r) (strings : Array String)
    (shared : Array Names) :
    putBack d p x (framesOf d.packed (.object o st) (.obj pks pvs pg pa ps r)) strings shared = .ok j := by
  rw [framesOf, putBack]
  have := hG strings shared
  simpa using this

/-- An array ends. -/
theorem goal_closeArray {o : Nat} {st : Stack} (he : stopAt d.packed o = p)
    (hG : ∀ strings shared, putBack d p (.arr vs) (framesOf d.packed st fr) strings shared = .ok j) :
    Goal d j .after p (.array o st) ks vs g ag fr := by
  intro strings shared
  rw [he, buildFrom_array_end]; exact hG strings shared

/-- An object ends. -/
theorem goal_closeObject {o : Nat} {st : Stack} {x : Json} (he : stopAt d.packed o = p)
    (hx : ∀ guess, mkObject d o p guess (namesOf ag g ks vs.size) vs = .ok x)
    (hG : ∀ strings shared, putBack d p x (framesOf d.packed st fr) strings shared = .ok j) :
    Goal d j .after p (.object o st) ks vs g ag fr := by
  intro strings shared
  rw [he]
  obtain ⟨guess, shared', e⟩ := buildFrom_object_end (d := d) (entry := o) (stop := p) (names := namesOf ag g ks vs.size)
    (values := vs) (rest := framesOf d.packed st fr) (strings := strings) (shared := shared)
  rw [e, hx guess]
  exact hG _ _

/-- The name of a member. -/
theorem buildFrom_name {entry stop : Nat} {names : Array String} {values : Array Json} {rest : Frames} {strings : Array String}
    {shared : Array Names} {nm : String} (h : p < stop) (h' : p < d.packed.size)
    (hn : string? d.bytes d.replaces (startAt d.packed p + 1).toUSize (stringAt d.packed p) = some nm)
    (hv : stringAt d.packed p / 2 ≤ d.bytes.size) :
    ∃ strings', buildFrom d p true entry stop names values rest strings shared =
      valueStep d (p + 1) true entry stop (names.push nm) values rest strings' shared := by
  rw [buildFrom.eq_def, dite_eq_left ⟨h, h'⟩]
  simp only [ite_true]
  split
  · next hs =>
    have := string?_of_stringIs hs hv d.small
    rw [hn] at this
    cases this
    exact ⟨strings, rfl⟩
  · rw [checkedString?_eq, hn]
    exact ⟨_, rfl⟩

/-- A name: `buildFrom` reads it as `direct` does. -/
theorem goal_name {o : Nat} {st : Stack} {ks' : Array String} {g' : Names} {ag' : Bool} {nm : String}
    (hp : p < d.packed.size) (hstop : p < stopAt d.packed o)
    (hn : string? d.bytes d.replaces (startAt d.packed p + 1).toUSize (stringAt d.packed p) = some nm)
    (hv : stringAt d.packed p / 2 ≤ d.bytes.size)
    (hN : namesOf ag' g' ks' (vs.size + 1) = (namesOf ag g ks vs.size).push nm)
    (hG : Goal d j .value (p + 1) (.object o st) ks' vs g' ag' fr) :
    Goal d j .name p (.object o st) ks vs g ag fr := by
  intro strings shared
  obtain ⟨strings', e⟩ := buildFrom_name (entry := o) (names := namesOf ag g ks vs.size) (values := vs)
    (rest := framesOf d.packed st fr) (strings := strings) (shared := shared) hstop hp hn hv
  rw [e, ← hN]
  exact hG strings' shared

end

/-! ## The steps of `go` -/

section
variable {a : ByteArray} {i j e k : USize} {v : Nat} {t : Array Nat} {st : Stack}

theorem go_string (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x22)
    (hv : stringEnd a (j + 1) false = v) (he : (v / 2).toUSize = e) (hie : i < e) :
    go a .value i t st = go a .after e (t.push (stringEntry j e v)) st := by
  subst hj hv he
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, hie]
  rfl

theorem go_arrayEmpty (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x5B)
    (hk : skipWs a (j + 1) = k) (h' : k < a.usize) (hb' : a.uget k (lt_size h') = 0x5D) :
    go a .value i t st =
      go a .after (k + 1) (setRest (t.push (openEntry j 2)) t.size ((t.push (openEntry j 2)).size - t.size)) st := by
  subst hj hk
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, dite_eq_left h', hb']
  rfl

theorem go_arrayOpen (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x5B)
    (hk : skipWs a (j + 1) = k) (h' : k < a.usize) (hb' : ¬ a.uget k (lt_size h') = 0x5D) :
    go a .value i t st = go a .value k (t.push (openEntry j 2)) (.array t.size st) := by
  subst hj hk
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, dite_eq_left h', hb']
  rfl

theorem go_objectEmpty (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x7B)
    (hk : skipWs a (j + 1) = k) (h' : k < a.usize) (hb' : a.uget k (lt_size h') = 0x7D) :
    go a .value i t st =
      go a .after (k + 1) (setRest (t.push (openEntry j 3)) t.size ((t.push (openEntry j 3)).size - t.size)) st := by
  subst hj hk
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, dite_eq_left h', hb']
  rfl

theorem go_objectOpen (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x7B)
    (hk : skipWs a (j + 1) = k) (h' : k < a.usize) (hb' : ¬ a.uget k (lt_size h') = 0x7D) :
    go a .value i t st = go a .name k (t.push (openEntry j 3)) (.object t.size st) := by
  subst hj hk
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, dite_eq_left h', hb']
  rfl

theorem go_number (hj : skipWs a i = j) (h : j < a.usize) (h1 : ¬ a.uget j (lt_size h) = 0x22)
    (h2 : ¬ a.uget j (lt_size h) = 0x5B) (h3 : ¬ a.uget j (lt_size h) = 0x7B)
    (hb : a.uget j (lt_size h) = 0x2D ∨ isDigit (a.uget j (lt_size h)))
    (he : integerEnd a (if a.uget j (lt_size h) = 0x2D then j + 1 else j) = e) (hie : i < e) :
    go a .value i t st = go a .after e (t.push (scalarEntry j e 0)) st := by
  subst hj he
  rw [go.eq_def]
  simp only [dite_eq_left h, h1, h2, h3, hb, hie, ite_true, ite_false]

theorem go_null (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x6E)
    (he : literalEnd a (j + 1) [0x75, 0x6C, 0x6C] = e) (hie : i < e) :
    go a .value i t st = go a .after e (t.push (scalarEntry j e 4)) st := by
  subst hj he
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, hie]
  rfl

theorem go_true (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x74)
    (he : literalEnd a (j + 1) [0x72, 0x75, 0x65] = e) (hie : i < e) :
    go a .value i t st = go a .after e (t.push (scalarEntry j e 5)) st := by
  subst hj he
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, hie]
  rfl

theorem go_false (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x66)
    (he : literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65] = e) (hie : i < e) :
    go a .value i t st = go a .after e (t.push (scalarEntry j e 6)) st := by
  subst hj he
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, hie]
  rfl

theorem go_name {c : USize} (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x22)
    (hv : stringEnd a (j + 1) false = v) (he : (v / 2).toUSize = e) (hie : i < e) (hc : skipWs a e = c)
    (h' : c < a.usize) (hb' : a.uget c (lt_size h') = 0x3A) :
    go a .name i t st = go a .value (c + 1) (t.push (stringEntry j e v)) st := by
  subst hj hv he hc
  rw [go.eq_def]
  simp only [dite_eq_left h, hb, hie, dite_eq_left h', hb']
  rfl

theorem go_arrayNext {o : Nat} (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x2C) :
    go a .after i t (.array o st) = go a .value (j + 1) t (.array o st) := by
  subst hj
  rw [go.eq_def]
  simp only [dite_eq_left h, hb]
  rfl

theorem go_arrayClose {o : Nat} (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x5D) :
    go a .after i t (.array o st) = go a .after (j + 1) (setRest t o (t.size - o)) st := by
  subst hj
  rw [go.eq_def]
  simp only [dite_eq_left h, hb]
  rfl

theorem go_objectNext {o : Nat} (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x2C) :
    go a .after i t (.object o st) = go a .name (j + 1) t (.object o st) := by
  subst hj
  rw [go.eq_def]
  simp only [dite_eq_left h, hb]
  rfl

theorem go_objectClose {o : Nat} (hj : skipWs a i = j) (h : j < a.usize) (hb : a.uget j (lt_size h) = 0x7D) :
    go a .after i t (.object o st) = go a .after (j + 1) (setRest t o (t.size - o)) st := by
  subst hj
  rw [go.eq_def]
  simp only [dite_eq_left h, hb]
  rfl

theorem go_textEnd (h : ¬ skipWs a i < a.usize) : go a .after i t .nil = .complete t := by
  rw [go.eq_def]
  simp only [dite_eq_right h]


end

/-! ## What the final index holds -/

section
variable {t T : Array Nat} {st : Stack}

theorem kept_scalar {y : Nat} (hb : st.Below t.size) (hK : Kept (t.push y) T st) :
    entryAt T t.size = y ∧ t.size < T.size ∧ ∀ o, st.Has o → t.size < stopAt T o := by
  refine ⟨?_, by have := hK.size; simp at this; omega, fun o ho => by have := (hK.opened o ho).2; simp at this; omega⟩
  rw [hK.closed t.size (by simp) (fun e => by have := hb.lt e; omega), entryAt_push, ite_eq_left rfl]

theorem kept_open {y : Nat} {st' : Stack} (hK : Kept (t.push y) T st') (h1 : st'.Has t.size)
    (h2 : ∀ o, st.Has o → st'.Has o) :
    firstOf (entryAt T t.size) = firstOf y ∧ t.size < T.size ∧ ∀ o, st.Has o → t.size < stopAt T o := by
  refine ⟨?_, by have := hK.size; simp at this; omega, fun o ho => by have := (hK.opened o (h2 o ho)).2; simp at this; omega⟩
  rw [(hK.opened _ h1).1, entryAt_push, ite_eq_left rfl]

theorem kept_empty {y : Nat} (hb : st.Below t.size) (hK : Kept (setRest (t.push y) t.size ((t.push y).size - t.size)) T st) :
    kindAt T t.size = kindAt (t.push y) t.size ∧ stopAt T t.size = t.size + 1 ∧ t.size < T.size ∧
      ∀ o, st.Has o → t.size < stopAt T o := by
  have e := hK.closed t.size (by simp) (fun e => by have := hb.lt e; omega)
  refine ⟨?_, ?_, by have := hK.size; simp at this; omega, fun o ho => by have := (hK.opened o ho).2; simp at this; omega⟩
  · rw [kindAt, e, ← kindAt, kindAt_setRest]
  · rw [stopAt, e, ← stopAt, stopAt_setRest (by simp)]; simp

theorem kept_close {o : Nat} (hb : (Stack.array o st).Below t.size ∨ (Stack.object o st).Below t.size)
    (hK : Kept (setRest t o (t.size - o)) T st) : stopAt T o = t.size := by
  have ho : o < t.size ∧ st.Below o := by rcases hb with hb | hb <;> exact hb
  have e := hK.closed o (by simp; omega) (fun e => by have := ho.2.lt e; omega)
  rw [stopAt, e, ← stopAt, stopAt_setRest ho.1]; omega

end

/-! ## Ends -/

theorem later_lt {a : ByteArray} {s e i : USize} (hL : Later a s e) (hie : i < e) : s.toNat < e.toNat := by
  rcases hL with h | h
  · subst h; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · exact h.1

theorem string_end {a : ByteArray} {i j : USize} (hs : a.size < USize.size) (hj : j < a.usize)
    (hie : i < (stringEnd a (j + 1) false / 2).toUSize) :
    (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 ∧
      j.toNat ≤ (stringEnd a (j + 1) false / 2).toUSize.toNat ∧ stringEnd a (j + 1) false / 2 ≤ a.size := by
  have h1 := toNat_succ hj
  rcases stringEnd_le (a := a) (j + 1) false with h | h
  · rw [h] at hie; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · have e : (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 :=
      USize.toNat_ofNat_of_lt' (by omega)
    exact ⟨e, by omega, h.2⟩

/-! ## The bookkeeping of `direct` -/

section
variable {p : Nat} {st : Stack} {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {fr : Open}

theorem inner_after {p' : Nat} {y : Json} (hin : Inner .value p st ks vs g ag) : Inner .after p' st ks (vs.push y) g ag := by
  cases st with
  | nil => obtain ⟨_, rfl⟩ := hin; rfl
  | array => trivial
  | object => simpa [Inner] using hin

theorem enclosing_enter {sl : Nat} (hout : Outer st fr) (hin : Inner .value p st ks vs g ag) :
    Enclosing st (Open.enter (stackKind st) ks vs g ag sl fr) := by
  cases st with
  | nil => simp only [Outer] at hout; subst hout; trivial
  | array => exact hout
  | object => exact ⟨hin, hout⟩

theorem first_name {n k : Nat} {G g' : Names} {S sl sl' : Nat} {ag' : Bool} {vs' : Array Json}
    (hn : vs.size = n) (hok : NamesOk ag g ks n)
    (hx : (if n = 0 then (G, G.keys.size != 0, S, roomy k) else (g, ag, sl, vs)) = (g', ag', sl', vs')) :
    vs' = vs ∧ NamesOk ag' g' ks n ∧ namesOf ag' g' ks n = namesOf ag g ks n := by
  by_cases h0 : n = 0
  · simp only [h0, ite_true, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    subst h0
    have hk : ks = #[] := by
      unfold NamesOk at hok; split at hok
      · exact hok.2
      · exact Array.eq_empty_of_size_eq_zero hok
    have hv : vs = #[] := Array.eq_empty_of_size_eq_zero hn
    subst hk hv
    refine ⟨roomy_eq _, ?_, ?_⟩
    · unfold NamesOk; split <;> simp
    · unfold namesOf; split <;> split <;> simp
  · simp only [h0, ite_false, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨rfl, hok, rfl⟩

theorem names_agree {n : Nat} (hok : NamesOk true g ks n) (hn : n < g.keys.size) :
    NamesOk true g ks (n + 1) ∧ namesOf true g ks (n + 1) = (namesOf true g ks n).push (g.keys.getD n "") := by
  simp only [NamesOk, ite_true] at hok ⊢
  refine ⟨⟨hn, hok.2⟩, ?_⟩
  simp only [namesOf, ite_true, Array.getD_eq_getD_getElem?, getElem?_pos g.keys n hn, Option.getD_some]
  exact Array.extract_succ_right (by omega) hn

theorem names_other {n : Nat} {nm : String} {g' : Names} (hok : NamesOk ag g ks n) :
    NamesOk false g' ((namesOf ag g ks n).push nm) (n + 1) ∧
      namesOf false g' ((namesOf ag g ks n).push nm) (n + 1) = (namesOf ag g ks n).push nm := by
  refine ⟨?_, rfl⟩
  cases ag <;> simp [NamesOk, namesOf] at hok ⊢ <;> omega

theorem names_size {n : Nat} (hok : NamesOk ag g ks n) : (namesOf ag g ks n).size = n := by
  cases ag <;> simp [NamesOk, namesOf] at hok ⊢ <;> omega

/-- `mkObjLike` makes the object that `mkObject` makes. -/
theorem mkObject_of_mkObjLike {d : Doc} {entry stop : Nat} {g G : Names} {ks : Array String} {vs : Array Json} {x : Json}
    (hl : ks.size = vs.size) (h : mkObjLike (ruleOf d.options.repeatedNames) G ks vs = some x) :
    mkObject d entry stop g ks vs = .ok x := by
  unfold mkObjLike at h
  split at h
  · next he =>
    cases h
    have : G.keys = ks := beq_iff_eq.1 he
    subst this
    exact mkObject_guessed hl.symm
  · exact mkObject_of_mkObj hl h

theorem mkObject_close {d : Doc} {o q : Nat} {y : Json} {G : Names} (hok : NamesOk ag g ks vs.size)
    (hx : (if ag = true ∧ vs.size = g.keys.size then some (Json.obj g vs)
      else mkObjLike (ruleOf d.options.repeatedNames) G (namesOf ag g ks vs.size) vs) = some y) :
    ∀ guess, mkObject d o q guess (namesOf ag g ks vs.size) vs = .ok y := by
  intro guess
  split at hx
  · next h =>
    cases hx
    have : namesOf ag g ks vs.size = g.keys := by
      simp only [namesOf, h.1, ite_true, h.2]; exact Array.extract_size
    rw [this]; exact mkObject_guessed h.2
  · exact mkObject_of_mkObjLike (names_size hok) hx

end

theorem toNat_zero' : (0 : USize).toNat = 0 := toNat_kind (n := 0) (by decide)
theorem toNat_two : (2 : USize).toNat = 2 := toNat_kind (n := 2) (by decide)
theorem toNat_three : (3 : USize).toNat = 3 := toNat_kind (n := 3) (by decide)
theorem toNat_four : (4 : USize).toNat = 4 := toNat_kind (n := 4) (by decide)
theorem toNat_five : (5 : USize).toNat = 5 := toNat_kind (n := 5) (by decide)
theorem toNat_six : (6 : USize).toNat = 6 := toNat_kind (n := 6) (by decide)

/-! ## Step by step -/

/-- Where `direct` gives a tree, the indexer completes, and from where both are on, `buildFrom` gives the same tree from the
final index. -/
theorem direct_go {a : ByteArray} {rule : UInt8} {replace : Bool} {m : Mode} {i : USize} {kind : UInt8}
    {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {sl : Nat} {fr : Open} {room cap : Nat}
    {strings : Array String} {shared : Array Names} {out : Json} (hs : a.size < USize.size)
    (h : direct a rule replace m i kind ks vs g ag sl fr room cap strings shared = some out) :
    ∀ (t : Array Nat) (st : Stack), st.Below t.size → kind = stackKind st → Outer st fr → Inner m t.size st ks vs g ag →
      ∃ T, go a m i t st = .complete T ∧ ∀ d : Doc, d.bytes = a → d.packed = T →
        ruleOf d.options.repeatedNames = rule → d.replaces = replace → Goal d out m t.size st ks vs g ag fr := by
  fun_induction direct a rule replace m i kind ks vs g ag sl fr room cap strings shared
  all_goals try (simp at h; done)
  -- a string
  case case1 i kind ks vs g ag sl fr room cap strings shared j hj b hb v e hie y hy ih =>
    intro t st hbl hkd hout hin
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (stringEntry j e v)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_string rfl hj hb rfl rfl hie]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_scalar (by rw [k1]; decide) (by rw [k1]; exact scalar_string k2 k3 (by rw [hd, hrep, ← stringValueOf_eq _ _ _ _ rfl]; exact hy)) hp hstop hin hG
  -- an empty array
  case case4 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb k hk hb' ih =>
    intro t st hbl hkd hout hin
    have es : (setRest (t.push (openEntry j 2)) t.size ((t.push (openEntry j 2)).size - t.size)).size = t.size + 1 := by simp
    obtain ⟨T, hgo, hG⟩ := ih h (setRest (t.push (openEntry j 2)) t.size ((t.push (openEntry j 2)).size - t.size)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨k1, k2, hp, hstop⟩ := kept_empty hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_arrayEmpty rfl hj hb rfl hk hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    rw [es] at hG
    exact goal_empty (isObject := false) (by rw [k1, kindAt_openEntry _ (by rw [toNat_two]; decide), toNat_two]; rfl) k2 hp
      hstop hin hG
  -- an array
  case case5 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb k hk hb' ih =>
    intro t st hbl hkd hout hin
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (openEntry j 2)) (Stack.array t.size st)
      (show (Stack.array t.size st).Below (t.push (openEntry j 2)).size from ⟨by simp, hbl⟩) rfl
      (by rw [hkd]; exact enclosing_enter hout hin) trivial
    obtain ⟨k1, hp, hstop⟩ := kept_open (st := st) (go_kept (show (Stack.array t.size st).Below (t.push (openEntry j 2)).size from ⟨by simp, hbl⟩) hgo)
      (Or.inl rfl) (fun o ho => Or.inr ho)
    refine ⟨T, by rw [go_arrayOpen rfl hj hb rfl hk hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push, roomy_eq, hkd] at hG
    exact goal_open (isObject := false) (by rw [decode_open k1 (by rw [toNat_two]; decide), toNat_two]; rfl) hp hstop hin sl hG
  -- an empty object
  case case7 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb k hk hb' ih =>
    intro t st hbl hkd hout hin
    have es : (setRest (t.push (openEntry j 3)) t.size ((t.push (openEntry j 3)).size - t.size)).size = t.size + 1 := by simp
    obtain ⟨T, hgo, hG⟩ := ih h (setRest (t.push (openEntry j 3)) t.size ((t.push (openEntry j 3)).size - t.size)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨k1, k2, hp, hstop⟩ := kept_empty hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_objectEmpty rfl hj hb rfl hk hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    rw [es] at hG
    exact goal_empty (isObject := true) (by rw [k1, kindAt_openEntry _ (by rw [toNat_three]; decide), toNat_three]; rfl) k2 hp
      hstop hin hG
  -- an object
  case case8 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb k hk hb' ih =>
    intro t st hbl hkd hout hin
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (openEntry j 3)) (Stack.object t.size st)
      (show (Stack.object t.size st).Below (t.push (openEntry j 3)).size from ⟨by simp, hbl⟩) rfl
      (by rw [hkd]; exact enclosing_enter hout hin) (by simp [Inner, NamesOk])
    obtain ⟨k1, hp, hstop⟩ := kept_open (st := st) (go_kept (show (Stack.object t.size st).Below (t.push (openEntry j 3)).size from ⟨by simp, hbl⟩) hgo)
      (Or.inl rfl) (fun o ho => Or.inr ho)
    refine ⟨T, by rw [go_objectOpen rfl hj hb rfl hk hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push, hkd] at hG
    exact goal_open (isObject := true) (by rw [decode_open k1 (by rw [toNat_three]; decide), toNat_three]; rfl) hp hstop hin sl hG
  -- a number
  case case10 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb e hie ih =>
    intro t st hbl hkd hout hin
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (if b = 0x2D then j + 1 else j).toNat < e.toNat := later_lt (later_integerEnd _) hie
      have h2 := toNat_succ hj
      split at h1 <;> omega
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (scalarEntry j e 0)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_number rfl hj hb1 hb2 hb3 hb rfl hie]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_scalar hT (by rw [toNat_zero']; decide) hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    refine goal_scalar (by rw [k1, toNat_zero']; decide) ?_ hp hstop hin hG
    rw [k1, toNat_zero']
    have := scalar_number (d := d) (p := t.size) k2 k3
    rwa [hd] at this
  -- null
  case case12 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb e hie ih =>
    intro t st hbl hkd hout hin
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (scalarEntry j e 4)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_null rfl hj hb rfl hie]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_scalar hT (by rw [toNat_four]; decide) hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_scalar (by rw [k1, toNat_four]; decide) (by rw [k1, toNat_four]; exact scalar_null) hp hstop hin hG
  -- true
  case case14 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb5 hb e hie ih =>
    intro t st hbl hkd hout hin
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (scalarEntry j e 5)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_true rfl hj hb rfl hie]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_scalar hT (by rw [toNat_five]; decide) hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_scalar (by rw [k1, toNat_five]; decide) (by rw [k1, toNat_five]; exact scalar_true) hp hstop hin hG
  -- false
  case case16 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb5 hb6 hb e hie ih =>
    intro t st hbl hkd hout hin
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (scalarEntry j e 6)) st (hbl.mono (by simp)) hkd hout (inner_after hin)
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_false rfl hj hb rfl hie]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_scalar hT (by rw [toNat_six]; decide) hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_scalar (by rw [k1, toNat_six]; decide) (by rw [k1, toNat_six]; exact scalar_false) hp hstop hin hG
  -- a name that is expected
  case case19 i kind ks vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨rfl, hn, hsi⟩ := hag
    obtain ⟨hok', hN⟩ := names_agree hok hn
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (stringEntry j e v)) (.object o st') (hbl.mono (by simp)) hkd hout hok'
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_name rfl hj hb rfl rfl hie rfl hc hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_name hp (hstop o (Or.inl rfl))
      (by rw [k2, k3, toUSize_succ, hd, hrep]; exact string?_of_stringIs hsi hva hs) (by rw [k3, hd]; exact hva)
      (hN.trans (congrArg (fun x => Array.push x _) hnames)) hG
  -- a name read lately
  case case20 i kind ks0 vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ks strings'
      old hold ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨hok', hN⟩ := names_other (g' := g) (nm := old) hok
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (stringEntry j e v)) (.object o st') (hbl.mono (by simp)) hkd hout hok'
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_name rfl hj hb rfl rfl hie rfl hc hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_name hp (hstop o (Or.inl rfl))
      (by rw [k2, k3, toUSize_succ, hd, hrep]; exact string?_of_stringIs hold hva hs) (by rw [k3, hd]; exact hva)
      (hN.trans (congrArg (fun x => Array.push x _) hnames)) hG
  -- a new name
  case case21 i kind ks0 vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ks strings'
      old hold nm hnm ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨hok', hN⟩ := names_other (g' := g) (nm := nm) hok
    obtain ⟨T, hgo, hG⟩ := ih h (t.push (stringEntry j e v)) (.object o st') (hbl.mono (by simp)) hkd hout hok'
    obtain ⟨hT, hp, hstop⟩ := kept_scalar hbl (go_kept (hbl.mono (by simp)) hgo)
    refine ⟨T, by rw [go_name rfl hj hb rfl rfl hie rfl hc hb']; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hG := hG d hd rfl hr hrep
    simp only [Array.size_push] at hG
    exact goal_name hp (hstop o (Or.inl rfl))
      (by rw [k2, k3, toUSize_succ, hd, hrep, ← scanned?_eq _ _ _ _ rfl]; exact hnm) (by rw [k3, hd]; exact hva)
      (hN.trans (congrArg (fun x => Array.push x _) hnames)) hG
  -- the next element
  case case27 i ks vs g ag sl fr room cap strings shared j hj b hb ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    obtain ⟨T, hgo, hG⟩ := ih h t (.array o st') hbl rfl hout trivial
    exact ⟨T, by rw [go_arrayNext rfl hj hb]; exact hgo, fun d hd hdT hr hrep => hG d hd hdT hr hrep⟩
  -- the next member
  case case32 i ks vs g ag sl fr room cap strings shared j hj b hb hne ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    obtain ⟨T, hgo, hG⟩ := ih h t (.object o st') hbl rfl hout hin
    exact ⟨T, by rw [go_objectNext rfl hj hb]; exact hgo, fun d hd hdT hr hrep => hG d hd hdT hr hrep⟩
  -- an array ends, at the top
  case case28 i ks vs g ag sl room cap strings shared j hj b hb1 hb x ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | array => exact hout.elim
    | object => exact hout.elim
    | nil =>
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) .nil trivial rfl rfl (by simp [Inner])
    have he := kept_close (.inl hbl) (go_kept trivial hgo)
    refine ⟨T, by rw [go_arrayClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeArray he (fun strings shared => putBack_nil hG strings shared)
  -- an array ends, in an array
  case case29 i ks vs g ag sl room cap strings shared j hj b hb1 hb x pvs r ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | nil => exact hout.elim
    | object => exact hout.elim
    | array o' st'' =>
    have hb2 : (Stack.array o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) (.array o' st'') hb2 rfl hout trivial
    have he := kept_close (.inl hbl) (go_kept hb2 hgo)
    refine ⟨T, by rw [go_arrayClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeArray he (fun strings shared => putBack_arr hG strings shared)
  -- an array ends, in an object
  case case30 i ks vs g ag sl room cap strings shared j hj b hb1 hb x pks pvs pg pa ps r ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | nil => exact hout.elim
    | array => exact hout.elim
    | object o' st'' =>
    have hb2 : (Stack.object o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) (.object o' st'') hb2 rfl hout.2 (by simpa [Inner] using hout.1)
    have he := kept_close (.inl hbl) (go_kept hb2 hgo)
    refine ⟨T, by rw [go_arrayClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeArray he (fun strings shared => putBack_obj hG strings shared)
  -- an object ends, at the top
  case case33 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared hne ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | array => exact hout.elim
    | object => exact hout.elim
    | nil =>
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) .nil trivial rfl rfl (by simp [Inner])
    have he := kept_close (.inr hbl) (go_kept trivial hgo)
    refine ⟨T, by rw [go_objectClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeObject he (mkObject_close hin (by rw [hr]; exact hy)) (fun strings shared => putBack_nil hG strings shared)
  -- an object ends, in an array
  case case34 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared pvs r hne ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | nil => exact hout.elim
    | object => exact hout.elim
    | array o' st'' =>
    have hb2 : (Stack.array o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) (.array o' st'') hb2 rfl hout trivial
    have he := kept_close (.inr hbl) (go_kept hb2 hgo)
    refine ⟨T, by rw [go_objectClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeObject he (mkObject_close hin (by rw [hr]; exact hy)) (fun strings shared => putBack_arr hG strings shared)
  -- an object ends, in an object
  case case35 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared pks pvs pg pa ps r hne ih =>
    intro t st hbl hkd hout hin
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | nil => exact hout.elim
    | array => exact hout.elim
    | object o' st'' =>
    have hb2 : (Stack.object o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    obtain ⟨T, hgo, hG⟩ := ih h (setRest t o (t.size - o)) (.object o' st'') hb2 rfl hout.2 (by simpa [Inner] using hout.1)
    have he := kept_close (.inr hbl) (go_kept hb2 hgo)
    refine ⟨T, by rw [go_objectClose rfl hj hb]; exact hgo, fun d hd hdT hr hrep => ?_⟩
    subst hdT
    have hG := hG d hd rfl hr hrep
    simp only [size_setRest] at hG
    exact goal_closeObject he (mkObject_close hin (by rw [hr]; exact hy)) (fun strings shared => putBack_obj hG strings shared)
  -- the end of the text
  case case39 i ks vs g ag sl fr room cap strings shared j hj =>
    intro t st hbl hkd hout hin
    cases st with
    | array => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | nil => exact ⟨t, go_textEnd hj, fun d hd hdT hr hrep => h⟩


/-! ## The whole text -/

/-- Where `direct` gives a tree, it is the tree that `Json.parseBytes` gives. -/
theorem parseBytes_of_directOf {a : ByteArray} {o : ReadOptions} {j : Json} (hf : directFits a o = true)
    (h : directOf a o = some j) : Json.parseBytes a o = .ok j := by
  simp only [directFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨hl, hls⟩, hrn⟩, hbom⟩, hs⟩ := hf
  obtain ⟨T, hgo, hG⟩ := direct_go hs h (Array.mkEmpty (reserved a.size)) .nil trivial rfl rfl (by simp [Inner])
  have hidx : indexText a = .complete T := by rw [indexText, hgo]; simp
  have hobj : objection? a o T = none := by
    simp [objection?, overLimit?, hl, earlier, hls, hrn]
  have hparse : Doc.parseBytes a o = .ok ⟨a, T, o, 0, 0, hs, by rw [Internal.index, hidx]⟩ := by
    rw [Doc.parseBytes, hbom]
    simp only [Bool.false_eq_true, ite_false]
    unfold Doc.parseFrom
    rw [hl]
    show Doc.parseFrom.go a o 0 = _
    unfold Doc.parseFrom.go
    rw [dite_eq_left hs]
    split
    · next heq => rw [hidx] at heq; cases heq
    · next t heq =>
      rw [hidx] at heq; cases heq
      rw [hobj]
  rw [Json.parseBytes, hparse]
  simp only
  rw [hG _ rfl rfl rfl rfl]

end JsonLib.Internal
