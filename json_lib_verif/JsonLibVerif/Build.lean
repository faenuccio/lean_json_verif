/-
# The tree of a node

`Doc.Node.Says.toJson`: `toJson` returns a tree exactly if the policy that belongs to the options
(`ReadOptions.policy`) gives a value to what the node says, and then the tree is this value. The proof goes through
the index entry by entry, as `buildFrom` does.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Ordered

public section

namespace JsonLib

open JsonSpec

namespace Internal

/-! ## Equivalent lists -/

/-- The values are equivalent one by one. -/
inductive AllEquiv : List Value → List Value → Prop
  | nil : AllEquiv [] []
  | cons {v w vs ws} : Value.Equiv v w → AllEquiv vs ws → AllEquiv (v :: vs) (w :: ws)

theorem AllEquiv.length {vs ws : List Value} (h : AllEquiv vs ws) : vs.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem AllEquiv.array {vs ws : List Value} (h : AllEquiv vs ws) : Value.Equiv (.array vs) (.array ws) := by
  refine .array h.length ?_
  induction h with
  | nil => intro i hi; simp at hi
  | cons h _ ih =>
    rintro (_ | i) hi hi'
    · exact h
    · exact ih i _ _

/-- The same names in the same order, with equivalent values. -/
inductive MembersEquiv : List (List Char × Value) → List (List Char × Value) → Prop
  | nil : MembersEquiv [] []
  | cons {k v w vs ws} : Value.Equiv v w → MembersEquiv vs ws → MembersEquiv ((k, v) :: vs) ((k, w) :: ws)

theorem MembersEquiv.names {ms ms' : List (List Char × Value)} (h : MembersEquiv ms ms') :
    JsonSpec.names ms = JsonSpec.names ms' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem MembersEquiv.append {a b a' b' : List (List Char × Value)} (h : MembersEquiv a b)
    (h' : MembersEquiv a' b') : MembersEquiv (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem MembersEquiv.reverse {a b : List (List Char × Value)} (h : MembersEquiv a b) :
    MembersEquiv a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.append (.cons h .nil)

theorem MembersEquiv.lookup {a b : List (List Char × Value)} (h : MembersEquiv a b) (k : List Char) :
    (Value.lookup a k = none ∧ Value.lookup b k = none) ∨
      ∃ v w, Value.lookup a k = some v ∧ Value.lookup b k = some w ∧ Value.Equiv v w := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons k' v w _ _ h _ ih =>
    rw [Value.lookup_cons, Value.lookup_cons]
    by_cases e : k' = k
    · simp only [e, ite_true]; exact .inr ⟨_, _, rfl, rfl, h⟩
    · simp only [e, ite_false]; exact ih

theorem object_equiv {a b : List (List Char × Value)} (h : ∀ k,
    (Value.lookup a k = none ∧ Value.lookup b k = none) ∨
      ∃ v w, Value.lookup a k = some v ∧ Value.lookup b k = some w ∧ Value.Equiv v w) :
    Value.Equiv (.object a) (.object b) := by
  refine .object (fun k => ?_) fun k v v' e e' => ?_
  · rcases h k with ⟨h, h'⟩ | ⟨_, _, h, h', _⟩ <;> simp [h, h']
  · rcases h k with ⟨h, h'⟩ | ⟨_, _, h, h', hv⟩
    · rw [e] at h; cases h
    · rw [e] at h; rw [e'] at h'; cases h; cases h'; exact hv

/-! ## One object -/

theorem zip_member (ks : List String) (vs : List Json) :
    (ks.map String.toList).zip (vs.map Json.value) = (ks.zip vs).map member := by
  rw [List.zip_map]; rfl

variable {d : Doc}

/-- The error of `mkObject`, for the object at entry `p`. -/
@[expose] def repeatedError (d : Doc) (p stop : Nat) : d.Error :=
  let k : d.Node := Internal.node d ((repeatedName? d.bytes d.replaces d.index (p + 2) stop {}).getD p)
  ⟨k, .repeatedName (k.str?.toOption.getD "")⟩

/-- The errors of `toJson`: at the entry of a string or name with a lone surrogate that is not to be replaced, or of the
name that `repeatedName?` finds in an object with names that are not distinct. `b` is 0 if the node that is read has an
even entry, as all nodes of a document have. -/
inductive TreeError (d : Doc) (b : Nat) : d.Error → Prop
  | lone {T : List Char} {p : Nat} {us : List UInt16} (hT : d.HasText T) (hp : p % 2 = b) (h : StringIn T d.index p us)
      (hn : charsOf d.replaces us = none) : TreeError d b ⟨Internal.node d p, .loneSurrogate⟩
  | repeated {T : List Char} {p : Nat} {ms : List (List UInt16 × Content)} {ks : List (List Char)} (hT : d.HasText T)
      (hp : p % 2 = b) (h : EntryAt T d.index p (.object ms))
      (ho : d.options.repeatedNames ≠ .keepFirst ∧ d.options.repeatedNames ≠ .keepLast)
      (hk : ms.map (fun m => charsOf d.replaces m.1) = ks.map some) (hn : ¬ ks.Nodup) :
      TreeError d b (repeatedError d p (numAt d.index (p + 1)))

/-- `mkObject` treats repeated names as the policy does. -/
theorem mkObject_spec (entry stop : Nat) (guess : Names) {ks : Array String} {vs : Array Json}
    (hl : ks.size = vs.size) {ms : List (List Char × Value)} (h : MembersEquiv ms ((ks.toList.zip vs.toList).map member)) :
    (∃ ms' j, d.options.policy.repeatedNames.apply ms = some ms' ∧ mkObject d entry stop guess ks vs = .ok j ∧
      Value.Equiv (.object ms') j.value ∧ ∀ cs, MadeOf d.options.policy cs (ks.toList.zip vs.toList) → Ordered d.options.policy (.object cs) j) ∨
    (d.options.policy.repeatedNames.apply ms = none ∧ mkObject d entry stop guess ks vs = .error (repeatedError d entry stop) ∧
      (d.options.repeatedNames ≠ .keepFirst ∧ d.options.repeatedNames ≠ .keepLast) ∧ ¬ (names ms).Nodup) := by
  have hn : names ms = ks.toList.map String.toList := by
    rw [h.names, names_member, List.map_fst_zip (by simp [hl])]
  have hnd : (names ms).Nodup ↔ ks.toList.Nodup := by rw [hn, nodup_toList]
  -- what is kept, if the names are distinct: everything
  have kept : ∀ r : JsonSpec.RepeatedNames, (names ms).Nodup → r.apply ms = some ms := by
    intro r hd
    cases r with
    | reject => exact ite_eq_left hd
    | keepFirst => exact congrArg some (Value.selectFirst_eq_self hd)
    | keepLast => exact congrArg some (Value.selectLast_eq_self hd)
  unfold mkObject
  rcases Names.ofKeysLike?_eq guess ks with ⟨n, e, hk, hd⟩ | ⟨e, hd⟩
  · rw [e]
    refine .inl ⟨ms, _, kept _ (hnd.2 hd), rfl, ?_, fun cs h => h.object hl (.inl ⟨hk, rfl⟩)⟩
    rw [Json.value_obj, hk, zip_member]
    exact object_equiv h.lookup
  · rw [e]
    have select : ∀ (last : Bool) (ms' : List (List Char × Value)),
        (∀ k, Value.lookup ms' k = Value.lookup (if last then ms.reverse else ms) k) →
        ∃ j : Json, (match Names.ofKeys? (selectMembers last ks vs).1 with
          | some names => Except.ok (Json.obj names (selectMembers last ks vs).2)
          | none => Except.ok (ε := d.Error) Json.null) = .ok j ∧ Value.Equiv (.object ms') j.value ∧
          (last = decide (d.options.policy.repeatedNames = .keepLast) →
            ∀ cs, MadeOf d.options.policy cs (ks.toList.zip vs.toList) → Ordered d.options.policy (.object cs) j) := by
      intro last ms' hm
      obtain ⟨h1, h2⟩ := selectMembers_spec last (ks := ks) (vs := vs)
      rcases Names.ofKeys?_eq (selectMembers last ks vs).1 with ⟨n, e, hk, _⟩ | ⟨_, e⟩
      · rw [e]
        refine ⟨_, rfl, ?_, fun e cs h => h.object hl (.inr ⟨e ▸ hk, e ▸ rfl⟩)⟩
        rw [Json.value_obj, hk]
        refine object_equiv fun k => ?_
        rw [hm, h2]
        cases last
        · exact h.lookup k
        · exact h.reverse.lookup k
      · exact absurd h1 e
    cases ho : d.options.repeatedNames with
    | keepLast =>
      obtain ⟨j, hj, hv, hc⟩ := select true (selectLast ms) (Value.lookup_selectLast ms)
      exact .inl ⟨selectLast ms, j, by simp [ReadOptions.policy, ho, JsonSpec.RepeatedNames.apply], hj, hv, hc (by simp [ReadOptions.policy, ho])⟩
    | keepFirst =>
      obtain ⟨j, hj, hv, hc⟩ := select false (selectFirst ms) (Value.lookup_selectFirst ms)
      exact .inl ⟨selectFirst ms, j, by simp [ReadOptions.policy, ho, JsonSpec.RepeatedNames.apply], hj, hv, hc (by simp [ReadOptions.policy, ho])⟩
    | reject | keepAll =>
      refine .inr ⟨?_, rfl, by simp, fun h => hd (hnd.1 h)⟩
      simp only [ReadOptions.policy, ho, JsonSpec.RepeatedNames.apply]
      exact ite_eq_right fun h => hd (hnd.1 h)

/-! ## The steps of `buildFrom` -/

/-- The value at entry `q`, and what comes after it. -/
@[expose] def valueStep (d : Doc) (q : Nat) (isObject : Bool) (entry stop : Nat) (names : Array String)
    (values : Array Json) (rest : Frames) (strings : Array String) (shared : Array Names) : Except d.Error Json :=
  let k := numAt d.index q % 8
  if k = kArray ∨ k = kObject then
    buildFrom d (q + 2) (k == kObject) q (numAt d.index (q + 1)) #[] #[]
      (.cons isObject entry stop names values rest) strings shared
  else match scalar d q k with
    | .ok v => buildFrom d (q + 2) isObject entry stop names (values.push v) rest strings shared
    | .error e => .error e

/-- A finished array or object is put into the one around it. -/
@[expose] def putBack (d : Doc) (p : Nat) (v : Json) (rest : Frames) (strings : Array String)
    (shared : Array Names) : Except d.Error Json :=
  match rest with
  | .nil => .ok v
  | .cons o e s ks vs r => buildFrom d p o e s ks (vs.push v) r strings shared

variable {p q entry stop : Nat} {names : Array String} {values : Array Json} {rest : Frames}
  {strings : Array String} {shared : Array Names} {isObject : Bool} {b : Nat}

theorem buildFrom_element (h : p < stop) (h' : p < d.index.size) :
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

/-- The name of a member is the one that the text denotes, whatever names have been read before. -/
theorem buildFrom_member {T : List Char} (hT : d.HasText T) {us : List UInt16} (hn : StringIn T d.index p us)
    (hp : p % 2 = b) (h : p < stop) (h' : p < d.index.size) :
    (∃ (s : String) (strings' : Array String), d.options.policy.loneSurrogates.apply us = some s.toList ∧
      buildFrom d p true entry stop names values rest strings shared =
        valueStep d (p + 2) true entry stop (names.push s) values rest strings' shared) ∨
    (d.options.policy.loneSurrogates.apply us = none ∧
      ∃ e, buildFrom d p true entry stop names values rest strings shared = .error e ∧ TreeError d b e) := by
  have hc : d.options.policy.loneSurrogates.apply us = charsOf d.replaces us := rfl
  rw [buildFrom.eq_def, dite_eq_left ⟨h, h'⟩, hc]
  simp only [ite_true]
  generalize Cache.slot d.bytes _ _ = slot
  split
  · next hs =>
    exact .inl ⟨_, _, (stringIs_iff hn d.small hT).1 hs, rfl⟩
  · rw [string?_eq hn d.small hT]
    cases hs : charsOf d.replaces us with
    | none => exact .inr ⟨rfl, _, rfl, .lone hT hp hn hs⟩
    | some cs => exact .inl ⟨String.ofList cs, _, by rw [String.toList_ofList], rfl⟩

/-! ## The whole value -/

/-- The result `r` of reading something that says `c`: either a tree `j` for its value under the policy,
with the rest of the work `next`, or an error. -/
@[expose] def Reads (d : Doc) (b : Nat) (c : Content) (r : Except d.Error Json)
    (next : Json → Array String → Array Names → Except d.Error Json) : Prop :=
  (∃ v j strings shared, c.value? d.options.policy = some v ∧ (Value.Equiv v j.value ∧ Ordered d.options.policy c j) ∧
      r = next j strings shared) ∨
    (c.value? d.options.policy = none ∧ ∃ e, r = .error e ∧ TreeError d b e)

/-- The entries of at most `n` numbers are read as they should be. -/
private def ReadsBelow (d : Doc) (b : Nat) (T : List Char) (n : Nat) : Prop :=
  ∀ {q : Nat} {es : List Nat} {c : Content}, es.length ≤ n → q % 2 = b → Entry T q es c → es <+: d.index.toList.drop q →
    ∀ (isObject : Bool) (entry stop : Nat) (names : Array String) (values : Array Json) (rest : Frames)
      (strings : Array String) (shared : Array Names),
      Reads d b c (valueStep d q isObject entry stop names values rest strings shared)
        fun j strings' shared' =>
          buildFrom d (q + es.length) isObject entry stop names (values.push j) rest strings' shared'

private theorem reads_elements {T : List Char} {n : Nat} (H : ReadsBelow d b T n) :
    ∀ {cs : List Content} {p : Nat} {es : List Nat}, es.length ≤ n → p % 2 = b → Elements T p es cs →
    es <+: d.index.toList.drop p →
    ∀ (entry stop : Nat) (names : Array String) (values : Array Json) (rest : Frames) (strings : Array String)
      (shared : Array Names), stop = p + es.length →
      (∃ (ws : List Value) (js : List Json) (strings' : Array String) (shared' : Array Names), Content.values? d.options.policy cs = some ws ∧ AllEquiv ws (js.map Json.value) ∧
        (cs.length = js.length ∧ ∀ i (h : i < cs.length) (h' : i < js.length), Ordered d.options.policy cs[i] js[i]) ∧
        buildFrom d p false entry stop names values rest strings shared =
          buildFrom d stop false entry stop names (values ++ js.toArray) rest strings' shared') ∨
      (Content.values? d.options.policy cs = none ∧
        ∃ e, buildFrom d p false entry stop names values rest strings shared = .error e ∧ TreeError d b e) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ _ h _ entry stop names values rest strings shared hs
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · cases hs
      exact .inl ⟨[], [], strings, shared, rfl, .nil, ⟨rfl, fun i h => (nomatch h)⟩, by simp⟩
    · cases e
  | cons c cs ih =>
    intro p es hn hp2 h hl entry stop names values rest strings shared hs
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    rw [List.length_append] at hn hs
    have hl1 := (List.prefix_append e r).trans hl
    have := h1.two_le
    have hp := (numAt_prefix hl1 (i := 0) (by omega)).1
    rw [buildFrom_element (by omega) (show p < _ from hp), Content.values?]
    have he := h1.even
    rcases H (by omega) hp2 h1 hl1 false entry stop names values rest strings shared with
      ⟨v, j, s1, n1, h3, h4, h5⟩ | ⟨h3, h4⟩
    · rw [h3, h5]
      rcases ih (by omega) (by omega) h2 (prefix_tail hl) entry stop names (values.push j) rest s1 n1 (by omega) with
        ⟨ws, js, s2, n2, h6, h7, ⟨hlen, h9⟩, h8⟩ | ⟨h6, h7⟩
      · rw [h6]
        refine .inl ⟨v :: ws, j :: js, s2, n2, rfl, .cons h4.1 h7, ⟨by simp [hlen], fun i hi hi' => ?_⟩, h8.trans (by simp)⟩
        cases i with
        | zero => exact h4.2
        | succ i => exact h9 i (by simpa using hi) (by simpa using hi')
      · rw [h6]; exact .inr ⟨rfl, h7⟩
    · rw [h3]; exact .inr ⟨rfl, h4⟩

private theorem reads_members {T : List Char} (hT : d.HasText T) {n : Nat} (H : ReadsBelow d b T n) :
    ∀ {cs : List (List UInt16 × Content)} {p : Nat} {es : List Nat}, es.length ≤ n → p % 2 = b → Members T p es cs →
    es <+: d.index.toList.drop p →
    ∀ (entry stop : Nat) (names : Array String) (values : Array Json) (rest : Frames) (strings : Array String)
      (shared : Array Names), stop = p + es.length →
      (∃ (ws : List (List Char × Value)) (ks : List String) (js : List Json) (strings' : Array String)
          (shared' : Array Names), Content.members? d.options.policy cs = some ws ∧ ks.length = js.length ∧
        MembersEquiv ws ((ks.zip js).map member) ∧ MadeOf d.options.policy cs (ks.zip js) ∧
        buildFrom d p true entry stop names values rest strings shared =
          buildFrom d stop true entry stop (names ++ ks.toArray) (values ++ js.toArray) rest strings' shared') ∨
      (Content.members? d.options.policy cs = none ∧
        ∃ e, buildFrom d p true entry stop names values rest strings shared = .error e ∧ TreeError d b e) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ _ h _ entry stop names values rest strings shared hs
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · cases hs
      exact .inl ⟨[], [], [], strings, shared, rfl, rfl, .nil, .nil, by simp⟩
    · cases e
  | cons c cs ih =>
    intro p es hn hp2 h hl entry stop names values rest strings shared hs
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    simp only [List.length_cons, List.length_append] at hn hs
    have hl1 : e ++ r <+: d.index.toList.drop (p + 2) := prefix_tail (l := [k₁, k₂]) hl
    have hl2 := (List.prefix_append e r).trans hl1
    have hp := numAt_prefix hl (i := 0) (by simp)
    have hp' := numAt_prefix hl (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at hp hp'
    have hk : StringIn T d.index p k := by rw [StringIn, hp.2, hp'.2]; exact hk
    rw [Content.members?]
    rcases buildFrom_member (entry := entry) (stop := stop) (names := names) (values := values) (rest := rest)
      (strings := strings) (shared := shared) hT hk hp2 (by omega) hp.1 with ⟨s, s0, h3, h4⟩ | ⟨h3, h4⟩
    · have h0 := h3
      rw [h3, h4]
      have he := h1.even
      rcases H (by omega) (by omega) h1 hl2 true entry stop (names.push s) values rest s0 shared with
        ⟨v, j, s1, n1, h3, h4, h5⟩ | ⟨h3, h4⟩
      · rw [h3, h5]
        rcases ih (by omega) (by omega) h2 (prefix_tail hl1) entry stop (names.push s) (values.push j) rest s1 n1 (by omega) with
          ⟨ws, ks, js, s2, n2, h6, hlen, h7, h9, h8⟩ | ⟨h6, h7⟩
        · rw [h6]
          exact .inl ⟨(s.toList, v) :: ws, s :: ks, j :: js, s2, n2, rfl, by simp [hlen], .cons h4.1 h7, .cons h0 h4.2 h9, h8.trans (by simp)⟩
        · rw [h6]; exact .inr ⟨rfl, h7⟩
      · rw [h3]; exact .inr ⟨rfl, h4⟩
    · rw [h3]; exact .inr ⟨rfl, h4⟩

private theorem members_names : ∀ {ms : List (List UInt16 × Content)} {ws : List (List Char × Value)},
    Content.members? d.options.policy ms = some ws → ms.map (fun m => charsOf d.replaces m.1) = (JsonSpec.names ws).map some
  | [], ws, h => by cases h; rfl
  | (k, c) :: ms, ws, h => by
    have hc : d.options.policy.loneSurrogates.apply k = charsOf d.replaces k := rfl
    rw [Content.members?, hc] at h
    split at h
    · next h1 _ h3 =>
      cases h
      rw [List.map_cons, h1, members_names h3]; rfl
    · cases h

/-- An array or object is read, up to `putBack`. -/
private theorem reads_container {T : List Char} (hT : d.HasText T) {n : Nat} (H : ReadsBelow d b T n) {q : Nat}
    {es : List Nat} {c : Content} (hn : es.length ≤ n + 1) (hq : q % 2 = b) (h : Entry T q es c) (hl : es <+: d.index.toList.drop q)
    (hc : codeOf c = kArray ∨ codeOf c = kObject) (rest : Frames) (strings : Array String) (shared : Array Names) :
    Reads d b c (buildFrom d (q + 2) (codeOf c == kObject) q (numAt d.index (q + 1)) #[] #[]
      rest strings shared) fun j strings' shared' => putBack d (q + es.length) j rest strings' shared' := by
  have h1 := (numAt_prefix hl (i := 1) (by have := h.two_le; omega)).2
  cases c with
  | array cs =>
    obtain ⟨k, r, rfl, h2⟩ := h.array_inv
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    simp only [List.length_cons] at hn
    have e : q + (k :: (q + 2 + r.length) :: r).length = q + 2 + r.length := by simp only [List.length_cons]; omega
    rw [h1, e]
    unfold Reads
    rw [Content.value?]
    rcases reads_elements H (by omega) (by omega) h2 (prefix_tail (l := [k, _]) hl) q (q + 2 + r.length) #[] #[] rest strings
      shared rfl with ⟨ws, js, s, n, h3, h4, ⟨hlen, h6⟩, h5⟩ | ⟨h3, h4⟩
    · refine .inl ⟨.array ws, .arr js.toArray, s, n, by rw [h3]; rfl, ⟨?_, .array (by simpa using hlen) fun i h h' => h6 i h (by simpa using h')⟩, ?_⟩
      · rw [Json.value_arr]; exact h4.array
      · rw [show (codeOf (.array cs) == kObject) = false from rfl, h5, buildFrom_array_end]; simp
    · exact .inr ⟨by rw [h3]; rfl, h4⟩
  | object cs =>
    have hE : EntryAt T d.index q (.object cs) := ⟨es, hl, h⟩
    obtain ⟨k, r, rfl, h2⟩ := h.object_inv
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    simp only [List.length_cons] at hn
    have e : q + (k :: (q + 2 + r.length) :: r).length = q + 2 + r.length := by simp only [List.length_cons]; omega
    rw [h1, e]
    unfold Reads
    rw [Content.value?]
    rcases reads_members hT H (by omega) (by omega) h2 (prefix_tail (l := [k, _]) hl) q (q + 2 + r.length) #[] #[] rest strings
      shared rfl with ⟨ws, ks, js, s, n, h3, hlen, h4, h11, h5⟩ | ⟨h3, h4⟩
    · rw [h3, show (codeOf (.object cs) == kObject) = true from rfl, h5]
      obtain ⟨guess, n', h6⟩ := buildFrom_object_end (d := d) (stop := q + 2 + r.length) (entry := q)
        (names := #[] ++ ks.toArray) (values := #[] ++ js.toArray) (rest := rest) (strings := s) (shared := n)
      rw [h6]
      rcases mkObject_spec (d := d) q (q + 2 + r.length) guess (ks := #[] ++ ks.toArray) (vs := #[] ++ js.toArray)
        (by simp [hlen]) (by simpa using h4) with ⟨ms', j, h7, h8, h9, h10⟩ | ⟨h7, h8, h9, h10⟩
      · rw [h8]; exact .inl ⟨.object ms', j, s, n' j, by simp [h7], ⟨h9, h10 cs (by simpa using h11)⟩, rfl⟩
      · rw [h8]
        refine .inr ⟨by simp [h7], _, rfl, ?_⟩
        rw [← h1]
        exact .repeated hT hq hE h9 (members_names h3) h10
    · exact .inr ⟨by rw [h3]; rfl, h4⟩
  | bool b => cases b <;> rcases hc with h | h <;> cases h
  | null | number | string => rcases hc with h | h <;> cases h

/-! ## Values that occur often -/

/-- A string with nothing between the quotation marks is empty. -/
theorem string?_empty {a : ByteArray} {r : Bool} {k : Nat} : string? a r (k + 1).toUSize (2 * (k + 2)) = some "" := by
  have e : 2 * (k + 2) / 2 - 1 = k + 1 := by omega
  unfold string? slice ofBytes
  simp only [e, Nat.mul_mod_right, ite_true, ByteArray.extract_same]
  split <;> rfl

/-- A text of digits only denotes the number that the digits give. -/
theorem _root_.JsonSpec.NumberText.digits {x : List Char} {d : Decimal} (h : NumberText .none x d)
    (hx : ∀ c ∈ x, IsDigit c) : d.toRat = (digitsVal x : Nat) := by
  obtain ⟨neg, int, fracPart, frac, expPart, exp, _, _, hfrac, hexp, _, _, hv⟩ := h
  have no {c : Char} (h : ¬ IsDigit c) (hc : c ∈ (if neg then ['-'] else []) ++ int ++ fracPart ++ expPart) : False := h (hx c hc)
  cases neg with
  | true => exact (no (c := '-') (by unfold IsDigit; decide) (by simp)).elim
  | false =>
    rcases hfrac with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · rcases hexp with ⟨rfl, rfl⟩ | h
      · rw [hv]; simp [numeralValue, Rat.div_def, Rat.add_zero]
      · cases h with | plain he | plus he | minus he =>
          rcases he with rfl | rfl
          · exact (no (c := 'e') (by unfold IsDigit; decide) (by simp)).elim
          · exact (no (c := 'E') (by unfold IsDigit; decide) (by simp)).elim
    · exact (no (c := '.') (by unfold IsDigit; decide) (by simp)).elim

theorem digit_of_le {c : Char} (hc : c.toNat < 128) (h : ¬ 9 < code c - 0x30) :
    IsDigit c ∧ (code c - 0x30).toUSize.toNat = digitVal c := by
  have e := code_toNat hc
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_sub, e] at h
  have h1 : (9 : UInt8).toNat = 9 := rfl
  have h2 : (0x30 : UInt8).toNat = 48 := rfl
  rw [h1, h2] at h
  have hd : IsDigit c := ⟨show 48 ≤ c.toNat by omega, show c.toNat ≤ 57 by omega⟩
  refine ⟨hd, ?_⟩
  rw [UInt8.toNat_toUSize, UInt8.toNat_sub, e, h2, digit_val]; omega

private theorem add_small {x y : USize} (h : x.toNat + y.toNat < 2 ^ 32) : (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

private theorem mul_small {x y : USize} (h : x.toNat * y.toNat < 2 ^ 32) : (x * y).toNat = x.toNat * y.toNat := by
  rw [USize.toNat_mul]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

theorem smallNumbers_size : smallNumbers.size = 512 := Array.size_ofFn

theorem smallNumbers_get {k : Nat} (h : k < smallNumbers.size) : smallNumbers[k] = .num (.ofInt k) := Array.getElem_ofFn ..

/-- **What `small` finds is the number of the text**, which has at most three characters. -/
theorem small_eq {a : ByteArray} {i j : USize} {x : List Char} {d : Decimal} (h : Piece a i j x) (hx : NumberText .none x d)
    (h3 : x.length ≤ 3) (hs : (small a i j).toNat < 1000) : d.toRat = ((small a i j).toNat : Nat) := by
  have ha : ∀ c ∈ x, c.toNat < 128 := fun c hc => by
    rcases hx.numberChars.1 c hc with h | h | h | h | h | h
    · exact digit_ascii h
    all_goals subst h; decide
  have h1000 : (1000 : USize).toNat = 1000 := toNat_small (by decide)
  have h2 : (2 : USize).toNat = 2 := toNat_small (by decide)
  have h10 : (10 : USize).toNat = 10 := toNat_small (by decide)
  have h100 : (100 : USize).toNat = 100 := toNat_small (by decide)
  have no (hs : (1000 : USize).toNat < 1000) : False := by omega
  have e2 : i + 1 + 1 = i + 2 := by
    have e : (1 : USize) + 1 = 2 := by rw [← USize.toNat_inj, add_small (by rw [toNat_one]; decide), toNat_one, h2]
    rw [USize.add_assoc, e]
  have nine {c : Char} (hc : IsDigit c) : digitVal c ≤ 9 := by have := digit_toNat hc; rw [digit_val]; omega
  unfold small at hs ⊢
  cases x with
  | nil => obtain ⟨_, c, hc, _⟩ := hx.numberChars; cases hc
  | cons c₁ x =>
  have b1 := h.byteAt
  have s1 := h.succ
  have hj := h.stop
  simp only [b1] at hs ⊢
  by_cases g1 : 9 < code c₁ - 0x30
  · rw [ite_eq_left g1] at hs; exact (no hs).elim
  rw [ite_eq_right g1] at hs ⊢
  obtain ⟨d1, v1⟩ := digit_of_le (ha c₁ (by simp)) g1
  have n1 := nine d1
  cases x with
  | nil =>
    rw [ite_eq_left (USize.toNat_inj.1 (by rw [s1, hj]; rfl)), v1, hx.digits (by simpa using d1)]
    simp [digitsVal_cons]
  | cons c₂ x =>
  have t1 := h.tail
  have b2 := t1.byteAt
  have s2 := t1.succ
  rw [e2] at s2
  have e1 : j ≠ i + 1 := fun e => by rw [← USize.toNat_inj, hj, s1] at e; simp at e
  rw [ite_eq_right e1] at hs ⊢
  simp only [b2] at hs ⊢
  by_cases g2 : 9 < code c₂ - 0x30
  · rw [ite_eq_left g2] at hs; exact (no hs).elim
  rw [ite_eq_right g2] at hs ⊢
  obtain ⟨d2, v2⟩ := digit_of_le (ha c₂ (by simp)) g2
  have n2 := nine d2
  cases x with
  | nil =>
    rw [ite_eq_left (USize.toNat_inj.1 (by rw [s2, s1, hj]; rfl)), hx.digits (by simpa using ⟨d1, d2⟩)]
    have m1 : (10 * (code c₁ - 0x30).toUSize).toNat = 10 * digitVal c₁ := by rw [mul_small (by rw [h10, v1]; omega), h10, v1]
    rw [add_small (by omega), m1, v2]
    simp [digitsVal_cons, Nat.mul_comm]
  | cons c₃ x =>
  have b3 := t1.tail.byteAt
  rw [e2] at b3
  have e3 : j ≠ i + 2 := fun e => by rw [← USize.toNat_inj, hj, s2, s1] at e; simp at e; omega
  rw [ite_eq_right e3] at hs ⊢
  simp only [b3] at hs ⊢
  by_cases g3 : 9 < code c₃ - 0x30
  · rw [ite_eq_left g3] at hs; exact (no hs).elim
  rw [ite_eq_right g3]
  obtain ⟨d3, v3⟩ := digit_of_le (ha c₃ (by simp)) g3
  have n3 := nine d3
  cases List.eq_nil_of_length_eq_zero (l := x) (by simp only [List.length_cons] at h3; omega)
  have m1 : (100 * (code c₁ - 0x30).toUSize).toNat = 100 * digitVal c₁ := by rw [mul_small (by rw [h100, v1]; omega), h100, v1]
  have m2 : (10 * (code c₂ - 0x30).toUSize).toNat = 10 * digitVal c₂ := by rw [mul_small (by rw [h10, v2]; omega), h10, v2]
  have m3 := add_small (x := 100 * (code c₁ - 0x30).toUSize) (y := 10 * (code c₂ - 0x30).toUSize) (by omega)
  rw [hx.digits (by simpa using ⟨d1, d2, d3⟩), add_small (by omega), m3, m1, m2, v3]
  congr 1
  simp only [digitsVal_cons, digitsVal_nil, List.length_cons, List.length_nil]
  omega

/-- The number of a piece of text, whether it is one of `smallNumbers` or not. -/
theorem numberJson_eq {a : ByteArray} {i j : USize} {x : List Char} {d : Decimal} (h : Piece a i j x) (hx : NumberText .none x d) :
    numberJson a i j = .num (number a i j) := by
  unfold numberJson
  split
  · rfl
  next h3 =>
  replace h3 : x.length ≤ 3 := (h.length_le (k := 3) (by decide)).1 (USize.not_lt.1 h3)
  unfold shortNumber
  dsimp only
  split
  · next hs =>
    have hs' : (small a i j).toNat < 1000 := Nat.lt_trans (smallNumbers_size ▸ hs) (by decide)
    have e' : (number a i j).decimal.toRat = (JsonNumber.ofInt (small a i j).toNat).decimal.toRat := by
      rw [number_toRat h hx, small_eq h hx h3 hs', JsonNumber.ofInt_toRat, Rat.intCast_natCast]
    rw [smallNumbers_get hs, JsonNumber.decimal_inj.1 (Decimal.toRat_inj.1 e')]
  · rfl

/-- The number of a node, whether it is one of `smallNumbers` or not. -/
theorem numberJson_says {n : d.Node} {x : Decimal} (h : n.Says (.number x)) :
    numberJson d.bytes n.start.toUSize n.second.toUSize = .num (number d.bytes n.start.toUSize n.second.toUSize) := by
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨A, t, B, rfl, hx, rfl⟩ := h.number_inv
  have h0 := (numAt_prefix hl (i := 0) (by simp)).2
  have h1 := (numAt_prefix hl (i := 1) (by simp)).2
  simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
  have e : n.start = pos A := by rw [Doc.Node.start, h0]; omega
  have e' : n.second = pos (A ++ t) := h1
  have hs := d.small
  have hT : utf8String (A ++ t ++ B) = d.bytes.data.toList := hT
  have hx' : utf8String t = t.map code := utf8String_ascii fun c hc => by
    rcases hx.numberChars.1 c hc with h | h | h | h | h | h
    · exact digit_ascii h
    all_goals subst h; decide
  have hz : pos (A ++ t) + (utf8String B).length = d.bytes.size := by
    rw [show d.bytes.size = d.bytes.data.toList.length from Array.length_toList.symm, ← hT, JsonSpec.utf8String_append,
      List.length_append, pos]
  have hp : pos (A ++ t) = pos A + t.length := by rw [pos_append, pos, pos, hx', List.length_map]
  have e1 : (pos A).toUSize.toNat = pos A := USize.toNat_ofNat_of_lt' (by omega)
  have e2 : (pos (A ++ t)).toUSize.toNat = pos (A ++ t) := USize.toNat_ofNat_of_lt' (by omega)
  rw [e, e']
  refine numberJson_eq ⟨⟨utf8String B, hs, ?_, by omega⟩, by omega⟩ hx
  rw [e1, ← hT, List.append_assoc, JsonSpec.utf8String_append, JsonSpec.utf8String_append, hx', pos, List.drop_left]

/-- A value that is no array and no object. -/
theorem scalar_spec {T : List Char} (hT : d.HasText T) (hq : q % 2 = b) {es : List Nat} {c : Content} (h : Entry T q es c)
    (hl : es <+: d.index.toList.drop q) (hc : ¬ (codeOf c = kArray ∨ codeOf c = kObject)) :
    (∃ v j, c.value? d.options.policy = some v ∧ scalar d q (codeOf c) = .ok j ∧ Value.Equiv v j.value) ∨
    (c.value? d.options.policy = none ∧ ∃ e, scalar d q (codeOf c) = .error e ∧ TreeError d b e) := by
  have hs : (Internal.node d q).Says c := ⟨T, hT, es, hl, h⟩
  cases c with
  | null => exact .inl ⟨.null, .null, rfl, rfl, .null⟩
  | bool b => cases b <;> exact .inl ⟨.bool _, .bool _, rfl, rfl, .bool _⟩
  | number x =>
    obtain ⟨y, h1, rfl⟩ := hs.number
    rw [Doc.Node.num?, ite_eq_left (show (Internal.node d q).code = kNumber from hs.code)] at h1
    refine .inl ⟨.number y.decimal, .num y, rfl, ?_, .number _⟩
    cases h1; exact congrArg Except.ok (numberJson_says hs)
  | string us =>
    have h1 := hs.saysString.string?
    have hc : d.options.policy.loneSurrogates.apply us = charsOf d.replaces us := rfl
    rw [Content.value?, hc]
    have e : scalar d q (codeOf (.string us)) = match d.stringOf us with
        | some s => .ok (.str s)
        | none => (Internal.node d q).fail .loneSurrogate := by
      unfold scalar
      simp only [show codeOf (.string us) = kString from rfl, ite_true, h1]
      split
      · next h2 =>
        rw [h2, string?_empty, eq_comm] at h1
        rw [h1]; rfl
      · rfl
    rw [e, Doc.stringOf_eq]
    cases hn : charsOf d.replaces us with
    | none =>
      obtain ⟨T', hT', h'⟩ := hs.saysString
      exact .inr ⟨rfl, _, rfl, .lone hT' hq h' hn⟩
    | some cs => exact .inl ⟨.string cs, .str (String.ofList cs), rfl, rfl, by rw [Json.value, String.toList_ofList]; exact .string _⟩
  | array => exact absurd (.inl rfl) hc
  | object => exact absurd (.inr rfl) hc

private theorem readsBelow {T : List Char} (hT : d.HasText T) : ∀ n, ReadsBelow d b T n := by
  intro n
  induction n with
  | zero => intro q es c hn _ h; have := h.two_le; omega
  | succ n ih =>
    intro q es c hn hq h hl isObject entry stop names values rest strings shared
    have hk := EntryAt.code ⟨es, hl, h⟩
    unfold valueStep
    simp only [hk]
    split
    · next hc => exact reads_container hT ih hn hq h hl hc _ strings shared
    · next hc =>
      rw [h.leaf (fun h => hc (.inl h)) (fun h => hc (.inr h))]
      rcases scalar_spec hT hq h hl hc with ⟨v, j, h1, h2, h3⟩ | ⟨h1, e, h2, h3⟩
      · rw [h2]; refine .inl ⟨v, j, strings, shared, h1, ⟨h3, .scalar ?_ ?_⟩, rfl⟩
        · rintro cs rfl; exact hc (.inl rfl)
        · rintro ms rfl; exact hc (.inr rfl)
      · rw [h2]; exact .inr ⟨h1, e, rfl, h3⟩

end Internal

namespace Doc.Node

open Internal

variable {d : Doc} {n : d.Node} {c : Content}

/-- The tree, or the error that is returned (`TreeError`). -/
theorem Says.toJson_cases (h : n.Says c) :
    (∃ v j, c.value? d.options.policy = some v ∧ n.toJson = .ok j ∧ Value.Equiv v j.value ∧ Ordered d.options.policy c j) ∨
    (c.value? d.options.policy = none ∧ ∃ e, n.toJson = .error e ∧ TreeError d (n.entry % 2) e) := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  unfold Node.toJson
  simp only [hc]
  split
  · next hk =>
    rcases reads_container hT (readsBelow hT es.length) (Nat.le_succ _) rfl h hl hk .nil (Cache.new d).strings
      (Cache.new d).names with ⟨v, j, _, _, h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨v, j, h1, h3, h2.1, h2.2⟩
    · exact .inr ⟨h1, h2⟩
  · next hk =>
    refine (scalar_spec hT rfl h hl hk).imp (fun ⟨v, j, h1, h2, h3⟩ => ⟨v, j, h1, h2, h3, .scalar ?_ ?_⟩) id
    · rintro cs rfl; exact hk (.inl rfl)
    · rintro ms rfl; exact hk (.inr rfl)

/-- **The tree of a node** is the value that the policy gives to what the node says; if it gives none, `toJson` is
an error. -/
theorem Says.toJson (h : n.Says c) :
    (∃ v j, c.value? d.options.policy = some v ∧ n.toJson = .ok j ∧ Value.Equiv v j.value) ∨
    (c.value? d.options.policy = none ∧ ∃ e, n.toJson = .error e) :=
  h.toJson_cases.imp (fun ⟨v, j, h1, h2, h3, _⟩ => ⟨v, j, h1, h2, h3⟩) fun ⟨h1, e, h2, _⟩ => ⟨h1, e, h2⟩

theorem Says.toJson_ok (h : n.Says c) {j : Json} (hj : n.toJson = .ok j) :
    ∃ v, c.value? d.options.policy = some v ∧ Value.Equiv v j.value := by
  rcases h.toJson with ⟨v, j', h1, h2, h3⟩ | ⟨_, e, h2⟩
  · rw [hj] at h2; cases h2; exact ⟨v, h1, h3⟩
  · rw [hj] at h2; cases h2

/-- **The members of the tree stand in the order in which their names occur first**, in every object, whichever member with a
name is kept. -/
theorem Says.toJson_ordered (h : n.Says c) {j : Json} (hj : n.toJson = .ok j) : Ordered d.options.policy c j := by
  rcases h.toJson_cases with ⟨v, j', h1, h2, _, h3⟩ | ⟨_, e, h2, _⟩
  · rw [hj] at h2; cases h2; exact h3
  · rw [hj] at h2; cases h2

/-- The same for the members of one object. -/
theorem Says.toJson_names {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) {j : Json} (hj : n.toJson = .ok j) :
    ∃ ns vs, j = .obj ns vs ∧ ns.keys.toList = (ms.filterMap fun m => d.stringOf m.1).eraseDups := by
  cases h.toJson_ordered hj with
  | scalar _ h => exact absurd rfl (h ms)
  | @object _ ks ns vs hk hn _ =>
    refine ⟨ns, vs, rfl, hn.trans (congrArg _ ?_)⟩
    have : (ms.map fun m => d.options.policy.loneSurrogates.apply m.1).filterMap (·.map String.ofList) = ks := by
      rw [hk, List.filterMap_map]
      simp [Function.comp_def]
    rw [← this, List.filterMap_map]
    exact congrArg (List.filterMap · ms) (funext fun m => (Doc.stringOf_eq d m.1).symm)

/-- **When `toJson` is an error**: exactly if the policy gives no value, that is, if a surrogate stands alone and is
not to be replaced, or a name is repeated and neither the first nor the last member with it is to be kept. -/
theorem Says.toJson_error (h : n.Says c) : (∃ e, n.toJson = .error e) ↔ c.value? d.options.policy = none := by
  rcases h.toJson with ⟨v, j, h1, h2, _⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

end Doc.Node

end JsonLib
