/-
# The members of an object, and `for`

*What `members?` gives*: `Says.members?_ok`, `Says.members?_exists`, `Says.members?_holds`. It succeeds exactly for an object whose
names are strings, none of them an error for `get?`; then each name is there once, in the order in which the names occur
first, with the node that `get?` finds for it; and its errors are true.

*What `for` does*: `forIn_eq`. It is a loop over the array that `elems?` returns.
-/
module

public import JsonLibNewVerif.TreeMap
public import JsonLibNew.Members

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

theorem eraseDups_concat {α : Type} [DecidableEq α] (l : List α) (a : α) :
    (l ++ [a]).eraseDups = l.eraseDups ++ if a ∈ l then [] else [a] := by
  rw [List.eraseDups_append]
  by_cases h : a ∈ l <;> simp [List.removeAll, h, List.eraseDups_cons]

variable {d : Doc}

/-- The members so far and the map of `noteMember` after the same names `ks`. -/
structure Distinct.Agrees (ms : Distinct d) (at_ : Std.TreeMap String Nat) (ks : List String) : Prop where
  places : ∀ (k : String) (i : Nat), ms.places[k]? = some i ↔ ∃ m, ms.list[i]? = some (k, m)
  entries : ∀ (k : String) (m : d.Node), at_[k]? = some m.entry ↔ (k, m) ∈ ms.list
  nonzero : ∀ m ∈ ms.list, m.2.entry ≠ 0
  names : ms.list.toList.map (·.1) = ks.eraseDups

theorem Distinct.Agrees.empty : Distinct.Agrees ({} : Distinct d) {} [] := ⟨by simp, by simp, by simp, rfl⟩

/-- One member: both fail with the same error, or both take it. -/
theorem Distinct.Agrees.put {ms : Distinct d} {at_ : Std.TreeMap String Nat} {ks : List String} (h : ms.Agrees at_ ks) (k v : d.Node)
    (hv : v.entry ≠ 0) : (∃ e, ms.put k v = .error e ∧ noteMember at_ k v = .error e) ∨
      ∃ s ms' at', k.str? = .ok s ∧ ms.put k v = .ok ms' ∧ noteMember at_ k v = .ok at' ∧ ms'.Agrees at' (ks ++ [s]) := by
  obtain ⟨places, list⟩ := ms
  obtain ⟨h1, h2, h0, h3⟩ := h
  simp only at h1 h2 h3 h0
  cases hs : k.str? with
  | error e => exact .inl ⟨e, by simp only [Distinct.put, hs], by simp only [noteMember, hs]⟩
  | ok s =>
    have hks : s ∈ ks ↔ ∃ m, (s, m) ∈ list := by rw [← List.mem_eraseDups, ← h3]; simp
    cases hp : places[s]? with
    | none =>
      have hno : ¬ ∃ m, (s, m) ∈ list := by
        rintro ⟨m, hm⟩
        obtain ⟨i, hi⟩ := Array.getElem?_of_mem hm
        rw [(h1 s i).2 ⟨m, hi⟩] at hp; cases hp
      have ha : at_[s]? = none := by
        cases ha : at_[s]? with
        | none => rfl
        | some p => exact absurd ⟨_, (h2 s ⟨p⟩).1 ha⟩ hno
      refine .inr ⟨s, _, at_.insert s v.entry, rfl, by simp only [Distinct.put, hs, hp]; rfl, ?_,
        ⟨fun k' i => ?_, fun k' m => ?_, fun m hm => ?_, ?_⟩⟩
      · simp only [noteMember, hs]
        rw [Std.TreeMap.getD_eq_getD_getElem?, ha, Option.getD_none, Doc.Node.choose, ite_eq_left rfl]
      · simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Array.getElem?_push]
        by_cases hi : i = list.size
        · subst hi
          by_cases e : s = k'
          · simp [e]
          · simp only [e, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq, false_and, exists_false, iff_false]
            rw [h1]; simp
        · by_cases e : s = k'
          · subst e
            simp only [ite_true, hi, ite_false, Option.some.injEq]
            exact ⟨fun h => absurd h.symm hi, fun ⟨m, hm⟩ => absurd ⟨m, Array.mem_of_getElem? hm⟩ hno⟩
          · simp only [e, hi, ite_false]; exact h1 k' i
      · simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Array.mem_push]
        by_cases e : s = k'
        · subst e
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
          constructor
          · intro h; cases v; cases m; cases h; exact .inr rfl
          · rintro (h | h)
            · exact absurd ⟨_, h⟩ hno
            · rw [← h]
        · simp only [e, ite_false, h2, Prod.mk.injEq, Ne.symm e, false_and, or_false]
      · rcases Array.mem_push.1 hm with hm | rfl
        · exact h0 m hm
        · exact hv
      · rw [eraseDups_concat, ite_eq_right (fun h => hno (hks.1 h)), ← h3]; simp
    | some i =>
      obtain ⟨m, hm⟩ := (h1 s i).1 hp
      obtain ⟨hi, hm'⟩ := Array.getElem?_eq_some_iff.1 hm
      have hold : (if h : i < list.size then list[i].2.entry else 0) = at_.getD s 0 := by
        rw [dite_eq_left hi, hm', Std.TreeMap.getD_eq_getD_getElem?, (h2 s m).2 (Array.mem_of_getElem? hm)]; rfl
      cases hc : k.choose (at_.getD s 0) v with
      | error e => exact .inl ⟨e, by simp only [Distinct.put, hs, hp, hold, hc], by simp only [noteMember, hs, hc]⟩
      | ok p =>
        have hp0 : p ≠ 0 := choose_ne hv hc
        have get : ∀ j : Nat, (list.setIfInBounds i (s, ⟨p⟩))[j]? = if j = i then some (s, ⟨p⟩) else list[j]? := by
          intro j
          rw [Array.getElem?_setIfInBounds]
          by_cases e : i = j
          · subst e; simp [hi]
          · simp [e, Ne.symm e]
        refine .inr ⟨s, _, at_.insert s p, rfl, by simp only [Distinct.put, hs, hp, hold, hc]; rfl, by simp only [noteMember, hs, hc],
          ⟨fun k' j => ?_, fun k' m' => ?_, fun m' hm' => ?_, ?_⟩⟩
        · rw [h1, get]
          by_cases e : j = i
          · subst e; simp [hm]
          · simp [e]
        · simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Array.mem_iff_getElem?, get]
          by_cases e : s = k'
          · subst e
            simp only [ite_true, Option.some.injEq]
            constructor
            · intro h; cases m'; cases h; exact ⟨i, ite_eq_left rfl⟩
            · rintro ⟨j, hj⟩
              by_cases e : j = i
              · rw [ite_eq_left e] at hj; cases hj; rfl
              · rw [ite_eq_right e] at hj
                have := (h1 s j).2 ⟨_, hj⟩
                rw [hp] at this; cases this; exact absurd rfl e
          · simp only [e, ite_false]
            rw [h2, Array.mem_iff_getElem?]
            constructor
            · rintro ⟨j, hj⟩
              refine ⟨j, ?_⟩
              rw [ite_eq_right]; · exact hj
              rintro rfl; rw [hm] at hj; cases hj; exact e rfl
            · rintro ⟨j, hj⟩
              by_cases e' : j = i
              · rw [ite_eq_left e'] at hj; cases hj; exact absurd rfl e
              · rw [ite_eq_right e'] at hj; exact ⟨j, hj⟩
        · obtain ⟨j, hj⟩ := Array.getElem?_of_mem hm'
          rw [get] at hj
          split at hj
          · cases hj; exact hp0
          · exact h0 _ (Array.mem_of_getElem? hj)
        · rw [eraseDups_concat, ite_eq_left (hks.2 ⟨m, Array.mem_of_getElem? hm⟩), List.append_nil, ← h3]
          apply List.ext_getElem?
          intro j
          simp only [List.getElem?_map, Array.getElem?_toList, get]
          by_cases e : j = i
          · subst e; simp [hm]
          · simp [e]

/-- All members: both fail with the same error, or both take them. -/
theorem Distinct.Agrees.fold : ∀ {ns : List (d.Node × d.Node)} {ms : Distinct d} {at_ : Std.TreeMap String Nat} {ks : List String},
    ms.Agrees at_ ks → (∀ m ∈ ns, m.2.entry ≠ 0) →
    (∃ e, ns.foldlM (fun x m => Distinct.put x m.1 m.2) ms = .error e ∧ ns.foldlM (fun x m => noteMember x m.1 m.2) at_ = .error e) ∨
      ∃ ms' at' ss, ns.map (fun m => m.1.str?) = ss.map .ok ∧ ns.foldlM (fun x m => Distinct.put x m.1 m.2) ms = .ok ms' ∧
        ns.foldlM (fun x m => noteMember x m.1 m.2) at_ = .ok at' ∧ ms'.Agrees at' (ks ++ ss)
  | [], ms, at_, ks, h, _ => .inr ⟨ms, at_, [], rfl, rfl, rfl, by simpa using h⟩
  | n :: ns, ms, at_, ks, h, hn => by
    rw [List.foldlM_cons, List.foldlM_cons]
    rcases h.put n.1 n.2 (hn n (by simp)) with ⟨e, h1, h2⟩ | ⟨s, ms', at', hs, h1, h2, h⟩
    · rw [h1, h2]; exact .inl ⟨e, rfl, rfl⟩
    · rw [h1, h2]
      rcases h.fold (ns := ns) fun m hm => hn m (List.mem_cons_of_mem _ hm) with h | ⟨ms'', at'', ss, h3, h4, h5, h⟩
      · exact .inl h
      · exact .inr ⟨ms'', at'', s :: ss, by rw [List.map_cons, hs, h3]; rfl, h4, h5, by simpa using h⟩

end Internal

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content}

/-- `members?` and the pass over the members that a map is made of. -/
theorem Says.members?_agrees (h : n.Says c) :
    (∃ e, n.members? = .error e ∧ n.foldMembers noteMember ({} : Std.TreeMap String Nat) = .error e) ∨
      ∃ ms at_ ks cs, c = .object cs ∧ n.members? = .ok ms.list ∧ n.foldMembers noteMember ({} : Std.TreeMap String Nat) = .ok at_ ∧
        cs.map (fun m => d.options.text m.1) = ks.map some ∧ Distinct.Agrees ms at_ ks := by
  by_cases hk : n.code = kObject
  · obtain ⟨cs, rfl⟩ := h.isObject hk
    obtain ⟨ns, h1, h2, h3⟩ := h.foldMembers
    unfold Node.members?
    rw [h3, h3]
    have hn : ∀ m ∈ ns, m.2.entry ≠ 0 := fun m hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact (h2 i hi (by omega)).2.2
    rcases Distinct.Agrees.empty.fold hn with ⟨e, h4, h5⟩ | ⟨ms, at_, ks, h6, h4, h5, h⟩
    · rw [h4, h5]; exact .inl ⟨e, rfl, rfl⟩
    · rw [h4, h5]
      refine .inr ⟨ms, at_, ks, cs, rfl, rfl, rfl, ?_, by simpa using h⟩
      have hl := congrArg List.length h6
      simp only [List.length_map] at hl
      refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
      simp only [List.getElem_map, List.length_map] at hi hi' ⊢
      have := List.getElem_of_eq h6 (i := i) (by simp; omega)
      simp only [List.getElem_map] at this
      rw [((h2 i (by omega) hi).1).str?] at this
      show d.stringOf _ = _
      cases h : d.stringOf cs[i].1 with
      | none => rw [h] at this; cases this
      | some t => rw [h] at this; cases this; rfl
  · refine .inl ?_
    unfold Node.members? Node.foldMembers
    simp only [hk, ite_false, Node.wrongType, Node.fail]
    exact ⟨_, rfl, rfl⟩

/-- **The members.** The names are those in the object without the repetitions, in the order in which they occur first, and each
stands with the node that `get?` finds for it; a name that is not among them is not in the object. -/
theorem Says.members?_ok (h : n.Says c) {ms : Array (String × d.Node)} (hm : n.members? = .ok ms) : ∃ cs, ∃ ks : List String, c = .object cs ∧
    cs.map (fun m => d.options.text m.1) = ks.map some ∧ ms.toList.map (·.1) = ks.eraseDups ∧
    ∀ (k : String) (m : d.Node), n.get? k = .ok (some m) ↔ (k, m) ∈ ms := by
  rcases h.members?_agrees with ⟨e, h1, _⟩ | ⟨ms', at_, ks, cs, hc, h1, h2, h3, h4⟩
  · rw [h1] at hm; cases hm
  rw [h1] at hm; cases hm
  refine ⟨cs, ks, hc, h3, h4.names, fun k m => ?_⟩
  obtain ⟨_, _, _, hz, hg⟩ := h.notes.1 h2
  rw [← h4.entries, hg, Std.TreeMap.getD_eq_getD_getElem?]
  cases hp : at_[k]? with
  | none => simp [ofEntry]
  | some p => cases m; simp [ofEntry, hz k p hp]

/-- It succeeds for an object whose names are strings, if `get?` does for each name: only with the option `keepAll` can it
fail. -/
theorem Says.members?_exists {cs : List (List UInt16 × Content)} (h : n.Says (.object cs))
    (ht : ∀ m ∈ cs, (d.options.text m.1).isSome) (hm : ∀ k, d.options.member (.object cs) k ≠ none) : ∃ ms, n.members? = .ok ms := by
  rcases h.members?_agrees with ⟨e, _, h2⟩ | ⟨ms, _, _, _, _, h1, _⟩
  · obtain ⟨at_, ha⟩ := h.notes.2 cs rfl ht hm
    rw [h2] at ha; cases ha
  · exact ⟨_, h1⟩

/-- Its errors are true. -/
theorem Says.members?_holds (h : n.Says c) (hn : ∃ k, d.Contains k n) {e : d.Error} (he : n.members? = .error e) : e.Holds := by
  rcases h.members?_agrees with ⟨e', h1, h2⟩ | ⟨_, _, _, _, _, h1, _⟩
  · rw [h1] at he; cases he; exact h.notes_holds hn h2
  · rw [h1] at he; cases he

end Doc.Node

/-- A node that the accessors give is a value of the document. -/
theorem Doc.Reached.contains {d : Doc} {n : d.Node} (h : d.Reached n) : ∃ k, d.Contains k n :=
  (Doc.Leads.of_find? (h.find?_locate .loneSurrogate)).contains

/-- `members?` gives nodes that `get?` gives, so **the path of an error finds them again** (`Doc.Reached.find?_locate`). -/
theorem Doc.Reached.members? {d : Doc} {n : d.Node} (h : d.Reached n) {ms : Array (String × d.Node)} (hm : n.members? = .ok ms)
    {k : String} {m : d.Node} (hk : (k, m) ∈ ms) : d.Reached m := by
  obtain ⟨_, hc⟩ := h.contains
  rcases hc.says with ⟨c, hc⟩ | ⟨us, hu⟩
  · obtain ⟨_, _, _, _, _, hg⟩ := hc.members?_ok hm
    exact h.get? ((hg k m).2 hk)
  · unfold Node.members? Node.foldMembers at hm
    rw [hu.code, ite_eq_right (by decide)] at hm; cases hm

/-! ## `for` -/

namespace Internal

theorem resultOf_foldlM {α ε β : Type} (f : α → β → Except ε (ForInStep β)) : ∀ (l : List α) (x : β),
    resultOf (l.foldlM (fun x a => stepOf (f a x)) x) = forIn l x f
  | [], x => rfl
  | a :: l, x => by
    rw [List.foldlM_cons, List.forIn_cons]
    cases h : f a x with
    | error e => rfl
    | ok r =>
      cases r with
      | done y => rfl
      | yield y => exact resultOf_foldlM f l y

end Internal

/-- **`for x in n` is a loop over the elements of `n`.** -/
theorem Doc.Node.forIn_eq {d : Doc} {β : Type} (n : d.Node) (x : β) (f : d.Node → β → Except d.Error (ForInStep β)) :
    forIn n x f = (n.elems? >>= fun ns => forIn ns x f) := by
  show (if n.code = kArray then resultOf (foldFrom d.index (fun x p => stepOf (f ⟨p⟩ x)) (n.entry + 2) n.second x)
    else n.wrongType "array") = _
  rw [elems?_starts]
  split
  · rw [foldFrom_starts _ (Nat.le_refl _)]
    show _ = forIn (List.toArray _) x f
    rw [List.forIn_toArray, ← resultOf_foldlM, List.foldlM_map]
  · rfl

theorem Doc.Decode.bind_apply {d : Doc} {α β : Type} (x : d.Decode α) (g : α → d.Decode β) (z : Option Nat) :
    (x >>= g) z = (x z >>= fun a => g a z) := by
  show (match x z with | .ok a => g a z | .error e => .error e) = _
  cases x z <;> rfl

/-- The same in a typed reader. -/
theorem Doc.Node.forIn_eq_decode {d : Doc} {β : Type} (n : d.Node) (x : β) (f : d.Node → β → d.Decode (ForInStep β)) :
    forIn n x f = (do let ns ← n.elems?; forIn ns x f) := by
  funext z
  show forIn (m := Except d.Error) n x (fun y x => f y x z) = _
  rw [forIn_eq]
  cases h : n.elems? with
  | error e => rfl
  | ok ns =>
    show forIn ns x _ = (forIn ns x f : d.Decode β) z
    rw [← Array.forIn_toList, ← Array.forIn_toList]
    generalize ns.toList = l
    induction l generalizing x with
    | nil => rfl
    | cons a l ih =>
      rw [List.forIn_cons, List.forIn_cons]
      rw [Doc.Decode.bind_apply]
      cases f a x z with
      | error e => rfl
      | ok r => cases r with
        | done y => rfl
        | yield y => exact ih y

end JsonLib
