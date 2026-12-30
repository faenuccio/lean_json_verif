/-
# One array, element by element: the other members

Where `read` reads one piece `t` (`ArrayReader.read α [t] o = .ok (xs, others)`), the other members that it returns are
found in the document that `Doc.parseBytes` reads from `t` (`read_others`). For the array at the root there are none. For the
array that is the value of the member `nm`, the members of the root (`allMembers?`) whose name, as `str?` reads it, is not
`nm` are, in their order, the other members that the reader read: each name is read as the same string, and each value, read
by `fromBytes?` with the options of the other members, as the same tree. Of these pairs, the rule for repeated names keeps
those that `read` returns: with `keepFirst` each pair with no pair of the same name before it, with `keepLast` each pair with
no pair of the same name after it, and with `reject` and `keepAll` every pair (`kept`).

The reader keeps the other members with `keepOther`, one after the other (`keepOthers`). With `reject` and `keepAll` it keeps
every pair (`keepOthers_all`); with `keepFirst` it adds a pair only if its name has not been seen (`keepOthers_first`); with
`keepLast` it adds every pair and takes out the last one of the same name, at the place where it has seen that name
(`keepOthers_last`, with `get?_insert` for the names seen). In each case the pairs left are those of `kept`
(`keepOthers_kept`). In the document, `member_setup` gives the members of the root, their names and the source of the value
of each, the bytes that the reader read as that value; `filter_others` matches the members with another name than `nm` with
the other members that the reader read, one by one. `read_join` lifts this to any list of pieces (`stream_agree_others`).
-/
module

public import JsonLibVerif.StreamMember

public section

namespace JsonLib.StreamOthers
open Internal Internal.Machine ArrayReader Internal.Stream StreamTrace

/-! ## The other members that the reader keeps -/

/-- Whether the pair `p`, at `i` in `ps`, is kept under `rule`: with `keepFirst` if no pair before it has its name, with
`keepLast` if no pair after it has its name, and else always. -/
@[expose] def keeps (rule : RepeatedNames) (ps : List (String × Json)) (p : String × Json) (i : Nat) : Bool :=
  match rule with
  | .keepFirst => !(ps.take i).any (·.1 == p.1)
  | .keepLast => !(ps.drop (i + 1)).any (·.1 == p.1)
  | _ => true

/-- The pairs of `ps` kept under `rule`, in their order. -/
@[expose] def kept (rule : RepeatedNames) (ps : List (String × Json)) : List (String × Json) :=
  (ps.zipIdx.filter fun q => keeps rule ps q.1 q.2).map (·.1)

theorem filterMap_ite {β : Type} (L : List (β × Nat)) (f : β × Nat → Bool) :
    (L.map fun q => if f q then some q.1 else none).filterMap id = (L.filter f).map (·.1) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    by_cases h : f q
    · simp only [List.map_cons, h, ↓reduceIte, List.filterMap_cons, id_eq, List.filter_cons_of_pos, ih]
    · simp only [List.map_cons, h, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, id_eq, ih,
        List.filter_cons_of_neg, not_false_eq_true]

theorem snoc_induction {β : Type} {P : List β → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a])) (l : List β) :
    P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a t ih => rw [List.reverse_cons]; exact snoc _ a ih

theorem get?_some_mem {rule : RepeatedNames} {ps : List (String × Json)} {n : String} {k : Nat}
    (h : (keepOthers rule ps).2.get? n = some k) : n ∈ ps.map (·.1) := by
  refine (keepOthers_seen rule ps n).1 ?_
  rw [← Std.TreeMap.isSome_getElem?_eq_contains, ← Std.TreeMap.get?_eq_getElem?, h]
  rfl

theorem get?_none {rule : RepeatedNames} {ps : List (String × Json)} {n : String}
    (h : (keepOthers rule ps).2.get? n = none) : n ∉ ps.map (·.1) := fun hn => by
  have := (keepOthers_seen rule ps n).2 hn
  rw [← Std.TreeMap.isSome_getElem?_eq_contains, ← Std.TreeMap.get?_eq_getElem?, h] at this
  cases this

theorem keepOther_none (rule : RepeatedNames) (os : Array (Option (String × Json))) {s : Std.TreeMap String Nat}
    {n : String} (v : Json) (h : s.get? n = none) :
    keepOther rule os s n v = (os.push (some (n, v)), s.insert n os.size) := by
  unfold keepOther
  rw [h]
  cases rule <;> rfl

theorem keepOther_first (os : Array (Option (String × Json))) {s : Std.TreeMap String Nat} {n : String} (v : Json)
    {k : Nat} (h : s.get? n = some k) : keepOther .keepFirst os s n v = (os, s) := by
  unfold keepOther
  rw [h]

theorem keepOther_last (os : Array (Option (String × Json))) {s : Std.TreeMap String Nat} {n : String} (v : Json)
    {k : Nat} (h : s.get? n = some k) :
    keepOther .keepLast os s n v = ((os.set! k none).push (some (n, v)), s.insert n os.size) := by
  unfold keepOther
  rw [h]

theorem keepOther_all {rule : RepeatedNames} (hr : rule ≠ .keepFirst ∧ rule ≠ .keepLast)
    (os : Array (Option (String × Json))) (s : Std.TreeMap String Nat) (n : String) (v : Json) :
    keepOther rule os s n v = (os.push (some (n, v)), s.insert n os.size) := by
  unfold keepOther
  cases rule with
  | keepFirst => exact absurd rfl hr.1
  | keepLast => exact absurd rfl hr.2
  | reject | keepAll => cases s.get? n <;> rfl

theorem any_name {ps : List (String × Json)} {n : String} : ps.any (·.1 == n) = true ↔ n ∈ ps.map (·.1) := by
  simp only [List.any_eq_true, beq_iff_eq, List.mem_map]

/-- With `reject` and `keepAll`, every pair is kept. -/
theorem keepOthers_all {rule : RepeatedNames} (hr : rule ≠ .keepFirst ∧ rule ≠ .keepLast) (ps : List (String × Json)) :
    (keepOthers rule ps).1.toList = ps.map some := by
  induction ps using snoc_induction with
  | nil => rfl
  | snoc ps p ih =>
    obtain ⟨n, v⟩ := p
    rw [keepOthers_snoc, keepOther_all hr]
    simp only [Array.toList_push, ih, List.map_append, List.map_cons, List.map_nil]

theorem kept_snoc_first (ps : List (String × Json)) (p : String × Json) :
    kept .keepFirst (ps ++ [p]) = kept .keepFirst ps ++ (if ps.any (·.1 == p.1) then [] else [p]) := by
  unfold kept
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  · congr 1
    refine List.filter_congr fun q hq => ?_
    have := (List.mem_zipIdx' (x := q.1) (i := q.2) hq).1
    simp only [keeps, List.take_append_of_le_length (Nat.le_of_lt this)]
  · simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add, List.filter_cons, keeps, List.take_left' rfl,
      List.filter_nil]
    cases ps.any (·.1 == p.1) <;> rfl

/-- With `keepFirst`, the reader keeps the first pair of each name. -/
theorem keepOthers_first (ps : List (String × Json)) :
    (keepOthers .keepFirst ps).1.toList = (kept .keepFirst ps).map some := by
  induction ps using snoc_induction with
  | nil => rfl
  | snoc ps p ih =>
    obtain ⟨n, v⟩ := p
    rw [keepOthers_snoc, kept_snoc_first]
    cases h : (keepOthers .keepFirst ps).2.get? n with
    | some k =>
      rw [keepOther_first _ _ h, any_name.2 (get?_some_mem h)]
      simp only [ih, ↓reduceIte, List.append_nil]
    | none =>
      have : ps.any (·.1 == n) = false := Bool.eq_false_iff.2 fun h' => get?_none h (any_name.1 h')
      rw [keepOther_none _ _ _ h]
      simp only [Array.toList_push, ih, this, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil]

theorem get?_insert (S : Std.TreeMap String Nat) (n m : String) (L : Nat) :
    (S.insert n L).get? m = if n = m then some L else S.get? m := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases h : n = m
  · subst h
    simp only [Std.ReflCmp.compare_self, ↓reduceIte]
  · rw [ite_eq_right (fun e => h (Std.LawfulEqCmp.compare_eq_iff_eq.1 e)), ite_eq_right h]

theorem keeps_last_lt (ps : List (String × Json)) (p : String × Json) {i : Nat} (hi : i < ps.length) :
    keeps .keepLast (ps ++ [p]) ((ps ++ [p])[i]'(by simp only [List.length_append]; omega)) i =
      (keeps .keepLast ps ps[i] i && !(p.1 == ps[i].1)) := by
  simp only [keeps, List.getElem_append_left hi, List.drop_append_of_le_length (show i + 1 ≤ ps.length by omega),
    List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.not_or]

theorem keeps_last_self (ps : List (String × Json)) (p : String × Json) :
    keeps .keepLast (ps ++ [p]) (ps ++ [p])[ps.length] ps.length = true := by
  simp only [keeps, List.drop_eq_nil_of_le (show (ps ++ [p]).length ≤ ps.length + 1 by simp), List.any_nil,
    Bool.not_false]

/-- With `keepLast`, the reader keeps, at each place, the pair if no later pair has its name; it has seen each name at the
last place where it stands. -/
theorem keepOthers_last (ps : List (String × Json)) :
    (keepOthers .keepLast ps).1.size = ps.length ∧
      (∀ i (h1 : i < (keepOthers .keepLast ps).1.size) (h2 : i < ps.length),
        (keepOthers .keepLast ps).1[i] = if keeps .keepLast ps ps[i] i then some ps[i] else none) ∧
      ∀ m k, (keepOthers .keepLast ps).2.get? m = some k → ∃ hk : k < ps.length, ps[k].1 = m ∧
        ∀ j (hj : j < ps.length), k < j → ps[j].1 ≠ m := by
  induction ps using snoc_induction with
  | nil =>
    refine ⟨rfl, fun i h => absurd h (by simp [keepOthers]), fun m k h => ?_⟩
    rw [keepOthers, List.foldl_nil, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_emptyc] at h
    cases h
  | snoc ps p ih =>
    obtain ⟨n, v⟩ := p
    obtain ⟨hsz, hel, hseen⟩ := ih
    have hnone : (keepOthers .keepLast ps).2.get? n = none → n ∉ ps.map (·.1) := get?_none
    rw [keepOthers_snoc]
    generalize (keepOthers .keepLast ps).1 = A at hsz hel ⊢
    generalize (keepOthers .keepLast ps).2 = S at hseen hnone ⊢
    have hseen' : ∀ m k, (S.insert n A.size).get? m = some k → ∃ hk : k < (ps ++ [(n, v)]).length,
        (ps ++ [(n, v)])[k].1 = m ∧ ∀ j (hj : j < (ps ++ [(n, v)]).length), k < j → (ps ++ [(n, v)])[j].1 ≠ m := by
      intro m k h
      rw [get?_insert] at h
      by_cases hnm : n = m
      · rw [ite_eq_left hnm] at h
        cases h
        refine ⟨by simp [hsz], ?_, fun j hj hkj => absurd hj (by simp only [List.length_append, List.length_singleton]; omega)⟩
        simp only [hsz, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, hnm]
      · rw [ite_eq_right hnm] at h
        obtain ⟨hk, hkm, hlast⟩ := hseen m k h
        refine ⟨by simp only [List.length_append]; omega, by rw [List.getElem_append_left hk, hkm], fun j hj hkj => ?_⟩
        rcases Nat.lt_or_ge j ps.length with hj' | hj'
        · rw [List.getElem_append_left hj']
          exact hlast j hj' hkj
        · have : j = ps.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
          subst this
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          exact hnm
    cases h : S.get? n with
    | none =>
      rw [keepOther_none _ _ _ h]
      refine ⟨by simp [hsz], fun i h1 h2 => ?_, hseen'⟩
      rw [Array.getElem_push]
      split
      · rename_i hi
        have hi' : i < ps.length := hsz ▸ hi
        have hne : (n == ps[i].1) = false := by
          refine beq_eq_false_iff_ne.2 fun e => hnone h (List.mem_map.2 ⟨ps[i], List.getElem_mem _, e.symm⟩)
        rw [hel i hi hi', keeps_last_lt _ _ hi', hne, Bool.not_false, Bool.and_true, List.getElem_append_left hi']
      · rename_i hi
        have : i = ps.length := by simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega
        subst this
        rw [keeps_last_self, ite_eq_left rfl, List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
    | some k =>
      rw [keepOther_last _ _ h]
      obtain ⟨hk, hkm, hlast⟩ := hseen n k h
      refine ⟨by simp [hsz], fun i h1 h2 => ?_, by simpa only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        using hseen'⟩
      rw [Array.getElem_push]
      split
      · rename_i hi
        have hi0 : i < A.size := by simpa only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hi
        have hi' : i < ps.length := hsz ▸ hi0
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds hi0, keeps_last_lt _ _ hi', List.getElem_append_left hi']
        by_cases hik : k = i
        · subst hik
          rw [ite_eq_left rfl, hkm, beq_self_eq_true, Bool.not_true, Bool.and_false]
          rfl
        · rw [ite_eq_right hik, hel i hi0 hi']
          by_cases hn : n = ps[i].1
          · have hlt : i < k := by
              rcases Nat.lt_or_ge i k with h' | h'
              · exact h'
              · exact absurd hn.symm (hlast i hi' (by omega))
            have hany : (ps.drop (i + 1)).any (·.1 == ps[i].1) = true := List.any_eq_true.2
              ⟨ps[k], List.mem_iff_getElem.2 ⟨k - (i + 1), by simp only [List.length_drop]; omega, by
                simp only [List.getElem_drop]; congr 1; omega⟩, by rw [hkm, hn, beq_self_eq_true]⟩
            simp only [keeps, hany, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · have hne : (n == ps[i].1) = false := beq_eq_false_iff_ne.2 hn
            rw [hne, Bool.not_false, Bool.and_true]
      · rename_i hi
        simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hi
        have : i = ps.length := by simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega
        subst this
        rw [keeps_last_self, ite_eq_left rfl, List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]

/-- **The other members that the reader returns**: of the pairs of the other members, in their order, those kept under the
rule for repeated names. -/
theorem keepOthers_kept (rule : RepeatedNames) (ps : List (String × Json)) :
    ((keepOthers rule ps).1.filterMap id).toList = kept rule ps := by
  rw [Array.toList_filterMap]
  cases rule with
  | keepFirst =>
    rw [keepOthers_first, List.filterMap_map]
    exact List.filterMap_some
  | keepLast =>
    obtain ⟨hsz, hel, -⟩ := keepOthers_last ps
    have e : (keepOthers .keepLast ps).1.toList =
        ps.zipIdx.map fun q => if keeps .keepLast ps q.1 q.2 then some q.1 else none := by
      refine List.ext_getElem (by simp only [Array.length_toList, hsz, List.length_map, List.length_zipIdx]) fun i h1 h2 => ?_
      have hi : i < ps.length := by simpa only [List.length_map, List.length_zipIdx] using h2
      rw [Array.getElem_toList, hel i (by simpa using h1) hi, List.getElem_map, List.getElem_zipIdx]
      simp only [Nat.zero_add]
    rw [e, filterMap_ite]
    rfl
  | reject | keepAll =>
    rw [keepOthers_all (by decide), List.filterMap_map, show (id ∘ some : String × Json → _) = some from rfl,
      List.filterMap_some, kept]
    simp only [keeps, List.filter_eq_self.2 fun _ _ => rfl]
    exact (List.zipIdx_map_fst 0 ps).symm

/-! ## The values of the members, in the document -/

/-- The members with another name than `nm`, each with its name and its value: those of the other members, in their order,
where the name of each member is `nm` exactly for the member with the array. -/
theorem filter_others {α β E1 E2 : Type} (str : β → Except E1 String) (val : β → Except E2 Json) (nm : String) :
    ∀ (N : List β) (M : List (Member α)), N.length = M.length →
      (∀ i (h1 : i < N.length) (h2 : i < M.length), str N[i] = .ok M[i].name ∧
        ∀ x n y v, M[i] = .other x n y v → val N[i] = .ok v) →
      (∀ m ∈ M, m.name = nm ↔ m.isTarget = true) →
      (N.filter fun b => (str b).toOption != some nm).map (fun b => (str b, val b)) =
        (M.flatMap Member.pairs).map fun p => (.ok p.1, .ok p.2)
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by cases hl
  | _ :: _, [], hl, _, _ => by cases hl
  | b :: N, m :: M, hl, hp, hn => by
    have ih := filter_others str val nm N M (by simpa using hl) (fun i h1 h2 =>
      hp (i + 1) (by simpa using h1) (by simpa using h2))
      (fun m' hm' => hn m' (List.mem_cons_of_mem _ hm'))
    obtain ⟨hs, hv⟩ := hp 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hs hv
    have hm := hn m List.mem_cons_self
    cases m with
    | other x n y v =>
      have hne : n ≠ nm := fun e => by
        simp only [Member.name, Member.isTarget, Bool.false_eq_true, iff_false] at hm
        exact hm e
      rw [List.filter_cons_of_pos (by simp only [hs, Except.toOption, bne_iff_ne, ne_eq, Option.some.injEq]; exact hne)]
      simp only [List.map_cons, List.flatMap_cons, Member.pairs, List.singleton_append, hs, hv x n y v rfl, ih]
      rfl
    | target x n es =>
      have he : n = nm := by simpa only [Member.name, Member.isTarget, iff_true] using hm
      rw [List.filter_cons_of_neg (by simp only [hs, Member.name, he, Except.toOption, bne_self_eq_false]; decide)]
      simp only [ih, List.flatMap_cons, Member.pairs, List.nil_append]

open JsonSpec StreamAccept StreamMember

/-- **The other members, read from the document**: where `read` reads one piece `t`, it returns no other members for the
array at the root. For the array that is the value of the member `nm`, take the members of the root of the document that
`Doc.parseBytes` reads from `t` whose name, as `str?` reads it, is not `nm`, in their order: each has a name, and its value
is read by `fromBytes?` with the options of the other members as a tree; the other members returned are those of these pairs
that the rule for repeated names keeps: with `keepFirst` those with no pair of the same name before them, with `keepLast`
those with no pair of the same name after them, and with `reject` and `keepAll` all of them. -/
theorem read_others {α : Type} [FromJson α] {o : StreamOptions} {t : ByteArray} (hs : t.size < USize.size) {xs : Array α}
    {others : Array (String × Json)} (h : ArrayReader.read α [t] o = .ok (xs, others)) :
    match o.target with
    | .root => others = #[]
    | .member nm => ∃ (d : Doc) (ms : Array (d.Node × d.Node)) (ps : List (String × Json)),
        Doc.parseBytes t o.read = .ok d ∧ d.root.allMembers? = .ok ms ∧
        (ms.toList.filter fun m => m.1.str?.toOption != some nm).map (fun m => (m.1.str?, fromBytes? Json m.2.source
          { o.read with
            skipBom := false
            limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } })) =
          ps.map (fun p => (.ok p.1, .ok p.2)) ∧
        others.toList = (ps.zipIdx.filter fun q => match o.read.repeatedNames with
          | .keepFirst => !(ps.take q.2).any (·.1 == q.1.1)
          | .keepLast => !(ps.drop (q.2 + 1)).any (·.1 == q.1.1)
          | _ => true).map (·.1) := by
  split
  · rename_i hroot
    obtain ⟨-, -, -, -, -, -, -, -, -, ho, -, -⟩ := read_root hs h hroot
    exact ho
  rename_i nm hm
  obtain ⟨before, after, x, es, L, d, P, ms, pms, hL, hfit, hval, -, ho, hd, hmsS, e, hlenP, hPl, hstr, -, -, -, hsrc⟩ :=
    member_setup hs h hm
  subst e
  have hname : ∀ m ∈ L, m.name = nm ↔ m.isTarget = true := by
    intro m hm'
    rw [hL] at hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · have := hfit m (List.mem_append_left _ hm')
      exact iff_of_false (name_ne hm this) (by rw [this.1]; decide)
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · simp only [Member.name, Member.isTarget]
      · have := hfit m (List.mem_append_right _ hm')
        exact iff_of_false (name_ne hm this) (by rw [this.1]; decide)
  have hpairs : L.flatMap Member.pairs = (before ++ after).flatMap Member.pairs := by
    simp only [hL, List.flatMap_append, List.flatMap_cons, Member.pairs, List.nil_append]
  refine ⟨d, _, (before ++ after).flatMap Member.pairs, hd, hmsS, ?_, ?_⟩
  · rw [List.toList_toArray, ← hpairs]
    refine filter_others _ _ nm _ _ (by rw [List.length_map, length_placedSlots, hlenP]) (fun i h1 h2 => ⟨?_, ?_⟩) hname
    · have := hstr i (by simpa using h1) h2
      simpa only [List.getElem_toArray] using this
    · intro x' n' y' v' hi
      have hi1 : i < pms.length := by omega
      have hPi := hPl i h2 hi1
      have hvi := hval _ (List.getElem_mem h2)
      rw [hi] at hPi hvi
      simp only [List.getElem_map]
      rw [hsrc i hi1, hPi.2]
      exact hvi.2.1
  · rw [ho, keepOthers_kept]
    rfl

end JsonLib.StreamOthers
