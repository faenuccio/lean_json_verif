/-
# The tree straight from the text, where repeated names are refused

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Where repeated names are refused, `direct` makes each object only if its names are distinct (the rule 2 of `mkObj`). So where it
gives a tree, no object of the index has a repeated name (`direct_fresh`), and the options have nothing against the text: the
tree is the one that `Json.parseBytes` gives (`parseBytes_of_directOf`), whatever the rule for repeated names.

The proof follows `direct` step by step beside the indexer `go`, as `direct_go` does. For the innermost open object and for those
around it, the names that `direct` holds are those of the index so far (`ObjD`), as `repeatedName?` reads them (`nameOf`).
-/
module

public import JsonLib.Internal.DirectProof
public import JsonLib.Internal.IndexNames
import all JsonLib.Doc

public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

namespace DirectFresh

/-- The name at the entry `q`, as `repeatedName?` reads it. -/
@[expose] def nameOf (a : ByteArray) (r : Bool) (T : Array Nat) (q : Nat) : Option String :=
  string? a r (startAt T q + 1).toUSize (stringAt T q)

/-- The object at `o` has no repeated name. -/
@[expose] def FreshR (a : ByteArray) (r : Bool) (T : Array Nat) (o : Nat) : Prop :=
  repeatedName? a r T (o + 1) (stopAt T o) {} = none

/-- The names of the object at `o` before `lim` are `ns`. -/
@[expose] def ObjD (a : ByteArray) (r : Bool) (T : Array Nat) (o lim : Nat) (ns : Array String) : Prop :=
  OnChain T (o + 1) lim ∧ (chainList T lim (o + 1)).map (nameOf a r T) = ns.toList.map some

/-- The objects of `t` that are closed have no repeated name. -/
@[expose] def ClosedD (a : ByteArray) (r : Bool) (T t : Array Nat) (st : Stack) : Prop :=
  ∀ o < t.size, kindAt T o = kObject → ¬ st.Has o → FreshR a r T o

/-- The open arrays and objects `st` around the one at `c`, with what `direct` holds for them. -/
@[expose] def OuterD (a : ByteArray) (r : Bool) (T : Array Nat) : Stack → Nat → Open → Prop
  | .nil, _, _ => True
  | .array o st, _, .arr _ fr => OuterD a r T st o fr
  | .object o st, c, .obj ks vs g ag _ fr => ObjD a r T o (after T c) (namesOf ag g ks (vs.size + 1)) ∧ OuterD a r T st o fr
  | _, _, _ => True

/-- The open arrays and objects around the innermost. -/
@[expose] def FramesD (a : ByteArray) (r : Bool) (T : Array Nat) : Stack → Open → Prop
  | .nil, _ => True
  | .array o st, fr => OuterD a r T st o fr
  | .object o st, fr => OuterD a r T st o fr

/-- What the innermost open object has read, in the mode `m`. -/
@[expose] def TopD (a : ByteArray) (r : Bool) (T : Array Nat) (m : Mode) (t : Array Nat) :
    Stack → Array String → Array Json → Names → Bool → Prop
  | .object o _, ks, vs, g, ag => match m with
    | .value => ∃ p, t.size = p + 1 ∧ ObjD a r T o (after T (p + 1)) (namesOf ag g ks (vs.size + 1))
    | _ => ObjD a r T o t.size (namesOf ag g ks vs.size)
  | _, _, _, _, _ => True

section
variable {a : ByteArray} {r : Bool} {T : Array Nat}

theorem chainList_split {first p lim : Nat} (h : OnChain T first p) (hle : p ≤ lim) :
    chainList T lim first = chainList T p first ++ chainList T lim p := by
  induction h with
  | refl q => rw [chainList.eq_def T q q, ite_eq_right (Nat.lt_irrefl _), List.nil_append]
  | @cons q p h ih =>
    have h1 := lt_nextName T q
    have h2 := h.le
    rw [chainList.eq_def T lim q, ite_eq_left (by omega), chainList.eq_def T p q, ite_eq_left (by omega), ih hle]
    rfl

theorem rn_none_of_nodup {first lim : Nat} (ns : List String)
    (hmap : (chainList T lim first).map (nameOf a r T) = ns.map some) (hnd : ns.Nodup) :
    ∀ (p : Nat) (seen : NameSet), OnChain T first p → p ≤ lim →
      (∀ s, s ∈ seen.strings ↔ ∃ q ∈ chainList T p first, nameOf a r T q = some s) →
      repeatedName? a r T p lim seen = none := by
  intro p seen hc hle hseen
  by_cases hr : p < lim ∧ p < T.size
  · have hmap0 := hmap
    have hsplit := chainList_split hc hle
    have hp : chainList T lim p = p :: chainList T lim (after T (p + 1)) := by
      rw [chainList.eq_def T lim p, ite_eq_left hr.1]
    rw [hp] at hsplit
    rw [hsplit, List.map_append, List.map_cons] at hmap
    have hnd' : (ns.map some).Nodup := List.Pairwise.map some (fun _ _ h e => h (Option.some.inj e)) hnd
    rw [← hmap] at hnd'
    have hmem : nameOf a r T p ∈ ns.map some := by
      rw [← hmap]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨s, -, hs⟩ := List.mem_map.1 hmem
    have hsome : nameOf a r T p = some s := hs.symm
    have hnot : s ∉ seen.strings := fun hm => by
      obtain ⟨x, hx, ex⟩ := (hseen s).1 hm
      have h1 : some s ∈ (chainList T p first).map (nameOf a r T) := List.mem_map.2 ⟨x, hx, ex⟩
      rw [hsome] at hnd'
      exact (List.nodup_append.1 hnd').2.2 _ h1 _ (List.mem_cons_self ..) rfl
    have hlt := lt_nextName T p
    have hsnoc := chainList_snoc hc
    have hseen' : ∀ s', s' ∈ ({ seen with strings := seen.strings.insert s } : NameSet).strings ↔
        ∃ q ∈ chainList T (after T (p + 1)) first, nameOf a r T q = some s' := by
      intro s'
      simp only [Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, hsnoc, List.mem_append, List.mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact ⟨p, Or.inr rfl, hsome⟩
        · obtain ⟨x, hx, ex⟩ := (hseen _).1 h
          exact ⟨x, Or.inl hx, ex⟩
      · rintro ⟨x, hx | rfl, ex⟩
        · exact Or.inr ((hseen _).2 ⟨x, hx, ex⟩)
        · rw [hsome] at ex; exact Or.inl (Option.some.inj ex)
    unfold nameOf at hsome
    rw [repeatedName?, dite_eq_left hr]
    simp only [hsome, hnot, ite_false, dite_eq_left hlt]
    by_cases hle' : after T (p + 1) ≤ lim
    · exact rn_none_of_nodup ns hmap0 hnd _ _ hc.snoc hle' hseen'
    · rw [repeatedName?, dite_eq_right (by omega)]
  · rw [repeatedName?, dite_eq_right hr]
termination_by p => T.size - p
decreasing_by have := lt_nextName T p; omega

theorem freshR_of_objD {o : Nat} {ns : Array String} (h : ObjD a r T o (stopAt T o) ns) (hnd : ns.toList.Nodup) :
    FreshR a r T o := by
  have hnil : chainList T (o + 1) (o + 1) = [] := by rw [chainList.eq_def, ite_eq_right (Nat.lt_irrefl _)]
  exact rn_none_of_nodup ns.toList h.2 hnd (o + 1) {} (.refl _) h.1.le (fun s => by simp [hnil])

theorem objD_start (o : Nat) : ObjD a r T o (o + 1) #[] :=
  ⟨.refl _, by rw [chainList.eq_def, ite_eq_right (Nat.lt_irrefl _)]; rfl⟩

theorem objD_name {o p : Nat} {ns : Array String} {nm : String} (h : ObjD a r T o p ns) (hn : nameOf a r T p = some nm) :
    ObjD a r T o (after T (p + 1)) (ns.push nm) :=
  ⟨h.1.snoc, by rw [chainList_snoc h.1, List.map_append, h.2]; simp [hn]⟩

theorem closedD_push {t : Array Nat} {st : Stack} (hcl : ClosedD a r T t st) (hk : kindAt T t.size ≠ kObject) (x : Nat) :
    ClosedD a r T (t.push x) st := fun o ho hko hn => by
  simp at ho
  by_cases e : o = t.size
  · subst e; exact absurd hko hk
  · exact hcl o (by omega) hko hn

theorem closedD_enter {t : Array Nat} {st st' : Stack} (hcl : ClosedD a r T t st) (x : Nat)
    (hs : ∀ o, st'.Has o ↔ o = t.size ∨ st.Has o) : ClosedD a r T (t.push x) st' := fun o ho hko hn => by
  simp at ho
  have e : o ≠ t.size := fun e => hn ((hs o).2 (.inl e))
  exact hcl o (by omega) hko (fun h => hn ((hs o).2 (.inr h)))

theorem closedD_close {t : Array Nat} {o : Nat} {st st' : Stack} (hcl : ClosedD a r T t st)
    (hst : ∀ x, st.Has x ↔ x = o ∨ st'.Has x) (hfo : kindAt T o = kObject → FreshR a r T o) (n : Nat) :
    ClosedD a r T (setRest t o n) st' := fun x hx hk hn => by
  rw [size_setRest] at hx
  by_cases e : x = o
  · subst e; exact hfo hk
  · exact hcl x hx hk (fun h => by rcases (hst x).1 h with h | h <;> contradiction)

/-- A scalar or a string is read: `t` gets the entry `x`. -/
theorem push_stepD {t : Array Nat} {st : Stack} {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {x : Nat}
    {y : Json} (hb : st.Below t.size) (hcl : ClosedD a r T t st) (htop : TopD a r T .value t st ks vs g ag)
    (hK : Kept (t.push x) T st) (hk : x &&& 7 ≠ kArray ∧ x &&& 7 ≠ kObject) :
    ClosedD a r T (t.push x) st ∧ TopD a r T .after (t.push x) st ks (vs.push y) g ag := by
  have he := Fused.kept_new hK hb (by simp)
  rw [entryAt_push, ite_eq_left rfl] at he
  have hkT : kindAt T t.size ≠ kArray ∧ kindAt T t.size ≠ kObject := by rw [kindAt, he]; exact hk
  refine ⟨closedD_push hcl hkT.2 x, ?_⟩
  match st, htop with
  | .nil, _ => trivial
  | .array _ _, _ => trivial
  | .object o _, ⟨p, hp, hok⟩ =>
    show ObjD a r T o (t.push x).size (namesOf ag g ks (vs.push y).size)
    have : after T (p + 1) = p + 2 := by rw [after, Fused.sizeAt_one (by rw [← hp]; exact hkT)]
    rw [this] at hok
    rw [Array.size_push, Array.size_push, hp]
    exact hok

/-- An array or object without elements: `t` gets its entry, with 1 as its rest. -/
theorem empty_stepD {t t' : Array Nat} {st : Stack} {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {y : Json}
    (hb : st.Below t.size) (hcl : ClosedD a r T t st) (htop : TopD a r T .value t st ks vs g ag) (hK : Kept t' T st)
    (hs : t'.size = t.size + 1) (hk : kindAt t' t.size = kArray ∨ kindAt t' t.size = kObject)
    (hst : stopAt t' t.size = t.size + 1) :
    ClosedD a r T t' st ∧ TopD a r T .after t' st ks (vs.push y) g ag := by
  have he := Fused.kept_new hK hb (by omega)
  have hkT : kindAt T t.size = kArray ∨ kindAt T t.size = kObject := by rw [kindAt, he]; exact hk
  have hsT : stopAt T t.size = t.size + 1 := by rw [stopAt, he, ← stopAt, hst]
  have hsz : sizeAt T t.size = 1 := by
    rw [Fused.sizeAt_open hkT]; unfold stopAt at hsT; omega
  refine ⟨fun o ho hko hn => ?_, ?_⟩
  · by_cases e : o = t.size
    · subst e
      unfold FreshR
      rw [hsT, repeatedName?, dite_eq_right (by omega)]
    · exact hcl o (by omega) hko hn
  · match st, htop with
    | .nil, _ => trivial
    | .array _ _, _ => trivial
    | .object o _, ⟨p, hp, hok⟩ =>
      show ObjD a r T o t'.size (namesOf ag g ks (vs.push y).size)
      have : after T (p + 1) = t'.size := by rw [after, ← hp, hsz]; omega
      rw [this] at hok
      rw [Array.size_push]
      exact hok

theorem outerD_enter {t : Array Nat} {st : Stack} {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {fr : Open}
    {sl : Nat} (hfr : FramesD a r T st fr) (htop : TopD a r T .value t st ks vs g ag) :
    OuterD a r T st t.size (Open.enter (stackKind st) ks vs g ag sl fr) := by
  match st, htop with
  | .nil, _ => trivial
  | .array _ _, _ => exact hfr
  | .object o _, ⟨p, hp, hok⟩ => exact ⟨by rw [hp]; exact hok, hfr⟩

/-- `mkObj` with the rule 2 makes an object only of distinct names. -/
theorem mkObj_nodup {ks : Array String} {vs : Array Json} {x : Json} (h : mkObj 2 ks vs = some x) : ks.toList.Nodup := by
  unfold mkObj at h
  split at h
  · next hd => exact Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left hd.1]; exact hd.2)
  · simp only [↓reduceIte] at h
    cases e : Names.ofKeys? ks with
    | none => rw [e] at h; cases h
    | some n =>
      unfold Names.ofKeys? at e
      split at e
      · next hk => exact Internal.Names.distinctKeys_spec hk
      · cases e

theorem close_nodup {rule : UInt8} {ag : Bool} {g G : Names} {ks : Array String} {vs : Array Json} {y : Json} (hr : rule = 2)
    (hx : (if ag = true ∧ vs.size = g.keys.size then some (Json.obj g vs)
      else mkObjLike rule G (namesOf ag g ks vs.size) vs) = some y) : (namesOf ag g ks vs.size).toList.Nodup := by
  subst hr
  split at hx
  · next h =>
    have : namesOf ag g ks vs.size = g.keys := by
      simp only [namesOf, h.1, ite_true, h.2]; exact Array.extract_size
    rw [this]; exact g.distinct
  · unfold mkObjLike at hx
    split at hx
    · next he => rw [← beq_iff_eq.1 he]; exact G.distinct
    · exact mkObj_nodup hx

end

section
variable {a : ByteArray} {T : Array Nat}

/-- Where `direct` with the rule 2 gives a tree, no object of the final index has a repeated name. -/
theorem direct_fresh {rule : UInt8} {replace : Bool} {m : Mode} {i : USize} {kind : UInt8}
    {ks : Array String} {vs : Array Json} {g : Names} {ag : Bool} {sl : Nat} {fr : Open} {room cap : Nat}
    {strings : Array String} {shared : Array Names} {out : Json} (hs : a.size < USize.size) (hr2 : rule = 2)
    (h : direct a rule replace m i kind ks vs g ag sl fr room cap strings shared = some out) :
    ∀ (t : Array Nat) (st : Stack), st.Below t.size → kind = stackKind st → Outer st fr → Inner m t.size st ks vs g ag →
      Fused.KindsOk T st → ClosedD a replace T t st → FramesD a replace T st fr → TopD a replace T m t st ks vs g ag →
      go a m i t st = .complete T → ∀ o < T.size, kindAt T o = kObject → FreshR a replace T o := by
  fun_induction direct a rule replace m i kind ks vs g ag sl fr room cap strings shared
  all_goals try (simp at h; done)
  -- a string
  case case1 i kind ks vs g ag sl fr room cap strings shared j hj b hb v e hie y hy ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    rw [go_string rfl hj hb rfl rfl hie] at hg
    obtain ⟨C, D⟩ := push_stepD (y := y) hbl hcl htop (go_kept (hbl.mono (by simp)) hg) (Fused.string_kind he hje)
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- an empty array
  case case4 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb k hk hb' ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    rw [go_arrayEmpty rfl hj hb rfl hk hb'] at hg
    have es : (setRest (t.push (openEntry j 2)) t.size ((t.push (openEntry j 2)).size - t.size)).size = t.size + 1 := by simp
    obtain ⟨C, D⟩ := empty_stepD (y := .arr #[]) hbl hcl htop (go_kept (hbl.mono (by simp)) hg) es
      (by rw [kindAt_setRest, kindAt_openEntry t (by rw [toNat_two]; decide), toNat_two]; exact .inl rfl)
      (by rw [stopAt_setRest (by simp)]; simp)
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- an array
  case case5 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb k hk hb' ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    rw [go_arrayOpen rfl hj hb rfl hk hb'] at hg
    have hb2 : (Stack.array t.size st).Below (t.push (openEntry j 2)).size := ⟨by simp, hbl⟩
    have hK := go_kept hb2 hg
    have hkind : kindAt T t.size = kArray := by
      rw [Fused.kind_of_first (hK.opened t.size (.inl rfl)).1, kindAt_openEntry t (by rw [toNat_two]; decide), toNat_two]
    exact ih h _ (.array t.size st) hb2 rfl (by rw [hkd]; exact enclosing_enter hout hin) trivial ⟨hkind, hkn⟩
      (closedD_enter hcl _ (fun _ => Iff.rfl)) (by rw [hkd]; exact outerD_enter hfr htop) trivial hg
  -- an empty object
  case case7 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb k hk hb' ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    rw [go_objectEmpty rfl hj hb rfl hk hb'] at hg
    have es : (setRest (t.push (openEntry j 3)) t.size ((t.push (openEntry j 3)).size - t.size)).size = t.size + 1 := by simp
    obtain ⟨C, D⟩ := empty_stepD (y := .obj default #[]) hbl hcl htop (go_kept (hbl.mono (by simp)) hg) es
      (by rw [kindAt_setRest, kindAt_openEntry t (by rw [toNat_three]; decide), toNat_three]; exact .inr rfl)
      (by rw [stopAt_setRest (by simp)]; simp)
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- an object
  case case8 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb k hk hb' ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    rw [go_objectOpen rfl hj hb rfl hk hb'] at hg
    have hb2 : (Stack.object t.size st).Below (t.push (openEntry j 3)).size := ⟨by simp, hbl⟩
    have hK := go_kept hb2 hg
    have hkind : kindAt T t.size = kObject := by
      rw [Fused.kind_of_first (hK.opened t.size (.inl rfl)).1, kindAt_openEntry t (by rw [toNat_three]; decide), toNat_three]
    refine ih h _ (.object t.size st) hb2 rfl (by rw [hkd]; exact enclosing_enter hout hin) (by simp [Inner, NamesOk])
      ⟨hkind, hkn⟩ (closedD_enter hcl _ (fun _ => Iff.rfl)) (by rw [hkd]; exact outerD_enter hfr htop) ?_ hg
    show ObjD a replace T t.size (t.push (openEntry j 3)).size (namesOf false default #[] 0)
    rw [Array.size_push]
    exact objD_start t.size
  -- a number
  case case10 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb e hie ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (if b = 0x2D then j + 1 else j).toNat < e.toNat := later_lt (later_integerEnd _) hie
      have h2 := toNat_succ hj
      split at h1 <;> omega
    rw [go_number rfl hj hb1 hb2 hb3 hb rfl hie] at hg
    obtain ⟨C, D⟩ := push_stepD (y := numberJson a j e) hbl hcl htop (go_kept (hbl.mono (by simp)) hg)
      (Fused.scalar_kind (by rw [toNat_zero']; decide) hje (by rw [toNat_zero']; decide) (by rw [toNat_zero']; decide))
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- null
  case case12 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb e hie ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    rw [go_null rfl hj hb rfl hie] at hg
    obtain ⟨C, D⟩ := push_stepD (y := .null) hbl hcl htop (go_kept (hbl.mono (by simp)) hg)
      (Fused.scalar_kind (by rw [toNat_four]; decide) hje (by rw [toNat_four]; decide) (by rw [toNat_four]; decide))
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- true
  case case14 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb5 hb e hie ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    rw [go_true rfl hj hb rfl hie] at hg
    obtain ⟨C, D⟩ := push_stepD (y := jsonTrue) hbl hcl htop (go_kept (hbl.mono (by simp)) hg)
      (Fused.scalar_kind (by rw [toNat_five]; decide) hje (by rw [toNat_five]; decide) (by rw [toNat_five]; decide))
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- false
  case case16 i kind ks vs g ag sl fr room cap strings shared j hj b hb1 hb2 hb3 hb4 hb5 hb6 hb e hie ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt (later_literalEnd _ _ _) hie
      have h2 := toNat_succ hj
      omega
    rw [go_false rfl hj hb rfl hie] at hg
    obtain ⟨C, D⟩ := push_stepD (y := jsonFalse) hbl hcl htop (go_kept (hbl.mono (by simp)) hg)
      (Fused.scalar_kind (by rw [toNat_six]; decide) hje (by rw [toNat_six]; decide) (by rw [toNat_six]; decide))
    exact ih h _ st (hbl.mono (by simp)) hkd hout (inner_after hin) hkn C hfr D hg
  -- a name that is expected
  case case19 i kind ks vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨rfl, hn, hsi⟩ := hag
    obtain ⟨hok', hN⟩ := names_agree hok hn
    rw [go_name rfl hj hb rfl rfl hie rfl hc hb'] at hg
    have hK := go_kept (hbl.mono (by simp)) hg
    obtain ⟨hT, -, -⟩ := kept_scalar hbl hK
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hname : nameOf a replace T t.size = some (g.keys.getD vs.size "") := by
      unfold nameOf; rw [k2, k3, toUSize_succ]; exact string?_of_stringIs hsi hva hs
    refine ih h _ (.object o st') (hbl.mono (by simp)) hkd hout hok' hkn
      (closedD_push hcl (by rw [k1]; decide) _) hfr ⟨t.size, by simp, ?_⟩ hg
    rw [hN]
    have := objD_name (show ObjD a replace T o t.size (namesOf ag0 g0 ks vs.size) from htop) hname
    rwa [← hnames] at this
  -- a name read lately
  case case20 i kind ks0 vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ks strings'
      old hold ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨hok', hN⟩ := names_other (g' := g) (nm := old) hok
    rw [go_name rfl hj hb rfl rfl hie rfl hc hb'] at hg
    have hK := go_kept (hbl.mono (by simp)) hg
    obtain ⟨hT, -, -⟩ := kept_scalar hbl hK
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hname : nameOf a replace T t.size = some old := by
      unfold nameOf; rw [k2, k3, toUSize_succ]; exact string?_of_stringIs hold hva hs
    refine ih h _ (.object o st') (hbl.mono (by simp)) hkd hout hok' hkn
      (closedD_push hcl (by rw [k1]; decide) _) hfr ⟨t.size, by simp, ?_⟩ hg
    rw [hN]
    have := objD_name (show ObjD a replace T o t.size (namesOf ag0 g0 ks0 vs.size) from htop) hname
    rwa [← hnames] at this
  -- a new name
  case case21 i kind ks0 vs0 g0 ag0 sl0 fr room cap strings shared j hj b hb v e hie c hc hb' n s g ag sl vs hx hag ks strings'
      old hold nm hnm ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => exact hin.elim
    | array => exact hin.elim
    | object o st' =>
    obtain ⟨he, hje, hva⟩ := string_end hs hj hie
    obtain ⟨rfl, hok, hnames⟩ := first_name rfl hin hx
    obtain ⟨hok', hN⟩ := names_other (g' := g) (nm := nm) hok
    rw [go_name rfl hj hb rfl rfl hie rfl hc hb'] at hg
    have hK := go_kept (hbl.mono (by simp)) hg
    obtain ⟨hT, -, -⟩ := kept_scalar hbl hK
    obtain ⟨k1, k2, k3⟩ := decode_string hT he hje
    have hname : nameOf a replace T t.size = some nm := by
      unfold nameOf; rw [k2, k3, toUSize_succ, ← scanned?_eq _ _ _ _ rfl]; exact hnm
    refine ih h _ (.object o st') (hbl.mono (by simp)) hkd hout hok' hkn
      (closedD_push hcl (by rw [k1]; decide) _) hfr ⟨t.size, by simp, ?_⟩ hg
    rw [hN]
    have := objD_name (show ObjD a replace T o t.size (namesOf ag0 g0 ks0 vs.size) from htop) hname
    rwa [← hnames] at this
  -- the next element
  case case27 i ks vs g ag sl fr room cap strings shared j hj b hb ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    rw [go_arrayNext rfl hj hb] at hg
    exact ih h t (.array o st') hbl rfl hout trivial hkn hcl hfr trivial hg
  -- the next member
  case case32 i ks vs g ag sl fr room cap strings shared j hj b hb hne ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    rw [go_objectNext rfl hj hb] at hg
    exact ih h t (.object o st') hbl rfl hout hin hkn hcl hfr htop hg
  -- an array ends, at the top
  case case28 i ks vs g ag sl room cap strings shared j hj b hb1 hb x ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | array => exact hout.elim
    | object => exact hout.elim
    | nil =>
    rw [go_arrayClose rfl hj hb] at hg
    exact ih h (setRest t o (t.size - o)) .nil trivial rfl rfl (by simp [Inner]) trivial
      (closedD_close hcl (fun _ => Iff.rfl) (fun hk => absurd (hkn.1.symm.trans hk) (by decide)) _) trivial trivial hg
  -- an array ends, in an array
  case case29 i ks vs g ag sl room cap strings shared j hj b hb1 hb x pvs r ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | nil => exact hout.elim
    | object => exact hout.elim
    | array o' st'' =>
    have hb2 : (Stack.array o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    rw [go_arrayClose rfl hj hb] at hg
    exact ih h (setRest t o (t.size - o)) (.array o' st'') hb2 rfl hout trivial hkn.2
      (closedD_close hcl (fun _ => Iff.rfl) (fun hk => absurd (hkn.1.symm.trans hk) (by decide)) _) hfr trivial hg
  -- an array ends, in an object
  case case30 i ks vs g ag sl room cap strings shared j hj b hb1 hb x pks pvs pg pa ps r ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | array o st' =>
    cases st' with
    | nil => exact hout.elim
    | array => exact hout.elim
    | object o' st'' =>
    have hsz' : (setRest t o (t.size - o)).size = t.size := size_setRest ..
    have hb2 : (Stack.object o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    rw [go_arrayClose rfl hj hb] at hg
    have hK := go_kept hb2 hg
    obtain ⟨-, ha⟩ := Fused.close_facts hbl.1 hbl.2 hK (.inl hkn.1)
    refine ih h (setRest t o (t.size - o)) (.object o' st'') hb2 rfl hout.2 (by simpa [Inner] using hout.1) hkn.2
      (closedD_close hcl (fun _ => Iff.rfl) (fun hk => absurd (hkn.1.symm.trans hk) (by decide)) _) hfr.2 ?_ hg
    show ObjD a replace T o' (setRest t o (t.size - o)).size (namesOf pa pg pks (pvs.push x).size)
    rw [hsz', Array.size_push, ← ha]
    exact hfr.1
  -- an object ends, at the top
  case case33 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared hne ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | array => exact hout.elim
    | object => exact hout.elim
    | nil =>
    rw [go_objectClose rfl hj hb] at hg
    have hK := go_kept (st := .nil) trivial hg
    obtain ⟨hst, -⟩ := Fused.close_facts hbl.1 hbl.2 hK (.inr hkn.1)
    have hf : FreshR a replace T o :=
      freshR_of_objD (by rw [hst]; exact htop) (close_nodup hr2 hy)
    exact ih h (setRest t o (t.size - o)) .nil trivial rfl rfl (by simp [Inner]) trivial
      (closedD_close hcl (fun _ => Iff.rfl) (fun _ => hf) _) trivial trivial hg
  -- an object ends, in an array
  case case34 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared pvs r hne ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | nil => exact hout.elim
    | object => exact hout.elim
    | array o' st'' =>
    have hb2 : (Stack.array o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    rw [go_objectClose rfl hj hb] at hg
    have hK := go_kept hb2 hg
    obtain ⟨hst, -⟩ := Fused.close_facts hbl.1 hbl.2 hK (.inr hkn.1)
    have hf : FreshR a replace T o :=
      freshR_of_objD (by rw [hst]; exact htop) (close_nodup hr2 hy)
    exact ih h (setRest t o (t.size - o)) (.array o' st'') hb2 rfl hout trivial hkn.2
      (closedD_close hcl (fun _ => Iff.rfl) (fun _ => hf) _) hfr trivial hg
  -- an object ends, in an object
  case case35 i ks vs g ag sl room cap strings shared0 j hj b hb1 hb xo y hy shared pks pvs pg pa ps r hne ih =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | nil => simp [stackKind] at hkd
    | array => simp [stackKind] at hkd
    | object o st' =>
    cases st' with
    | nil => exact hout.elim
    | array => exact hout.elim
    | object o' st'' =>
    have hsz' : (setRest t o (t.size - o)).size = t.size := size_setRest ..
    have hb2 : (Stack.object o' st'').Below (setRest t o (t.size - o)).size := hbl.2.mono (by have := hbl.1; simp; omega)
    rw [go_objectClose rfl hj hb] at hg
    have hK := go_kept hb2 hg
    obtain ⟨hst, ha⟩ := Fused.close_facts hbl.1 hbl.2 hK (.inr hkn.1)
    have hf : FreshR a replace T o :=
      freshR_of_objD (by rw [hst]; exact htop) (close_nodup hr2 hy)
    refine ih h (setRest t o (t.size - o)) (.object o' st'') hb2 rfl hout.2 (by simpa [Inner] using hout.1) hkn.2
      (closedD_close hcl (fun _ => Iff.rfl) (fun _ => hf) _) hfr.2 ?_ hg
    show ObjD a replace T o' (setRest t o (t.size - o)).size (namesOf pa pg pks (pvs.push y).size)
    rw [hsz', Array.size_push, ← ha]
    exact hfr.1
  -- the end of the text
  case case39 i ks vs g ag sl fr room cap strings shared j hj =>
    intro t st hbl hkd hout hin hkn hcl hfr htop hg
    cases st with
    | array => simp [stackKind] at hkd
    | object => simp [stackKind] at hkd
    | nil =>
    rw [go_textEnd hj] at hg
    have ht : t = T := by injection hg
    subst ht
    exact fun o ho hk => hcl o ho hk (fun h => h)

end

end DirectFresh

/-! ## The whole text -/

/-- Where the options keep lone surrogates and no object has a repeated name if they refuse them, nothing is refused. -/
theorem refused?_none {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hls : o.loneSurrogates ≠ .reject)
    (hf : o.repeatedNames = .reject → ∀ p < t.size, kindAt t p = kObject →
      DirectFresh.FreshR a (o.loneSurrogates == .replace) t p) :
    ∀ (p : Nat) (found : Option (Nat × ParseError.Kind)), found = none → refused? a o t p found = none := by
  intro p found hfd
  unfold refused?
  split
  · next hp =>
    rw [refused?_none hls hf (p + 1) _ ?_]
    subst hfd
    simp only [earlier]
    split
    · rw [ite_eq_right (by cases h : o.loneSurrogates <;> simp_all)]
    · split
      · next hk =>
        split
        · next hr =>
          have := hf (by simpa using hr) p hp hk
          unfold DirectFresh.FreshR at this
          rw [this]; rfl
        · rfl
      · rfl
  · exact hfd
termination_by p => t.size - p

/-- Where `direct` gives a tree, it is the tree that `Json.parseBytes` gives. -/
theorem parseBytes_of_directOf {a : ByteArray} {o : ReadOptions} {j : Json} (hf : directFits a o = true)
    (h : directOf a o = some j) : Json.parseBytes a o = .ok j := by
  simp only [directFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hl, hls⟩, hbom⟩, hs⟩ := hf
  obtain ⟨T, hgo, hG⟩ := direct_go hs h (Array.mkEmpty (reserved a.size)) .nil trivial rfl rfl (by simp [Inner])
  have hidx : indexText a = .complete T := by rw [indexText, hgo]; simp
  have hobj : objection? a o T = none := by
    by_cases hrn : o.repeatedNames = .reject
    · have hr2 : (if o.repeatedNames = .keepLast then (0 : UInt8) else if o.repeatedNames = .keepFirst then 1 else 2) = 2 := by
        simp [hrn]
      have hfr := DirectFresh.direct_fresh hs hr2 h (Array.mkEmpty (reserved a.size)) .nil trivial rfl rfl (by simp [Inner])
        trivial (fun o ho => by simp at ho) trivial trivial hgo
      have hr := refused?_none (a := a) (o := o) (t := T) hls (fun _ => hfr) 0 none rfl
      simp [objection?, overLimit?, hl, earlier, hr]
    · simp [objection?, overLimit?, hl, earlier, hls, hrn]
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
