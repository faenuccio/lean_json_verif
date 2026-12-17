/-
# Every object has as many values as names

The type `Json` does not say so, and `Json.value` would drop what is left over. `toJson_balanced`,
`Json.parseBytes_balanced`: the library returns no tree in which the numbers differ.
-/
module

public import JsonLibVerif.Build

public section

namespace JsonLib

mutual
/-- In the tree, every object has as many values as names. -/
@[expose] def Json.Balanced : Json → Prop
  | .arr ⟨es⟩ => Json.AllBalanced es
  | .obj names ⟨vs⟩ => names.keys.size = vs.length ∧ Json.AllBalanced vs
  | .null | .bool _ | .num _ | .str _ => True
@[expose] def Json.AllBalanced : List Json → Prop
  | [] => True
  | v :: vs => v.Balanced ∧ Json.AllBalanced vs
end

theorem Json.allBalanced_iff {vs : List Json} : AllBalanced vs ↔ ∀ v ∈ vs, v.Balanced := by
  induction vs with
  | nil => simp [AllBalanced]
  | cons v vs ih => rw [AllBalanced, ih]; simp

theorem Json.balanced_arr {es : Array Json} : (Json.arr es).Balanced ↔ ∀ v ∈ es, v.Balanced := by
  obtain ⟨es⟩ := es; rw [Balanced, allBalanced_iff]; simp

theorem Json.balanced_obj {names : Names} {vs : Array Json} :
    (Json.obj names vs).Balanced ↔ names.keys.size = vs.size ∧ ∀ v ∈ vs, v.Balanced := by
  obtain ⟨vs⟩ := vs; rw [Balanced, allBalanced_iff]; simp

namespace Internal

variable {d : Doc}

/-- `selectMembers` keeps values that it was given. -/
theorem selectMembers_balanced {last : Bool} {ks : Array String} {vs : Array Json} (h : ∀ v ∈ vs, v.Balanced) :
    (selectMembers last ks vs).1.size = (selectMembers last ks vs).2.size ∧
      ∀ v ∈ (selectMembers last ks vs).2, v.Balanced := by
  rw [selectMembers_eq]
  refine ⟨(selected last _).size, ?_⟩
  have key : ∀ (l : List (String × Json)) (s : Array String × Array Json × Std.TreeMap String Nat),
      (∀ m ∈ l, m.2.Balanced) → (∀ v ∈ s.2.1, v.Balanced) → ∀ v ∈ (l.foldl (selectStep last) s).2.1, v.Balanced := by
    intro l
    induction l with
    | nil => intro s _ h; exact h
    | cons m l ih =>
      intro s hl h
      refine ih _ (fun m hm => hl m (by simp [hm])) ?_
      have hm := hl m (by simp)
      obtain ⟨ks, vs, t⟩ := s
      obtain ⟨k, v⟩ := m
      unfold selectStep
      simp only
      split
      · intro w hw
        rcases Array.mem_push.1 hw with hw | rfl
        · exact h w hw
        · exact hm
      · intro w hw
        cases last with
        | false => exact h w hw
        | true =>
          simp only [ite_true, Array.set!_eq_setIfInBounds] at hw
          rcases Array.mem_or_eq_of_mem_setIfInBounds hw with hw | rfl
          · exact h w hw
          · exact hm
  exact key _ _ (fun m hm => h _ (by simpa using (List.of_mem_zip (a := m.1) (b := m.2) hm).2)) (by simp)

theorem mkObject_balanced {entry stop : Nat} {guess : Names} {ks : Array String} {vs : Array Json} {j : Json}
    (hl : ks.size = vs.size) (h : ∀ v ∈ vs, v.Balanced) (e : mkObject d entry stop guess ks vs = .ok j) : j.Balanced := by
  unfold mkObject at e
  rcases Names.ofKeysLike?_eq guess ks with ⟨n, e', hk, _⟩ | ⟨e', _⟩
  · rw [e'] at e; cases e
    exact Json.balanced_obj.2 ⟨hk ▸ hl, h⟩
  · rw [e'] at e
    have select : ∀ last : Bool, (match Names.ofKeys? (selectMembers last ks vs).1 with
        | some names => Except.ok (Json.obj names (selectMembers last ks vs).2)
        | none => Except.ok (ε := d.Error) Json.null) = .ok j → j.Balanced := by
      intro last e
      obtain ⟨h1, h2⟩ := selectMembers_balanced (last := last) (ks := ks) h
      rcases Names.ofKeys?_eq (selectMembers last ks vs).1 with ⟨n, e', hk, _⟩ | ⟨e', _⟩
      · rw [e'] at e; cases e
        exact Json.balanced_obj.2 ⟨hk ▸ h1, h2⟩
      · rw [e'] at e; cases e; rw [Json.Balanced]; trivial
    cases ho : d.options.repeatedNames with
    | keepLast => simp only [ho] at e; exact select true e
    | keepFirst => simp only [ho] at e; exact select false e
    | reject | keepAll => simp only [ho] at e; cases e

theorem numberJson_num (a : ByteArray) (i e : USize) : ∃ n, numberJson a i e = .num n := by
  unfold numberJson
  split
  · exact ⟨_, rfl⟩
  unfold shortNumber
  dsimp only
  split
  · exact ⟨_, smallNumbers_get _⟩
  · exact ⟨_, rfl⟩

theorem scalar_balanced {p k : Nat} {j : Json} (e : scalar d p k = .ok j) : j.Balanced := by
  unfold scalar at e
  simp only at e
  split at e
  · split at e
    · cases e; rw [jsonEmpty, Json.Balanced]; trivial
    · split at e
      · cases e; rw [Json.Balanced]; trivial
      · cases e
  · split at e
    · obtain ⟨n, h⟩ := numberJson_num d.bytes (Internal.node d p).start.toUSize (Internal.node d p).endOf.toUSize
      rw [h] at e
      cases e; rw [Json.Balanced]; trivial
    · split at e
      · cases e; rw [Json.Balanced]; trivial
      · cases e; split
        · rw [jsonTrue, Json.Balanced]; trivial
        · rw [jsonFalse, Json.Balanced]; trivial

/-- The arrays and objects around the innermost one: in an object the name of the open member has been read, but not its
value. -/
@[expose] def Frames.Balanced : Frames → Prop
  | .nil => True
  | .cons o _ _ ks vs r => (o = true → ks.size = vs.size + 1) ∧ (∀ v ∈ vs, v.Balanced) ∧ r.Balanced

/-- The induction hypothesis: from the entry `p` on, with `m` open arrays and objects, all goes well. -/
private def Good (d : Doc) (p m : Nat) : Prop :=
  ∀ {isObject : Bool} {entry stop : Nat} {names : Array String} {values : Array Json} {rest : Frames}
    {strings : Array String} {shared : Array Names} {j : Json}, rest.length = m →
    (isObject = true → names.size = values.size) → (∀ v ∈ values, v.Balanced) → rest.Balanced →
    buildFrom d p isObject entry stop names values rest strings shared = .ok j → j.Balanced

private theorem push_balanced {vs : Array Json} {v : Json} (h : ∀ v ∈ vs, v.Balanced) (hv : v.Balanced) :
    ∀ w ∈ vs.push v, w.Balanced := by
  intro w hw
  rcases Array.mem_push.1 hw with hw | rfl
  · exact h w hw
  · exact hv

private theorem putBack_balanced {p : Nat} {v : Json} {rest : Frames} {strings : Array String} {shared : Array Names}
    {j : Json} (H : ∀ m < rest.length, Good d p m) (hv : v.Balanced) (hr : rest.Balanced)
    (e : putBack d p v rest strings shared = .ok j) : j.Balanced := by
  cases rest with
  | nil => cases e; exact hv
  | cons o en s ks vs r =>
    obtain ⟨h1, h2, h3⟩ := hr
    exact H r.length (by simp [Frames.length]) rfl (fun h => by rw [h1 h, Array.size_push]) (push_balanced h2 hv) h3 e

private theorem valueStep_balanced {p q : Nat} (hle : p ≤ q) (H : ∀ p', p < p' → ∀ m, Good d p' m)
    {isObject : Bool} {entry stop : Nat} {names : Array String} {values : Array Json} {rest : Frames}
    {strings : Array String} {shared : Array Names} {j : Json} (h1 : isObject = true → names.size = values.size + 1)
    (h2 : ∀ v ∈ values, v.Balanced) (h3 : rest.Balanced)
    (e : valueStep d q isObject entry stop names values rest strings shared = .ok j) : j.Balanced := by
  unfold valueStep at e
  simp only at e
  split at e
  · exact H (q + 1) (by omega) _ (rest := .cons isObject entry stop names values rest) rfl (fun _ => rfl) (by simp)
      ⟨h1, h2, h3⟩ e
  · split at e
    · next v hv =>
      exact H (q + 1) (by omega) _ rfl (fun h => by rw [h1 h, Array.size_push]) (push_balanced h2 (scalar_balanced hv)) h3 e
    · cases e

private theorem good : ∀ (n p : Nat), d.packed.size - p ≤ n → ∀ m, Good d p m := by
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro p hn m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro isObject entry stop names values rest strings shared j hm h1 h2 h3 e
      subst hm
      by_cases hp : p < stop ∧ p < d.packed.size
      · first
        | omega
        | have H : ∀ p', p < p' → ∀ m, Good d p' m := fun p' h => ih p' (by omega)
          cases isObject with
          | false =>
            rw [buildFrom_element hp.1 hp.2] at e
            exact valueStep_balanced (Nat.le_refl _) H (fun h => by cases h) h2 h3 e
          | true =>
            have h1 := h1 rfl
            have e : _ = Except.ok j := e
            rw [buildFrom.eq_def, dite_eq_left hp] at e
            simp only [ite_true] at e
            split at e
            · exact valueStep_balanced (Nat.le_add_right _ _) H (fun _ => by rw [Array.size_push, h1]) h2 h3 e
            · split at e
              · exact valueStep_balanced (Nat.le_add_right _ _) H (fun _ => by rw [Array.size_push, h1]) h2 h3 e
              · cases e
      · have harr : (Json.arr values).Balanced := Json.balanced_arr.2 h2
        rw [buildFrom.eq_def, dite_eq_right hp] at e
        cases isObject with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at e
          refine putBack_balanced (strings := strings) (shared := shared) ihm harr h3 ?_
          cases rest <;> exact e
        | true =>
          simp only [ite_true] at e
          split at e
          · cases e
          · next v hv =>
            have hv := mkObject_balanced (h1 rfl) h2 hv
            cases rest with
            | nil => cases e; exact hv
            | cons o en s ks vs r => exact putBack_balanced (strings := strings) ihm hv h3 e

end Internal

open Internal

/-- **The tree of a node** has in every object as many values as names. -/
theorem Doc.Node.toJson_balanced {d : Doc} {n : d.Node} {j : Json} (h : n.toJson = .ok j) : j.Balanced := by
  unfold Doc.Node.toJson at h
  simp only at h
  split at h
  · exact good _ _ (Nat.le_refl _) _ (rest := .nil) rfl (fun _ => rfl) (by simp) trivial h
  · exact scalar_balanced h

theorem Json.parseBytes_balanced {a : ByteArray} {o : ReadOptions} {j : Json} (h : Json.parseBytes a o = .ok j) :
    j.Balanced := by
  unfold Json.parseBytes at h
  split at h
  · cases h
  · split at h
    · next hj => cases h; exact Doc.Node.toJson_balanced hj
    · split at h <;> cases h

end JsonLib
