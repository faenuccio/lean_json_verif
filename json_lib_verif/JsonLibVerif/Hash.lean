/-
# The hash of a tree

`Json.hash_eq`: equal trees have equal hashes, whatever the order of the members.
-/
module

public import JsonLibVerif.Equal

public section

namespace JsonLib

open JsonSpec Internal

/-! ## The model -/

mutual
/-- The hash as a recursive function. -/
@[expose] def Json.hashValue : Json → UInt64
  | .null => hashScalar .null
  | .bool b => hashScalar (.bool b)
  | .number n c x h => hashScalar (.number n c x h)
  | .str s => hashScalar (.str s)
  | .arr ⟨es⟩ => Json.hashElements (hashStart false) es
  | .obj ns ⟨vs⟩ => Json.hashMembers (hashStart true) ns.keys.toList vs
@[expose] def Json.hashElements (acc : UInt64) : List Json → UInt64
  | [] => acc
  | v :: vs => Json.hashElements (mixHash acc v.hashValue) vs
@[expose] def Json.hashMembers (acc : UInt64) (ks : List String) : List Json → UInt64
  | [] => acc
  | v :: vs => match ks with
    | [] => acc
    | k :: ks => Json.hashMembers (acc + mixHash (hash k) v.hashValue) ks vs
end

namespace Internal

@[expose] def tailHash (isObject : Bool) (ns : Array String) (vs : Array Json) (i : Nat) (acc : UInt64) : UInt64 :=
  if isObject then Json.hashMembers acc (ns.toList.drop i) (vs.toList.drop i)
  else Json.hashElements acc (vs.toList.drop i)

/-- What is returned in the end, if the innermost array or object has the hash `h`. -/
@[expose] def Hashing.finish : Hashing → UInt64 → UInt64
  | .nil, h => h
  | .cons o ns vs i acc rest, h => rest.finish (tailHash o ns vs i (hashStep o ns (i - 1) acc h))

theorem hashFrom_eq : ∀ (n : Nat) {isObject : Bool} {names : Array String} {values : Array Json} {i : Nat} {acc : UInt64}
    {rest : Hashing}, sizeOf (values.toList.drop i) + rest.remaining ≤ n →
    hashFrom isObject names values i acc rest = rest.finish (tailHash isObject names values i acc) := by
  intro n
  induction n with
  | zero =>
    intro o names values i acc rest h
    have : 0 < sizeOf (values.toList.drop i) := by cases values.toList.drop i <;> simp <;> omega
    omega
  | succ n ih =>
    intro o names values i acc rest hn
    rw [hashFrom.eq_def]
    split
    · next h =>
      have hs := sizeOf_drop' h.1
      have hd : values.toList.drop i = values[i] :: values.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using h.1)]; simp
      have e : tailHash o names values i acc =
          tailHash o names values (i + 1) (hashStep o names i acc values[i].hashValue) := by
        unfold tailHash hashStep
        rw [hd]
        cases o with
        | false => simp [Json.hashElements]
        | true =>
          have hk : i < names.size := h.2.resolve_left (by simp)
          have : names.toList.drop i = names.getD i "" :: names.toList.drop (i + 1) := by
            rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp [hk]
          simp [Json.hashMembers, this]
      rw [e]
      split
      · next es hes =>
        rw [hes] at hs ⊢
        rw [ih (by
          obtain ⟨es⟩ := es
          simp [Hashing.remaining] at hs ⊢; omega)]
        obtain ⟨es⟩ := es
        simp [Hashing.finish, tailHash, Json.hashValue]
      · next ns vs hes =>
        rw [hes] at hs ⊢
        rw [ih (by
          obtain ⟨vs⟩ := vs
          simp [Hashing.remaining] at hs ⊢; omega)]
        obtain ⟨vs⟩ := vs
        simp [Hashing.finish, tailHash, Json.hashValue]
      · next h1 h2 =>
        rw [ih (by omega)]
        congr 3
        cases hv : values[i] using Json.casesOn with
        | arr es => exact absurd hv (h1 es)
        | obj ns vs => exact absurd hv (h2 ns vs)
        | _ => rw [Json.hashValue]
    · next h =>
      have e : tailHash o names values i acc = acc := by
        unfold tailHash
        by_cases hv : i < values.size
        · cases o with
          | false => exact absurd ⟨hv, .inl rfl⟩ h
          | true =>
            have hd : values.toList.drop i = values[i] :: values.toList.drop (i + 1) := by
              rw [List.drop_eq_getElem_cons (by simpa using hv)]; simp
            have : names.toList.drop i = [] := List.drop_eq_nil_of_le (by simp [hv] at h ⊢; exact h)
            simp [this, hd, Json.hashMembers]
        · have : values.toList.drop i = [] := List.drop_eq_nil_of_le (by simp at hv ⊢; exact hv)
          cases o <;> simp [this, Json.hashMembers, Json.hashElements]
      rw [e]
      cases rest with
      | nil => rfl
      | cons o' ns vs i' acc' rest => exact ih (by simp only [Hashing.remaining] at hn; omega)

/-! ## Equal trees -/

theorem hashElements_congr : ∀ {vs ws : List Json} {acc : UInt64}, vs.length = ws.length →
    (∀ (i : Nat) (v w : Json), vs[i]? = some v → ws[i]? = some w → v.hashValue = w.hashValue) →
    Json.hashElements acc vs = Json.hashElements acc ws
  | [], [], _, _, _ => rfl
  | v :: vs, w :: ws, acc, hl, h => by
    rw [Json.hashElements, Json.hashElements, h 0 v w rfl rfl]
    exact hashElements_congr (by simpa using hl) fun i v' w' hv hw => h (i + 1) v' w' (by simpa using hv) (by simpa using hw)

theorem hashMembers_eq : ∀ {ks : List String} {vs : List Json} {acc : UInt64}, Json.hashMembers acc ks vs =
    (ks.zip (vs.map Json.hashValue)).foldl (fun acc p => acc + mixHash (hash p.1) p.2) acc
  | [], [], _ | _ :: _, [], _ | [], _ :: _, _ => by simp [Json.hashMembers]
  | k :: ks, v :: vs, acc => by
    rw [Json.hashMembers, hashMembers_eq]; simp

theorem nodup_zip {α β : Type} {ks : List α} {vs : List β} (h : ks.Nodup) : (ks.zip vs).Nodup := by
  have := Json.nodup_names_zip (vs := vs) h
  rw [JsonSpec.names, List.nodup_iff_pairwise_ne, List.pairwise_map] at this
  rw [List.nodup_iff_pairwise_ne]
  exact this.imp fun h e => h (congrArg _ e)

/-- Each member of the first object, with the hash of its value, is one of the second. -/
theorem members_sub {ks ks' : List String} {vs vs' : List Json} (hn : ks.Nodup) (hn' : ks'.Nodup)
    (h : Value.Equiv (.object (mems ks vs)) (.object (mems ks' vs')))
    (hh : ∀ v ∈ vs, ∀ w ∈ vs', Value.Equiv v.value w.value → v.hashValue = w.hashValue) :
    ∀ p ∈ ks.zip (vs.map Json.hashValue), p ∈ ks'.zip (vs'.map Json.hashValue) := by
  intro p hp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [List.getElem?_zip_eq_some, List.getElem?_map] at hi
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 h2
  cases h with
  | object hd h =>
    have l1 : Value.lookup (mems ks vs) p.1.toList = some v.value := by rw [lookup_mems hn h1, hv]; rfl
    obtain ⟨j, s, w, es, h3, h4⟩ := lookup_mems_some ((hd p.1.toList).1 (by rw [l1]; rfl))
    cases toList_inj.1 es
    have hq := h _ _ _ l1 (by rw [lookup_mems hn' h3, h4]; rfl)
    refine List.mem_of_getElem? (i := j) ?_
    rw [List.getElem?_zip_eq_some, List.getElem?_map, h4]
    exact ⟨h3, by rw [← e, hh v (List.mem_of_getElem? hv) w (List.mem_of_getElem? h4) hq]; rfl⟩

theorem mem_named {ks : Array String} {vs : Array Json} {v : Json} (h : v ∈ named ks vs) : v ∈ vs := by
  unfold named at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.1 h; simp
  · exact h

theorem hashValue_named (ns : Names) (vs : Array Json) : (Json.obj ns vs).hashValue =
    Json.hashMembers (hashStart true) ns.keys.toList (named ns.keys vs).toList := by
  obtain ⟨vs⟩ := vs
  rw [Json.hashValue, hashMembers_eq, hashMembers_eq]
  unfold named
  split
  · rw [← zip_take _ (vs.map Json.hashValue)]
    simp [List.map_take]
  · rfl

theorem hashValue_congr : ∀ (n : Nat) {a b : Json}, sizeOf a ≤ n → Value.Equiv a.value b.value → a.hashValue = b.hashValue := by
  intro n
  induction n with
  | zero =>
    intro a b h
    cases a using Json.casesOn <;>
      simp only [Json.null.sizeOf_spec, Json.bool.sizeOf_spec, Json.number.sizeOf_spec, Json.str.sizeOf_spec,
        Json.arr.sizeOf_spec, Json.obj.sizeOf_spec] at h <;> omega
  | succ n ih =>
    intro a b hn h
    by_cases ha : ∃ es es', a = .arr es ∧ b = .arr es'
    · obtain ⟨es, es', rfl, rfl⟩ := ha
      obtain ⟨hl, h⟩ := same_iff.1 (equiv_arr.1 h)
      obtain ⟨es⟩ := es
      obtain ⟨es'⟩ := es'
      rw [Json.hashValue, Json.hashValue]
      refine hashElements_congr hl fun i v w hv hw => ih ?_ (h i v w hv hw)
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hv)
      simp at hn; omega
    by_cases ho : ∃ ks vs ks' vs', a = .obj ks vs ∧ b = .obj ks' vs'
    · obtain ⟨ks, vs, ks', vs', rfl, rfl⟩ := ho
      rw [value_named, value_named] at h
      have hh : ∀ v ∈ (named ks.keys vs).toList, ∀ w : Json, Value.Equiv v.value w.value → v.hashValue = w.hashValue := by
        intro v hv w hq
        refine ih ?_ hq
        have := Array.sizeOf_lt_of_mem (mem_named (Array.mem_toList_iff.1 hv))
        simp at hn; omega
      have hp : (ks.keys.toList.zip ((named ks.keys vs).toList.map Json.hashValue)).Perm
          (ks'.keys.toList.zip ((named ks'.keys vs').toList.map Json.hashValue)) :=
        (List.perm_ext_iff_of_nodup (nodup_zip ks.distinct) (nodup_zip ks'.distinct)).2 fun p =>
          ⟨members_sub ks.distinct ks'.distinct h (fun v hv w _ => hh v hv w) p,
            members_sub ks'.distinct ks.distinct h.symm (fun w _ v hv hq => (hh v hv w hq.symm).symm) p⟩
      rw [hashValue_named, hashValue_named, hashMembers_eq, hashMembers_eq]
      exact hp.foldl_eq' (fun x _ y _ z => by
        rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm (mixHash _ _)]) _
    · have hb := (scalarEqual_iff (fun es es' h1 h2 => ha ⟨es, es', h1, h2⟩)
        (fun ks vs ks' vs' h1 h2 => ho ⟨ks, vs, ks', vs', h1, h2⟩)).2 h
      cases a using Json.casesOn <;> cases b using Json.casesOn <;> simp_all [scalarEqual, Json.hashValue]

end Internal

namespace Json

theorem hash_eq_hashValue (j : Json) : hash j = mixHash 0 j.hashValue := by
  show hashFrom false #[] #[j] 0 0 .nil = _
  rw [hashFrom_eq _ (Nat.le_refl _)]
  simp [Hashing.finish, tailHash, hashElements]

/-- **Equal trees have equal hashes.** -/
theorem hash_eq {a b : Json} (h : (a == b) = true) : hash a = hash b := by
  rw [hash_eq_hashValue, hash_eq_hashValue, hashValue_congr _ (Nat.le_refl _) (beq_iff.1 h)]

instance : LawfulHashable Json := ⟨fun _ _ => hash_eq⟩

end Json

end JsonLib
