/-
# Derived inductive types straight from the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

A derived inductive type that is not a structure has the form of `Doc.Node.variant`: a constructor without arguments is a string, its
name; one with arguments is an object with one member, whose name is that of the constructor and whose value has its arguments. The
reader from the text (`variantText`) finds the name, without escapes, among the names of the constructors, and reads the value with
the reader of the constructor (`body`); then the object has to end. Names with escapes, other names, more members, and constructors
whose readers give up make it give up, and the text is read by way of the index, which gives the errors.

The law (`variantLaw`) is that of `variant`: for a string the place of its name (`Doc.Node.place`); for an object with one member,
the slots of `Doc.Node.entries` (`entries_members`), of which only the one of the constructor is not 0.
-/
module

public import JsonLib.Internal.FromFields

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## The reader -/

/-- The reader of the constructor `j` among those with arguments, `f`, and `g` for the others. -/
@[inline] def caseText {γ : Type} (j : Nat) (f : TextReader γ) (g : Nat → TextReader γ) : Nat → TextReader γ := fun k =>
  if k = j then f else g k

/-- No constructor with arguments from here on. -/
@[inline] def noCase {γ : Type} : Nat → TextReader γ := fun _ _ _ _ => .fail

/-- A value of an inductive type whose constructors without arguments have the names `plain` and the values `pk`, and those with
arguments the names `tagged` and the readers `body`, of the values of the objects with one member. -/
@[inline] def variantText {γ : Type} (plain tagged : Array String) (pk : Array γ) (body : Nat → TextReader γ) : TextReader γ :=
  fun o a i =>
    let j := skipWs a i
    if h : j < a.usize then
      if a.uget j (lt_size h) = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e ∧ v % 2 = 0 ∧ Doc.Node.distinctNames plain = true then
          let k := fieldOf a (j + 1) (v / 2 - 1 - (j + 1).toNat) plain 0 plain.size
          if hk : k < pk.size then .ok pk[k] e else .fail
        else .fail
      else if a.uget j (lt_size h) = 0x7B ∧ Doc.Node.distinctNames tagged = true ∧ tagged.size < 4294967296 then
        withNext (nextMember a tagged false 0 (j + 1) true) fun c k =>
          if k < tagged.size then
            match body k o a c with
            | .ok x e1 =>
              let e2 := closeAt a e1
              if e2 ≠ 0 then .ok x e2 else .fail
            | .fail => .fail
          else .fail
      else .fail
    else .fail

/-! ## The law -/

section
variable {a : ByteArray}

theorem caseLaw {γ : Type} {n : Nat} {read : Nat → {d : Doc} → d.Node → d.Decode γ} {j : Nat} {f : TextReader γ}
    {g : Nat → TextReader γ} (hf : TextLaw (read j) f) (hg : ∀ k, k < n → TextLaw (read k) (g k)) :
    ∀ k, k < n → TextLaw (read k) (caseText j f g k) := fun k hk => by
  unfold caseText
  split
  · next h => subst h; exact hf
  · exact hg k hk

theorem noCaseLaw {γ : Type} {n : Nat} {read : Nat → {d : Doc} → d.Node → d.Decode γ} :
    ∀ k, k < n → TextLaw (read k) (noCase (γ := γ) k) := fun _ _ => TextLaw.fail _

/-- Facts for `k < n`, given one by one: the proofs about the constructors of a type, which the deriving handler gives each alone. -/
theorem below_zero {P : Nat → Prop} : ∀ k, k < 0 → P k := fun _ h => absurd h (Nat.not_lt_zero _)

theorem below_succ {P : Nat → Prop} {n : Nat} (h : ∀ k, k < n → P k) (hn : P n) : ∀ k, k < n + 1 → P k := fun k hk => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact h k hk
  · exact hn

/-- A constructor with one argument, whose value is that of the argument. -/
theorem argLaw {α γ : Type} [FromJson α] (g : α → γ) :
    TextLaw (fun n => Doc.Decode.andThen (FromJson.read n) (fun x => Doc.Decode.done (g x)))
      ((FromJson.fromText (α := α)).text.map g) :=
  TextLaw.map (FromJson.fromText (α := α)).law g fun _ _ h => by simp [Doc.Decode.andThen, Doc.Decode.done, h]

/-- A constructor whose arguments are not read from the text: several without names. -/
@[inline] def giveUp {γ : Type} : TextReader γ := fun _ _ _ => .fail

theorem giveUpLaw {γ : Type} (read : {d : Doc} → d.Node → d.Decode γ) : TextLaw read giveUp := TextLaw.fail read

theorem slots_one {t : Array Nat} {p m k : Nat} (hk : k < m) :
    slots t p [some k] (Array.replicate m 0) = (Array.replicate m 0).set k (p + 1) (by simpa using hk) := by
  simp [slots, Array.setIfInBounds, hk]

theorem countP_one {m k v : Nat} (h : k < m) (hv : v ≠ 0) :
    ((Array.replicate m 0).set k v (by simpa using h)).countP (· != 0) = 1 ∧
    ((Array.replicate m 0).set k v (by simpa using h)).findIdx (· != 0) = k ∧
    ((Array.replicate m 0).set k v (by simpa using h)).getD k 0 = v := by
  refine ⟨?_, ?_, by simp [Array.getD_eq_getD_getElem?, h]⟩
  · rw [Array.countP_set]; simp [Array.countP_replicate, hv]
  · rw [Array.findIdx_eq (by simpa using h)]
    refine ⟨by simp [hv], fun j hj => ?_⟩
    simp only [Array.getElem_set, Array.getElem_replicate]
    rw [ite_eq_right (by omega)]
    rfl

/-- The object ends at `cur`. -/
theorem close_closed {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} (hat : At a i0 t0 cur first tk) (hc : closeAt a cur ≠ 0) :
    Closed a i0 t0 (closeAt a cur) (setRest tk t0.size (tk.size - t0.size)) := by
  have h := hc
  simp only [closeAt] at h
  split at h
  case isFalse => exact absurd rfl h
  next hj =>
  split at h
  case isFalse => exact absurd rfl h
  next hcb =>
  have hv : closeAt a cur = skipWs a cur + 1 := by simp only [closeAt]; rw [dite_eq_left hj, ite_eq_left hcb]
  rw [hv]
  obtain ⟨hj0, hb, hlt0, hkeep0⟩ := hat.base
  have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep0 _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
  refine closed_at hat hlt0 hk fun st => ?_
  cases hat with
  | first => exact go_objectEmpty rfl hj0 hb rfl hj hcb
  | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]

theorem variantLaw {γ : Type} {plain tagged : Array String} {pk : Array γ} {body : Nat → TextReader γ}
    {rest : Nat → {d : Doc} → d.Node → d.Decode γ} (hps : pk.size = plain.size)
    (hp : ∀ k (hk : k < pk.size) {d : Doc} (m : d.Node), rest k m = .ok pk[k])
    (hb : ∀ k, k < tagged.size → TextLaw (rest (plain.size + k)) (body k)) :
    TextLaw (fun n => Doc.Decode.andThen (n.variant plain tagged) (fun v => rest v.1 v.2)) (variantText plain tagged pk body) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [variantText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  · -- a string: a constructor without arguments
    next hb0 =>
    split at h
    case isFalse => cases h
    next hc =>
    obtain ⟨hie, hv, hdist⟩ := hc
    split at h
    case isFalse => cases h
    next hk =>
    cases h
    have hkp : _ < plain.size := hps ▸ hk
    obtain ⟨he, hje, -⟩ := string_end hs hj hie
    have k := decode_string (T := t.push (stringEntry (skipWs a i) ((stringEnd a (skipWs a i + 1) false / 2).toUSize)
      (stringEnd a (skipWs a i + 1) false))) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) he hje
    refine ⟨_, growsR_scalar hj (by rw [k.1, byteKind, ite_eq_left hb0]) (by rw [k.1]; decide),
      fun st => go_string rfl hj hb0 rfl rfl hie, fun d hd ho hh => ?_⟩
    have hent := holds_scalar hh
    have k' := decode_string (T := d.packed) (p := t.size) hent he hje
    have hnd : plain.toList.Nodup := by simpa [Doc.Node.distinctNames] using hdist
    have pk' := fieldOf_spec (a := a) (names := plain) (skipWs a i + 1)
      (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) 0 plain.size
    have hname := name_entry hs hj hie hv d t.size hd hent
    have hstr : (node d t.size).isString plain[fieldOf a (skipWs a i + 1)
        (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) plain 0 plain.size] = true := by
      rw [hname, nameIs_eq hv]; exact pk'.1 hkp hkp
    have hpl := Doc.Node.place_eq hnd hkp hstr (Nat.zero_le _)
    have hcode : (node d t.size).code = kString := by
      simp only [Doc.Node.code, node_slot, k'.1]
    simp only [Doc.Node.variant, hcode, ite_true, hpl, hkp, Doc.Decode.andThen]
    exact hp _ hk _
  · -- an object with one member: a constructor with arguments
    next hb0 =>
    split at h
    case isFalse => cases h
    next hc =>
    obtain ⟨hb1, hdist, hsz⟩ := hc
    have hat := At.first (t0 := t) hj hb1
    have hne : nextMember a tagged false 0 (skipWs a i + 1) true ≠ 0 := by
      intro h0; simp only [withNext, h0, ite_true] at h; cases h
    obtain ⟨c, k, heq, hc0, -, hnx⟩ := nextMember_spec hs (Nat.zero_le _) _ true hat hne
    obtain ⟨tu, cur, first, hatu, hlt0, hle, hkeep, hunk, hskip, hkn, -, hname⟩ := hnx
    rw [heq, withNext_pack hc0 (by omega)] at h
    split at h
    case isFalse => cases h
    next hk =>
    split at h
    case h_2 => cases h
    next x1 e1 hx =>
    split at h
    case isFalse => cases h
    next hc2 =>
    cases h
    obtain ⟨y, hy, hyent, hgo⟩ := hname hk
    have htu : tu.size = t.size + 1 := by
      have : ¬ (t.size + 1 < tu.size) := fun h' => by simp at hle; have := hskip (by simpa using h'); cases this
      simp at hle; omega
    obtain ⟨t1, hg1, hgo1, hr1⟩ := (hb k hk).holds hx hs (tu.push y)
    have l1 := hg1.lt
    simp only [Array.size_push] at l1
    have hk1 : ∀ q ≤ t.size, entryAt t1 q = entryAt (t.push (openEntry (skipWs a i) 3)) q := fun q hq => by
      rw [hg1.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep q (by simp; omega)]
    have hat2 : At a i t e1 false t1 :=
      .next hj hb1 (by omega) hk1 (fun st => by rw [hgo, hgo1])
    have hcl := close_closed hat2 hc2
    have hnd : tagged.toList.Nodup := by simpa [Doc.Node.distinctNames] using hdist
    generalize hT : setRest t1 t.size (t1.size - t.size) = T at hcl
    have hTs : T.size = t1.size := by rw [← hT]; simp
    have hTe : ∀ q, q ≠ t.size → entryAt T q = entryAt t1 q := fun q hq => by rw [← hT, entryAt_setRest_ne hq]
    have hy1 : entryAt t1 (t.size + 1) = y := by
      rw [hg1.keep _ (by simp; omega), entryAt_push, ite_eq_left htu.symm]
    have hsz2 : t.size + 1 + 1 + sizeAt T (t.size + 1 + 1) = T.size := by
      rw [sizeAt_congr (hTe _ (by omega)), hTs]
      have := hg1.size; simp only [Array.size_push, htu] at this; omega
    have hyT : entryAt T (t.size + 1) = y := by rw [hTe _ (by omega), hy1]
    have hm : ReadMembers a tagged false T (t.size + 1) 0 [some k] :=
      ⟨Nat.zero_le _, hk, by omega, ⟨fun d' hd' hp' => hy d' _ hd' (by rw [hp', hyT]), (hyent T _ hyT).2⟩, hsz2⟩
    have hfr : o.repeatedNames = .reject → Fresh a (o.loneSurrogates == .replace) T t.size T.size := fun hr => by
      have hlt := hcl.grows.lt
      refine Fresh.head (fun _ => ?_) (Fresh.cons (by rw [(hyent T _ hyT).1]; decide) ?_)
      · have hstop : stopAt T t.size = T.size := by simp only [stopAt, hcl.rest]; omega
        rw [hstop]
        exact ⟨Nat.le_refl _, members_fresh hnd hm fun x hx => by simp at hx⟩
      · have f1 := (hg1.fresh hr).congr (t' := T) (Nat.le_refl _) (by omega) (fun q h1 _ => hTe q (by simp at h1; omega))
        simp only [Array.size_push, htu] at f1
        rw [hTs]; exact f1
    refine ⟨_, ⟨hcl.grows, hfr⟩, hcl.go, fun d hd ho hh => ?_⟩
    have e0 : entryAt d.packed t.size = entryAt T t.size := hh.2 t.size (Nat.le_refl _) hcl.grows.lt
    have hcode : (node d t.size).code = kObject := by
      simp only [Doc.Node.code, node_slot, kindAt, e0]; have := hcl.kind; simp only [kindAt] at this; exact this
    have hin : (node d t.size).entriesInside = T.size - (t.size + 1) := by
      simp only [Doc.Node.entriesInside, node_slot, e0, hcl.rest]; omega
    have hent := entries_members hd hh hnd hcode hin hm (unknown := some (Doc.Node.nameError plain tagged)) (fun h => by cases h)
    rw [slots_one hk] at hent
    obtain ⟨c1, c2, c3⟩ := countP_one hk (v := t.size + 1 + 1) (by omega)
    have hks : ¬ (kObject = kString) := by decide
    simp only [Doc.Node.variant, hcode, hks, ite_false, ite_true, hent, c1, c2, c3, Doc.Decode.andThen]
    have hh1 : Holds d t1 (tu.push y).size := ⟨by have := hh.1; omega, fun q h1 h2 => by
      simp only [Array.size_push] at h1
      rw [hh.2 q (by omega) (by omega), hTe q (by omega)]⟩
    have := hr1 d hd ho hh1
    simpa [htu] using this

end

end JsonLib.Internal
