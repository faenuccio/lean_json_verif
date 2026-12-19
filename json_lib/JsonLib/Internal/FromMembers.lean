/-
# Derived structures straight from the text, members in any order

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Where the reader of `JsonLib.Internal.FromFields`, at field `i`, finds the member `n` of a later field, `switchText` looks at the
rest of the object. The fields before `i` are marked as read (`readBefore`). From the pending member, `scanMembers` goes through the
rest of the object in the order of the text: for each name, without escapes, it finds the field, searching from the next one first,
keeps the position of the value, and skips the value (`skipFrom`); members with other names are skipped, unless the type is
`json_strict`. A repeated name, a field already read, or a name with an escape makes it give up. If the field `i` has a default and
the members after `n` are in the order of the fields, all after `n`, the field is absent and the rest is read in order, known to be
ordered. Otherwise the value of each field from `i` on is read, in the order of the fields, at its position, or takes the default
(`posField`, `posDone`), with the values of the fields before `i` kept. Each value is skipped at most once and read once. The reading
at positions has a part at every field, which the switch at that field calls.

The law of the scan (`scan_spec`) gives the entries of the object and, for each field, those of its value, as the indexer makes them.
That of the reading at positions (`PosLaw`) is composed field by field as the reader is; the reader of a field, which reads from a
position with the entries before it, obeys its law there, and the entries it gives are those of the scan, since `go` is a function
(`index_after`). `switchLaw` concludes the `RestLaw` of the switch at field `i`; where the rest is read in order, it is the law of
the field taken as absent.
-/
module

public import JsonLib.Internal.FromFields

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## The reader -/

/-- The members from `cur` on, which is after the `{` if `first` and else after a value: for each field the position of its
value in `s` (0: absent so far), then the position after the object, then 1 if the names of fields came in the order of the fields
(from `last` on, if `ordered`). Empty if there is no object, or a name is repeated, has an escape, or is unknown and `skip` false. -/
def scanMembers (a : @& ByteArray) (names : @& Array String) (skip : Bool) (cur : USize) (first : Bool) (last : Nat)
    (ordered : Bool) (s : Array Nat) : Array Nat :=
  let j := skipWs a cur
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x7D then (s.push (j + 1).toNat).push (if ordered then 1 else 0)
    else if first || b == 0x2C then
      let i := if first then j else j + 1
      let q := skipWs a i
      if hq : q < a.usize then
        if a.uget q (lt_size hq) = 0x22 then
          let v := stringEnd a (q + 1) false
          let e := (v / 2).toUSize
          if i < e ∧ v % 2 = 0 then
            let c := skipWs a e
            if hc : c < a.usize then
              if a.uget c (lt_size hc) = 0x3A then
                let k := fieldFrom a (q + 1) (v / 2 - 1 - (q + 1).toNat) names last
                let stop := skipFrom a (2 * a.size + 2) 1023 .value (c + 1)
                if _h : stop ≠ 0 ∧ cur < stop then
                  if hk : k < s.size then
                    if s[k] = 0 then
                      scanMembers a names skip stop false (k + 1) (ordered && decide (last ≤ k)) (s.set k (c + 1).toNat)
                    else #[]
                  else if skip then scanMembers a names skip stop false last ordered s else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]
termination_by USize.size - cur.toNat
decreasing_by
  all_goals exact Nat.sub_lt_sub_left (USize.toNat_lt_size _) (USize.lt_iff_toNat_lt.1 _h.2)

/-- The rest of the second pass: given the positions of the values and the position after the object. -/
abbrev PosCont (γ : Type) : Type := Array Nat → USize → TextResult γ

/-- The field `k`, read by `r` at its position, or absent with the default `dflt`; then `next`. -/
@[inline] def posField {β γ : Type} (o : ReadOptions) (a : @& ByteArray) (r : TextReader β) (dflt : Option β) (k : Nat)
    (next : β → PosCont γ) : PosCont γ := fun s e =>
  let c := s.getD k 0
  if c ≠ 0 then
    match r o a c.toUSize with
    | .ok x _ => next x s e
    | .fail => .fail
  else
    match dflt with
    | some x => next x s e
    | none => .fail

/-- The end of the second pass, with the result `x`. -/
@[inline] def posDone {γ : Type} (x : γ) : PosCont γ := fun _ e => .ok x e

/-- The positions of the values of the fields before `i`, which are read: not 0, so that their names, if they come again, make
`scanMembers` give up. -/
@[inline] def readBefore (n i : Nat) : Array Nat := Array.ofFn (n := n) fun k => if k.1 < i then 1 else 0

/-- The rest of the object, from the field `i` on, when the next member is the later field `n`, whose value is at `v`: the members
from there are found by `scanMembers`. If the field `i` has a default, with which the rest is `kd`, and the members after `n` come in
the order of the fields, all after `n`, the field is absent, and `kd` reads the rest in order, knowing it is `ordered`. Otherwise
`body` reads the members, in any order, at their positions. -/
@[inline] def switchText {γ : Type} (a : @& ByteArray) (names : @& Array String) (skip : Bool) (i : Nat) (body : PosCont γ)
    (kd : Option (Cont γ)) : Cont γ := fun v n _ =>
  if _h : i < n ∧ n < names.size then
    let s1 := (readBefore names.size i).setIfInBounds n v.toNat
    let stop := skipFrom a (2 * a.size + 2) 1023 .value v
    if stop ≠ 0 ∧ v < stop ∧ v ≠ 0 then
      let s := scanMembers a names skip stop false (n + 1) true s1
      if s.size = names.size + 2 then
        match kd with
        | some kd => if s.getD (names.size + 1) 0 = 1 then kd v n true else body s (s.getD names.size 0).toUSize
        | none => body s (s.getD names.size 0).toUSize
      else .fail
    else .fail
  else .fail

/-! ## What is read -/

/-- The members of `t` from the entry `p` up to its end: those with the names of the distinct places `some k` in `names`, in any
order, and, if `skip`, members `none` with names that are not in `names`. -/
def AnyMembers (a : ByteArray) (names : Array String) (skip : Bool) (t : Array Nat) : Nat → List (Option Nat) → Prop
  | p, [] => p = t.size
  | p, some k :: ks => ∃ h : k < names.size, some k ∉ ks ∧ p + 1 < t.size ∧ NameIs a t p names[k] ∧
      AnyMembers a names skip t (p + 1 + sizeAt t (p + 1)) ks
  | p, none :: ks => skip = true ∧ p + 1 < t.size ∧ NotName a names t p ∧
      AnyMembers a names skip t (p + 1 + sizeAt t (p + 1)) ks

/-- At `c` is a value whose entries, after the entries `tq` with `q` of them, are those of `T` from `q` on. -/
def PosOK (a : ByteArray) (t0 : Array Nat) (T : Array Nat) (c : USize) (q : Nat) : Prop :=
  ∃ tq t2 : Array Nat, ∃ e2 : USize, tq.size = q ∧ t0.size < q ∧ t2.size ≤ T.size ∧
    (∀ r, q ≤ r → r < t2.size → entryAt T r = entryAt t2 r) ∧ ∀ st, go a .value c tq st = go a .after e2 t2 st

/-- The positions `s` of the values of the fields, against the members `ks` of the object after the entries `t0`. -/
def PosFacts (a : ByteArray) (names : Array String) (i : Nat) (t0 : Array Nat) (p : Nat) (t' : Array Nat) (ks : List (Option Nat))
    (s : Array Nat) : Prop :=
  ∀ k, i ≤ k → k < names.size → (s.getD k 0 = 0 → slotOf t' p ks k = 0) ∧
    (s.getD k 0 ≠ 0 → PosOK a t0 t' (s.getD k 0).toUSize (slotOf t' p ks k))

/-- What the rest `kt` of the second pass does, from the field `i` on, against the rest `kr` of the derived reader. -/
structure PosLaw {γ : Type} (o : ReadOptions) (a : ByteArray) (names : Array String) (i : Nat) (kt : PosCont γ)
    (kr : {d : Doc} → d.Node → Array Nat → d.Decode γ) : Prop where
  holds : ∀ {s : Array Nat} {e e' : USize} {y : γ}, kt s e = .ok y e' → a.size < USize.size →
    ∀ {t0 : Array Nat} {p : Nat} {t' : Array Nat} {ks : List (Option Nat)}, PosFacts a names i t0 p t' ks s →
      e' = e ∧ ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t0.size →
        ∀ sl : Array Nat, (∀ k, i ≤ k → sl.getD k 0 = slotOf t' p ks k) → kr (node d t0.size) sl = .ok y

/-! ## Lemmas -/

section
variable {a : ByteArray} {names : Array String} {skip : Bool}

/-- The index in a result of the indexer. -/
def indexOf : Indexed → Array Nat
  | .complete t => t
  | .stopped _ _ t _ => t

theorem index_after (e : USize) (T : Array Nat) : indexOf (go a .after e T .nil) = T := by
  rw [go.eq_def]
  dsimp only
  split <;> rfl

/-- Two runs of the indexer over the same value give the same entries. -/
theorem same_entries {c e1 e2 : USize} {tq t1 t2 : Array Nat} (h1 : ∀ st, go a .value c tq st = go a .after e1 t1 st)
    (h2 : ∀ st, go a .value c tq st = go a .after e2 t2 st) : t1 = t2 := by
  have := congrArg indexOf ((h1 .nil).symm.trans (h2 .nil))
  rwa [index_after, index_after] at this

theorem anyMembers_le {t : Array Nat} : ∀ {p : Nat} {ks : List (Option Nat)}, AnyMembers a names skip t p ks → p ≤ t.size
  | _, [], h => Nat.le_of_eq h
  | _, some _ :: _, ⟨_, _, h, _⟩ => by omega
  | _, none :: _, ⟨_, h, _⟩ => by omega

theorem posOK_mono {t0 T T' : Array Nat} {c : USize} {q : Nat} (h : PosOK a t0 T c q) (hle : T.size ≤ T'.size)
    (he : ∀ r, t0.size < r → r < T.size → entryAt T' r = entryAt T r) : PosOK a t0 T' c q := by
  obtain ⟨tq, t2, e2, h1, h2, h3, h4, h5⟩ := h
  exact ⟨tq, t2, e2, h1, h2, by omega, fun r hr1 hr2 => by rw [he r (by omega) (by omega), h4 r hr1 hr2], h5⟩

/-! ### The second pass -/

theorem posDoneLaw {γ : Type} {o : ReadOptions} {i : Nat} (x : γ) :
    PosLaw o a names i (posDone x) (fun _ _ => Doc.Decode.done x) :=
  ⟨fun h _ _ _ _ _ _ => by simp only [posDone] at h; cases h; exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩⟩

theorem posFieldLaw {β γ : Type} [FromJson β] {o : ReadOptions} {i : Nat} {name : String} (hn : names[i]? = some name)
    {dflt : Option β} {k : β → PosCont γ} {kr : β → {d : Doc} → d.Node → Array Nat → d.Decode γ}
    (hk : ∀ x, PosLaw o a names (i + 1) (k x) (kr x)) :
    PosLaw o a names i (posField o a (FromJson.fromText (α := β)).text dflt i k)
      (fun n s => Doc.Decode.andThen (n.fieldAt β name (s.getD i 0) dflt) (fun x => kr x n s)) := by
  refine ⟨fun {s e e' y} h hs {t0 p t' ks} hf => ?_⟩
  obtain ⟨hi, -⟩ := Array.getElem?_eq_some_iff.1 hn
  have hf1 : PosFacts a names (i + 1) t0 p t' ks s := fun k hk1 hk2 => hf k (by omega) hk2
  simp only [posField] at h
  split at h
  · next hc =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    obtain ⟨he', hread⟩ := (hk x).holds h hs hf1
    obtain ⟨tq, t2, e2, hq, hq0, hle, hagree, hgo⟩ := (hf i (Nat.le_refl _) hi).2 hc
    obtain ⟨t'', -, hgo'', hr⟩ := (FromJson.fromText (α := β)).law.holds hx hs tq
    have h2 : t'' = t2 := same_entries hgo'' hgo
    subst h2
    refine ⟨he', fun d hd ho hh sl hfit => ?_⟩
    have hhq : Holds d t'' tq.size := ⟨by have := hh.1; omega, fun r h1 h2 => by
      rw [hh.2 r (by omega) (by omega), hagree r (by omega) h2]⟩
    have hx' := hr d hd ho hhq
    have hs1 : sl.getD i 0 = tq.size := by rw [hfit i (Nat.le_refl _), hq]
    have hne : tq.size ≠ 0 := by omega
    simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs1, hne, ite_false, hx']
    exact hread d hd ho hh sl fun k hk => hfit k (by omega)
  · next hc =>
    split at h
    case h_2 => cases h
    next x =>
    obtain ⟨he', hread⟩ := (hk x).holds h hs hf1
    have hc' : s.getD i 0 = 0 := by simpa using hc
    have hsl := (hf i (Nat.le_refl _) hi).1 hc'
    refine ⟨he', fun d hd ho hh sl hfit => ?_⟩
    have hs0 : sl.getD i 0 = 0 := by rw [hfit i (Nat.le_refl _), hsl]
    simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs0, ite_true]
    exact hread d hd ho hh sl fun k hk => hfit k (by omega)

/-! ### The first pass -/

/-- What the first pass gives from `cur` on, with the entries `tk`: the result `r`. -/
def ScanResult (a : ByteArray) (names : Array String) (skip : Bool) (i0 : USize) (t0 tk : Array Nat) (s r : Array Nat) : Prop :=
  ∃ t' : Array Nat, ∃ ks : List (Option Nat), tk.size ≤ t'.size ∧
    (∀ q < tk.size, t0.size < q → entryAt t' q = entryAt tk q) ∧
    Closed a i0 t0 (r.getD names.size 0).toUSize t' ∧ AnyMembers a names skip t' tk.size ks ∧ (∀ k, some k ∈ ks → s.getD k 0 = 0) ∧
    ∀ k < names.size,
      (s.getD k 0 ≠ 0 → r.getD k 0 = s.getD k 0 ∧ slotOf t' tk.size ks k = 0) ∧
      (s.getD k 0 = 0 → (r.getD k 0 = 0 → slotOf t' tk.size ks k = 0) ∧
        (r.getD k 0 ≠ 0 → PosOK a t0 t' (r.getD k 0).toUSize (slotOf t' tk.size ks k)))

theorem scan_spec (hs : a.size < USize.size) {i0 : USize} {t0 : Array Nat} (cur : USize) (first : Bool) (last : Nat)
    (ordered : Bool) (s : Array Nat) {tk : Array Nat} (hat : At a i0 t0 cur first tk) (hsz : s.size = names.size)
    (hsize : (scanMembers a names skip cur first last ordered s).size = names.size + 2) :
    ScanResult a names skip i0 t0 tk s (scanMembers a names skip cur first last ordered s) := by
  obtain ⟨hj0, hb0, hlt0, hkeep0⟩ := hat.base
  generalize hp : scanMembers a names skip cur first last ordered s = r at hsize ⊢
  rw [scanMembers] at hp
  dsimp only at hp
  have bad : r = #[] → False := fun h => by rw [h] at hsize; simp at hsize
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at hp; exact absurd hp.symm bad
  rw [dite_eq_left hj] at hp
  by_cases hcb : a.uget (skipWs a cur) (lt_size hj) = 0x7D
  · rw [ite_eq_left hcb] at hp
    subst hp
    have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep0 _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
    have g1 : ∀ k < names.size, ((s.push (skipWs a cur + 1).toNat).push (if ordered then 1 else 0)).getD k 0 = s.getD k 0 :=
      fun k hk => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, show k ≠ names.size by omega,
        show k ≠ names.size + 1 by omega]
    have g2 : ((s.push (skipWs a cur + 1).toNat).push (if ordered then 1 else 0)).getD names.size 0 = (skipWs a cur + 1).toNat := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, Array.getElem_push]
    refine ⟨setRest tk t0.size (tk.size - t0.size), [], by simp, fun q h1 h2 => by rw [entryAt_setRest_ne (by omega)], ?_,
      by simp [AnyMembers], fun k h => by simp at h, fun k hk => ⟨fun h => ⟨g1 k hk, rfl⟩,
        fun h => ⟨fun _ => rfl, fun h' => absurd (by rw [g1 k hk, h]) h'⟩⟩⟩
    rw [g2, toUSize_toNat]
    refine closed_at hat hlt0 hk fun st => ?_
    cases hat with
    | first => exact go_objectEmpty rfl hj0 hb0 rfl hj hcb
    | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]
  rw [ite_eq_right hcb] at hp
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at hp; exact absurd hp.symm bad
  rw [ite_eq_left hf] at hp
  have hgoM := member_go hat hj hcb hf
  generalize hi : (if first = true then skipWs a cur else skipWs a cur + 1) = i at hp hgoM
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at hp; exact absurd hp.symm bad
  rw [dite_eq_left hq] at hp
  by_cases hqb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hqb] at hp; exact absurd hp.symm bad
  rw [ite_eq_left hqb] at hp
  by_cases hm : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧ stringEnd a (skipWs a i + 1) false % 2 = 0
  case neg => rw [ite_eq_right hm] at hp; exact absurd hp.symm bad
  rw [ite_eq_left hm] at hp
  by_cases hc : skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize < a.usize
  case neg => rw [dite_eq_right hc] at hp; exact absurd hp.symm bad
  rw [dite_eq_left hc] at hp
  by_cases hcc : a.uget (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hcc] at hp; exact absurd hp.symm bad
  rw [ite_eq_left hcc] at hp
  have hname := name_entry hs hq hm.1 hm.2
  have hgoN : ∀ (t : Array Nat) st, go a .name i t st = go a .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1) (t.push (stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false))) st :=
    fun t st => go_name rfl hq hqb rfl rfl hm.1 rfl hc hcc
  have pk := fieldFrom_spec (a := a) (names := names) (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) last
  by_cases hst : (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)) ≠ 0 ∧ cur < (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1))
  case neg => rw [dite_eq_right hst] at hp; exact absurd hp.symm bad
  rw [dite_eq_left hst] at hp
  obtain ⟨t2, hg, hgo⟩ := (skipFrom_spec hs _).1 rfl hst.1 (tk.push (stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false)))
  have l2 := hg.lt
  have s2 := hg.size
  simp only [Array.size_push] at l2 s2
  have hat2 : At a i0 t0 (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)) false t2 :=
    .next hj0 hb0 (by omega) (fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep0 q hq])
      (fun st => by rw [hgoM, hgoN, hgo])
  have hnext : tk.size + 1 + sizeAt t2 (tk.size + 1) = t2.size := by rw [s2]; omega
  have hc1 := toNat_succ hc
  by_cases hk : fieldFrom a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names last < s.size
  · rw [dite_eq_left hk] at hp
    by_cases hz : s[fieldFrom a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names last] = 0
    case neg => rw [ite_eq_right hz] at hp; exact absurd hp.symm bad
    rw [ite_eq_left hz] at hp
    subst hp
    generalize hK : fieldFrom a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names last = K at hk hz pk
    have hK' : K < names.size := by omega
    obtain ⟨t', ks, hle, hkeep, hcl, hm', hnot, hper⟩ := scan_spec hs (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)) false (K + 1) (ordered && decide (last ≤ K))
      (s.set K (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1).toNat hk) hat2 (by simp [hsz]) hsize
    have gK : (s.set K (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1).toNat hk).getD K 0 = (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1).toNat := by simp [Array.getD_eq_getD_getElem?, hk]
    have gO : ∀ k, k ≠ K → (s.set K (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1).toNat hk).getD k 0 = s.getD k 0 := fun k hne => by
      simp [Array.getD_eq_getD_getElem?, Ne.symm hne]
    have hCV : (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1).toNat ≠ 0 := by rw [hc1]; omega
    have hsl : sizeAt t' (tk.size + 1) = sizeAt t2 (tk.size + 1) := sizeAt_congr (hkeep _ (by omega) (by omega))
    have hn2 : tk.size + 1 + sizeAt t' (tk.size + 1) = t2.size := by rw [hsl]; exact hnext
    have hKks : some K ∉ ks := fun h => by have := hnot K h; rw [gK] at this; exact hCV this
    refine ⟨t', some K :: ks, by omega, fun q h1 h2 => by rw [hkeep q (by omega) h2, hg.keep q (by simp; omega),
      entryAt_push_lt h1], hcl, ⟨hK', hKks, by omega, fun d hd hp => ?_, by rw [hn2]; exact hm'⟩, fun k h => ?_,
      fun k hk2 => ?_⟩
    · rw [hkeep _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
      rw [hname d _ hd hp, nameIs_eq hm.2]; exact pk.1 hK' hK'
    · rcases List.mem_cons.1 h with h1 | h1
      · cases h1; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]; simpa using hz
      · by_cases e : k = K
        · subst e; exact absurd h1 hKks
        · have := hnot k h1; rwa [gO k e] at this
    · by_cases e : k = K
      · subst e
        have hzK : s.getD k 0 = 0 := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]; simpa using hz
        refine ⟨fun h => absurd hzK h, fun _ => ⟨fun h0 => ?_, fun _ => ?_⟩⟩
        · have := (hper k hk2).1 (by rw [gK]; exact hCV); rw [this.1, gK] at h0; exact absurd h0 hCV
        · have hr := ((hper k hk2).1 (by rw [gK]; exact hCV)).1
          rw [hr, gK, slotOf, ite_eq_left rfl, toUSize_toNat]
          exact ⟨tk.push (stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false)), t2, (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)), by first | rfl | simp, by first | omega | (simp; omega), by omega,
            fun r h1 h2 => hkeep r h2 (by first | omega | (simp at h1; omega)), hgo⟩
      · rw [slotOf, ite_eq_right e, hn2, ← gO k e]
        exact hper k hk2
  rw [dite_eq_right hk] at hp
  by_cases hsk : skip = true
  case neg => rw [ite_eq_right hsk] at hp; exact absurd hp.symm bad
  rw [ite_eq_left hsk] at hp
  subst hp
  have hkn : fieldFrom a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names last = names.size := by have := pk.2.2.1; omega
  obtain ⟨t', ks, hle, hkeep, hcl, hm', hnot, hper⟩ := scan_spec hs (skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)) false last ordered s hat2 hsz hsize
  have hsl : sizeAt t' (tk.size + 1) = sizeAt t2 (tk.size + 1) := sizeAt_congr (hkeep _ (by omega) (by omega))
  have hn2 : tk.size + 1 + sizeAt t' (tk.size + 1) = t2.size := by rw [hsl]; exact hnext
  refine ⟨t', none :: ks, by omega, fun q h1 h2 => by rw [hkeep q (by omega) h2, hg.keep q (by simp; omega),
    entryAt_push_lt h1], hcl, ⟨hsk, by omega, fun d hd hp l hl => ?_, by rw [hn2]; exact hm'⟩,
    fun k h => hnot k (by simpa using h), fun k hk2 => by rw [slotOf, hn2]; exact hper k hk2⟩
  rw [hkeep _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
  rw [hname d _ hd hp, nameIs_eq hm.2]
  exact pk.2.2.2 hkn l hl (Nat.zero_le _) hl
termination_by USize.size - cur.toNat
decreasing_by all_goals exact Nat.sub_lt_sub_left (USize.toNat_lt_size _) (USize.lt_iff_toNat_lt.1 hst.2)

/-! ### The object -/

theorem any_read {t : Array Nat} {i : Nat} : ∀ {p : Nat} {ks : List (Option Nat)}, AnyMembers a names skip t p ks →
    (∀ k, some k ∈ ks → i ≤ k) → ReadMembers a names skip t p i ks
  | _, [], h, _ => h
  | _, some k :: _, ⟨hk, hnot, hlt, hn, hm⟩, hi => ⟨hi k (by simp), hk, hnot, hlt, hn, any_read hm fun k' h => hi k' (by simp [h])⟩
  | _, none :: _, ⟨hsk, hlt, hn, hm⟩, hi => ⟨hsk, hlt, hn, any_read hm fun k' h => hi k' (by simp [h])⟩

theorem getD_set_self {s : Array Nat} {n x : Nat} (h : n < s.size) : (s.setIfInBounds n x).getD n 0 = x := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem getD_set_ne {s : Array Nat} {n k x : Nat} (hk : k ≠ n) : (s.setIfInBounds n x).getD k 0 = s.getD k 0 := by
  simp [Array.getD_eq_getD_getElem?, Ne.symm hk]

theorem readBefore_size {n i : Nat} (_hi : i ≤ n) : (readBefore n i).size = n := by simp [readBefore]

theorem readBefore_getD {n i k : Nat} (_hi : i ≤ n) : (readBefore n i).getD k 0 = if k < i then 1 else 0 := by
  simp only [readBefore, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : k < n
  · simp [h]
  · simp [h]; omega

theorem switchLaw {γ : Type} {o : ReadOptions} {i : Nat} {body : PosCont γ} {kr : {d : Doc} → d.Node → Array Nat → d.Decode γ}
    (hb : PosLaw o a names i body kr) (kd : Option (Cont γ)) (hkd : ∀ c, kd = some c → DeferLaw o a names skip i c kr) :
    RestLaw o a names skip i (switchText a names skip i body kd) kr := by
  refine ⟨fun {v n f y e} h hs hn32 {i0 t0 tk} hin hnx => ?_⟩
  simp only [switchText] at h
  split at h
  case isFalse => cases h
  next hc =>
  obtain ⟨hin', hn⟩ := hc
  split at h
  case isFalse => cases h
  next hst =>
  split at h
  case isFalse => cases h
  next hsize =>
  suffices hbody : body (scanMembers a names skip (skipFrom a (2 * a.size + 2) 1023 .value v) false (n + 1) true
      ((readBefore names.size i).setIfInBounds n v.toNat))
      ((scanMembers a names skip (skipFrom a (2 * a.size + 2) 1023 .value v) false (n + 1) true
      ((readBefore names.size i).setIfInBounds n v.toNat)).getD names.size 0).toUSize = .ok y e →
      Result o a names skip i kr i0 t0 tk e y by
    split at h
    · split at h
      · rename_i c _; exact hkd c rfl h hs hn32 hin' hnx
      · exact hbody h
    · exact hbody h
  intro h
  obtain ⟨tu, cur, first, hat, hlt0, hle, hkeep, hu, hsk, -, -, hnm⟩ := hnx
  obtain ⟨y0, hname, hgo0⟩ := hnm hn
  obtain ⟨hj, hb0, -, hkeep0⟩ := hat.base
  obtain ⟨t2, hg, hgo⟩ := (skipFrom_spec hs _).1 rfl hst.1 (tu.push y0)
  have l2 := hg.lt
  have s2 := hg.size
  simp only [Array.size_push] at l2 s2
  have hat2 : At a i0 t0 (skipFrom a (2 * a.size + 2) 1023 .value v) false t2 :=
    .next hj hb0 (by omega) (fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep0 q hq])
      (fun st => by rw [hgo0, hgo])
  have hrb : i ≤ names.size := by omega
  have hrs := readBefore_size hrb
  generalize hs1 : (readBefore names.size i).setIfInBounds n v.toNat = s1 at h hsize
  have hs1n : s1.getD n 0 = v.toNat := by rw [← hs1]; exact getD_set_self (by omega)
  have hs1k : ∀ k, k ≠ n → s1.getD k 0 = if k < i then 1 else 0 := fun k hk => by
    rw [← hs1, getD_set_ne hk, readBefore_getD hrb]
  have hsz1 : s1.size = names.size := by rw [← hs1, Array.size_setIfInBounds, hrs]
  obtain ⟨t', ks, hle', hkeep', hcl, hm, hnot, hper⟩ := scan_spec hs _ false (n + 1) true s1 hat2 hsz1 hsize
  have hv0 : v.toNat ≠ 0 := fun h0 => hst.2.2 (USize.toNat_inj.1 (by rw [h0]; rfl))
  have hks : ∀ k, some k ∈ ks → i ≤ k ∧ k ≠ n := fun k hk => by
    have h0 := hnot k hk
    by_cases e : k = n
    · subst e; rw [hs1n] at h0; exact absurd h0 hv0
    · rw [hs1k k e] at h0; split at h0
      · cases h0
      · exact ⟨by omega, e⟩
  have hsl : sizeAt t' (tu.size + 1) = sizeAt t2 (tu.size + 1) := sizeAt_congr (hkeep' _ (by omega) (by omega))
  have hn2 : tu.size + 1 + sizeAt t' (tu.size + 1) = t2.size := by rw [hsl]; omega
  have hslot : ∀ k, slotOf t' tu.size (some n :: ks) k = if k = n then tu.size + 1 else slotOf t' t2.size ks k := fun k => by
    rw [slotOf, hn2]
  have hpf : PosFacts a names i t0 tu.size t' (some n :: ks) (scanMembers a names skip (skipFrom a (2 * a.size + 2) 1023 .value v)
      false (n + 1) true s1) := fun k hk1 hk2 => by
    rw [hslot k]
    by_cases e : k = n
    · subst e
      have hr := ((hper k hk2).1 (by rw [hs1n]; exact hv0))
      rw [hr.1, hs1n, ite_eq_left rfl]
      refine ⟨fun h0 => absurd h0 hv0, fun _ => ?_⟩
      rw [toUSize_toNat]
      exact ⟨tu.push y0, t2, _, by simp, by omega, by omega, fun r h1 h2 => hkeep' r h2 (by first | omega | (simp only [Array.size_push] at h1; omega)), hgo⟩
    · rw [ite_eq_right e]
      have h0 : s1.getD k 0 = 0 := by rw [hs1k k e, ite_eq_right (by omega)]
      exact (hper k hk2).2 h0
  obtain ⟨he, hread⟩ := hb.holds h hs hpf
  subst he
  refine result_unknowns hlt0 hsk hu hle hkeep ⟨t', some n :: ks, by omega, fun q h1 h2 => by
    rw [hkeep' q (by omega) h2, hg.keep q (by simp; omega), entryAt_push_lt h1], hcl,
    ⟨Nat.le_of_lt hin', hn, fun h' => (hks n h').2 rfl, by omega, fun d hd hp => ?_, by rw [hn2]; exact any_read hm fun k hk => (hks k hk).1⟩,
    fun d hd ho hh sl hfit => hread d hd ho hh sl fun k hk => hfit k hk⟩
  rw [hkeep' _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
  exact hname d _ hd hp

end

end JsonLib.Internal
