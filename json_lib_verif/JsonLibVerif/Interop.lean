/-
# Conversion to and from `Lean.Json`

`SameJson j l`: the trees `j` and `l` are the same JSON value. `toLean_same`, `toLeanUpTo?_same`, `ofLean_same`: the conversions keep
the value. So what is converted forth and back is an equal tree (`ofLean_toLean`), though the order of the members changes, and
a reader of Lean's core library that depends only on the value gets the same data.

A `Lean.Json` may contain maps that are no search trees, since its type does not exclude them. `Proper` does; what the
functions of Lean's core library make should be so, but this is not proved here.
-/
module

public import JsonLibVerif.Access
public import JsonLibVerif.Edit
public import JsonLibVerif.Number
public import JsonLib.Interop
public import Std.Data.TreeMap.Raw.WF

public section

namespace JsonLib
open JsonLib.Internal.Json

open JsonSpec Internal

/-! ## The same value -/

/-- The number that a `Lean.JsonNumber` stands for: `mantissa · 10^-exponent`. -/
@[expose] def leanRat (n : Lean.JsonNumber) : Rat := n.mantissa * (10 : Rat) ^ (-(n.exponent : Int))

/-- The two trees are the same JSON value: numbers are equal, arrays have the same elements, and objects the same names with
the same values. -/
inductive SameJson : Json → Lean.Json → Prop
  | null : SameJson .null .null
  | bool (b : Bool) : SameJson (.bool b) (.bool b)
  | str (s : String) : SameJson (.str s) (.str s)
  | num {n : JsonNumber} {m : Lean.JsonNumber} (h : n.decimal.toRat = leanRat m) : SameJson (.num n) (.num m)
  | arr {es : Array Json} {ls : Array Lean.Json} (hl : es.size = ls.size)
      (h : ∀ (i : Nat) (j : Json) (l : Lean.Json), es[i]? = some j → ls[i]? = some l → SameJson j l) : SameJson (.arr es) (.arr ls)
  | obj {ns : Names} {vs : Array Json} {m : Std.TreeMap.Raw String Lean.Json}
      (hn : ∀ k, ((Json.obj ns vs).get? k).isSome = m[k]?.isSome)
      (h : ∀ (k : String) (j : Json) (l : Lean.Json), (Json.obj ns vs).get? k = some j → m[k]? = some l → SameJson j l) :
      SameJson (.obj ns vs) (.obj m)

/-- All maps in the tree are search trees. -/
inductive Proper : Lean.Json → Prop
  | null : Proper .null
  | bool (b : Bool) : Proper (.bool b)
  | str (s : String) : Proper (.str s)
  | num (n : Lean.JsonNumber) : Proper (.num n)
  | arr {ls : Array Lean.Json} (h : ∀ l ∈ ls, Proper l) : Proper (.arr ls)
  | obj {m : Std.TreeMap.Raw String Lean.Json} (hm : m.WF) (h : ∀ (k : String) (l : Lean.Json), m[k]? = some l → Proper l) :
      Proper (.obj m)

/-! ## The loop -/

namespace Internal

/-- The results of the parts, one by one, with the same names. -/
inductive AllParts {T S : Type} (P : T → S → Prop) : List (String × T) → List (String × S) → Prop
  | nil : AllParts P [] []
  | cons {k : String} {t : T} {s : S} {ps ss} (h : P t s) (hs : AllParts P ps ss) : AllParts P ((k, t) :: ps) ((k, s) :: ss)

section
variable {T S ε : Type} [SizeOf T] {view : (t : T) → Part T S ε t} {close : Bool → List (String × S) → S} {P : T → S → Prop}

/-- `s` is what the innermost array or object is closed to, and `r` comes out in the end. -/
inductive Finishes (close : Bool → List (String × S) → S) (P : T → S → Prop) : Unfinished T S → S → S → Prop
  | nil {s} : Finishes close P .nil s s
  | cons {o k parts done rest s r ss} (h : AllParts P parts ss) (hr : Finishes close P rest (close o (done.reverse ++ (k, s) :: ss)) r) :
      Finishes close P (.cons o k parts done rest) s r

theorem convertFrom_ok (h1 : ∀ t s, view t = .scalar (.ok s) → P t s)
    (h2 : ∀ t o ps hp ss, view t = .node o ps hp → AllParts P ps ss → P t (close o ss)) {o : Bool} {parts : List (String × T)}
    {done : List (String × S)} {rest : Unfinished T S} {r : S} (h : convertFrom view close o parts done rest = .ok r) :
    ∃ ss, AllParts P parts ss ∧ Finishes close P rest (close o (done.reverse ++ ss)) r := by
  fun_induction convertFrom view close o parts done rest with
  | case1 o done rest k t parts s hv ih =>
    obtain ⟨ss, h3, h4⟩ := ih h
    exact ⟨(k, s) :: ss, .cons (h1 t s hv) h3, by simpa using h4⟩
  | case2 => cases h
  | case3 o done rest k t parts o' parts' hp hv ih =>
    obtain ⟨ss, h3, h4⟩ := ih h
    cases h4 with
    | cons h5 h6 => exact ⟨_, .cons (h2 t _ _ _ _ hv h3) h5, by simpa using h6⟩
  | case4 o done => cases h; exact ⟨[], .nil, by simpa using Finishes.nil⟩
  | case5 o done s o' k parts done' rest ih =>
    obtain ⟨ss, h3, h4⟩ := ih (by simpa [s] using h)
    exact ⟨[], .nil, .cons h3 (by simpa [s] using h4)⟩

theorem convert_ok (h1 : ∀ t s, view t = .scalar (.ok s) → P t s)
    (h2 : ∀ t o ps hp ss, view t = .node o ps hp → AllParts P ps ss → P t (close o ss)) {t : T} {s : S}
    (h : convert view close t = .ok s) : P t s := by
  unfold convert at h
  split at h
  · next hv => exact h1 _ _ (h ▸ hv)
  · next o ps hp hv =>
    obtain ⟨ss, h3, h4⟩ := convertFrom_ok h1 h2 h
    cases h4
    exact h2 _ _ _ _ _ hv h3

theorem convertFrom_error {o : Bool} {parts : List (String × T)} {done : List (String × S)} {rest : Unfinished T S} {e : ε}
    (h : convertFrom view close o parts done rest = .error e) : ∃ t, view t = .scalar (.error e) := by
  fun_induction convertFrom view close o parts done rest with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih h
  | case2 _ _ _ _ t _ _ hv => cases h; exact ⟨t, hv⟩
  | case3 _ _ _ _ _ _ _ _ _ _ ih => exact ih h
  | case4 => cases h
  | case5 _ _ s _ _ _ _ _ ih => exact ih (by simpa [s] using h)

/-- An error is that of a scalar. -/
theorem convert_error {t : T} {e : ε} (h : convert view close t = .error e) : ∃ t, view t = .scalar (.error e) := by
  unfold convert at h
  split at h
  · next hv => exact ⟨t, h ▸ hv⟩
  · exact convertFrom_error h

end

/-! ## Parts with their names -/

section
variable {T S : Type} {P : T → S → Prop} {ps : List (String × T)} {ss : List (String × S)}

theorem AllParts.names (h : AllParts P ps ss) : ps.map (·.1) = ss.map (·.1) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.map_cons, ih]

theorem AllParts.get (h : AllParts P ps ss) {i : Nat} {p : String × T} {s : String × S} (hp : ps[i]? = some p)
    (hs : ss[i]? = some s) : P p.2 s.2 := by
  induction h generalizing i with
  | nil => cases hp
  | cons h _ ih =>
    cases i with
    | zero => cases hp; cases hs; exact h
    | succ i => exact ih (by simpa using hp) (by simpa using hs)

/-- If the names are distinct, parts with the same name are at the same place. -/
theorem AllParts.same_name (h : AllParts P ps ss) (hd : (ps.map (·.1)).Nodup) {k : String} {t : T} {s : S} (ht : (k, t) ∈ ps)
    (hs : (k, s) ∈ ss) : P t s := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
  have e1 : (ps.map (·.1))[i]? = some k := by rw [List.getElem?_map, hi]; rfl
  have e2 : (ps.map (·.1))[j]? = some k := by rw [h.names, List.getElem?_map, hj]; rfl
  have : i = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 e1).1 hd).1 (e1.trans e2.symm)
  subst this
  exact h.get hi hj

theorem mem_names {ps : List (String × T)} {k : String} : k ∈ ps.map (·.1) ↔ ∃ t, (k, t) ∈ ps := by simp

/-- Two ways to look up the parts, of which one gives the parts `ps` and the other their results. -/
theorem AllParts.lookups (h : AllParts P ps ss) (hd : (ps.map (·.1)).Nodup) {f : String → Option T} {g : String → Option S}
    (hf : ∀ k t, f k = some t ↔ (k, t) ∈ ps) (hg : ∀ k s, g k = some s ↔ (k, s) ∈ ss) :
    (∀ k, (f k).isSome = (g k).isSome) ∧ ∀ k t s, f k = some t → g k = some s → P t s := by
  refine ⟨fun k => ?_, fun k t s h1 h2 => h.same_name hd ((hf _ _).1 h1) ((hg _ _).1 h2)⟩
  rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
  simp only [hf, hg]
  rw [← mem_names, ← mem_names, h.names]

end

theorem get?_mem {ns : Names} {vs : Array Json} {k : String} {j : Json} :
    (Json.obj ns vs).get? k = some j ↔ (k, j) ∈ ns.keys.toList.zip vs.toList := by
  show (ns.keys.idxOf? k).bind (vs[·]?) = some j ↔ _
  rw [Option.bind_eq_some_iff, List.mem_iff_getElem?]
  simp only [idxOf?_spec ns.distinct, List.getElem?_zip_eq_some, Array.getElem?_toList]

theorem zip_names_nodup (ns : Names) (vs : Array Json) : ((ns.keys.toList.zip vs.toList).map (·.1)).Nodup :=
  Json.nodup_names_zip ns.distinct

end Internal

/-! ## To `Lean.Json` -/

namespace Json

theorem leanParts_ok {ε : Type} {num : JsonNumber → Except ε Lean.JsonNumber}
    (hn : ∀ n m, num n = .ok m → n.decimal.toRat = leanRat m) {j : Json} {l : Lean.Json}
    (h : convert (parts num) leanOf j = .ok l) : SameJson j l ∧ Proper l := by
  refine convert_ok (P := fun j l => SameJson j l ∧ Proper l) ?_ ?_ h
  · intro j l h
    cases j with
    | num n =>
      cases n
      simp only [parts, Json.num, Part.scalar.injEq] at h
      split at h
      · next m hm => cases h; exact ⟨.num (hn _ m hm), .num m⟩
      · cases h
    | null => cases h; exact ⟨.null, .null⟩
    | bool b => cases h; exact ⟨.bool b, .bool b⟩
    | str s => cases h; exact ⟨.str s, .str s⟩
    | arr es => cases h
    | obj ns vs => cases h
  · intro j o ps hp ss h hs
    cases j with
    | arr es =>
      simp only [parts, Part.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := congrArg List.length hs.names
      simp only [List.length_map, Array.length_toList] at hl
      refine ⟨.arr (by simpa using hl) fun i j l hj hl => ?_, .arr fun l hl => ?_⟩
      · simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hl
        obtain ⟨s, hs', rfl⟩ := hl
        exact (hs.get (i := i) (p := ("", j)) (by simp [hj]) hs').1
      · simp only [List.mem_toArray, List.mem_map] at hl
        obtain ⟨s, hs', rfl⟩ := hl
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hs'
        have : i < es.size := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
        exact (hs.get (i := i) (p := ("", es[i])) (by simp [this]) hi).2
    | obj ns vs =>
      simp only [parts, Part.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd := zip_names_nodup ns vs
      have hw : (Std.TreeMap.Raw.ofList ss : Std.TreeMap.Raw String Lean.Json).WF := Std.TreeMap.Raw.WF.ofList 
      have hd' : ss.Pairwise fun a b => ¬ compare a.1 b.1 = .eq := by
        have := hs.names ▸ hd
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at this
        exact this.imp fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.1 e)
      have hg : ∀ (k : String) (l : Lean.Json),
          (Std.TreeMap.Raw.ofList ss : Std.TreeMap.Raw String Lean.Json)[k]? = some l ↔ (k, l) ∈ ss := by
        intro k l
        constructor
        · intro h
          cases hc : (ss.map Prod.fst).contains k with
          | false => rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false hc] at h; cases h
          | true =>
            obtain ⟨l', hl'⟩ := mem_names.1 (List.contains_iff_mem.1 hc)
            rw [Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self hd' hl'] at h
            cases h; exact hl'
        · exact fun h => Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self hd' h
      obtain ⟨h1, h2⟩ := hs.lookups hd (fun _ _ => get?_mem) hg
      refine ⟨.obj h1 fun k j l hj hl => (h2 k j l hj hl).1, .obj hw fun k l hl => ?_⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((h1 k).trans (by rw [hl]; rfl))
      exact (h2 k j l hj hl).2
    | num n => cases h
    | _ => cases h

end Json

namespace JsonNumber

theorem toLean_rat (n : JsonNumber) : n.decimal.toRat = leanRat n.toLean := by
  unfold toLean leanRat
  rw [Internal.pow10_eq]
  split
  · next h =>
    have : -(n.exp.natAbs : Int) = n.exp := by omega
    simp only [this]; rfl
  · next h =>
    simp only [Int.natCast_zero, Int.neg_zero, Rat.zpow_zero, Rat.mul_one]
    exact toRat_eq_int.2 ⟨by omega, rfl⟩

theorem ofLean_rat (n : Lean.JsonNumber) : (ofLean n).decimal.toRat = leanRat n := by
  rw [ofLean, make_toRat, leanRat]
  by_cases h : n.mantissa < 0
  · simp only [h, decide_true, ite_true, ← Rat.intCast_natCast, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
    push_cast; grind
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, ← Rat.intCast_natCast, Int.natAbs_of_nonneg (Int.not_lt.1 h)]
    grind

/-- With a limit the result is the same, if the number does not need more zeros. -/
theorem toLeanUpTo?_ok {n : JsonNumber} {z : Option Nat} {m : Lean.JsonNumber} :
    n.toLeanUpTo? z = .ok m ↔ m = n.toLean ∧ Allows z n.exp.toNat := by
  unfold toLeanUpTo? toLean
  split
  · next h =>
    have : n.exp.toNat = 0 := by omega
    rw [this]
    simp [Allows, eq_comm]
  · exact limited_ok

theorem toLeanUpTo?_error {n : JsonNumber} {z : Option Nat} {e : ConvertError} (h : n.toLeanUpTo? z = .error e) :
    Internal.JsonNumber.zeroBound z < n.exp.toNat ∧ e = .tooManyZeros (Internal.JsonNumber.zeroBound z) := by
  unfold toLeanUpTo? at h
  split at h
  · cases h
  · exact limited_error.1 h

end JsonNumber

namespace Json

/-- **`toLean` keeps the value.** -/
theorem toLean_same (j : Json) : SameJson j j.toLean ∧ Proper j.toLean := by
  unfold toLean
  split
  next l h => exact leanParts_ok (fun _ _ h => by cases h; exact JsonNumber.toLean_rat _) h

theorem toLeanUpTo?_same {j : Json} {z : Option Nat} {l : Lean.Json} (h : j.toLeanUpTo? z = .ok l) : SameJson j l ∧ Proper l :=
  leanParts_ok (fun _ _ h => by rw [(JsonNumber.toLeanUpTo?_ok.1 h).1]; exact JsonNumber.toLean_rat _) h

/-- The only error is that a number needs more zeros than the limit, or without one, more than `2^32 - 1`. -/
theorem toLeanUpTo?_error {j : Json} {z : Option Nat} {e : ConvertError} (h : j.toLeanUpTo? z = .error e) :
    e = .tooManyZeros (Internal.JsonNumber.zeroBound z) := by
  obtain ⟨j', h⟩ := convert_error h
  cases j' with
  | num n =>
    cases n
    simp only [parts, Json.num, Part.scalar.injEq] at h
    split at h
    · cases h
    · next h' => cases h; exact (JsonNumber.toLeanUpTo?_error h').2
  | _ => cases h

/-- **`ofLean` keeps the value.** -/
theorem ofLean_same {l : Lean.Json} (h : Proper l) : SameJson (ofLean l) l := by
  unfold ofLean
  split
  next j hj =>
  refine convert_ok (P := fun l j => Proper l → SameJson j l) ?_ ?_ hj h
  · intro l j h _
    cases l with
    | num n => cases h; exact .num (JsonNumber.ofLean_rat n)
    | null => cases h; exact .null
    | bool b => cases h; exact .bool b
    | str s => cases h; exact .str s
    | arr es => cases h
    | obj m => cases h
  · intro l o ps hp ss h hs hl
    cases l with
    | arr ls =>
      simp only [leanParts, Part.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hn := congrArg List.length hs.names
      simp only [List.length_map, Array.length_toList] at hn
      cases hl with
      | arr hl =>
        refine .arr (by simpa using hn.symm) fun i j l hj hi => ?_
        simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hj
        obtain ⟨s, hs', rfl⟩ := hj
        exact hs.get (i := i) (p := ("", l)) (by simp [hi]) hs' (hl l (Array.mem_of_getElem? hi))
    | obj m =>
      simp only [leanParts, Part.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hl with
      | obj hm hl =>
        have hd : (m.toList.map (·.1)).Nodup := by
          rw [Std.TreeMap.Raw.map_fst_toList_eq_keys]; exact Std.TreeMap.Raw.nodup_keys hm
        have he : ∃ ns : Names, mkObj ss = .obj ns (ss.map (·.2)).toArray ∧ ns.keys.toList = ss.map (·.1) := by
          unfold mkObj
          simp only
          rcases Names.ofKeys?_eq (ss.map (·.1)).toArray with ⟨ns, e, hk, _⟩ | ⟨_, e⟩
          · rw [e]; exact ⟨ns, rfl, by rw [hk]⟩
          · exact absurd (hs.names ▸ hd) e
        obtain ⟨ns, e, hk⟩ := he
        show SameJson (mkObj ss) _
        rw [e]
        obtain ⟨h1, h2⟩ := hs.lookups hd (f := (m[·]?)) (g := (Json.obj ns (ss.map (·.2)).toArray).get?)
          (fun k l => (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hm).symm) fun k j => by
            rw [get?_mem, hk, show (ss.map (·.2)).toArray.toList = ss.map (·.2) from rfl, List.zip_map', List.map_id']
        exact .obj (fun k => (h1 k).symm) fun k j l hj hi => h2 k l j hi hj (hl k l hi)
    | num n => cases h
    | _ => cases h

end Json

/-- The value determines the tree up to `==`. -/
theorem SameJson.unique {j j' : Json} {l : Lean.Json} (h : SameJson j l) (h' : SameJson j' l) : (j == j') = true := by
  rw [Json.beq_iff]
  induction h generalizing j' with
  | null => cases h'; exact .refl _
  | bool b => cases h'; exact .refl _
  | str s => cases h'; exact .refl _
  | num h =>
    cases h' with
    | num h' =>
      rw [JsonNumber.decimal_inj.1 (Decimal.toRat_inj.1 (h.trans h'.symm))]; exact .refl _
  | arr hl _ ih =>
    cases h' with
    | arr hl' h' =>
      rw [Json.value_arr, Json.value_arr]
      refine .array (by simp; omega) fun i hi hi' => ?_
      simp only [List.length_map, Array.length_toList] at hi hi'
      simp only [List.getElem_map, Array.getElem_toList]
      have hi'' := hl ▸ hi
      exact ih i _ _ (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hi'') (h' i _ _ (Array.getElem?_eq_getElem hi') (Array.getElem?_eq_getElem hi''))
  | @obj ns vs m hn _ ih =>
    cases h' with
    | @obj ns' vs' _ hn' h' =>
      have e : ∀ (ns : Names) (vs : Array Json) (k : String),
          Value.lookup (mems ns.keys.toList vs.toList) k.toList = ((Json.obj ns vs).get? k).map Json.value := fun ns vs k => by
        rw [Json.get?_value, Json.value_obj]; rfl
      rw [Json.value_obj, Json.value_obj]
      refine object_equiv fun k => ?_
      show (Value.lookup (mems ns.keys.toList vs.toList) k = none ∧ Value.lookup (mems ns'.keys.toList vs'.toList) k = none) ∨ _
      rw [← String.toList_ofList (l := k)]
      generalize String.ofList k = k
      have h1 := hn k
      have h2 := hn' k
      cases hm : m[k]? with
      | none =>
        rw [hm, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1 h2
        exact .inl ⟨by rw [e, h1]; rfl, by rw [e, h2]; rfl⟩
      | some l =>
        rw [hm, Option.isSome_some, Option.isSome_iff_exists] at h1 h2
        obtain ⟨j, h1⟩ := h1
        obtain ⟨j', h2⟩ := h2
        exact .inr ⟨j.value, j'.value, (e ns vs k).trans (by rw [h1]; rfl), (e ns' vs' k).trans (by rw [h2]; rfl), ih k j l h1 hm (h' k j' l h2 hm)⟩

/-- **Forth and back** gives an equal tree. -/
theorem Json.ofLean_toLean (j : Json) : (Json.ofLean j.toLean == j) = true :=
  (Json.ofLean_same j.toLean_same.2).unique j.toLean_same.1

end JsonLib
