/-
# The value parser against the `value` production, and the main parser theorems

`JsonLib.Json.Parser.anyCore` reads one `value` production of RFC 8259 (Request for Comments
8259) together with the whitespace that follows it; it dispatches on the first character to the
literals `false`, `true`, `null`, to the string parser `str`, to the number parser `num`, or to
the loops `arrayCore` and `objectCore` over the elements of an array and the members of an
object. `any` is `ws; anyCore; eof`, and `parse` runs `any` on a string.

This file verifies the mutual block `arrayCore`/`objectCore`/`anyCore` against the mutual
relations `JsonSpec.ElementsText`/`JsonSpec.MembersText`/`JsonSpec.ValueText` of
`JsonSpec.Relations.Grammar` and the policy `implPolicy`, and derives the main theorems about `parse`:

* soundness (`anyCore_sound`, `any_sound`, `parse_sound'`, theorem **T1**): whatever the parser
  accepts is a JSON text within the limits `implNumberLimits`, the returned datum has the value that
  `implPolicy` gives to what the text says, and it is well-formed (`JsonLib.Json.WF`);
* completeness (`anyCore_complete`, `any_complete`, `parse_ok_of_isJsonText'`, theorem **T2**):
  every JSON text within the limits is accepted.

Since a text says one thing, no separate proof is needed that the parser returns *the* value of the
text (theorem **T3**, in `JsonLibVerif.Theorems`).

The specifications are Hoare triples for `Std.Internal.Parsec` (see `JsonLibVerif.Proofs.Parsec.WP`)
whose pre- and postconditions speak about the remaining input `rest it : List Char`
(`JsonLibVerif.Proofs.Parsec.Rest`). Whitespace is written with `JsonSpec.skipWs`, which is by
definition the `List.dropWhile` that the specification of `ws` produces.

Structure of the proofs. The three parsers are `partial_fixpoint` definitions, so the proofs
unfold them one step at a time with the equation lemmas `anyCore.eq_1`, `arrayCore.eq_1` and
`objectCore.eq_1`, and run `vcgen` on the unfolded body with the induction hypotheses as
specifications.

* Soundness is a strong induction on the length of the remaining input, over the conjunction
  of the three specifications (`sound_all`): `anyCore` on an input of length `n` calls
  `arrayCore` and `objectCore` on strictly shorter inputs, and those call `anyCore` on an input
  of length at most `n` and themselves on strictly shorter inputs.
* Completeness is proved by structural recursion on the derivation (a `mutual` block, as in
  `JsonSpec.Proofs.Complete`). It says only that the parser succeeds and where it stops.

The object accumulator. `objectCore` inserts every member into a `Std.TreeMap.Raw`, where a
repeated name replaces the earlier value. The soundness invariant is `LastWins`: looking up a name in
the resulting map gives the value that `JsonSpec.selectLast` keeps of the members read, or, if there is
none with that name, what the map contained before, up to `Value.Equiv`.
-/
module

public import JsonLibVerif.Proofs.Parser.String
public import JsonLibVerif.Proofs.Parser.Number
public import JsonLibVerif.Proofs.Definitions
public import JsonSpec.Proofs.Lemmas
-- for the `#guard` checks, which run code at elaboration time
meta import Batteries
meta import JsonSpec
meta import JsonLib
meta import JsonLibVerif.Definitions
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib JsonLib.Json.Parser Std.WP Std.Internal.Parsec Std.Internal.Parsec.String

/-- The specification of `ws` produces `List.dropWhile`; the grammar-level lemmas are stated with
`skipWs`, which is the same function. -/
@[simp] theorem dropWhile_isWs_eq_skipWs (cs : List Char) :
    cs.dropWhile (fun c => decide (IsWs c)) = skipWs cs := rfl

/-- The first character of a `number` production is not one of the dispatch characters of
`anyCore`, and the test of the number branch holds. -/
theorem number_head_cases {c : Char} (hc : c = '-' ∨ IsDigit c) :
    (c == '[') = false ∧ (c == '{') = false ∧ (c == '"') = false ∧ (c == 'f') = false ∧
      (c == 't') = false ∧ (c == 'n') = false ∧
      (c == '-' || (decide ('0' ≤ c) && decide (c ≤ '9'))) = true ∧ ¬ IsWs c := by
  rw [decide_isDigit]
  rcases hc with rfl | hc
  · decide
  · have hws := hc.not_ws
    have hd : decide (IsDigit c) = true := decide_eq_true hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [hd], hws⟩ <;>
      (rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd hc (by decide))


/-! ## The elements of an array, up to equivalence -/

/-- Element-wise equivalence of two lists of values. -/
inductive ElemsEquiv : List Value → List Value → Prop
  | nil : ElemsEquiv [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : Value.Equiv v v') (ih : ElemsEquiv vs vs') :
      ElemsEquiv (v :: vs) (v' :: vs')

theorem ElemsEquiv.length_eq {vs vs' : List Value} (h : ElemsEquiv vs vs') :
    vs.length = vs'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ElemsEquiv.getElem {vs vs' : List Value} (h : ElemsEquiv vs vs') :
    ∀ (i : Nat) (hi : i < vs.length) (hi' : i < vs'.length), Value.Equiv vs[i] vs'[i] := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons he _ ih =>
    intro i hi hi'
    cases i with
    | zero => exact he
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem Value.Equiv.array_of_elemsEquiv {vs vs' : List Value} (h : ElemsEquiv vs vs') :
    Value.Equiv (.array vs) (.array vs') :=
  .array h.length_eq h.getElem

/-! ## The members of an object

`objectCore` accumulates the members in a `Std.TreeMap.Raw String JsonLib.Json`; `members` reads
them back as the specification sees them (`JsonLib.Json.toValue_obj`). -/

/-- The members of the tree map of an object, as the specification sees them. -/
def members (kvs : Std.TreeMap.Raw String JsonLib.Json) : List (List Char × Value) :=
  kvs.toList.map fun p => (p.1.toList, p.2.toValue)

theorem toValue_obj_members (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    JsonLib.Json.toValue (.obj kvs) = .object (members kvs) :=
  JsonLib.Json.toValue_obj kvs

theorem mem_members_iff {kvs : Std.TreeMap.Raw String JsonLib.Json} {p : List Char × Value} :
    p ∈ members kvs ↔ ∃ q ∈ kvs.toList, p = (q.1.toList, q.2.toValue) := by
  simp only [members, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem toList_emptyc : (∅ : Std.TreeMap.Raw String JsonLib.Json).toList = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨k, v⟩ h
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some Std.TreeMap.Raw.WF.emptyc,
    Std.TreeMap.Raw.getElem?_emptyc] at h
  exact absurd h (by simp)

theorem members_emptyc : members (∅ : Std.TreeMap.Raw String JsonLib.Json) = [] := by
  rw [members, toList_emptyc, List.map_nil]

/-- The names of the members of a well-formed tree map are pairwise distinct. -/
theorem nodup_names_members {kvs : Std.TreeMap.Raw String JsonLib.Json} (h : kvs.WF) :
    (names (members kvs)).Nodup := by
  have hk : (kvs.toList.map Prod.fst).Nodup := by
    rw [Std.TreeMap.Raw.map_fst_toList_eq_keys]
    exact Std.TreeMap.Raw.nodup_keys h
  have hmap : (kvs.toList.map Prod.fst).map String.toList = names (members kvs) := by
    simp only [names, members, List.map_map, Function.comp_def]
  rw [← hmap, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.1 hk).imp fun hne he => hne (String.toList_inj.1 he)

/-- Membership in the list of a well-formed tree map after an insertion: the new pair, or an old
pair with a different key. -/
theorem mem_toList_insert {kvs : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF)
    {p : String × JsonLib.Json} {k : String} {v : JsonLib.Json} :
    p ∈ (kvs.insert k v).toList ↔ p = (k, v) ∨ (p.1 ≠ k ∧ p ∈ kvs.toList) := by
  obtain ⟨a, b⟩ := p
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf.insert,
    Std.TreeMap.Raw.getElem?_insert hwf, Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases h : k = a
  · subst h; simp [eq_comm]
  · simp [h, Ne.symm h]

/-! ### Looking up a name -/

/-- The two results of looking up a name are both absent, or both present and equivalent. -/
abbrev LookupEquiv : Option Value → Option Value → Prop := Option.Rel Value.Equiv

theorem LookupEquiv.refl : ∀ o : Option Value, LookupEquiv o o
  | none => .none
  | some v => .some (.refl v)

theorem LookupEquiv.or {a a' b b' : Option Value} (h : LookupEquiv a a') (h' : LookupEquiv b b') :
    LookupEquiv (a.or b) (a'.or b') := by
  cases h with
  | none => exact h'
  | some h => exact .some h

theorem LookupEquiv.trans {a b c : Option Value} (h : LookupEquiv a b) (h' : LookupEquiv b c) :
    LookupEquiv a c := by
  cases h with
  | none => exact h'
  | some h => cases h' with | some h' => exact .some (h.trans h')

/-- Two objects are equivalent when every name gives equivalent results. -/
theorem equiv_object_of_lookup {ms ms' : List (List Char × Value)}
    (h : ∀ k, LookupEquiv (Value.lookup ms k) (Value.lookup ms' k)) :
    Value.Equiv (.object ms) (.object ms') := by
  refine .object (fun k => ?_) (fun k v v' hv hv' => ?_)
  · have hk := h k
    revert hk
    cases Value.lookup ms k <;> cases Value.lookup ms' k <;> intro hk <;> cases hk <;> simp
  · have hk := h k
    rw [hv, hv'] at hk
    cases hk with | some hk => exact hk

/-- Inserting a member into a well-formed map replaces what the map has under that name. -/
theorem lookup_members_insert {kvs : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF)
    (k : String) (j : JsonLib.Json) (k' : List Char) :
    Value.lookup (members (kvs.insert k j)) k' =
      if k.toList = k' then some j.toValue else Value.lookup (members kvs) k' := by
  refine Option.ext fun v => ?_
  rw [Value.lookup_eq_some_iff (nodup_names_members hwf.insert)]
  split
  · rename_i hk
    subst hk
    constructor
    · intro h
      obtain ⟨q, hq, e⟩ := mem_members_iff.1 h
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      rcases (mem_toList_insert hwf).1 hq with rfl | ⟨hne, -⟩
      · rfl
      · exact absurd (String.toList_inj.1 e₁).symm hne
    · intro h
      cases h
      exact mem_members_iff.2 ⟨(k, j), (mem_toList_insert hwf).2 (Or.inl rfl), rfl⟩
  · rename_i hk
    rw [Value.lookup_eq_some_iff (nodup_names_members hwf)]
    constructor
    · intro h
      obtain ⟨q, hq, e⟩ := mem_members_iff.1 h
      rcases (mem_toList_insert hwf).1 hq with rfl | ⟨-, hq⟩
      · exact absurd (Prod.mk.inj e).1.symm hk
      · exact mem_members_iff.2 ⟨q, hq, e⟩
    · intro h
      obtain ⟨q, hq, e⟩ := mem_members_iff.1 h
      refine mem_members_iff.2 ⟨q, (mem_toList_insert hwf).2 (Or.inr ⟨?_, hq⟩), e⟩
      rintro rfl
      exact hk (Prod.mk.inj e).1.symm

/-- `LastWins kvs ms kvs'`: the map `kvs'` is what remains when the members `ms` are added to `kvs` one
after the other, each replacing what was there under its name. -/
def LastWins (kvs : Std.TreeMap.Raw String JsonLib.Json) (ms : List (List Char × Value))
    (kvs' : Std.TreeMap.Raw String JsonLib.Json) : Prop :=
  ∀ k, LookupEquiv (Value.lookup (members kvs') k)
    ((Value.lookup (selectLast ms) k).or (Value.lookup (members kvs) k))

theorem LastWins.nil (kvs : Std.TreeMap.Raw String JsonLib.Json) : LastWins kvs [] kvs :=
  fun _ => .refl _

theorem LastWins.cons {kvs kvs' : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF) {k : String}
    {j : JsonLib.Json} {v : Value} (he : Value.Equiv j.toValue v) {ms : List (List Char × Value)}
    (h : LastWins (kvs.insert k j) ms kvs') : LastWins kvs ((k.toList, v) :: ms) kvs' := by
  intro k'
  refine (h k').trans ?_
  rw [Value.lookup_selectLast, Value.lookup_selectLast, List.reverse_cons, Value.lookup_append,
    Option.or_assoc]
  refine .or (.refl _) ?_
  rw [lookup_members_insert hwf, Value.lookup_cons]
  split
  · exact .some he
  · exact .refl _

theorem LastWins.object {ms : List (List Char × Value)}
    {kvs' : Std.TreeMap.Raw String JsonLib.Json} (h : LastWins ∅ ms kvs') :
    Value.Equiv (.object (members kvs')) (.object (selectLast ms)) := by
  refine equiv_object_of_lookup fun k => ?_
  have hk := h k
  rwa [members_emptyc, show Value.lookup [] k = none from rfl, Option.or_none] at hk

/-! ## Soundness

The postconditions of the three parsers, as predicates on the input `cs`, the result and the
remaining input. -/

/-- The `value` production `body` says something to which `implPolicy` gives the value of `j`. -/
def ValueReads (body : List Char) (j : JsonLib.Json) : Prop :=
  ∃ c v, ValueText implNumberLimits body c ∧ c.value? implPolicy = some v ∧ Value.Equiv j.toValue v

/-- The elements `inner` of an array have the values of `js`. -/
def ElementsRead (inner : List Char) (js : List JsonLib.Json) : Prop :=
  ∃ es vs, ElementsText implNumberLimits inner es ∧ Content.values? implPolicy es = some vs ∧
    ElemsEquiv (js.map JsonLib.Json.toValue) vs

/-- The members `inner` of an object have names and values which, added to `kvs`, give `kvs'`. -/
def MembersRead (inner : List Char) (kvs kvs' : Std.TreeMap.Raw String JsonLib.Json) : Prop :=
  ∃ ms ms', MembersText implNumberLimits inner ms ∧ Content.members? implPolicy ms = some ms' ∧
    LastWins kvs ms' kvs'

/-- Soundness postcondition of `anyCore` on the input `cs`: the consumed text is a `value`
production followed by whitespace, with the value of the well-formed result. -/
def AnyPost (cs : List Char) (j : JsonLib.Json) (rest' : List Char) : Prop :=
  ∃ body w, cs = body ++ w ++ rest' ∧ Ws w ∧ ValueReads body j ∧ j.WF

/-- Soundness postcondition of `arrayCore acc` on the input `cs`: the consumed text is the
elements of an array followed by `ws ] ws`, and the result extends `acc` by data with their
values. -/
def ArrPost (acc : Array JsonLib.Json) (cs : List Char) (arr : Array JsonLib.Json)
    (rest' : List Char) : Prop :=
  ∃ inner w₃ w₄ js, cs = inner ++ w₃ ++ ']' :: w₄ ++ rest' ∧ Ws w₃ ∧ Ws w₄ ∧
    ElementsRead inner js ∧ arr.toList = acc.toList ++ js ∧ ∀ e ∈ arr, e.WF

/-- All values stored in a tree map are well-formed. (A definition rather than the bare
quantifier, so that `simp_all` leaves the hypothesis alone.) -/
def MembersWF (kvs : Std.TreeMap.Raw String JsonLib.Json) : Prop := ∀ p ∈ kvs.toList, p.2.WF

/-- Soundness postcondition of `objectCore kvs` on the input `cs`: the consumed text is the
members of an object followed by `ws } ws`, and the well-formed result is `kvs` with these members
added, the last of those with the same name winning. -/
def ObjPost (kvs : Std.TreeMap.Raw String JsonLib.Json) (cs : List Char)
    (kvs' : Std.TreeMap.Raw String JsonLib.Json) (rest' : List Char) : Prop :=
  ∃ inner w₃ w₄, cs = inner ++ w₃ ++ '}' :: w₄ ++ rest' ∧ Ws w₃ ∧ Ws w₄ ∧
    MembersRead inner kvs kvs' ∧ kvs'.WF ∧ MembersWF kvs'

theorem MembersWF.emptyc : MembersWF (∅ : Std.TreeMap.Raw String JsonLib.Json) := by
  intro p hp
  rw [toList_emptyc] at hp
  exact absurd hp List.not_mem_nil

/-! ### The cases of `anyCore`

Each lemma closes one verification condition of `anyCore_sound_step`, in the shape in which
`simp_all` leaves it. -/

theorem length_skipWs_tail_lt {cs : List Char} {n : Nat} (hcs : cs.length ≤ n) (hne : cs ≠ []) :
    (skipWs cs.tail).length < n := by
  have h1 := length_skipWs_le cs.tail
  have h2 : cs.tail.length < cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  omega

theorem anyPost_arrayEmpty {cs₁ cs₃ : List Char} (h : skipWs cs₁ = ']' :: cs₃) :
    AnyPost ('[' :: cs₁) (.arr #[]) (skipWs (skipWs cs₁).tail) := by
  rw [h, List.tail_cons]
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  obtain ⟨w₄, cs₃', hw₄, rfl, hs₃⟩ := skipWs_split cs₃
  rw [hs₁] at h
  subst h
  rw [hs₃]
  refine ⟨'[' :: w₂ ++ ']' :: w₄, [], by simp, Ws.nil, ⟨.array [], .array [],
    .array (.empty ⟨[], w₂, rfl, Ws.nil, hw₂⟩ ⟨[], w₄, rfl, Ws.nil, hw₄⟩), rfl, ?_⟩, ?_⟩
  · rw [JsonLib.Json.toValue_arr]
    simp only [Array.map_empty, Array.toList_empty]
    exact Value.Equiv.refl _
  · rw [JsonLib.Json.WF_arr]
    intro e he
    simp at he

theorem anyPost_array {cs₁ : List Char} {arr : Array JsonLib.Json} {rest' : List Char}
    (h : ArrPost #[] (skipWs cs₁) arr rest') : AnyPost ('[' :: cs₁) (.arr arr) rest' := by
  obtain ⟨inner, w₃, w₄, js, heq, hw₃, hw₄, ⟨es, vs, hel, hvs, he⟩, harr, hwf⟩ := h
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  rw [hs₁] at heq
  subst heq
  refine ⟨'[' :: w₂ ++ inner ++ (w₃ ++ ']' :: w₄), [], by simp, Ws.nil, ⟨.array es, .array vs,
    .array (.elements ⟨[], w₂, rfl, Ws.nil, hw₂⟩ hel ⟨w₃, w₄, rfl, hw₃, hw₄⟩),
    Content.value?_array_iff.mpr ⟨vs, hvs, rfl⟩, ?_⟩, ?_⟩
  · rw [JsonLib.Json.toValue_arr, Array.toList_map, harr]
    exact Value.Equiv.array_of_elemsEquiv he
  · rw [JsonLib.Json.WF_arr]
    exact hwf

theorem anyPost_objectEmpty {cs₁ cs₃ : List Char} (h : skipWs cs₁ = '}' :: cs₃) :
    AnyPost ('{' :: cs₁) (.obj ∅) (skipWs (skipWs cs₁).tail) := by
  rw [h, List.tail_cons]
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  obtain ⟨w₄, cs₃', hw₄, rfl, hs₃⟩ := skipWs_split cs₃
  rw [hs₁] at h
  subst h
  rw [hs₃]
  refine ⟨'{' :: w₂ ++ '}' :: w₄, [], by simp, Ws.nil, ⟨.object [], .object [],
    .object (.empty ⟨[], w₂, rfl, Ws.nil, hw₂⟩ ⟨[], w₄, rfl, Ws.nil, hw₄⟩), rfl, ?_⟩, ?_⟩
  · rw [toValue_obj_members, members_emptyc]
    exact Value.Equiv.refl _
  · rw [JsonLib.Json.WF_obj, toList_emptyc]
    exact ⟨Std.TreeMap.Raw.WF.emptyc, fun _ h => absurd h List.not_mem_nil⟩

theorem anyPost_object {cs₁ : List Char} {kvs' : Std.TreeMap.Raw String JsonLib.Json}
    {rest' : List Char} (h : ObjPost ∅ (skipWs cs₁) kvs' rest') :
    AnyPost ('{' :: cs₁) (.obj kvs') rest' := by
  obtain ⟨inner, w₃, w₄, heq, hw₃, hw₄, ⟨ms, ms', hmem, hms, hlast⟩, hwf, hwf'⟩ := h
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  rw [hs₁] at heq
  subst heq
  refine ⟨'{' :: w₂ ++ inner ++ (w₃ ++ '}' :: w₄), [], by simp, Ws.nil, ⟨.object ms,
    .object (selectLast ms'),
    .object (.members ⟨[], w₂, rfl, Ws.nil, hw₂⟩ hmem ⟨w₃, w₄, rfl, hw₃, hw₄⟩),
    Content.value?_object_iff.mpr ⟨ms', _, hms, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [toValue_obj_members]
    exact hlast.object
  · rw [JsonLib.Json.WF_obj]
    exact ⟨hwf, hwf'⟩

theorem anyPost_string {cs₁ body rest' : List Char} {us : List UInt16} {s : String}
    (h : cs₁ = body ++ '"' :: rest') (hb : CharsText body us)
    (hs : LoneSurrogates.replace.apply us = some s.toList) : AnyPost ('"' :: cs₁) (.str s) (skipWs rest') := by
  subst h
  obtain ⟨w, rest'', hw, rfl, hsk⟩ := skipWs_split rest'
  rw [hsk]
  refine ⟨'"' :: body ++ ['"'], w, by simp, hw, ⟨.string us, .string s.toList,
    .string ⟨body, rfl, hb⟩, Content.value?_string_iff.mpr ⟨_, hs, rfl⟩, ?_⟩, JsonLib.Json.WF_str s⟩
  rw [JsonLib.Json.toValue_str]
  exact Value.Equiv.refl _

theorem anyPost_literal {lit tl : List Char} {j : JsonLib.Json} {c : Content}
    (hc : ValueText implNumberLimits lit c) (hj : c.value? implPolicy = some j.toValue) (hwf : j.WF) (n : Nat)
    (hn : n = lit.length) : AnyPost (lit ++ tl) j (skipWs (List.drop n (lit ++ tl))) := by
  subst hn
  rw [List.drop_left]
  obtain ⟨w, tl', hw, rfl, hs⟩ := skipWs_split tl
  rw [hs]
  exact ⟨lit, w, by simp, hw, ⟨c, _, hc, hj, Value.Equiv.refl _⟩, hwf⟩

theorem anyPost_number {cs ns rest' : List Char} {r : JsonNumber} (h : cs = ns ++ rest')
    (hn : NumberText implNumberLimits ns r.toDecimal) :
    AnyPost cs (.num r) (skipWs rest') := by
  subst h
  obtain ⟨w, rest'', hw, rfl, hs⟩ := skipWs_split rest'
  rw [hs]
  refine ⟨ns, w, by simp, hw, ⟨_, _, .number hn, rfl, ?_⟩, JsonLib.Json.WF_num r⟩
  rw [JsonLib.Json.toValue_num]
  exact Value.Equiv.refl _

/-- The soundness step for `anyCore`: given the soundness of `arrayCore` and `objectCore` on
strictly shorter inputs. -/
theorem anyCore_sound_step (n : Nat)
    (harr : ∀ (acc : Array JsonLib.Json), (∀ e ∈ acc, e.WF) → ∀ cs : List Char, cs.length < n →
      ⦃fun it => rest it = cs⦄ arrayCore acc ⦃fun arr it' => ArrPost acc cs arr (rest it');
        fun _ _ => True⦄)
    (hobj : ∀ (kvs : Std.TreeMap.Raw String JsonLib.Json), kvs.WF → MembersWF kvs →
      ∀ cs : List Char, cs.length < n →
      ⦃fun it => rest it = cs⦄ objectCore kvs ⦃fun kvs' it' => ObjPost kvs cs kvs' (rest it');
        fun _ _ => True⦄)
    (cs : List Char) (hcs : cs.length ≤ n) :
    ⦃fun it => rest it = cs⦄ anyCore ⦃fun j it' => AnyPost cs j (rest it'); fun _ _ => True⦄ := by
  have hstr := str_sound
  have hnum := num_sound
  rw [anyCore.eq_1]
  vcgen [harr, hobj, hstr, hnum]
  all_goals (simp_all)
  -- `[` `]`: the empty array
  · have hclose := ‹_ ∧ (skipWs cs.tail).head? = some ']'›
    obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '[' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '['›.2⟩
    simp only [List.tail_cons] at hclose ⊢
    exact anyPost_arrayEmpty (eq_cons_tail_of_head? hclose.2)
  -- `[` value: the result, then the input is shorter
  · obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '[' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '['›.2⟩
    exact anyPost_array ‹ArrPost _ _ _ _›
  · exact length_skipWs_tail_lt hcs ‹_ ∧ ¬cs = []›.2
  -- `{` `}`: the empty object
  · have hclose := ‹_ ∧ (skipWs cs.tail).head? = some '}'›
    obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '{' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '{'›.2⟩
    simp only [List.tail_cons] at hclose ⊢
    exact anyPost_objectEmpty (eq_cons_tail_of_head? hclose.2)
  -- `{` member: the result, the empty map is well-formed, the input is shorter
  · obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '{' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '{'›.2⟩
    exact anyPost_object ‹ObjPost _ _ _ _›
  · exact Std.TreeMap.Raw.WF.emptyc
  · exact MembersWF.emptyc
  · exact length_skipWs_tail_lt hcs ‹_ ∧ ¬cs = []›.2
  -- a string
  · obtain ⟨body, hb1, us, hb2, hb3⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '"' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '"'›.2⟩
    exact anyPost_string hb1 hb2 hb3
  -- the three literals
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .false_ (by rw [JsonLib.Json.toValue_bool]; rfl) (JsonLib.Json.WF_bool false) _
      (by decide)
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .true_ (by rw [JsonLib.Json.toValue_bool]; rfl) (JsonLib.Json.WF_bool true) _
      (by decide)
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .null_ (by rw [JsonLib.Json.toValue_null]; rfl) JsonLib.Json.WF_null _ (by decide)
  -- a number
  · obtain ⟨ns, h1', h2'⟩ := ‹∃ ns, cs = ns ++ _ ∧ _›
    exact anyPost_number h1' h2'

/-! ### The cases of `arrayCore` and `objectCore` -/

/-- After a value followed by one character, the remaining input is shorter than the input. -/
theorem length_lt_of_anyPost {cs r : List Char} {j : JsonLib.Json} {c : Char}
    (h : AnyPost cs j (c :: r)) : r.length < cs.length := by
  obtain ⟨body, w, rfl, -, -, -⟩ := h
  simp only [List.length_append, List.length_cons]
  omega

theorem length_skipWs_lt_of_anyPost {cs r : List Char} {j : JsonLib.Json} {c : Char} {n : Nat}
    (h : AnyPost cs j (c :: r)) (hcs : cs.length ≤ n) : (skipWs r).length < n := by
  have h1 := length_lt_of_anyPost h
  have h2 := length_skipWs_le r
  omega

theorem wf_push {acc : Array JsonLib.Json} (hacc : ∀ e ∈ acc, e.WF) {hd : JsonLib.Json} (hwf : hd.WF) :
    ∀ e ∈ acc.push hd, e.WF := by
  intro e he
  rcases Array.mem_push.1 he with he | rfl
  · exact hacc e he
  · exact hwf

/-- `arrayCore`, the branch `]`: the last element. -/
theorem arrPost_close {cs r₁ : List Char} {acc : Array JsonLib.Json} {hd : JsonLib.Json}
    (hacc : ∀ e ∈ acc, e.WF) (h : AnyPost cs hd (']' :: r₁)) :
    ArrPost acc cs (acc.push hd) (skipWs r₁) := by
  obtain ⟨body, w, rfl, hw, hv, hwf⟩ := h
  obtain ⟨w₄, r₁', hw₄, rfl, hs⟩ := skipWs_split r₁
  rw [hs]
  obtain ⟨c, v, hc, hv, he⟩ := hv
  exact ⟨body, w, w₄, [hd], by simp, hw, hw₄,
    ⟨[c], [v], .single hc, Content.values?_cons_iff.mpr ⟨v, [], hv, rfl, rfl⟩, .cons he .nil⟩,
    by simp, wf_push hacc hwf⟩

/-- `arrayCore`, the branch `,`: one more element before the recursive call. -/
theorem arrPost_comma {cs r₂ r : List Char} {acc arr : Array JsonLib.Json} {hd : JsonLib.Json}
    (h : AnyPost cs hd (',' :: r₂)) (h' : ArrPost (acc.push hd) (skipWs r₂) arr r) :
    ArrPost acc cs arr r := by
  obtain ⟨body, w, rfl, hw, hv, -⟩ := h
  obtain ⟨c, v, hc, hv, he⟩ := hv
  obtain ⟨inner, w₃, w₄, js, heq, hw₃, hw₄, ⟨es, vs, hel, hvs, hes⟩, harr, hwf'⟩ := h'
  obtain ⟨w₂, r₂', hw₂, rfl, hs⟩ := skipWs_split r₂
  rw [hs] at heq
  subst heq
  exact ⟨body ++ (w ++ ',' :: w₂) ++ inner, w₃, w₄, hd :: js, by simp, hw₃, hw₄,
    ⟨c :: es, v :: vs, .cons hc ⟨w, w₂, rfl, hw, hw₂⟩ hel,
      Content.values?_cons_iff.mpr ⟨v, vs, hv, hvs, rfl⟩, .cons he hes⟩,
    by rw [harr, Array.toList_push]; simp, hwf'⟩

theorem MembersWF.insert {kvs : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF)
    (hacc : MembersWF kvs) {k : String} {v : JsonLib.Json} (hv : v.WF) :
    MembersWF (kvs.insert k v) := by
  intro p hp
  rcases (mem_toList_insert hwf).1 hp with rfl | ⟨-, hp⟩
  · exact hv
  · exact hacc p hp

/-- The text of one member, as `objectCore` reads it: the key, `ws : ws`, and the value with its
trailing whitespace. -/
theorem objectCore_member_shape {cs body r₇ : List Char} (hhd : cs.head? = some '"')
    (hbody : cs.tail = body ++ '"' :: r₇) (hcolon : (skipWs r₇).head? = some ':') :
    ∃ w₁ w₂ cs₂, Ws w₁ ∧ Ws w₂ ∧ cs = '"' :: body ++ ['"'] ++ w₁ ++ ':' :: w₂ ++ cs₂ ∧
      skipWs (skipWs r₇).tail = cs₂ := by
  have hcs := eq_cons_tail_of_head? hhd
  rw [hbody] at hcs
  obtain ⟨w₁, r₇', hw₁, rfl, hs₇⟩ := skipWs_split r₇
  rw [hs₇] at hcolon ⊢
  have hc := eq_cons_tail_of_head? hcolon
  obtain ⟨w₂, cs₂, hw₂, hr, hs₂⟩ := skipWs_split r₇'.tail
  refine ⟨w₁, w₂, cs₂, hw₁, hw₂, ?_, hs₂⟩
  rw [hcs, hc, hr]
  simp

/-- `objectCore`, the branch `}`: the last member. -/
theorem objPost_close {cs r₇ r₁ : List Char} {kvs : Std.TreeMap.Raw String JsonLib.Json}
    (hwf : kvs.WF) (hacc : MembersWF kvs) {k : String} {v : JsonLib.Json}
    (hhd : cs.head? = some '"') {body : List Char} {us : List UInt16}
    (hbody : cs.tail = body ++ '"' :: r₇) (hb : CharsText body us)
    (hk : LoneSurrogates.replace.apply us = some k.toList) (hcolon : (skipWs r₇).head? = some ':')
    (hA : AnyPost (skipWs (skipWs r₇).tail) v ('}' :: r₁)) :
    ObjPost kvs cs (kvs.insert k v) (skipWs r₁) := by
  obtain ⟨w₁, w₂, cs₂, hw₁, hw₂, rfl, hs₂⟩ := objectCore_member_shape hhd hbody hcolon
  rw [hs₂] at hA
  obtain ⟨vbody, w, rfl, hw, hv, hwfv⟩ := hA
  obtain ⟨c, v', hc, hv, he⟩ := hv
  obtain ⟨w₄, r₁', hw₄, rfl, hs₁⟩ := skipWs_split r₁
  rw [hs₁]
  exact ⟨'"' :: body ++ ['"'] ++ (w₁ ++ ':' :: w₂) ++ vbody, w, w₄, by simp, hw, hw₄,
    ⟨[(us, c)], [(k.toList, v')], .single (.mk ⟨body, rfl, hb⟩ ⟨w₁, w₂, rfl, hw₁, hw₂⟩ hc),
      Content.members?_cons_iff.mpr ⟨_, _, _, hk, hv, rfl, rfl⟩, .cons hwf he (.nil _)⟩,
    hwf.insert, hacc.insert hwf hwfv⟩

/-- `objectCore`, the branch `,`: one more member before the recursive call. -/
theorem objPost_comma {cs r₇ r₂ r : List Char} {kvs kvs' : Std.TreeMap.Raw String JsonLib.Json}
    (hwf : kvs.WF) {k : String} {v : JsonLib.Json}
    (hhd : cs.head? = some '"') {body : List Char} {us : List UInt16}
    (hbody : cs.tail = body ++ '"' :: r₇) (hb : CharsText body us)
    (hk : LoneSurrogates.replace.apply us = some k.toList) (hcolon : (skipWs r₇).head? = some ':')
    (hA : AnyPost (skipWs (skipWs r₇).tail) v (',' :: r₂))
    (h' : ObjPost (kvs.insert k v) (skipWs r₂) kvs' r) : ObjPost kvs cs kvs' r := by
  obtain ⟨w₁, w₂, cs₂, hw₁, hw₂, rfl, hs₂⟩ := objectCore_member_shape hhd hbody hcolon
  rw [hs₂] at hA
  obtain ⟨vbody, w, rfl, hw, hv, -⟩ := hA
  obtain ⟨c, v', hc, hv, he⟩ := hv
  obtain ⟨inner, w₃, w₄, heq, hw₃, hw₄, ⟨ms, ms', hmem, hms, hlast⟩, hwf', hwfs⟩ := h'
  obtain ⟨w₅, r₂', hw₅, rfl, hs₅⟩ := skipWs_split r₂
  rw [hs₅] at heq
  subst heq
  exact ⟨'"' :: body ++ ['"'] ++ (w₁ ++ ':' :: w₂) ++ vbody ++ (w ++ ',' :: w₅) ++ inner, w₃, w₄,
    by simp, hw₃, hw₄,
    ⟨(us, c) :: ms, (k.toList, v') :: ms',
      .cons (.mk ⟨body, rfl, hb⟩ ⟨w₁, w₂, rfl, hw₁, hw₂⟩ hc) ⟨w, w₅, rfl, hw, hw₅⟩ hmem,
      Content.members?_cons_iff.mpr ⟨_, _, _, hk, hv, hms, rfl⟩, .cons hwf he hlast⟩,
    hwf', hwfs⟩

/-- The remaining input after the key of a member is at most as long as the input. -/
theorem length_after_key_le {cs body r₇ : List Char} {n : Nat} (hbody : cs.tail = body ++ '"' :: r₇)
    (hcs : cs.length ≤ n) : (skipWs (skipWs r₇).tail).length ≤ n := by
  have h1 := length_skipWs_le (skipWs r₇).tail
  have h2 : (skipWs r₇).tail.length ≤ (skipWs r₇).length := by rw [List.length_tail]; omega
  have h3 := length_skipWs_le r₇
  have h4 : r₇.length < cs.tail.length := by
    rw [hbody]; simp only [List.length_append, List.length_cons]; omega
  have h5 : cs.tail.length ≤ cs.length := by rw [List.length_tail]; omega
  omega

/-- The remaining input after a member and a comma is strictly shorter than the input. -/
theorem length_after_member_lt {cs body r₇ r₂ : List Char} {v : JsonLib.Json} {n : Nat}
    (hbody : cs.tail = body ++ '"' :: r₇) (hA : AnyPost (skipWs (skipWs r₇).tail) v (',' :: r₂))
    (hcs : cs.length ≤ n) : (skipWs r₂).length < n := by
  have h1 := length_after_key_le hbody hcs
  have h2 := length_lt_of_anyPost hA
  have h3 := length_skipWs_le r₂
  omega

/-- The soundness step for `arrayCore`: given the soundness of `anyCore` on inputs of at most
the same length and of `arrayCore` on strictly shorter inputs. -/
theorem arrayCore_sound_step (n : Nat)
    (hany : ∀ cs : List Char, cs.length ≤ n →
      ⦃fun it => rest it = cs⦄ anyCore ⦃fun j it' => AnyPost cs j (rest it'); fun _ _ => True⦄)
    (harr : ∀ (acc : Array JsonLib.Json), (∀ e ∈ acc, e.WF) → ∀ cs : List Char, cs.length < n →
      ⦃fun it => rest it = cs⦄ arrayCore acc ⦃fun arr it' => ArrPost acc cs arr (rest it');
        fun _ _ => True⦄)
    (acc : Array JsonLib.Json) (hacc : ∀ e ∈ acc, e.WF) (cs : List Char) (hcs : cs.length ≤ n) :
    ⦃fun it => rest it = cs⦄ arrayCore acc ⦃fun arr it' => ArrPost acc cs arr (rest it');
      fun _ _ => True⦄ := by
  rw [arrayCore.eq_1]
  vcgen [hany, harr]
  all_goals (simp_all +zetaDelta)
  -- `]`
  · exact arrPost_close hacc ‹AnyPost _ _ (']' :: _)›
  -- `,`: the result, the accumulator is well-formed, the input is shorter
  · exact arrPost_comma ‹AnyPost _ _ (',' :: _)› ‹ArrPost _ _ _ _›
  · obtain ⟨_, _, _, _, _, hwf⟩ := ‹AnyPost _ _ (',' :: _)›
    rcases ‹_ ∈ acc ∨ _› with he | rfl
    · exact hacc _ he
    · exact hwf
  · exact length_skipWs_lt_of_anyPost ‹AnyPost _ _ (',' :: _)› hcs

/-- The soundness step for `objectCore`: given the soundness of `anyCore` on inputs of at most
the same length and of `objectCore` on strictly shorter inputs. -/
theorem objectCore_sound_step (n : Nat)
    (hany : ∀ cs : List Char, cs.length ≤ n →
      ⦃fun it => rest it = cs⦄ anyCore ⦃fun j it' => AnyPost cs j (rest it'); fun _ _ => True⦄)
    (hobj : ∀ (kvs : Std.TreeMap.Raw String JsonLib.Json), kvs.WF → MembersWF kvs →
      ∀ cs : List Char, cs.length < n →
      ⦃fun it => rest it = cs⦄ objectCore kvs ⦃fun kvs' it' => ObjPost kvs cs kvs' (rest it');
        fun _ _ => True⦄)
    (kvs : Std.TreeMap.Raw String JsonLib.Json) (hwf : kvs.WF) (hacc : MembersWF kvs)
    (cs : List Char) (hcs : cs.length ≤ n) :
    ⦃fun it => rest it = cs⦄ objectCore kvs ⦃fun kvs' it' => ObjPost kvs cs kvs' (rest it');
      fun _ _ => True⦄ := by
  have hstr := str_sound
  rw [objectCore.eq_1]
  vcgen [hany, hobj, hstr]
  all_goals (simp_all)
  -- `}`
  · obtain ⟨body, hb, us, hus, hk⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact objPost_close hwf hacc ‹_ ∧ cs.head? = some '"'›.2 hb hus hk
      ‹_ ∧ (JsonSpec.skipWs _).head? = some ':'›.2 ‹AnyPost _ _ ('}' :: _)›
  -- `,`: the result, the accumulator is well-formed, the input is shorter
  · obtain ⟨body, hb, us, hus, hk⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact objPost_comma hwf ‹_ ∧ cs.head? = some '"'›.2 hb hus hk
      ‹_ ∧ (JsonSpec.skipWs _).head? = some ':'›.2 ‹AnyPost _ _ (',' :: _)› ‹ObjPost _ _ _ _›
  · exact hwf.insert
  · obtain ⟨_, _, _, _, _, hwfv⟩ := ‹AnyPost _ _ (',' :: _)›
    exact hacc.insert hwf hwfv
  · obtain ⟨body, hb, -⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact length_after_member_lt hb ‹AnyPost _ _ (',' :: _)› hcs
  -- the value is read on an input of at most the same length
  · obtain ⟨body, hb, -⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact length_after_key_le hb hcs


/-! ### The three soundness theorems -/

/-- The conjunction of the three soundness specifications for inputs of length at most `n`. -/
theorem sound_all (n : Nat) :
    (∀ cs : List Char, cs.length ≤ n →
      ⦃fun it => rest it = cs⦄ anyCore ⦃fun j it' => AnyPost cs j (rest it'); fun _ _ => True⦄) ∧
    (∀ (acc : Array JsonLib.Json), (∀ e ∈ acc, e.WF) → ∀ cs : List Char, cs.length ≤ n →
      ⦃fun it => rest it = cs⦄ arrayCore acc ⦃fun arr it' => ArrPost acc cs arr (rest it');
        fun _ _ => True⦄) ∧
    (∀ (kvs : Std.TreeMap.Raw String JsonLib.Json), kvs.WF → MembersWF kvs →
      ∀ cs : List Char, cs.length ≤ n →
      ⦃fun it => rest it = cs⦄ objectCore kvs ⦃fun kvs' it' => ObjPost kvs cs kvs' (rest it');
        fun _ _ => True⦄) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have harr : ∀ (acc : Array JsonLib.Json), (∀ e ∈ acc, e.WF) → ∀ cs : List Char, cs.length < n →
        ⦃fun it => rest it = cs⦄ arrayCore acc ⦃fun arr it' => ArrPost acc cs arr (rest it');
          fun _ _ => True⦄ :=
      fun acc hacc cs hcs => (ih cs.length hcs).2.1 acc hacc cs (Nat.le_refl _)
    have hobj : ∀ (kvs : Std.TreeMap.Raw String JsonLib.Json), kvs.WF → MembersWF kvs →
        ∀ cs : List Char, cs.length < n →
        ⦃fun it => rest it = cs⦄ objectCore kvs ⦃fun kvs' it' => ObjPost kvs cs kvs' (rest it');
          fun _ _ => True⦄ :=
      fun kvs hwf hacc cs hcs => (ih cs.length hcs).2.2 kvs hwf hacc cs (Nat.le_refl _)
    have hany := anyCore_sound_step n harr hobj
    exact ⟨hany, fun acc hacc cs hcs => arrayCore_sound_step n hany harr acc hacc cs hcs,
      fun kvs hwf hacc cs hcs => objectCore_sound_step n hany hobj kvs hwf hacc cs hcs⟩

/-- Soundness of `anyCore`: whatever it accepts is a `value` production within the limits, followed by
whitespace, and the well-formed datum returned has the value that `implPolicy` gives to what the
production says. -/
theorem anyCore_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ anyCore ⦃fun j it' => AnyPost cs j (rest it'); fun _ _ => True⦄ :=
  (sound_all cs.length).1 cs (Nat.le_refl _)

/-- Soundness of `any`: whatever it accepts is a JSON text within the limits, the whole input is
consumed, and the datum returned has the value that `implPolicy` gives to the text. -/
theorem any_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => (∃ v, HasValueWithin implPolicy implNumberLimits cs v ∧ Value.Equiv j.toValue v) ∧ j.WF ∧
        rest it' = []; fun _ _ => True⦄ := by
  have hany := anyCore_sound
  unfold JsonLib.Json.Parser.any
  vcgen [hany]
  all_goals (simp_all)
  all_goals
    obtain ⟨body, w, hb, hw, ⟨c, v, hc, hv, he⟩, hwf⟩ := ‹AnyPost _ _ _›
  · refine ⟨v, ⟨c, ⟨takeWs cs, body, w, ws_takeWs cs, hw, ?_, hc⟩, hv⟩, he⟩
    rw [List.append_nil] at hb
    rw [List.append_assoc, ← hb, takeWs_append_skipWs]
  · exact hwf

/-- **T1**, soundness of the parser. -/
theorem parse_sound' (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    (∃ v, HasValueWithin implPolicy implNumberLimits s.toList v ∧ Value.Equiv j.toValue v) ∧ j.WF := by
  obtain ⟨cs', h1, h2, -⟩ := run_ok_sound (p := JsonLib.Json.Parser.any) h
    (Q := fun j cs' => (∃ v, HasValueWithin implPolicy implNumberLimits s.toList v ∧ Value.Equiv j.toValue v) ∧
      j.WF ∧ cs' = [])
    (any_sound s.toList)
  exact ⟨h1, h2⟩


/-! ## Completeness

On a text of the grammar within the limits the parsers succeed, and stop after the whitespace that
follows the text of the production. What they return is the matter of soundness. -/

/-- Discharges the verification conditions of one unfolded step: `simp_all`, and then the
impossible branches that `simp_all` cannot close because the character read by `peek!` is only
known through an equation `x = c` with the literal on the left, which `simp_all` does not rewrite
with: that character is substituted and the goal simplified again. A goal is changed only if this
closes it, so the goals of the possible branches are left as they are. -/
macro "vc_discharge" : tactic =>
  `(tactic| (all_goals (simp_all)
             all_goals
               try
                 obtain ⟨_, h⟩ := ‹_ ∧ (_ : Char) = _›
                 subst h
                 simp_all (config := { decide := true })
                 done))

/-- The first character of the elements of an array, after whitespace, is not `]`. -/
theorem ElementsText.skipWs_head {L : NumberLimits} {inner : List Char} {es : List Content}
    (h : ElementsText L inner es) : ∃ c inner', skipWs inner = c :: inner' ∧ c ≠ ']' := by
  cases h with
  | single hc =>
    obtain ⟨c, inner', h1, -, h2, -⟩ := hc.skipWs_head
    exact ⟨c, inner', h1, h2⟩
  | @cons cs s rest₁ _ _ hc _ _ =>
    obtain ⟨c, cs', h1, -, h2, -⟩ := hc.skipWs_head
    refine ⟨c, cs' ++ (s ++ rest₁), ?_, h2⟩
    rw [List.append_assoc, hc.skipWs_append, h1]
    rfl

/-- A specification for a call that is never reached: its precondition is `False`. -/
theorem triple_false {α : Type} (p : Parser α) :
    ⦃fun _ => False⦄ p ⦃fun _ _ => False; fun _ _ => False⦄ :=
  triple_iff.2 fun _ h => h.elim

mutual

/-- Completeness of `anyCore`: on a `value` production within the limits, followed by a delimited
text, the parser succeeds and consumes the production and the whitespace after it. The proof is by
recursion on the derivation. -/
theorem anyCore_complete : ∀ {body : List Char} {c : Content},
    ValueText implNumberLimits body c → ∀ (rest₀ : List Char), Delimited rest₀ →
    ⦃fun it => rest it = skipWs body ++ rest₀⦄ anyCore ⦃fun _ it' => rest it' = skipWs rest₀⦄
  | _, _, .false_ => fun rest₀ _ => by
    have hsk : skipWs ['f', 'a', 'l', 's', 'e'] = ['f', 'a', 'l', 's', 'e'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    rfl
  | _, _, .null_ => fun rest₀ _ => by
    have hsk : skipWs ['n', 'u', 'l', 'l'] = ['n', 'u', 'l', 'l'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    rfl
  | _, _, .true_ => fun rest₀ _ => by
    have hsk : skipWs ['t', 'r', 'u', 'e'] = ['t', 'r', 'u', 'e'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    rfl
  | _, _, @ValueText.number _ ns d hn => fun rest₀ hd => by
    obtain ⟨c, ns', rfl, hc⟩ := hn.head
    have hcases := number_head_cases hc
    have hsk : skipWs (c :: ns') = c :: ns' := skipWs_cons_of_not_ws hcases.2.2.2.2.2.2.2 _
    have hnum := num_complete hn hd
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hnum]
    vc_discharge
  | _, _, .string hs => fun rest₀ _ => by
    obtain ⟨b, rfl, hb⟩ := hs
    have hsk : skipWs ('"' :: b ++ ['"']) = '"' :: b ++ ['"'] := skipWs_cons_of_not_ws (by decide) _
    have hstr := str_complete hb rest₀
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr]
    vc_discharge
  | _, _, .array (.empty ⟨w₁, w₂, rfl, h₁, h₂⟩ ⟨w₃, w₄, rfl, h₃, h₄⟩) => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '[' :: w₂ ++ (w₃ ++ ']' :: w₄)) = '[' :: (w₂ ++ (w₃ ++ ']' :: w₄)) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (w₃ ++ (']' :: (w₄ ++ rest₀)))) = ']' :: (w₄ ++ rest₀) := by
      rw [skipWs_append_of_ws h₂, skipWs_append_cons_of_not_ws h₃ (by decide)]
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
  | _, _, .array (@ArrayText.elements _ _ inner _ _ ⟨w₁, w₂, rfl, h₁, h₂⟩ hel ⟨w₃, w₄, rfl, h₃, h₄⟩) =>
    fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '[' :: w₂ ++ inner ++ (w₃ ++ ']' :: w₄)) =
        '[' :: (w₂ ++ (inner ++ (w₃ ++ ']' :: w₄))) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (inner ++ (w₃ ++ (']' :: (w₄ ++ rest₀))))) =
        skipWs inner ++ (w₃ ++ ']' :: (w₄ ++ rest₀)) := by
      rw [skipWs_append_of_ws h₂, hel.skipWs_append]
    obtain ⟨c, inner', hc, hne⟩ := ElementsText.skipWs_head hel
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    have harr := fun acc => arrayCore_complete hel acc w₃ (w₄ ++ rest₀) h₃
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [harr]
    vc_discharge
  | _, _, .object (.empty ⟨w₁, w₂, rfl, h₁, h₂⟩ ⟨w₃, w₄, rfl, h₃, h₄⟩) => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '{' :: w₂ ++ (w₃ ++ '}' :: w₄)) = '{' :: (w₂ ++ (w₃ ++ '}' :: w₄)) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (w₃ ++ ('}' :: (w₄ ++ rest₀)))) = '}' :: (w₄ ++ rest₀) := by
      rw [skipWs_append_of_ws h₂, skipWs_append_cons_of_not_ws h₃ (by decide)]
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
  | _, _, .object (@ObjectText.members _ _ inner _ _ ⟨w₁, w₂, rfl, h₁, h₂⟩ hmem
      ⟨w₃, w₄, rfl, h₃, h₄⟩) => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '{' :: w₂ ++ inner ++ (w₃ ++ '}' :: w₄)) =
        '{' :: (w₂ ++ (inner ++ (w₃ ++ '}' :: w₄))) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (inner ++ (w₃ ++ ('}' :: (w₄ ++ rest₀))))) =
        inner ++ (w₃ ++ '}' :: (w₄ ++ rest₀)) := by
      rw [skipWs_append_of_ws h₂, hmem.skipWs_eq]
    obtain ⟨-, inner', hinner⟩ := hmem.skipWs_append (w₃ ++ '}' :: (w₄ ++ rest₀))
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    have hobj := objectCore_complete hmem ∅ w₃ (w₄ ++ rest₀) h₃
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hobj]
    vc_discharge

/-- Completeness of `arrayCore acc` on the elements of an array followed by `ws ]`. -/
theorem arrayCore_complete : ∀ {inner : List Char} {es : List Content},
    ElementsText implNumberLimits inner es → ∀ (acc : Array JsonLib.Json) (w rest₀ : List Char), Ws w →
    ⦃fun it => rest it = skipWs inner ++ w ++ ']' :: rest₀⦄ arrayCore acc
      ⦃fun _ it' => rest it' = skipWs rest₀⦄
  | _, _, .single hc => fun acc w rest₀ hw => by
    have hany := anyCore_complete hc (w ++ ']' :: rest₀) ((Delimited.closeArray rest₀).ws_append hw)
    have e1 : skipWs (w ++ ']' :: rest₀) = ']' :: rest₀ :=
      skipWs_append_cons_of_not_ws hw (by decide) _
    have hfalse := fun acc' => triple_false (arrayCore acc')
    rw [arrayCore.eq_1]
    vcgen [hany, hfalse]
    all_goals (simp_all +zetaDelta)
  | _, _, @ElementsText.cons _ cs _ rest₁ _ _ hc ⟨w₁, w₂, rfl, h₁, h₂⟩ hel => fun acc w rest₀ hw => by
    have hany := anyCore_complete hc (w₁ ++ ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀))))
      ((Delimited.comma _).ws_append h₁)
    have harr := fun acc' => arrayCore_complete hel acc' w rest₀ hw
    have e1 : skipWs (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀))) = skipWs rest₁ ++ (w ++ ']' :: rest₀) := by
      rw [skipWs_append_of_ws h₂, hel.skipWs_append]
    have e2 : skipWs (w₁ ++ ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀)))) =
        ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀))) := skipWs_append_cons_of_not_ws h₁ (by decide) _
    have hsk : skipWs (cs ++ (w₁ ++ ',' :: w₂) ++ rest₁) ++ w ++ ']' :: rest₀ =
        skipWs cs ++ (w₁ ++ ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀)))) := by
      simp only [List.append_assoc, List.cons_append]
      rw [hc.skipWs_append]
      simp
    rw [hsk, arrayCore.eq_1]
    vcgen [hany, harr]
    all_goals (simp_all +zetaDelta)

/-- Completeness of `objectCore kvs` on the members of an object followed by `ws }`. -/
theorem objectCore_complete : ∀ {inner : List Char} {ms : List (List UInt16 × Content)},
    MembersText implNumberLimits inner ms → ∀ (kvs : Std.TreeMap.Raw String JsonLib.Json)
    (w rest₀ : List Char), Ws w →
    ⦃fun it => rest it = inner ++ w ++ '}' :: rest₀⦄ objectCore kvs
      ⦃fun _ it' => rest it' = skipWs rest₀⦄
  | _, _, .single (@MemberText.mk _ _ _ cs _ _ ⟨kb, hks, hkb⟩ ⟨w₁, w₂, hs, h₁, h₂⟩ hc) =>
    fun kvs w rest₀ hw => by
    subst hks hs
    have hstr := str_complete hkb (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀))))
    have hany := anyCore_complete hc (w ++ '}' :: rest₀) ((Delimited.closeObject rest₀).ws_append hw)
    have hfalse := fun kvs' => triple_false (objectCore kvs')
    have e1 : skipWs (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀)))) =
        ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀))) := skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e2 : skipWs (w₂ ++ (cs ++ (w ++ '}' :: rest₀))) = skipWs cs ++ (w ++ '}' :: rest₀) := by
      rw [skipWs_append_of_ws h₂, hc.skipWs_append]
    have e3 : skipWs (w ++ '}' :: rest₀) = '}' :: rest₀ :=
      skipWs_append_cons_of_not_ws hw (by decide) _
    rw [objectCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr, hany, hfalse]
    vc_discharge
  | _, _, @MembersText.cons _ _ _ rest₁ _ _ (@MemberText.mk _ _ _ cs _ _ ⟨kb, hks, hkb⟩
      ⟨w₁, w₂, hs, h₁, h₂⟩ hc) ⟨w₃, w₄, hs', h₃, h₄⟩ hmem => fun kvs w rest₀ hw => by
    subst hks hs hs'
    have hstr := str_complete hkb
      (w₁ ++ ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))))
    have hany := anyCore_complete hc (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))))
      ((Delimited.comma _).ws_append h₃)
    have hobj := fun kvs' => objectCore_complete hmem kvs' w rest₀ hw
    have e1 : skipWs (w₁ ++ ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))))))) =
        ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))) :=
      skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e2 : skipWs (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))) =
        skipWs cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))) := by
      rw [skipWs_append_of_ws h₂, hc.skipWs_append]
    have e3 : skipWs (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))) = rest₁ ++ (w ++ '}' :: rest₀) := by
      rw [skipWs_append_of_ws h₄, hmem.skipWs_eq]
    have e4 : skipWs (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))) =
        ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))) := skipWs_append_cons_of_not_ws h₃ (by decide) _
    rw [objectCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr, hany, hobj]
    vc_discharge

end

/-- Completeness of `any`: on a JSON text within the limits the parser succeeds. -/
theorem any_complete {cs : List Char} {c : Content} (h : JsonTextWithin implNumberLimits cs c) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.any ⦃fun _ _ => True⦄ := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, rfl, hb⟩ := h
  have hany := anyCore_complete hb w₂ (Delimited.of_ws hw₂)
  have e1 : skipWs (w₁ ++ body ++ w₂) = skipWs body ++ w₂ := by
    rw [List.append_assoc, skipWs_append_of_ws hw₁, hb.skipWs_append]
  have e2 : skipWs w₂ = [] := skipWs_of_ws hw₂
  unfold JsonLib.Json.Parser.any
  vcgen [hany]
  all_goals (simp_all)

/-- **T2**, completeness of the parser. -/
theorem parse_ok_of_isJsonText' (cs : List Char) (h : IsJsonTextWithin implNumberLimits cs) :
    ∃ j, parse (String.ofList cs) = .ok j := by
  obtain ⟨c, hc⟩ := h
  have hspec : ⦃fun it => rest it = (String.ofList cs).toList⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => (fun (_ : JsonLib.Json) (_ : List Char) => True) j (rest it')⦄ := by
    rw [String.toList_ofList]
    exact any_complete hc
  obtain ⟨j, _, hj, -⟩ := run_ok_of_triple (p := JsonLib.Json.Parser.any)
    (Q := fun (_ : JsonLib.Json) (_ : List Char) => True) hspec
  exact ⟨j, hj⟩

/-! ## Sanity checks -/

-- `parse` accepts a small text with an array, a number, an object, whitespace, and a literal.
#guard (match parse "[1, {\"a\":null}] " with
  | .ok j => JsonLib.Json.compress j == "[1,{\"a\":null}]"
  | .error _ => false)

-- `parse` rejects an unterminated array, a trailing comma, and a bare exponent.
#guard (match parse "[1, 2" with | .ok _ => false | .error _ => true)
#guard (match parse "[1,]" with | .ok _ => false | .error _ => true)
#guard (match parse "1e" with | .ok _ => false | .error _ => true)

-- Repeated names: the last member wins, as `implPolicy` says.
#guard (match parse "{\"a\":1,\"a\":2}" with
  | .ok j => JsonLib.Json.compress j == "{\"a\":2}"
  | .error _ => false)

#print axioms parse_sound'
#print axioms parse_ok_of_isJsonText'

/-! ### The exact number returned -/

/-- `anyCore` on a number text: the pair of mantissa and exponent returned is the one that
`numberOfParts` forms from the parts of the text. -/
theorem anyCore_number {ns rest₀ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (h : NumberPartsWithin implNumberLimits ns neg int frac exp) (hd : Delimited rest₀) :
    ⦃fun it => rest it = ns ++ rest₀⦄ anyCore
      ⦃fun j it' => rest it' = skipWs rest₀ ∧ j = .num (numberOfParts neg int frac exp)⦄ := by
  obtain ⟨c, ns', rfl, hc⟩ := (numberText_iff.mpr ⟨_, _, _, _, h, rfl⟩).head
  have hcases := number_head_cases hc
  have hnum := num_exact_complete h hd
  rw [anyCore.eq_1]
  vcgen (errorOnMissingSpec := false) [hnum]
  all_goals (intros; simp_all)

/-- `parse` on a number, with whitespace around it or not: the exact `JsonLib.JsonNumber`. -/
theorem parse_number' {w₁ ns w₂ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (hw₁ : Ws w₁) (hw₂ : Ws w₂) (h : NumberPartsWithin implNumberLimits ns neg int frac exp) :
    parse (String.ofList (w₁ ++ ns ++ w₂)) = .ok (.num (numberOfParts neg int frac exp)) := by
  have hv : ValueText implNumberLimits ns (.number (Decimal.ofParts neg int frac exp)) :=
    .number (numberText_iff.mpr ⟨_, _, _, _, h, rfl⟩)
  have hany := anyCore_number h (Delimited.of_ws hw₂)
  obtain ⟨c, ns', hns, hc⟩ := (numberText_iff.mpr ⟨_, _, _, _, h, rfl⟩).head
  have hsk : skipWs ns = ns := by
    rw [hns]
    exact skipWs_cons_of_not_ws (number_head_cases hc).2.2.2.2.2.2.2 _
  have e1 : skipWs (w₁ ++ ns ++ w₂) = ns ++ w₂ := by
    rw [List.append_assoc, skipWs_append_of_ws hw₁, hv.skipWs_append, hsk]
  have e2 : skipWs w₂ = [] := skipWs_of_ws hw₂
  have hspec : ⦃fun it => rest it = (String.ofList (w₁ ++ ns ++ w₂)).toList⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => (fun (j : JsonLib.Json) (_ : List Char) =>
        j = .num (numberOfParts neg int frac exp)) j (rest it')⦄ := by
    rw [String.toList_ofList]
    unfold JsonLib.Json.Parser.any
    vcgen [hany]
    all_goals (simp_all)
  obtain ⟨j, _, hj, rfl⟩ := run_ok_of_triple (p := JsonLib.Json.Parser.any)
    (Q := fun (j : JsonLib.Json) (_ : List Char) =>
      j = .num (numberOfParts neg int frac exp)) hspec
  exact hj

end Verif
