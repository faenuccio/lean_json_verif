/-
# The value parser against the `value` production, and the main parser theorems

`JsonLib.Json.Parser.anyCore` reads one `value` production of RFC 8259 (Request for Comments
8259) together with the whitespace that follows it; it dispatches on the first character to the
literals `false`, `true`, `null`, to the string parser `str`, to the number parser `num`, or to
the loops `arrayCore` and `objectCore` over the elements of an array and the members of an
object. `any` is `ws; anyCore; eof`, and `parse` runs `any` on a string.

This file verifies the mutual block `arrayCore`/`objectCore`/`anyCore` against the mutual
relations `Grammar.ElementsText`/`Grammar.MembersText`/`Grammar.ValueText` of
`JsonLib.Grammar.Grammar`, and derives the main theorems about `parse`:

* soundness (`anyCore_sound`, `any_sound`, `parse_sound'`, theorem **T1**): whatever the parser
  accepts is a JSON text of the liberal grammar within the limits `implLimits`, denoting the
  value of the returned datum, and the datum is well-formed (`JsonLib.Json.WF`);
* completeness (`anyCore_complete`, `any_complete`, `parse_ok_of_isJsonText'`, theorem **T2**):
  every JSON text within the limits is accepted;
* determinacy (`anyCore_det`, `parse_equiv_of_strict'`, theorem **T3**): on a text of the strict
  grammar, under any limits, an accepted datum denotes the value of the text.

The specifications are Hoare triples for `Std.Internal.Parsec` (see `JsonLibVerif.Parsec.WP`)
whose pre- and postconditions speak about the remaining input `rest it : List Char`
(`JsonLibVerif.Parsec.Rest`). Whitespace is written with `Grammar.skipWs`, which is by
definition the `List.dropWhile` that the specification of `ws` produces.

Structure of the proofs. The three parsers are `partial_fixpoint` definitions, so the proofs
unfold them one step at a time with the equation lemmas `anyCore.eq_1`, `arrayCore.eq_1` and
`objectCore.eq_1`, and run `vcgen` on the unfolded body with the induction hypotheses as
specifications.

* Soundness is a strong induction on the length of the remaining input, over the conjunction
  of the three specifications (`sound_all`): `anyCore` on an input of length `n` calls
  `arrayCore` and `objectCore` on strictly shorter inputs, and those call `anyCore` on an input
  of length at most `n` and themselves on strictly shorter inputs.
* Completeness and determinacy are proved together, by structural recursion on the derivation
  (a `mutual` block, as in `JsonLibVerif.Grammar.Complete`). The combined statement is
  `anyCore_complete_aux`, with the postcondition `AnyComp`: on a `value` production under the
  limits `L`, the parser fails only if `L` is not within `implLimits`, and when it succeeds the
  remaining input and the result are as expected, provided that either `L` is within
  `implLimits` or the remaining input is `Delimited`. The proviso comes from the number parser:
  on a number outside `implLimits`, `num` may fail, and only `num_sound` describes what it does,
  which pins down the number read only when what follows it is delimited
  (`NumberText.unique_of_delimited`). The callers of `anyCore` always know what follows a value they accept,
  so the proviso disappears in `any_complete`; `anyCore_complete` (total, within `implLimits`)
  and `anyCore_det` (partial, any limits) are the two readings of the combined statement.

The object accumulator. `objectCore` inserts every member into a `Std.TreeMap.Raw`, where a
repeated name replaces the earlier value (last wins). The soundness invariant is `Covers`: the
members of the map are members of the text, and every name of the text has a member in the map;
with the distinctness of the keys of a well-formed map this is `Grammar.Select .liberal`. The
determinacy invariant is `MembersEquiv`: the same, with values compared up to `Value.Equiv`.
-/
module

public import JsonLibVerif.Basic
public import JsonLibVerif.Parser.String
public import JsonLibVerif.Parser.Number
public import JsonLibVerif.Json.Value
public import JsonLibVerif.Grammar.Complete
-- for the `#guard` checks, which run code at elaboration time
meta import Batteries
meta import JsonLib.Grammar
meta import JsonLib
meta import JsonLibVerif.Basic
meta import JsonLibVerif.Json.Value
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace Grammar

/-! ## Whitespace and the first character of a production -/

theorem length_skipWs_le (cs : List Char) : (skipWs cs).length ≤ cs.length :=
  (List.dropWhile_suffix _).length_le

theorem Delimited.of_skipWs {cs : List Char} (h : Delimited (skipWs cs)) : Delimited cs := by
  obtain ⟨w, cs', hw, rfl, hcs'⟩ := skipWs_split cs
  rw [hcs'] at h
  exact h.ws_append hw

/-- A `value` production begins, after whitespace, with a character that is not whitespace, so
skipping the whitespace of a `value` production followed by anything skips only its own. -/
theorem ValueText.skipWs_append {m : Mode} {L : Limits} {body : List Char} {v : Value}
    (h : ValueText m L body v) (X : List Char) : skipWs (body ++ X) = skipWs body ++ X := by
  obtain ⟨w, c, body', hw, rfl, hc, -, -⟩ := h.head
  rw [List.append_assoc, List.cons_append, skipWs_append_cons_of_not_ws hw hc,
    skipWs_append_cons_of_not_ws hw hc]
  rfl

/-- The first character of a `value` production, after whitespace, is not whitespace and is
neither `]` nor `}`. -/
theorem ValueText.skipWs_head {m : Mode} {L : Limits} {body : List Char} {v : Value}
    (h : ValueText m L body v) :
    ∃ c body', skipWs body = c :: body' ∧ ¬ IsWs c ∧ c ≠ ']' ∧ c ≠ '}' := by
  obtain ⟨w, c, body', hw, rfl, hc, h1, h2⟩ := h.head
  exact ⟨c, body', skipWs_append_cons_of_not_ws hw hc _, hc, h1, h2⟩

theorem ElementsText.skipWs_append {m : Mode} {L : Limits} {inner : List Char} {vs : List Value}
    (h : ElementsText m L inner vs) (X : List Char) : skipWs (inner ++ X) = skipWs inner ++ X := by
  cases h with
  | single hv => exact hv.skipWs_append X
  | cons hv _ _ _ =>
    simp only [List.append_assoc, List.cons_append]
    rw [hv.skipWs_append, hv.skipWs_append]
    simp

theorem MembersText.skipWs_eq {m : Mode} {L : Limits} {inner : List Char}
    {ms : List (List Char × Value)} (h : MembersText m L inner ms) (X : List Char) :
    skipWs (inner ++ X) = inner ++ X :=
  (h.skipWs_append X).1

/-! ## Numbers

The number parser is greedy, so the number it reads is determined by the text when what follows
is delimited; this is expressed through the reference checker of `JsonLib.Grammar.Decide`, whose result
does not depend on the limits beyond accepting or rejecting. -/

/-- `checkNumber` computes the same result under any two limits, when it accepts under both. -/
theorem checkNumber_eq_of_some {L L' : Limits} {cs : List Char} {x y : Decimal × List Char}
    (h : checkNumber L cs = some x) (h' : checkNumber L' cs = some y) : x = y := by
  unfold checkNumber at h h'
  rcases hm : checkMinus cs with ⟨neg, cs₁⟩
  simp only [hm] at h h'
  rcases hi : checkInt cs₁ with _ | ⟨int, cs₂⟩
  · simp [hi] at h
  simp only [hi] at h h'
  rcases hf : checkFrac cs₂ with _ | ⟨frac, cs₃⟩
  · simp [hf] at h
  simp only [hf] at h h'
  rcases he : checkExp cs₃ with _ | ⟨exp, cs₄⟩
  · simp [he] at h
  simp only [he] at h h'
  split at h
  · split at h'
    · rw [← Option.some.inj h, ← Option.some.inj h']
    · exact absurd h' (by simp)
  · exact absurd h (by simp)

/-- Two `number` productions at the head of the same text, each followed by a delimited text,
are the same production and denote the same decimal. -/
theorem NumberText.unique_of_delimited {L L' : Limits} {ns ns' r r' : List Char} {d d' : Decimal}
    (h : NumberText L ns d) (h' : NumberText L' ns' d') (heq : ns ++ r = ns' ++ r')
    (hr : Delimited r) (hr' : Delimited r') : ns = ns' ∧ d = d' := by
  have c := checkNumber_complete h hr
  have c' := checkNumber_complete h' hr'
  rw [heq] at c
  have hxy := checkNumber_eq_of_some c c'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨List.append_cancel_right heq, rfl⟩

end Grammar

namespace Verif

open Grammar JsonLib JsonLib.Json.Parser Std.WP Std.Internal.Parsec Std.Internal.Parsec.String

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

/-- `Covers ms' src`: `ms'` consists of members of `src` and has a member for every name of
`src`; with pairwise distinct names in `ms'`, this is `Select .liberal src ms'`. -/
def Covers (ms' src : List (List Char × Value)) : Prop :=
  (∀ p ∈ ms', p ∈ src) ∧ (∀ p ∈ src, ∃ q ∈ ms', q.1 = p.1)

theorem Covers.refl (ms : List (List Char × Value)) : Covers ms ms :=
  ⟨fun _ h => h, fun p hp => ⟨p, hp, rfl⟩⟩

theorem Covers.trans {a b c : List (List Char × Value)} (h₁ : Covers a b) (h₂ : Covers b c) :
    Covers a c :=
  ⟨fun p hp => h₂.1 p (h₁.1 p hp), fun p hp =>
    let ⟨q, hq, hq1⟩ := h₂.2 p hp
    let ⟨r, hr, hr1⟩ := h₁.2 q hq
    ⟨r, hr, hr1.trans hq1⟩⟩

theorem Covers.append_right {a b : List (List Char × Value)} (h : Covers a b)
    (c : List (List Char × Value)) : Covers (a ++ c) (b ++ c) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (h.1 p hp)
    · exact List.mem_append_right _ hp
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, hq1⟩ := h.2 p hp
      exact ⟨q, List.mem_append_left _ hq, hq1⟩
    · exact ⟨p, List.mem_append_right _ hp, rfl⟩

theorem Select.liberal_of_covers {ms ms' : List (List Char × Value)} (hnd : (names ms').Nodup)
    (h : Covers ms' ms) : Select .liberal ms ms' :=
  ⟨hnd, h.1, h.2⟩

/-- Inserting a member into a well-formed map: the members afterwards cover the members before
together with the new one (last wins). -/
theorem covers_members_insert {kvs : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF)
    (k : String) (v : JsonLib.Json) :
    Covers (members (kvs.insert k v)) (members kvs ++ [(k.toList, v.toValue)]) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_members_iff.1 hp
    rcases (mem_toList_insert hwf).1 hq with rfl | ⟨-, hq⟩
    · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · exact List.mem_append_left _ (mem_members_iff.2 ⟨q, hq, rfl⟩)
  · have hnew : (k.toList, v.toValue) ∈ members (kvs.insert k v) :=
      mem_members_iff.2 ⟨(k, v), (mem_toList_insert hwf).2 (Or.inl rfl), rfl⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := mem_members_iff.1 hp
      by_cases hk : q.1 = k
      · exact ⟨_, hnew, by simp [hk]⟩
      · exact ⟨_, mem_members_iff.2 ⟨q, (mem_toList_insert hwf).2 (Or.inr ⟨hk, hq⟩), rfl⟩, rfl⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨_, hnew, rfl⟩

/-- `MembersEquiv A B`: `Covers A B` with the values compared up to `Value.Equiv`. -/
def MembersEquiv (A B : List (List Char × Value)) : Prop :=
  (∀ p ∈ A, ∃ v', (p.1, v') ∈ B ∧ Value.Equiv p.2 v') ∧ (∀ p ∈ B, ∃ q ∈ A, q.1 = p.1)

theorem MembersEquiv.of_covers {A B : List (List Char × Value)} (h : Covers A B) :
    MembersEquiv A B :=
  ⟨fun p hp => ⟨p.2, h.1 p hp, Value.Equiv.refl _⟩, h.2⟩

theorem MembersEquiv.trans {A B C : List (List Char × Value)} (h₁ : MembersEquiv A B)
    (h₂ : MembersEquiv B C) : MembersEquiv A C := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨v', hv', he⟩ := h₁.1 p hp
    obtain ⟨v'', hv'', he'⟩ := h₂.1 (p.1, v') hv'
    exact ⟨v'', hv'', he.trans he'⟩
  · obtain ⟨q, hq, hq1⟩ := h₂.2 p hp
    obtain ⟨r, hr, hr1⟩ := h₁.2 q hq
    exact ⟨r, hr, hr1.trans hq1⟩

theorem MembersEquiv.append_left {B C : List (List Char × Value)} (h : MembersEquiv B C)
    (A : List (List Char × Value)) : MembersEquiv (A ++ B) (A ++ C) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨p.2, List.mem_append_left _ hp, Value.Equiv.refl _⟩
    · obtain ⟨v', hv', he⟩ := h.1 p hp
      exact ⟨v', List.mem_append_right _ hv', he⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨p, List.mem_append_left _ hp, rfl⟩
    · obtain ⟨q, hq, hq1⟩ := h.2 p hp
      exact ⟨q, List.mem_append_right _ hq, hq1⟩

theorem MembersEquiv.cons_equiv {k : List Char} {v v' : Value} (h : Value.Equiv v v')
    (C : List (List Char × Value)) : MembersEquiv ((k, v) :: C) ((k, v') :: C) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨v', List.mem_cons_self .., h⟩
    · exact ⟨p.2, List.mem_cons_of_mem _ hp, Value.Equiv.refl _⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(k, v), List.mem_cons_self .., rfl⟩
    · exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/-- The step of the determinacy invariant of `objectCore`: inserting the parsed member `(k, v)`,
equivalent to the member `(k.toList, v')` of the text. -/
theorem membersEquiv_insert_step {kvs kvs' : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF)
    {k : String} {v : JsonLib.Json} {v' : Value} (he : Value.Equiv v.toValue v')
    {ms : List (List Char × Value)}
    (h : MembersEquiv (members kvs') (members (kvs.insert k v) ++ ms)) :
    MembersEquiv (members kvs') (members kvs ++ (k.toList, v') :: ms) := by
  refine MembersEquiv.trans h ?_
  have h₁ := MembersEquiv.of_covers ((covers_members_insert hwf k v).append_right ms)
  rw [List.append_assoc, List.singleton_append] at h₁
  exact MembersEquiv.trans h₁ (MembersEquiv.append_left (MembersEquiv.cons_equiv he ms) _)

theorem lookup_isSome_iff {ms : List (List Char × Value)} {k : List Char} :
    (Value.lookup ms k).isSome ↔ ∃ p ∈ ms, p.1 = k := by
  simp [Value.lookup, List.find?_isSome]

/-- With pairwise distinct names, every member is found by `lookup`. -/
theorem lookup_eq_some_of_mem {ms : List (List Char × Value)} (hnd : (names ms).Nodup)
    {k : List Char} {v : Value} (h : (k, v) ∈ ms) : Value.lookup ms k = some v := by
  induction ms with
  | nil => exact absurd h (List.not_mem_nil)
  | cons p tl ih =>
    obtain ⟨k', v'⟩ := p
    have hnd' := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 h with heq | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [Value.lookup]
    · have hne : k' ≠ k := fun hk => hnd'.1 (hk ▸ List.mem_map.2 ⟨(k, v), h, rfl⟩)
      have := ih hnd'.2 h
      have hd : decide (k' = k) = false := decide_eq_false hne
      simp only [Value.lookup, List.find?_cons, hd] at this ⊢
      exact this

/-- Two member lists with pairwise distinct names that are `MembersEquiv` denote equivalent
objects. -/
theorem Value.Equiv.object_of_membersEquiv {A B : List (List Char × Value)}
    (hB : (names B).Nodup) (h : MembersEquiv A B) :
    Value.Equiv (.object A) (.object B) := by
  refine .object (fun k => ?_) (fun k v v' hv hv' => ?_)
  · rw [lookup_isSome_iff, lookup_isSome_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨w, hw, -⟩ := h.1 p hp
      exact ⟨_, hw, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hq1⟩ := h.2 p hp
      exact ⟨q, hq, hq1⟩
  · have hmem := Value.mem_of_lookup_eq_some hv
    obtain ⟨v'', hv'', he⟩ := h.1 (k, v) hmem
    have := lookup_eq_some_of_mem hB hv''
    rw [hv'] at this
    cases this
    exact he


/-! ## Soundness

The postconditions of the three parsers, as predicates on the input `cs`, the result and the
remaining input. -/

/-- Soundness postcondition of `anyCore` on the input `cs`: the consumed text is a `value`
production followed by whitespace, denoting the value of the well-formed result. -/
def AnyPost (cs : List Char) (j : JsonLib.Json) (rest' : List Char) : Prop :=
  ∃ body w, cs = body ++ w ++ rest' ∧ Ws w ∧ ValueText .liberal implLimits body j.toValue ∧ j.WF

/-- Soundness postcondition of `arrayCore acc` on the input `cs`: the consumed text is the
elements of an array followed by `ws ] ws`, and the result extends `acc` by their values. -/
def ArrPost (acc : Array JsonLib.Json) (cs : List Char) (arr : Array JsonLib.Json)
    (rest' : List Char) : Prop :=
  ∃ inner w₃ w₄ vs, cs = inner ++ w₃ ++ ']' :: w₄ ++ rest' ∧ Ws w₃ ∧ Ws w₄ ∧
    ElementsText .liberal implLimits inner vs ∧
    arr.toList.map JsonLib.Json.toValue = acc.toList.map JsonLib.Json.toValue ++ vs ∧ ∀ e ∈ arr, e.WF

/-- All values stored in a tree map are well-formed. (A definition rather than the bare
quantifier, so that `simp_all` leaves the hypothesis alone.) -/
def MembersWF (kvs : Std.TreeMap.Raw String JsonLib.Json) : Prop := ∀ p ∈ kvs.toList, p.2.WF

/-- Soundness postcondition of `objectCore kvs` on the input `cs`: the consumed text is the
members of an object followed by `ws } ws`, and the well-formed result covers the members of
`kvs` and of the text (last wins). -/
def ObjPost (kvs : Std.TreeMap.Raw String JsonLib.Json) (cs : List Char)
    (kvs' : Std.TreeMap.Raw String JsonLib.Json) (rest' : List Char) : Prop :=
  ∃ inner w₃ w₄ ms, cs = inner ++ w₃ ++ '}' :: w₄ ++ rest' ∧ Ws w₃ ∧ Ws w₄ ∧
    MembersText .liberal implLimits inner ms ∧ kvs'.WF ∧ MembersWF kvs' ∧
    Covers (members kvs') (members kvs ++ ms)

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
  refine ⟨[] ++ '[' :: w₂ ++ [] ++ ']' :: w₄, [], by simp, Ws.nil, ?_, ?_⟩
  · rw [JsonLib.Json.toValue_arr]
    simp only [Array.map_empty, Array.toList_empty]
    exact ValueText.arrayEmpty Ws.nil hw₂ Ws.nil hw₄
  · rw [JsonLib.Json.WF_arr]
    intro e he
    simp at he

theorem anyPost_array {cs₁ : List Char} {arr : Array JsonLib.Json} {rest' : List Char}
    (h : ArrPost #[] (skipWs cs₁) arr rest') : AnyPost ('[' :: cs₁) (.arr arr) rest' := by
  obtain ⟨inner, w₃, w₄, vs, heq, hw₃, hw₄, hel, hvals, hwf⟩ := h
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  rw [hs₁] at heq
  subst heq
  refine ⟨[] ++ '[' :: w₂ ++ inner ++ w₃ ++ ']' :: w₄, [], by simp, Ws.nil, ?_, ?_⟩
  · rw [JsonLib.Json.toValue_arr, Array.toList_map, hvals]
    simp only [List.map_nil, List.nil_append]
    exact ValueText.array Ws.nil hw₂ hw₃ hw₄ hel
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
  refine ⟨[] ++ '{' :: w₂ ++ [] ++ '}' :: w₄, [], by simp, Ws.nil, ?_, ?_⟩
  · rw [toValue_obj_members, members_emptyc]
    exact ValueText.objectEmpty Ws.nil hw₂ Ws.nil hw₄
  · rw [JsonLib.Json.WF_obj, toList_emptyc]
    exact ⟨Std.TreeMap.Raw.WF.emptyc, fun _ h => absurd h List.not_mem_nil⟩

theorem anyPost_object {cs₁ : List Char} {kvs' : Std.TreeMap.Raw String JsonLib.Json}
    {rest' : List Char} (h : ObjPost ∅ (skipWs cs₁) kvs' rest') :
    AnyPost ('{' :: cs₁) (.obj kvs') rest' := by
  obtain ⟨inner, w₃, w₄, ms, heq, hw₃, hw₄, hmem, hwf, hwf', hcov⟩ := h
  obtain ⟨w₂, cs₁', hw₂, rfl, hs₁⟩ := skipWs_split cs₁
  rw [hs₁] at heq
  subst heq
  rw [members_emptyc, List.nil_append] at hcov
  refine ⟨[] ++ '{' :: w₂ ++ inner ++ w₃ ++ '}' :: w₄, [], by simp, Ws.nil, ?_, ?_⟩
  · rw [toValue_obj_members]
    exact ValueText.object Ws.nil hw₂ hw₃ hw₄ hmem
      (Select.liberal_of_covers (nodup_names_members hwf) hcov)
  · rw [JsonLib.Json.WF_obj]
    exact ⟨hwf, hwf'⟩

theorem anyPost_string {cs₁ body rest' : List Char} {s : String} (h : cs₁ = body ++ '"' :: rest')
    (hb : CharsText .liberal body s.toList) : AnyPost ('"' :: cs₁) (.str s) (skipWs rest') := by
  subst h
  obtain ⟨w, rest'', hw, rfl, hs⟩ := skipWs_split rest'
  rw [hs]
  refine ⟨'"' :: body ++ ['"'], w, by simp, hw, ?_, JsonLib.Json.WF_str s⟩
  rw [JsonLib.Json.toValue_str]
  exact ValueText.string ⟨body, rfl, hb⟩

theorem anyPost_literal {lit tl : List Char} {j : JsonLib.Json} {v : Value}
    (hv : ValueText .liberal implLimits lit v) (hj : j.toValue = v) (hwf : j.WF) (n : Nat)
    (hn : n = lit.length) : AnyPost (lit ++ tl) j (skipWs (List.drop n (lit ++ tl))) := by
  subst hn hj
  rw [List.drop_left]
  obtain ⟨w, tl', hw, rfl, hs⟩ := skipWs_split tl
  rw [hs]
  exact ⟨lit, w, by simp, hw, hv, hwf⟩

theorem anyPost_number {cs ns rest' : List Char} {r : JsonNumber} (h : cs = ns ++ rest')
    (hn : NumberText implLimits ns ⟨r.mantissa, r.exponent⟩) :
    AnyPost cs (.num r) (skipWs rest') := by
  subst h
  obtain ⟨w, rest'', hw, rfl, hs⟩ := skipWs_split rest'
  rw [hs]
  refine ⟨ns, w, by simp, hw, ?_, JsonLib.Json.WF_num r⟩
  rw [JsonLib.Json.toValue_num]
  exact ValueText.number hn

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
  · obtain ⟨body, hb1, hb2⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    obtain ⟨cs₁, rfl⟩ : ∃ cs₁, cs = '"' :: cs₁ :=
      ⟨_, eq_cons_tail_of_head? ‹_ ∧ cs.head? = some '"'›.2⟩
    exact anyPost_string hb1 hb2
  -- the three literals
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .false_ (JsonLib.Json.toValue_bool false) (JsonLib.Json.WF_bool false) _
      (by decide)
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .true_ (JsonLib.Json.toValue_bool true) (JsonLib.Json.WF_bool true) _
      (by decide)
  · obtain ⟨tl, rfl⟩ := ‹_ <+: cs ∧ _›.1
    exact anyPost_literal .null_ JsonLib.Json.toValue_null JsonLib.Json.WF_null _ (by decide)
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
  refine ⟨body, w, w₄, [hd.toValue], by simp, hw, hw₄, .single hv, by simp, wf_push hacc hwf⟩

/-- `arrayCore`, the branch `,`: one more element before the recursive call. -/
theorem arrPost_comma {cs r₂ r : List Char} {acc arr : Array JsonLib.Json} {hd : JsonLib.Json}
    (h : AnyPost cs hd (',' :: r₂)) (h' : ArrPost (acc.push hd) (skipWs r₂) arr r) :
    ArrPost acc cs arr r := by
  obtain ⟨body, w, rfl, hw, hv, -⟩ := h
  obtain ⟨inner, w₃, w₄, vs, heq, hw₃, hw₄, hel, hvals, hwf'⟩ := h'
  obtain ⟨w₂, r₂', hw₂, rfl, hs⟩ := skipWs_split r₂
  rw [hs] at heq
  subst heq
  refine ⟨body ++ w ++ ',' :: w₂ ++ inner, w₃, w₄, hd.toValue :: vs, by simp, hw₃, hw₄,
    .cons hv hw hw₂ hel, ?_, hwf'⟩
  rw [hvals, Array.toList_push, List.map_append]
  simp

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
    (hhd : cs.head? = some '"') {body : List Char} (hbody : cs.tail = body ++ '"' :: r₇)
    (hk : CharsText .liberal body k.toList) (hcolon : (skipWs r₇).head? = some ':')
    (hA : AnyPost (skipWs (skipWs r₇).tail) v ('}' :: r₁)) :
    ObjPost kvs cs (kvs.insert k v) (skipWs r₁) := by
  obtain ⟨w₁, w₂, cs₂, hw₁, hw₂, rfl, hs₂⟩ := objectCore_member_shape hhd hbody hcolon
  rw [hs₂] at hA
  obtain ⟨vbody, w, rfl, hw, hv, hwfv⟩ := hA
  obtain ⟨w₄, r₁', hw₄, rfl, hs₁⟩ := skipWs_split r₁
  rw [hs₁]
  refine ⟨'"' :: body ++ ['"'] ++ w₁ ++ ':' :: w₂ ++ vbody, w, w₄, [(k.toList, v.toValue)],
    by simp, hw, hw₄, MembersText.single ⟨body, rfl, hk⟩ hw₁ hw₂ hv, hwf.insert,
    hacc.insert hwf hwfv, covers_members_insert hwf k v⟩

/-- `objectCore`, the branch `,`: one more member before the recursive call. -/
theorem objPost_comma {cs r₇ r₂ r : List Char} {kvs kvs' : Std.TreeMap.Raw String JsonLib.Json}
    (hwf : kvs.WF) {k : String} {v : JsonLib.Json}
    (hhd : cs.head? = some '"') {body : List Char} (hbody : cs.tail = body ++ '"' :: r₇)
    (hk : CharsText .liberal body k.toList) (hcolon : (skipWs r₇).head? = some ':')
    (hA : AnyPost (skipWs (skipWs r₇).tail) v (',' :: r₂))
    (h' : ObjPost (kvs.insert k v) (skipWs r₂) kvs' r) : ObjPost kvs cs kvs' r := by
  obtain ⟨w₁, w₂, cs₂, hw₁, hw₂, rfl, hs₂⟩ := objectCore_member_shape hhd hbody hcolon
  rw [hs₂] at hA
  obtain ⟨vbody, w, rfl, hw, hv, -⟩ := hA
  obtain ⟨inner, w₃, w₄, ms, heq, hw₃, hw₄, hmem, hwf', hwfs, hcov⟩ := h'
  obtain ⟨w₅, r₂', hw₅, rfl, hs₅⟩ := skipWs_split r₂
  rw [hs₅] at heq
  subst heq
  refine ⟨'"' :: body ++ ['"'] ++ w₁ ++ ':' :: w₂ ++ vbody ++ w ++ ',' :: w₅ ++ inner, w₃, w₄,
    (k.toList, v.toValue) :: ms, by simp, hw₃, hw₄,
    MembersText.cons ⟨body, rfl, hk⟩ hw₁ hw₂ hv hw hw₅ hmem, hwf', hwfs, ?_⟩
  refine hcov.trans ?_
  have h := (covers_members_insert hwf k v).append_right ms
  rwa [List.append_assoc, List.singleton_append] at h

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
  · obtain ⟨body, hb, hk⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact objPost_close hwf hacc ‹_ ∧ cs.head? = some '"'›.2 hb hk
      ‹_ ∧ (Grammar.skipWs _).head? = some ':'›.2 ‹AnyPost _ _ ('}' :: _)›
  -- `,`: the result, the accumulator is well-formed, the input is shorter
  · obtain ⟨body, hb, hk⟩ := ‹∃ body, cs.tail = body ++ '"' :: _ ∧ _›
    exact objPost_comma hwf ‹_ ∧ cs.head? = some '"'›.2 hb hk
      ‹_ ∧ (Grammar.skipWs _).head? = some ':'›.2 ‹AnyPost _ _ (',' :: _)› ‹ObjPost _ _ _ _›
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

/-- Soundness of `anyCore`: whatever it accepts is a `value` production of the liberal grammar
within the limits, followed by whitespace, denoting the value of the returned datum, which is
well-formed. -/
theorem anyCore_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ anyCore
      ⦃fun j it' => ∃ body w, cs = body ++ w ++ rest it' ∧ Ws w ∧
        ValueText .liberal implLimits body j.toValue ∧ j.WF; fun _ _ => True⦄ :=
  (sound_all cs.length).1 cs (Nat.le_refl _)

/-- Soundness of `arrayCore acc`: whatever it accepts is the elements of an array followed by
`ws ] ws`, and the result extends `acc` by the values of the elements. -/
theorem arrayCore_sound (acc : Array JsonLib.Json) (hacc : ∀ e ∈ acc, e.WF) (cs : List Char) :
    ⦃fun it => rest it = cs⦄ arrayCore acc
      ⦃fun arr it' => ∃ inner w₃ w₄ vs, cs = inner ++ w₃ ++ ']' :: w₄ ++ rest it' ∧ Ws w₃ ∧ Ws w₄ ∧
        ElementsText .liberal implLimits inner vs ∧
        arr.toList.map JsonLib.Json.toValue = acc.toList.map JsonLib.Json.toValue ++ vs ∧
        ∀ e ∈ arr, e.WF; fun _ _ => True⦄ :=
  (sound_all cs.length).2.1 acc hacc cs (Nat.le_refl _)

/-- Soundness of `objectCore kvs`: whatever it accepts is the members of an object followed by
`ws } ws`, and the well-formed result covers, with pairwise distinct names, the members of `kvs`
and of the text (last wins). -/
theorem objectCore_sound (kvs : Std.TreeMap.Raw String JsonLib.Json) (hwf : kvs.WF)
    (hacc : ∀ p ∈ kvs.toList, p.2.WF) (cs : List Char) :
    ⦃fun it => rest it = cs⦄ objectCore kvs
      ⦃fun kvs' it' => ∃ inner w₃ w₄ ms, cs = inner ++ w₃ ++ '}' :: w₄ ++ rest it' ∧ Ws w₃ ∧ Ws w₄ ∧
        MembersText .liberal implLimits inner ms ∧ kvs'.WF ∧ (∀ p ∈ kvs'.toList, p.2.WF) ∧
        Covers (members kvs') (members kvs ++ ms); fun _ _ => True⦄ :=
  (sound_all cs.length).2.2 kvs hwf hacc cs (Nat.le_refl _)

/-- Soundness of `any`: whatever it accepts is a JSON text of the liberal grammar within the
limits, denoting the value of the returned datum, and the whole input is consumed. -/
theorem any_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => JsonText .liberal implLimits cs j.toValue ∧ j.WF ∧ rest it' = [];
        fun _ _ => True⦄ := by
  have hany := anyCore_sound
  unfold JsonLib.Json.Parser.any
  vcgen [hany]
  all_goals (simp_all)
  all_goals
    obtain ⟨body, w, hb, hw, hv, hwf⟩ := ‹∃ body w, _ = body ++ w ∧ _›
  · refine ⟨takeWs cs, body, w, ws_takeWs cs, hw, ?_, hv⟩
    rw [List.append_assoc, ← hb, takeWs_append_skipWs]
  · exact hwf

/-- **T1**, soundness of the parser. -/
theorem parse_sound' (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    JsonText .liberal implLimits s.toList j.toValue ∧ j.WF := by
  obtain ⟨cs', h1, h2, -⟩ := run_ok_sound (p := JsonLib.Json.Parser.any) h
    (Q := fun j cs' => JsonText .liberal implLimits s.toList j.toValue ∧ j.WF ∧ cs' = [])
    (any_sound s.toList)
  exact ⟨h1, h2⟩


/-! ## Completeness and determinacy

The postconditions of the three parsers on a derivation. `AnyComp` carries the proviso discussed
in the file header: the conclusions hold when either the limits `L` of the derivation are within
`implLimits` or the remaining input is delimited. The failure part of every triple is
`¬ Limits.Weaker L implLimits`: within the implementation limits the parser cannot fail. -/

/-- Completeness postcondition of `anyCore` on a `value` production denoting `v`, followed by
`rest₀`. -/
def AnyComp (m : Mode) (L : Limits) (v : Value) (rest₀ : List Char) (j : JsonLib.Json)
    (rest' : List Char) : Prop :=
  (Limits.Weaker L implLimits ∨ Delimited rest') →
    rest' = skipWs rest₀ ∧ j.WF ∧ (m = .strict → Value.Equiv j.toValue v)

/-- Completeness postcondition of `arrayCore acc` on the elements of an array denoting `vs`,
followed by `ws ]` and `rest₀`. -/
def ArrComp (m : Mode) (acc : Array JsonLib.Json) (vs : List Value) (rest₀ : List Char)
    (arr : Array JsonLib.Json) (rest' : List Char) : Prop :=
  rest' = skipWs rest₀ ∧ (∀ e ∈ arr, e.WF) ∧
    (m = .strict → ∃ vs', arr.toList.map JsonLib.Json.toValue = acc.toList.map JsonLib.Json.toValue ++ vs' ∧
      ElemsEquiv vs' vs)

/-- Completeness postcondition of `objectCore kvs` on the members of an object denoting `ms`,
followed by `ws }` and `rest₀`. -/
def ObjComp (m : Mode) (kvs : Std.TreeMap.Raw String JsonLib.Json) (ms : List (List Char × Value))
    (rest₀ : List Char) (kvs' : Std.TreeMap.Raw String JsonLib.Json) (rest' : List Char) : Prop :=
  rest' = skipWs rest₀ ∧ kvs'.WF ∧ MembersWF kvs' ∧
    (m = .strict → MembersEquiv (members kvs') (members kvs ++ ms))

/-! ### Reading the postcondition of `anyCore` in its callers -/

theorem AnyComp.of_delimited {m : Mode} {L : Limits} {v : Value} {rest₀ : List Char}
    {j : JsonLib.Json} {rest' : List Char} (h : AnyComp m L v rest₀ j rest') (hd : Delimited rest') :
    rest' = skipWs rest₀ ∧ j.WF ∧ (m = .strict → Value.Equiv j.toValue v) :=
  h (Or.inr hd)

/-- After a value followed by `ws c`, the parser sees `c`: the continuation cannot begin with
another character within the limits. -/
theorem AnyComp.not_ok_of_ne {m : Mode} {L : Limits} {v : Value} {w rest₀ : List Char} {c c' : Char}
    {j : JsonLib.Json} {r : List Char} (h : AnyComp m L v (w ++ c :: rest₀) j (c' :: r)) (hw : Ws w)
    (hc : ¬ IsWs c) (hne : c' ≠ c) : ¬ Limits.Weaker L implLimits := by
  intro hok
  have := (h (Or.inl hok)).1
  rw [skipWs_append_cons_of_not_ws hw hc] at this
  exact hne (List.cons.inj this).1

/-- After a value followed by `ws c`, the input is not exhausted within the limits. -/
theorem AnyComp.not_ok_of_nil {m : Mode} {L : Limits} {v : Value} {w rest₀ : List Char} {c : Char}
    {j : JsonLib.Json} (h : AnyComp m L v (w ++ c :: rest₀) j []) (hw : Ws w) (hc : ¬ IsWs c) :
    ¬ Limits.Weaker L implLimits := by
  intro hok
  have := (h (Or.inl hok)).1
  rw [skipWs_append_cons_of_not_ws hw hc] at this
  exact absurd this (by simp)

/-- After a value followed by `ws c`, the parser sees exactly `c` and then the rest. -/
theorem AnyComp.cons {m : Mode} {L : Limits} {v : Value} {w rest₀ : List Char} {c : Char}
    {j : JsonLib.Json} {r : List Char} (h : AnyComp m L v (w ++ c :: rest₀) j (c :: r)) (hw : Ws w)
    (hc : ¬ IsWs c) (hd : Delimited (c :: r)) :
    r = rest₀ ∧ j.WF ∧ (m = .strict → Value.Equiv j.toValue v) := by
  obtain ⟨h1, h2, h3⟩ := h.of_delimited hd
  rw [skipWs_append_cons_of_not_ws hw hc] at h1
  exact ⟨(List.cons.inj h1).2, h2, h3⟩

/-! ### The cases of `anyCore` -/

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

theorem anyComp_literal {m : Mode} {L : Limits} {v : Value} {j : JsonLib.Json}
    (lit : List Char) {rest₀ cs : List Char} (hv : j.toValue = v) (hwf : j.WF) (n : Nat)
    (hn : n = lit.length) (hcs : cs = lit ++ rest₀) :
    AnyComp m L v rest₀ j (skipWs (List.drop n cs)) := by
  subst hn hcs
  rw [List.drop_left]
  exact fun _ => ⟨rfl, hwf, fun _ => hv ▸ Value.Equiv.refl _⟩

theorem anyComp_string {m : Mode} {L : Limits} {t rest₀ : List Char} {r : String}
    (hr : m = .strict → r.toList = t) :
    AnyComp m L (.string t) rest₀ (.str r) (skipWs rest₀) := by
  refine fun _ => ⟨rfl, JsonLib.Json.WF_str r, fun hm => ?_⟩
  rw [JsonLib.Json.toValue_str, hr hm]
  exact Value.Equiv.string t

/-- The number branch within the limits: `num_complete` gives the exact decimal. -/
theorem anyComp_number_exact {m : Mode} {L : Limits} {d : Decimal} {rest₀ : List Char}
    {n : JsonNumber} (h1 : n.mantissa = d.mantissa) (h2 : n.exponent = d.scale) :
    AnyComp m L (.number d) rest₀ (.num n) (skipWs rest₀) := by
  refine fun _ => ⟨rfl, JsonLib.Json.WF_num n, fun _ => ?_⟩
  rw [JsonLib.Json.toValue_num, h1, h2]
  exact Value.Equiv.refl _

/-- The number branch outside the limits: `num_sound` describes a successful run, and the number
read is the number of the derivation when what follows is delimited (`NumberText.unique_of_delimited`). -/
theorem anyComp_number_sound {m : Mode} {L : Limits} {ns ns' rest₀ r₁ : List Char} {d : Decimal}
    {n : JsonNumber} (hn : NumberText L ns d) (hd : Delimited rest₀)
    (hlim : ¬ NumberText implLimits ns d) (heq : ns ++ rest₀ = ns' ++ r₁)
    (hn' : NumberText implLimits ns' ⟨n.mantissa, n.exponent⟩) :
    AnyComp m L (.number d) rest₀ (.num n) (skipWs r₁) := by
  rintro (hok | hdel)
  · exact absurd (hn.weaken hok) hlim
  · obtain ⟨rfl, hdd⟩ := NumberText.unique_of_delimited hn hn' heq hd hdel.of_skipWs
    have hr : rest₀ = r₁ := List.append_cancel_left heq
    subst hr
    refine ⟨rfl, JsonLib.Json.WF_num n, fun _ => ?_⟩
    rw [JsonLib.Json.toValue_num, ← hdd]
    exact Value.Equiv.refl _

theorem anyComp_arrayEmpty {m : Mode} {L : Limits} {rest₀ : List Char} :
    AnyComp m L (.array []) rest₀ (.arr (Array.mkEmpty 0)) (skipWs rest₀) := by
  refine fun _ => ⟨rfl, ?_, fun _ => ?_⟩
  · rw [JsonLib.Json.WF_arr]; intro e he; simp at he
  · rw [Array.mkEmpty_eq, JsonLib.Json.toValue_arr]
    simp only [Array.map_empty, Array.toList_empty]
    exact Value.Equiv.refl _

theorem anyComp_array {m : Mode} {L : Limits} {vs : List Value} {rest₀ rest₁ rest' : List Char}
    {arr : Array JsonLib.Json} (e : skipWs rest₁ = skipWs rest₀) (h : ArrComp m #[] vs rest₁ arr rest') :
    AnyComp m L (.array vs) rest₀ (.arr arr) rest' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [e] at h1
  refine fun _ => ⟨h1, (JsonLib.Json.WF_arr arr).2 h2, fun hm => ?_⟩
  obtain ⟨vs', hvs, he⟩ := h3 hm
  rw [JsonLib.Json.toValue_arr, Array.toList_map, hvs]
  simp only [List.map_nil, List.nil_append]
  exact Value.Equiv.array_of_elemsEquiv he

theorem anyComp_objectEmpty {m : Mode} {L : Limits} {rest₀ : List Char} :
    AnyComp m L (.object []) rest₀ (.obj ∅) (skipWs rest₀) := by
  refine fun _ => ⟨rfl, ?_, fun _ => ?_⟩
  · rw [JsonLib.Json.WF_obj]
    exact ⟨Std.TreeMap.Raw.WF.emptyc, MembersWF.emptyc⟩
  · rw [toValue_obj_members, members_emptyc]
    exact Value.Equiv.refl _

theorem anyComp_object {m : Mode} {L : Limits} {ms ms' : List (List Char × Value)}
    {rest₀ rest₁ rest' : List Char} {kvs' : Std.TreeMap.Raw String JsonLib.Json}
    (hsel : Select m ms ms') (e : skipWs rest₁ = skipWs rest₀) (h : ObjComp m ∅ ms rest₁ kvs' rest') :
    AnyComp m L (.object ms') rest₀ (.obj kvs') rest' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1
  refine fun _ => ⟨h1, (JsonLib.Json.WF_obj kvs').2 ⟨h2, h3⟩, fun hm => ?_⟩
  subst hm
  obtain ⟨rfl, hnd⟩ := hsel
  have h4 := h4 rfl
  rw [members_emptyc, List.nil_append] at h4
  rw [toValue_obj_members]
  exact Value.Equiv.object_of_membersEquiv hnd h4

/-- The first character of the elements of an array, after whitespace, is not `]`. -/
theorem ElementsText.skipWs_head {m : Mode} {L : Limits} {inner : List Char} {vs : List Value}
    (h : ElementsText m L inner vs) : ∃ c inner', skipWs inner = c :: inner' ∧ c ≠ ']' := by
  cases h with
  | single hv =>
    obtain ⟨c, inner', h1, -, h2, -⟩ := hv.skipWs_head
    exact ⟨c, inner', h1, h2⟩
  | @cons cs w₁ w₂ rest₁ _ _ hv _ _ _ =>
    obtain ⟨c, cs', h1, -, h2, -⟩ := hv.skipWs_head
    refine ⟨c, cs' ++ (w₁ ++ ',' :: (w₂ ++ rest₁)), ?_, h2⟩
    simp only [List.append_assoc, List.cons_append]
    rw [hv.skipWs_append, h1]
    rfl


/-- After a value followed by `ws c`, the parser cannot see another character `c'` (the
contradiction closing the impossible branches of the loops). -/
theorem AnyComp.ne_cons {m : Mode} {L : Limits} {v : Value} {w rest₀ : List Char} {c c' : Char}
    {j : JsonLib.Json} {r : List Char} (h : AnyComp m L v (w ++ c :: rest₀) j (c' :: r)) (hw : Ws w)
    (hc : ¬ IsWs c) (hd : Delimited (c' :: r)) (hne : c' ≠ c) : False := by
  have := (h.of_delimited hd).1
  rw [skipWs_append_cons_of_not_ws hw hc] at this
  exact hne (List.cons.inj this).1

/-- A specification for a call that is never reached: its precondition is `False`. -/
theorem triple_false {α : Type} (p : Parser α) :
    ⦃fun _ => False⦄ p ⦃fun _ _ => False; fun _ _ => False⦄ :=
  triple_iff.2 fun _ h => h.elim

theorem arrComp_close {m : Mode} {L : Limits} {v : Value} {w rest₀ r : List Char}
    {acc : Array JsonLib.Json} (hacc : ∀ e ∈ acc, e.WF) {hd : JsonLib.Json}
    (h : AnyComp m L v (w ++ ']' :: rest₀) hd (']' :: r)) (hw : Ws w) :
    ArrComp m acc [v] rest₀ (acc.push hd) (skipWs r) := by
  obtain ⟨rfl, hwf, he⟩ := h.cons hw (by decide) (Delimited.closeArray r)
  refine ⟨rfl, wf_push hacc hwf, fun hm => ⟨[hd.toValue], by simp, .cons (he hm) .nil⟩⟩

theorem arrComp_comma {m : Mode} {v : Value} {vs : List Value} {rest₀ r : List Char}
    {acc arr : Array JsonLib.Json} {hd : JsonLib.Json} (he : m = .strict → Value.Equiv hd.toValue v)
    (h : ArrComp m (acc.push hd) vs rest₀ arr r) : ArrComp m acc (v :: vs) rest₀ arr r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun hm => ?_⟩
  obtain ⟨vs', hvs, hvs'⟩ := h3 hm
  refine ⟨hd.toValue :: vs', ?_, .cons (he hm) hvs'⟩
  rw [hvs, Array.toList_push, List.map_append]
  simp

theorem objComp_close {m : Mode} {L : Limits} {v : Value} {w rest₀ r kt : List Char}
    {kvs : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF) (hacc : MembersWF kvs) {k : String}
    (hk : m = .strict → k.toList = kt) {j : JsonLib.Json}
    (h : AnyComp m L v (w ++ '}' :: rest₀) j ('}' :: r)) (hw : Ws w) :
    ObjComp m kvs [(kt, v)] rest₀ (kvs.insert k j) (skipWs r) := by
  obtain ⟨rfl, hwfj, he⟩ := h.cons hw (by decide) (Delimited.closeObject r)
  refine ⟨rfl, hwf.insert, hacc.insert hwf hwfj, fun hm => ?_⟩
  rw [← hk hm]
  exact membersEquiv_insert_step hwf (he hm)
    (by rw [List.append_nil]; exact MembersEquiv.of_covers (Covers.refl _))

theorem objComp_comma {m : Mode} {v : Value} {ms : List (List Char × Value)} {rest₀ r kt : List Char}
    {kvs kvs' : Std.TreeMap.Raw String JsonLib.Json} (hwf : kvs.WF) {k : String}
    (hk : m = .strict → k.toList = kt) {j : JsonLib.Json} (he : m = .strict → Value.Equiv j.toValue v)
    (h : ObjComp m (kvs.insert k j) ms rest₀ kvs' r) : ObjComp m kvs ((kt, v) :: ms) rest₀ kvs' r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun hm => ?_⟩
  rw [← hk hm]
  exact membersEquiv_insert_step hwf (he hm) (h4 hm)

mutual

/-- Completeness and determinacy of `anyCore` on a `value` production, by recursion on the
derivation. See `AnyComp` and the file header for the proviso. -/
theorem anyCore_complete_aux {m : Mode} {L : Limits} : ∀ {body : List Char} {v : Value},
    ValueText m L body v → ∀ (rest₀ : List Char), Delimited rest₀ →
    ⦃fun it => rest it = skipWs body ++ rest₀⦄ anyCore
      ⦃fun j it' => AnyComp m L v rest₀ j (rest it'); fun _ _ => ¬ Limits.Weaker L implLimits⦄
  | _, _, .false_ => fun rest₀ _ => by
    have hsk : skipWs ['f', 'a', 'l', 's', 'e'] = ['f', 'a', 'l', 's', 'e'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    refine anyComp_literal ['f', 'a', 'l', 's', 'e'] (JsonLib.Json.toValue_bool false)
      (JsonLib.Json.WF_bool false) _ ?_ rfl
    decide
  | _, _, .null_ => fun rest₀ _ => by
    have hsk : skipWs ['n', 'u', 'l', 'l'] = ['n', 'u', 'l', 'l'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    refine anyComp_literal ['n', 'u', 'l', 'l'] JsonLib.Json.toValue_null JsonLib.Json.WF_null _ ?_ rfl
    decide
  | _, _, .true_ => fun rest₀ _ => by
    have hsk : skipWs ['t', 'r', 'u', 'e'] = ['t', 'r', 'u', 'e'] := by decide
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    refine anyComp_literal ['t', 'r', 'u', 'e'] (JsonLib.Json.toValue_bool true)
      (JsonLib.Json.WF_bool true) _ ?_ rfl
    decide
  | _, _, @ValueText.number _ _ ns d hn => fun rest₀ hd => by
    obtain ⟨c, ns', rfl, hc⟩ := hn.head
    have hcases := number_head_cases hc
    have hsk : skipWs (c :: ns') = c :: ns' := skipWs_cons_of_not_ws hcases.2.2.2.2.2.2.2 _
    rw [hsk, anyCore.eq_1]
    by_cases hlim : NumberText implLimits (c :: ns') d
    · have hnum := num_complete hlim hd
      vcgen (errorOnMissingSpec := false) [hnum]
      vc_discharge
      have h1 := ‹_ ∧ _ = d.mantissa ∧ _ = d.scale›
      exact anyComp_number_exact h1.2.1 h1.2.2
    · have hnum := num_sound ((c :: ns') ++ rest₀)
      vcgen (errorOnMissingSpec := false) [hnum]
      vc_discharge
      · exact fun hok => hlim (hn.weaken hok)
      · obtain ⟨ns'', heq, hn'⟩ := ‹∃ ns, _ = ns ++ _ ∧ _›
        exact anyComp_number_sound hn hd hlim heq hn'
  | _, _, .string hs => fun rest₀ _ => by
    obtain ⟨b, rfl, hb⟩ := hs
    have hsk : skipWs ('"' :: b ++ ['"']) = '"' :: b ++ ['"'] := skipWs_cons_of_not_ws (by decide) _
    have hstr := str_complete hb rest₀
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr]
    vc_discharge
    exact anyComp_string ‹_ ∧ (_ = Mode.strict → _)›.2
  | _, _, @ValueText.arrayEmpty _ _ w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '[' :: w₂ ++ w₃ ++ ']' :: w₄) = '[' :: (w₂ ++ (w₃ ++ ']' :: w₄)) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (w₃ ++ (']' :: (w₄ ++ rest₀)))) = ']' :: (w₄ ++ rest₀) := by
      rw [skipWs_append_of_ws h₂, skipWs_append_cons_of_not_ws h₃ (by decide)]
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    exact anyComp_arrayEmpty
  | _, _, @ValueText.array _ _ w₁ w₂ inner w₃ w₄ vs h₁ h₂ h₃ h₄ hel => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '[' :: w₂ ++ inner ++ w₃ ++ ']' :: w₄) =
        '[' :: (w₂ ++ (inner ++ (w₃ ++ ']' :: w₄))) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (inner ++ (w₃ ++ (']' :: (w₄ ++ rest₀))))) =
        skipWs inner ++ (w₃ ++ ']' :: (w₄ ++ rest₀)) := by
      rw [skipWs_append_of_ws h₂, hel.skipWs_append]
    obtain ⟨c, inner', hc, hne⟩ := ElementsText.skipWs_head hel
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    have harr := fun acc hacc => arrayCore_complete_aux hel acc hacc w₃ (w₄ ++ rest₀) h₃
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [harr]
    vc_discharge
    exact anyComp_array e2 ‹ArrComp _ _ _ _ _ _›
  | _, _, @ValueText.objectEmpty _ _ w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '{' :: w₂ ++ w₃ ++ '}' :: w₄) = '{' :: (w₂ ++ (w₃ ++ '}' :: w₄)) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (w₃ ++ ('}' :: (w₄ ++ rest₀)))) = '}' :: (w₄ ++ rest₀) := by
      rw [skipWs_append_of_ws h₂, skipWs_append_cons_of_not_ws h₃ (by decide)]
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    vc_discharge
    exact anyComp_objectEmpty
  | _, _, @ValueText.object _ _ w₁ w₂ inner w₃ w₄ ms ms' h₁ h₂ h₃ h₄ hmem hsel => fun rest₀ _ => by
    have hsk : skipWs (w₁ ++ '{' :: w₂ ++ inner ++ w₃ ++ '}' :: w₄) =
        '{' :: (w₂ ++ (inner ++ (w₃ ++ '}' :: w₄))) := by
      simp only [List.append_assoc, List.cons_append]
      exact skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e1 : skipWs (w₂ ++ (inner ++ (w₃ ++ ('}' :: (w₄ ++ rest₀))))) =
        inner ++ (w₃ ++ '}' :: (w₄ ++ rest₀)) := by
      rw [skipWs_append_of_ws h₂, hmem.skipWs_eq]
    obtain ⟨-, inner', hinner⟩ := hmem.skipWs_append (w₃ ++ '}' :: (w₄ ++ rest₀))
    have e2 : skipWs (w₄ ++ rest₀) = skipWs rest₀ := skipWs_append_of_ws h₄ _
    have hobj := objectCore_complete_aux hmem ∅ Std.TreeMap.Raw.WF.emptyc MembersWF.emptyc
      w₃ (w₄ ++ rest₀) h₃
    rw [hsk, anyCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hobj]
    vc_discharge
    exact anyComp_object hsel e2 ‹ObjComp _ _ _ _ _ _›

/-- Completeness and determinacy of `arrayCore acc` on the elements of an array followed by
`ws ]`. -/
theorem arrayCore_complete_aux {m : Mode} {L : Limits} : ∀ {inner : List Char} {vs : List Value},
    ElementsText m L inner vs → ∀ (acc : Array JsonLib.Json), (∀ e ∈ acc, e.WF) →
    ∀ (w rest₀ : List Char), Ws w →
    ⦃fun it => rest it = skipWs inner ++ w ++ ']' :: rest₀⦄ arrayCore acc
      ⦃fun arr it' => ArrComp m acc vs rest₀ arr (rest it');
        fun _ _ => ¬ Limits.Weaker L implLimits⦄
  | _, _, .single hv => fun acc hacc w rest₀ hw => by
    have hany := anyCore_complete_aux hv (w ++ ']' :: rest₀)
      ((Delimited.closeArray rest₀).ws_append hw)
    have hfalse := fun acc' => triple_false (arrayCore acc')
    rw [arrayCore.eq_1]
    vcgen [hany, hfalse]
    all_goals (simp_all +zetaDelta)
    -- the input ends after the value
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_nil hA hw (by decide)
    -- `]`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact arrComp_close hacc hA hw
    -- `,`: excluded, the value is followed by `]`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.ne_cons hA hw (by decide) (Delimited.comma _) (by decide)
    -- another character
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_ne hA hw (by decide) ‹_›
  | _, _, @ElementsText.cons _ _ cs w₁ w₂ rest₁ v vs hv h₁ h₂ hel => fun acc hacc w rest₀ hw => by
    have hany := anyCore_complete_aux hv (w₁ ++ ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀))))
      ((Delimited.comma _).ws_append h₁)
    have harr := fun acc' hacc' => arrayCore_complete_aux hel acc' hacc' w rest₀ hw
    have e1 : skipWs (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀))) = skipWs rest₁ ++ (w ++ ']' :: rest₀) := by
      rw [skipWs_append_of_ws h₂, hel.skipWs_append]
    have hsk : skipWs (cs ++ w₁ ++ ',' :: w₂ ++ rest₁) ++ w ++ ']' :: rest₀ =
        skipWs cs ++ (w₁ ++ ',' :: (w₂ ++ (rest₁ ++ (w ++ ']' :: rest₀)))) := by
      simp only [List.append_assoc, List.cons_append]
      rw [hv.skipWs_append]
      simp
    rw [hsk, arrayCore.eq_1]
    vcgen [hany, harr]
    all_goals (simp_all +zetaDelta)
    -- the input ends after the value
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_nil hA h₁ (by decide)
    -- `]`: excluded, the value is followed by `,`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact (AnyComp.ne_cons hA h₁ (by decide) (Delimited.closeArray _) (by decide)).elim
    -- `,`: the remaining elements, the result, the accumulator is well-formed
    · have hA := ‹AnyComp _ _ _ _ _ _›
      rw [(AnyComp.cons hA h₁ (by decide) (Delimited.comma _)).1]
      exact e1
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact arrComp_comma (AnyComp.cons hA h₁ (by decide) (Delimited.comma _)).2.2 ‹_›
    · have hA := ‹AnyComp _ _ _ _ _ _›
      rcases ‹_ ∈ acc ∨ _› with he | rfl
      · exact hacc _ he
      · exact (AnyComp.cons hA h₁ (by decide) (Delimited.comma _)).2.1
    -- another character
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_ne hA h₁ (by decide) ‹_›

/-- Completeness and determinacy of `objectCore kvs` on the members of an object followed by
`ws }`. -/
theorem objectCore_complete_aux {m : Mode} {L : Limits} : ∀ {inner : List Char}
    {ms : List (List Char × Value)},
    MembersText m L inner ms → ∀ (kvs : Std.TreeMap.Raw String JsonLib.Json), kvs.WF → MembersWF kvs →
    ∀ (w rest₀ : List Char), Ws w →
    ⦃fun it => rest it = inner ++ w ++ '}' :: rest₀⦄ objectCore kvs
      ⦃fun kvs' it' => ObjComp m kvs ms rest₀ kvs' (rest it');
        fun _ _ => ¬ Limits.Weaker L implLimits⦄
  | _, _, @MembersText.single _ _ ks kt w₁ w₂ cs v hk h₁ h₂ hv => fun kvs hwf hacc w rest₀ hw => by
    obtain ⟨kb, rfl, hkb⟩ := hk
    have hstr := str_complete hkb (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀))))
    have hany := anyCore_complete_aux hv (w ++ '}' :: rest₀)
      ((Delimited.closeObject rest₀).ws_append hw)
    have hfalse := fun kvs' => triple_false (objectCore kvs')
    have e1 : skipWs (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀)))) =
        ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest₀))) := skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e2 : skipWs (w₂ ++ (cs ++ (w ++ '}' :: rest₀))) = skipWs cs ++ (w ++ '}' :: rest₀) := by
      rw [skipWs_append_of_ws h₂, hv.skipWs_append]
    rw [objectCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr, hany, hfalse]
    vc_discharge
    -- the input ends after the value
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_nil hA hw (by decide)
    -- `}`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact objComp_close hwf hacc ‹_ ∧ (_ = Mode.strict → _)›.2 hA hw
    -- `,`: excluded, the value is followed by `}`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.ne_cons hA hw (by decide) (Delimited.comma _) (by decide)
    -- another character
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_ne hA hw (by decide) ‹_›
  | _, _, @MembersText.cons _ _ ks kt w₁ w₂ cs w₃ w₄ rest₁ v ms hk h₁ h₂ hv h₃ h₄ hmem =>
    fun kvs hwf hacc w rest₀ hw => by
    obtain ⟨kb, rfl, hkb⟩ := hk
    have hstr := str_complete hkb
      (w₁ ++ ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))))
    have hany := anyCore_complete_aux hv (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))))
      ((Delimited.comma _).ws_append h₃)
    have hobj := fun kvs' hwf' hacc' => objectCore_complete_aux hmem kvs' hwf' hacc' w rest₀ hw
    have e1 : skipWs (w₁ ++ ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))))))) =
        ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))) :=
      skipWs_append_cons_of_not_ws h₁ (by decide) _
    have e2 : skipWs (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))))) =
        skipWs cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀)))) := by
      rw [skipWs_append_of_ws h₂, hv.skipWs_append]
    have e3 : skipWs (w₄ ++ (rest₁ ++ (w ++ '}' :: rest₀))) = rest₁ ++ (w ++ '}' :: rest₀) := by
      rw [skipWs_append_of_ws h₄, hmem.skipWs_eq]
    rw [objectCore.eq_1]
    vcgen (errorOnMissingSpec := false) [hstr, hany, hobj]
    vc_discharge
    -- the input ends after the value
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_nil hA h₃ (by decide)
    -- `}`: excluded, the value is followed by `,`
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact (AnyComp.ne_cons hA h₃ (by decide) (Delimited.closeObject _) (by decide)).elim
    -- `,`: the remaining members, the result, the accumulator is well-formed
    · have hA := ‹AnyComp _ _ _ _ _ _›
      rw [(AnyComp.cons hA h₃ (by decide) (Delimited.comma _)).1]
      exact e3
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact objComp_comma hwf ‹_ ∧
        (_ = Mode.strict → _)›.2 (AnyComp.cons hA h₃ (by decide) (Delimited.comma _)).2.2 ‹_›
    · exact hwf.insert
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact hacc.insert hwf (AnyComp.cons hA h₃ (by decide) (Delimited.comma _)).2.1
    -- another character
    · have hA := ‹AnyComp _ _ _ _ _ _›
      exact AnyComp.not_ok_of_ne hA h₃ (by decide) ‹_›

end


/-! ### The completeness and determinacy theorems -/

/-- A triple whose failure part is a false proposition is a total-correctness triple. -/
theorem triple_of_not_fail {α : Type} {p : Parser α} {P : Sigma String.Pos → Prop}
    {Q Q' : α → Sigma String.Pos → Prop} {E : Prop}
    (h : ⦃fun it => P it⦄ p ⦃fun a it' => Q a it'; fun _ _ => E⦄) (hE : ¬ E)
    (hQ : ∀ a it', Q a it' → Q' a it') : ⦃fun it => P it⦄ p ⦃fun a it' => Q' a it'⦄ := by
  refine triple_iff.2 fun it hit => ?_
  have h2 := triple_iff.1 h it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases p it with
  | success it' a => exact fun h2 => hQ a it' h2
  | error it' e => exact fun h2 => absurd h2 hE

/-- Every triple is a partial-correctness triple. -/
theorem triple_may_throw {α : Type} {p : Parser α} {P : Sigma String.Pos → Prop}
    {Q Q' : α → Sigma String.Pos → Prop} {E : Std.Internal.Parsec.Error → Sigma String.Pos → Prop}
    (h : ⦃fun it => P it⦄ p ⦃fun a it' => Q a it'; fun e it' => E e it'⦄)
    (hQ : ∀ a it', Q a it' → Q' a it') : ⦃fun it => P it⦄ p ⦃fun a it' => Q' a it';
      fun _ _ => True⦄ := by
  refine triple_iff.2 fun it hit => ?_
  have h2 := triple_iff.1 h it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases p it with
  | success it' a => exact fun h2 => hQ a it' h2
  | error it' e => exact fun _ => trivial

/-- Completeness of `anyCore`: on a `value` production within the limits, followed by a
delimited text, the parser succeeds, consumes the production and the whitespace after it, and
returns a well-formed datum, which in strict mode denotes the value of the production. -/
theorem anyCore_complete {m : Mode} {body : List Char} {v : Value}
    (h : ValueText m implLimits body v) (rest₀ : List Char) (hd : Delimited rest₀) :
    ⦃fun it => rest it = skipWs body ++ rest₀⦄ anyCore
      ⦃fun j it' => rest it' = skipWs rest₀ ∧ j.WF ∧ (m = .strict → Value.Equiv j.toValue v)⦄ :=
  triple_of_not_fail (anyCore_complete_aux h rest₀ hd) (fun hn => hn (Limits.Weaker.refl _))
    (fun _ _ hc => hc (Or.inl (Limits.Weaker.refl _)))

/-- Determinacy of `anyCore`: on a `value` production of the strict grammar, under any limits,
followed by a delimited text, whenever the parser succeeds and what remains is delimited, it has
consumed the production and the whitespace after it, and the datum denotes the value of the
production. -/
theorem anyCore_det {L : Limits} {body : List Char} {v : Value}
    (h : ValueText .strict L body v) (rest₀ : List Char) (hd : Delimited rest₀) :
    ⦃fun it => rest it = skipWs body ++ rest₀⦄ anyCore
      ⦃fun j it' => Delimited (rest it') → rest it' = skipWs rest₀ ∧ Value.Equiv j.toValue v;
        fun _ _ => True⦄ := by
  refine triple_may_throw (anyCore_complete_aux h rest₀ hd) ?_
  intro j it' hc hdel
  obtain ⟨h1, -, h3⟩ := hc (Or.inr hdel)
  exact ⟨h1, h3 rfl⟩

/-- Completeness and determinacy of `any` on a JSON text: within `implLimits` the parser
succeeds; whenever it succeeds the datum is well-formed and, in strict mode, denotes the value of
the text. -/
theorem any_complete {m : Mode} {L : Limits} {cs : List Char} {v : Value} (h : JsonText m L cs v) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.any
      ⦃fun j _ => j.WF ∧ (m = .strict → Value.Equiv j.toValue v);
        fun _ _ => ¬ Limits.Weaker L implLimits⦄ := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, rfl, hb⟩ := h
  have hany := anyCore_complete_aux hb w₂ (Delimited.of_ws hw₂)
  have e1 : skipWs (w₁ ++ body ++ w₂) = skipWs body ++ w₂ := by
    rw [List.append_assoc, skipWs_append_of_ws hw₁, hb.skipWs_append]
  have e2 : skipWs w₂ = [] := skipWs_of_ws hw₂
  unfold JsonLib.Json.Parser.any
  vcgen [hany]
  all_goals (simp_all)
  -- `eof` fails: within the limits the remaining input would be `skipWs w₂ = []`
  · have hA := ‹AnyComp _ _ _ _ _ _›
    have hne := ‹¬_ = [] ∧ _›
    intro hok
    have := (hA (Or.inl hok)).1
    rw [e2] at this
    exact hne.1 this
  -- `eof` succeeds: the whole text is consumed, and `[]` is delimited
  · exact (AnyComp.of_delimited ‹AnyComp _ _ _ _ _ _› (fun _ h => by simp_all)).2.1
  · exact (AnyComp.of_delimited ‹AnyComp _ _ _ _ _ _› (fun _ h => by simp_all)).2.2 rfl

/-- **T2**, completeness of the parser. -/
theorem parse_ok_of_isJsonText' (cs : List Char) (h : IsJsonText implLimits cs) :
    ∃ j, parse (String.ofList cs) = .ok j := by
  obtain ⟨v, hv⟩ := h
  have hspec := triple_of_not_fail (Q' := fun _ _ => True) (any_complete hv)
    (fun hn => hn (Limits.Weaker.refl _)) (fun _ _ _ => trivial)
  have hspec' : ⦃fun it => rest it = (String.ofList cs).toList⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => (fun (_ : JsonLib.Json) (_ : List Char) => True) j (rest it')⦄ := by
    rw [String.toList_ofList]
    exact hspec
  obtain ⟨j, _, hj, -⟩ := run_ok_of_triple (p := JsonLib.Json.Parser.any)
    (Q := fun (_ : JsonLib.Json) (_ : List Char) => True) hspec'
  exact ⟨j, hj⟩

/-- **T3**, determinacy on the strict grammar: the parsed datum denotes the value of the text. -/
theorem parse_equiv_of_strict' {L : Limits} {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : JsonText .strict L cs v) (hp : parse (String.ofList cs) = .ok j) :
    Value.Equiv j.toValue v := by
  have hspec := triple_may_throw (any_complete h) (fun _ _ hq => hq)
  have hspec' : ⦃fun it => rest it = (String.ofList cs).toList⦄ JsonLib.Json.Parser.any
      ⦃fun j it' => (fun (j : JsonLib.Json) (_ : List Char) =>
        j.WF ∧ (Mode.strict = Mode.strict → Value.Equiv j.toValue v)) j (rest it');
          fun _ _ => True⦄ := by
    rw [String.toList_ofList]
    exact hspec
  obtain ⟨_, -, he⟩ := run_ok_sound (p := JsonLib.Json.Parser.any)
    (Q := fun (j : JsonLib.Json) (_ : List Char) =>
      j.WF ∧ (Mode.strict = Mode.strict → Value.Equiv j.toValue v)) hp hspec'
  exact he rfl

/-! ## Sanity checks -/

-- `parse` accepts a small text with an array, a number, an object, whitespace, and a literal.
#guard (match parse "[1, {\"a\":null}] " with
  | .ok j => JsonLib.Json.compress j == "[1,{\"a\":null}]"
  | .error _ => false)

-- `parse` rejects an unterminated array, a trailing comma, and a bare exponent.
#guard (match parse "[1, 2" with | .ok _ => false | .error _ => true)
#guard (match parse "[1,]" with | .ok _ => false | .error _ => true)
#guard (match parse "1e" with | .ok _ => false | .error _ => true)

-- Repeated names: the last member wins, as `Select .liberal` admits.
#guard (match parse "{\"a\":1,\"a\":2}" with
  | .ok j => JsonLib.Json.compress j == "{\"a\":2}"
  | .error _ => false)

#print axioms parse_sound'
#print axioms parse_ok_of_isJsonText'
#print axioms parse_equiv_of_strict'

end Verif
