/-
# The reference printer writes a JSON text of the strict grammar

`JsonLib.Json.toText` is the structural printer that `JsonLib.Json.compress` was shown to compute
(`Verif.compress_eq_toText`). This file proves that its output is a `value` production
of the strict grammar of RFC 8259 (`Grammar.ValueText`) denoting the datum up to
`Grammar.Value.Equiv`, and derives the main printer theorem **T4** in the form
`compress_jsonText'`.

The proof is one induction on `sizeOf` of the datum, because `JsonLib.Json` is a nested inductive
type (over `Array` and `Std.TreeMap.Raw`) whose recursor is unusable directly; it follows the
model of `Grammar.Value.inductionOn`. Three points deserve comment.

* *The limits.* The grammar is parameterised by the limits (RFC 8259 §6) that an implementation
  places on numbers. The number printer produces a text with no exponent part without minus
  sign and at most as many fraction digits as characters, so the whole text is a production
  within `⟨some 0, some N⟩` for any `N` bounding its length. The induction therefore carries the
  bound `N` as a parameter and the hypothesis that the printed text is no longer than `N`; each
  sub-text is a part of the whole, hence no longer, so the same `N` serves throughout and no
  weakening is needed inside the induction (`Limits.Weaker` is used only once, to raise the
  limits of a single number to `N`).
* *Whitespace.* The productions `array` and `object` carry four whitespace slots each
  (`begin-array`, the separators and `end-array`); the printer emits none, so all four are
  instantiated with the empty list and `Grammar.Ws.nil`.
* *Equivalence.* The printed value differs from `JsonLib.Json.toValue` only in the representation
  of numbers (`1500 · 10^-3` is printed `1.5`), so the two are related by `Value.Equiv`, which
  on arrays and objects is stated through indices and name lookup. The bridge from the pointwise
  relation produced by the induction (`List.Forall₂`) to `Value.Equiv` is proved first.

The hypothesis `JsonLib.Json.PrintableNumbers` excludes a number with zero mantissa and a scale
above ten, which the number printer writes as `0.e-N`, a text the grammar does not
admit; see `docs/findings/compress-zero-numbers.md` at the root of the repository and
`Verif.JsonNumber.toString_zero_not_numberText`.
-/
module

public import JsonLibVerif.Printer.Compress
public import JsonLibVerif.Printer.Escape
public import JsonLibVerif.Printer.Number
-- for the `#guard` checks, which run code at elaboration time
meta import Batteries
meta import JsonLib.Grammar
meta import JsonLib
meta import JsonLibVerif.Printer.Compress
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

universe u

namespace Verif

open Grammar JsonLib JsonLib.Json

/-! ## The characters of one-character string literals

The printer builds its output from `String` literals; the grammar speaks of `List Char`. These
are the conversions used below, all true by reduction. -/

theorem toList_comma : ",".toList = [','] := rfl
theorem toList_colon : ":".toList = [':'] := rfl
theorem toList_lbracket : "[".toList = ['['] := rfl
theorem toList_rbracket : "]".toList = [']'] := rfl
theorem toList_lbrace : "{".toList = ['{'] := rfl
theorem toList_rbrace : "}".toList = ['}'] := rfl

/-! ## Equivalence of values from a pointwise relation

The induction produces the elements of an array, and the values of the members of an object,
one by one; `Value.Equiv` compares arrays by index and objects by name lookup. -/

theorem lookup_cons (p : List Char × Value) (ms : List (List Char × Value)) (k : List Char) :
    Value.lookup (p :: ms) k = if p.1 = k then some p.2 else Value.lookup ms k := by
  unfold Value.lookup
  rw [List.find?_cons]
  by_cases h : p.1 = k <;> simp [h]

/-- Member lists related pairwise (equal names, equivalent values) assign to each name either
nothing on both sides or equivalent values. -/
theorem lookup_of_forall₂ {ms ms' : List (List Char × Value)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.Equiv p.2 q.2) ms ms') (k : List Char) :
    (Value.lookup ms k = none ∧ Value.lookup ms' k = none) ∨
      ∃ v v', Value.lookup ms k = some v ∧ Value.lookup ms' k = some v' ∧ Value.Equiv v v' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons p q ms ms' hpq _ ih =>
    by_cases hk : p.1 = k
    · exact .inr ⟨p.2, q.2, by simp [lookup_cons, hk], by simp [lookup_cons, ← hpq.1, hk], hpq.2⟩
    · have hk' : q.1 ≠ k := by rw [← hpq.1]; exact hk
      rcases ih with ⟨h₁, h₂⟩ | ⟨v, v', h₁, h₂, he⟩
      · exact .inl ⟨by simp [lookup_cons, hk, h₁], by simp [lookup_cons, hk', h₂]⟩
      · exact .inr ⟨v, v', by simp [lookup_cons, hk, h₁], by simp [lookup_cons, hk', h₂], he⟩

theorem length_and_getElem_of_forall₂ {vs vs' : List Value} (h : List.Forall₂ Value.Equiv vs vs') :
    vs.length = vs'.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Value.Equiv vs[i] vs'[i] := by
  induction h with
  | nil => exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | @cons a b l l' hab _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro i hi hi'
    match i with
    | 0 => exact hab
    | i + 1 => exact ih.2 i (by simpa using hi) (by simpa using hi')

/-- Arrays whose elements are pairwise equivalent are equivalent. -/
theorem equiv_array_of_forall₂ {vs vs' : List Value} (h : List.Forall₂ Value.Equiv vs vs') :
    Value.Equiv (.array vs) (.array vs') :=
  .array (length_and_getElem_of_forall₂ h).1 (length_and_getElem_of_forall₂ h).2

/-- Objects whose members are pairwise related (equal names, equivalent values) are
equivalent. -/
theorem equiv_object_of_forall₂ {ms ms' : List (List Char × Value)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.Equiv p.2 q.2) ms ms') :
    Value.Equiv (.object ms) (.object ms') := by
  refine .object (fun k => ?_) (fun k v v' h₁ h₂ => ?_)
  · rcases lookup_of_forall₂ h k with ⟨e₁, e₂⟩ | ⟨w, w', e₁, e₂, -⟩ <;> simp [e₁, e₂]
  · rcases lookup_of_forall₂ h k with ⟨e₁, -⟩ | ⟨w, w', e₁, e₂, he⟩
    · rw [e₁] at h₁; exact absurd h₁ (by simp)
    · rw [e₁] at h₁; rw [e₂] at h₂; cases h₁; cases h₂; exact he

/-- Member lists related pairwise have the same names. -/
theorem names_eq_of_forall₂ {ms ms' : List (List Char × Value)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.Equiv p.2 q.2) ms ms') :
    names ms = names ms' := by
  induction h with
  | nil => rfl
  | cons hpq _ ih =>
    simp only [names, List.map_cons] at ih ⊢
    rw [hpq.1, ih]

/-! ## Limits and lengths

Every sub-text of the printed text is no longer than the whole, so one bound `N` serves for the
whole induction; a number text is a production within its own length, which is raised to `N`. -/

/-- Raising the bound on the number of fraction digits weakens the limits. -/
theorem weaker_of_le {k N : Nat} (h : k ≤ N) :
    Limits.Weaker ⟨some 0, some k⟩ ⟨some 0, some N⟩ :=
  ⟨fun _ hx => hx,
    fun _ hx => Limits.within_some.2 (Nat.le_trans (Limits.within_some.1 hx) h)⟩

/-- A part of a comma-separated join is no longer than the join. -/
theorem length_le_length_intercalate {α : Type u} (sep : List α) {L : List (List α)}
    {x : List α} (h : x ∈ L) : x.length ≤ (List.intercalate sep L).length := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases L with
    | nil =>
      rw [List.intercalate_singleton]
      cases List.mem_singleton.1 h
      exact Nat.le_refl _
    | cons b L' =>
      rw [List.intercalate_cons_cons]
      rcases List.mem_cons.1 h with rfl | h
      · simp only [List.length_append]; omega
      · have := ih h
        simp only [List.length_append]
        omega

/-! ## The texts of the elements of an array and of the members of an object -/

/-- The characters of the texts of a list of array elements, separated by commas. -/
noncomputable def elemsChars (L : List JsonLib.Json) : List Char :=
  List.intercalate [','] (L.map fun e => e.toText.toList)

/-- The characters of the texts of a list of object members, separated by commas. -/
noncomputable def membersChars (L : List (String × JsonLib.Json)) : List Char :=
  List.intercalate [','] (L.map fun p => (renderString p.1 ++ ":" ++ p.2.toText).toList)

theorem toList_toText_arr (elems : Array JsonLib.Json) :
    (JsonLib.Json.toText (.arr elems)).toList = [] ++ '[' :: [] ++ elemsChars elems.toList
      ++ [] ++ ']' :: ([] : List Char) := by
  rw [JsonLib.Json.toText_arr]
  simp only [String.toList_append, String.toList_intercalate, Array.toList_map, List.map_map,
    Function.comp_def, toList_comma, toList_lbracket, toList_rbracket, elemsChars,
    List.nil_append, List.append_nil, List.cons_append]

theorem toList_toText_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    (JsonLib.Json.toText (.obj kvs)).toList = [] ++ '{' :: [] ++ membersChars kvs.toList
      ++ [] ++ '}' :: ([] : List Char) := by
  rw [JsonLib.Json.toText_obj]
  simp only [String.toList_append, String.toList_intercalate, List.map_map, Function.comp_def,
    toList_comma, toList_lbrace, toList_rbrace, membersChars, List.nil_append, List.append_nil,
    List.cons_append]

/-- The text of one member is a `string`, a colon and the text of the value. -/
theorem memberChars_eq (p : String × JsonLib.Json) :
    ∃ ks, (renderString p.1 ++ ":" ++ p.2.toText).toList
        = ks ++ [] ++ ':' :: [] ++ p.2.toText.toList ∧ StringText .strict ks p.1.toList := by
  obtain ⟨ks, hks, hst⟩ := renderString_stringText p.1 ""
  refine ⟨ks, ?_, hst⟩
  simp only [String.toList_append, hks, toList_colon, String.toList_empty, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc]

/-- From a derivation for each element of a nonempty list of data, a derivation of the
comma-separated join as an `elements` production. -/
theorem elementsText_of_forall (N : Nat) : ∀ (L : List JsonLib.Json), L ≠ [] →
    (∀ e ∈ L, ∃ v, ValueText .strict ⟨some 0, some N⟩ e.toText.toList v ∧
      Value.Equiv v e.toValue) →
    ∃ vs, ElementsText .strict ⟨some 0, some N⟩ (elemsChars L) vs ∧
      List.Forall₂ Value.Equiv vs (L.map JsonLib.Json.toValue) := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons e L ih =>
    intro _ hall
    obtain ⟨v, hv, he⟩ := hall e (by simp)
    cases L with
    | nil =>
      refine ⟨[v], ?_, .cons he .nil⟩
      have : elemsChars [e] = e.toText.toList := by
        simp [elemsChars, List.intercalate_singleton]
      rw [this]
      exact .single hv
    | cons e' L' =>
      obtain ⟨vs, hvs, hes⟩ := ih (by simp) (fun x hx => hall x (by simp [hx]))
      refine ⟨v :: vs, ?_, .cons he hes⟩
      have : elemsChars (e :: e' :: L')
          = e.toText.toList ++ [] ++ ',' :: [] ++ elemsChars (e' :: L') := by
        simp only [elemsChars, List.map_cons, List.intercalate_cons_cons, List.append_nil]
      rw [this]
      exact .cons hv Ws.nil Ws.nil hvs

/-- From a derivation for the value of each member of a nonempty list, a derivation of the
comma-separated join as a `members` production. -/
theorem membersText_of_forall (N : Nat) : ∀ (L : List (String × JsonLib.Json)), L ≠ [] →
    (∀ p ∈ L, ∃ v, ValueText .strict ⟨some 0, some N⟩ p.2.toText.toList v ∧
      Value.Equiv v p.2.toValue) →
    ∃ ms, MembersText .strict ⟨some 0, some N⟩ (membersChars L) ms ∧
      List.Forall₂ (fun a b => a.1 = b.1 ∧ Value.Equiv a.2 b.2) ms
        (L.map fun p => (p.1.toList, p.2.toValue)) := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons p L ih =>
    intro _ hall
    obtain ⟨v, hv, he⟩ := hall p (by simp)
    obtain ⟨ks, hks, hst⟩ := memberChars_eq p
    cases L with
    | nil =>
      refine ⟨[(p.1.toList, v)], ?_, .cons ⟨rfl, he⟩ .nil⟩
      have : membersChars [p] = ks ++ [] ++ ':' :: [] ++ p.2.toText.toList := by
        rw [← hks]; simp [membersChars, List.intercalate_singleton]
      rw [this]
      exact .single hst Ws.nil Ws.nil hv
    | cons p' L' =>
      obtain ⟨ms, hms, hes⟩ := ih (by simp) (fun x hx => hall x (by simp [hx]))
      refine ⟨(p.1.toList, v) :: ms, ?_, .cons ⟨rfl, he⟩ hes⟩
      have : membersChars (p :: p' :: L')
          = ks ++ [] ++ ':' :: [] ++ p.2.toText.toList ++ [] ++ ',' :: []
            ++ membersChars (p' :: L') := by
        simp only [membersChars, List.map_cons, List.intercalate_cons_cons, hks]
        simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc]
      rw [this]
      exact .cons hst Ws.nil Ws.nil hv Ws.nil Ws.nil hms

/-! ## The names of an object are pairwise distinct

The members are those of a well-formed tree map, whose keys are pairwise distinct as `String`s;
they are pairwise distinct as `List Char` because `String.toList` is injective. -/

theorem nodup_names_toList (kvs : Std.TreeMap.Raw String JsonLib.Json) (h : kvs.WF) :
    (kvs.toList.map fun p => p.1.toList).Nodup := by
  have hk : (kvs.toList.map Prod.fst).Nodup := by
    rw [Std.TreeMap.Raw.map_fst_toList_eq_keys]
    exact Std.TreeMap.Raw.nodup_keys h
  have hmap : (kvs.toList.map Prod.fst).map String.toList
      = kvs.toList.map fun p => p.1.toList := by
    simp only [List.map_map, Function.comp_def]
  rw [← hmap, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.1 hk).imp fun hne he => hne (String.toList_inj.1 he)

/-! ## The main induction -/

/-- The text of a datum of size at most `n` and length at most `N` is a `value` production of
the strict grammar, within the limits `⟨some 0, some N⟩`, denoting a value equivalent to the
datum. The two bounds are what makes the statement amenable to induction. -/
theorem toText_valueText_of_sizeOf_le (N : Nat) : ∀ (n : Nat) (j : JsonLib.Json), sizeOf j ≤ n →
    j.WF → j.PrintableNumbers → j.toText.length ≤ N →
    ∃ v, ValueText .strict ⟨some 0, some N⟩ j.toText.toList v ∧ Value.Equiv v j.toValue := by
  intro n
  induction n with
  | zero => intro j hsz; exact absurd hsz (by cases j <;> simp)
  | succ n ih =>
    intro j hsz hwf hpn hlen
    match j with
    | .null =>
      refine ⟨.null, ?_, ?_⟩
      · rw [JsonLib.Json.toText_null]
        exact .null_
      · simp only [JsonLib.Json.toValue_null]
        exact Value.Equiv.null
    | .bool b =>
      refine ⟨.bool b, ?_, ?_⟩
      · rw [JsonLib.Json.toText_bool]
        cases b
        · exact .false_
        · exact .true_
      · simp only [JsonLib.Json.toValue_bool]
        exact Value.Equiv.bool b
    | .num m =>
      rw [JsonLib.Json.toText_num] at hlen ⊢
      obtain ⟨d, hd, heq⟩ :=
        JsonNumber.toString_numberText m (JsonLib.Json.printableNumbers_num m |>.1 hpn)
      refine ⟨.number d, .number (hd.weaken (weaker_of_le hlen)), ?_⟩
      simp only [JsonLib.Json.toValue_num]
      exact Value.Equiv.number heq
    | .str s =>
      rw [JsonLib.Json.toText_str]
      obtain ⟨cs, hcs, hst⟩ := renderString_stringText s ""
      refine ⟨.string s.toList, ?_, ?_⟩
      · rw [hcs]
        simpa using ValueText.string hst
      · simp only [JsonLib.Json.toValue_str]
        exact Value.Equiv.string _
    | .arr elems =>
      rw [toList_toText_arr]
      rw [JsonLib.Json.toValue_arr, Array.toList_map]
      have hsub : ∀ e ∈ elems.toList, ∃ v,
          ValueText .strict ⟨some 0, some N⟩ e.toText.toList v ∧ Value.Equiv v e.toValue := by
        intro e hmemL
        refine ih e ?_ ?_ ?_ ?_
        · have h₁ := List.sizeOf_lt_of_mem hmemL
          have h₂ := sizeOf_arr elems
          omega
        · exact (JsonLib.Json.WF_arr elems).1 hwf e (by simpa using hmemL)
        · exact (JsonLib.Json.printableNumbers_arr elems).1 hpn e (by simpa using hmemL)
        · have hmem : e.toText.toList ∈ elems.toList.map (fun e => e.toText.toList) :=
            List.mem_map_of_mem hmemL
          have := length_le_length_intercalate [','] hmem
          have hlen' := hlen
          rw [← String.length_toList, toList_toText_arr] at hlen'
          simp only [List.length_append, List.length_cons, List.length_nil, elemsChars] at hlen'
          rw [← String.length_toList]
          omega
      cases hL : elems.toList with
      | nil =>
        refine ⟨.array [], ?_, ?_⟩
        · have : elemsChars ([] : List JsonLib.Json) = [] := by simp [elemsChars]
          rw [this]
          exact .arrayEmpty Ws.nil Ws.nil Ws.nil Ws.nil
        · simp only [List.map_nil]
          exact Value.Equiv.refl _
      | cons e L =>
        obtain ⟨vs, hvs, hes⟩ :=
          elementsText_of_forall N (e :: L) (by simp) (by rw [← hL]; exact hsub)
        exact ⟨.array vs, .array Ws.nil Ws.nil Ws.nil Ws.nil hvs, equiv_array_of_forall₂ hes⟩
    | .obj kvs =>
      rw [toList_toText_obj]
      rw [JsonLib.Json.toValue_obj]
      obtain ⟨hkvs, hwf'⟩ := (JsonLib.Json.WF_obj kvs).1 hwf
      have hsub : ∀ p ∈ kvs.toList, ∃ v,
          ValueText .strict ⟨some 0, some N⟩ p.2.toText.toList v ∧ Value.Equiv v p.2.toValue := by
        intro p hp
        refine ih p.2 ?_ (hwf' p hp) ((JsonLib.Json.printableNumbers_obj kvs).1 hpn p hp) ?_
        · have h₁ := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList hp
          have h₂ := sizeOf_obj kvs
          omega
        · have hmem : (renderString p.1 ++ ":" ++ p.2.toText).toList
              ∈ kvs.toList.map (fun p => (renderString p.1 ++ ":" ++ p.2.toText).toList) :=
            List.mem_map_of_mem hp
          have hle := length_le_length_intercalate [','] hmem
          have hlen' := hlen
          rw [← String.length_toList, toList_toText_obj] at hlen'
          simp only [List.length_append, List.length_cons, List.length_nil, membersChars] at hlen'
          have hpart : p.2.toText.toList.length
              ≤ (renderString p.1 ++ ":" ++ p.2.toText).toList.length := by
            simp only [String.toList_append, List.length_append]
            omega
          rw [← String.length_toList]
          omega
      cases hL : kvs.toList with
      | nil =>
        refine ⟨.object [], ?_, ?_⟩
        · have : membersChars ([] : List (String × JsonLib.Json)) = [] := by simp [membersChars]
          rw [this]
          exact .objectEmpty Ws.nil Ws.nil Ws.nil Ws.nil
        · simp only [List.map_nil]
          exact Value.Equiv.refl _
      | cons p L =>
        obtain ⟨ms, hms, hes⟩ :=
          membersText_of_forall N (p :: L) (by simp) (by rw [← hL]; exact hsub)
        have hnd : (names ms).Nodup := by
          rw [names_eq_of_forall₂ hes]
          have : names ((p :: L).map fun q => (q.1.toList, q.2.toValue))
              = (p :: L).map fun q => q.1.toList := by
            simp [names, List.map_map, Function.comp_def]
          rw [this, ← hL]
          exact nodup_names_toList kvs hkvs
        exact ⟨.object ms, .object Ws.nil Ws.nil Ws.nil Ws.nil hms ⟨rfl, hnd⟩,
          equiv_object_of_forall₂ hes⟩

/-- The reference printer writes a `value` production of the strict grammar of RFC 8259
denoting the datum (up to `Value.Equiv`). The limits record that the text contains no exponent
part without minus sign and, trivially, no more fraction digits than characters. -/
theorem toText_valueText (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    ∃ v, ValueText .strict ⟨some 0, some j.toText.length⟩ j.toText.toList v ∧
      Value.Equiv v j.toValue :=
  toText_valueText_of_sizeOf_le _ (sizeOf j) j (Nat.le_refl _) hj hp (Nat.le_refl _)

/-- **T4**, validity of the printer: `compress` writes a JSON text of the strict grammar
denoting the datum. -/
theorem compress_jsonText' (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    ∃ v, JsonText .strict ⟨some 0, some (JsonLib.Json.compress j).length⟩
      (JsonLib.Json.compress j).toList v ∧ Value.Equiv v j.toValue := by
  rw [compress_eq_toText]
  obtain ⟨v, hv, he⟩ := toText_valueText j hj hp
  exact ⟨v, ⟨[], j.toText.toList, [], Ws.nil, Ws.nil, by simp, hv⟩, he⟩

/-- The statement of **T4** as it is worded in `JsonLibVerif.Theorems`, with the abbreviation
`compress` in place of `JsonLib.Json.compress`. -/
example (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    ∃ v, JsonText .strict ⟨some 0, some (compress j).length⟩ (compress j).toList v ∧
      Value.Equiv v j.toValue := compress_jsonText' j hj hp

/-! ## Spot checks

The shape of the statement is checked against the printer on a few data, parsed from texts by
`JsonLib`'s parser; the checks are evaluated whenever this file is elaborated. -/

#guard (JsonLib.Json.parse "[1, \"a\\nb\"]").map JsonLib.Json.toText == .ok "[1,\"a\\nb\"]"
#guard (JsonLib.Json.parse "{\"b\":2,\"a\":[]}").map JsonLib.Json.toText == .ok "{\"a\":[],\"b\":2}"
#guard (JsonLib.Json.parse "[[],{},[{}]]").map JsonLib.Json.toText == .ok "[[],{},[{}]]"
#guard (JsonLib.Json.parse "1.500").map JsonLib.Json.toText == .ok "1.5"

end Verif

