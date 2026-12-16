/-
# The reference printer writes a JSON text with the value of the datum

`JsonLib.Json.toText` is the structural printer that `JsonLib.Json.compress` was shown to compute
(`Verif.compress_eq_toText`). This file proves that its output is a `value` production of the grammar
of RFC 8259 (`JsonSpec.ValueText`) which says exactly the value of the datum, `j.toValue.content`, and
derives the main printer theorem **T4** in the form `compress_strictText'`.

The proof is one induction on `sizeOf` of the datum, because `JsonLib.Json` is a nested inductive
type (over `Array` and `Std.TreeMap.Raw`) whose recursor is unusable directly. Three points deserve
comment.

* *The limits.* The grammar is parameterised by the limits (RFC 8259 §6) that an implementation
  places on numbers. The number printer produces a text with no exponent part without minus
  sign and at most as many fraction digits as characters, so the whole text is a production
  within `⟨some 0, some N⟩` for any `N` bounding its length. The induction therefore carries the
  bound `N` as a parameter and the hypothesis that the printed text is no longer than `N`; each
  sub-text is a part of the whole, hence no longer, so the same `N` serves throughout and no
  weakening is needed inside the induction (`NumberLimits.Weaker` is used only once, to raise the
  limits of a single number to `N`).
* *Whitespace.* The printer emits none, so each structural character is written alone
  (`JsonSpec.Structural.of_char`).
* *Well-formedness.* What the text says does not depend on the tree maps of the datum being
  well-formed: it lists their members. That the names are then distinct, so that the text has a value in
  the strict reading, does (`namesDistinct_toValue`).
-/
module

public import JsonLibVerif.Proofs.Printer.Compress
public import JsonLibVerif.Proofs.Printer.Escape
public import JsonLibVerif.Proofs.Printer.Number
-- for the `#guard` checks, which run code at elaboration time
meta import JsonSpec.Checker.Decide
meta import JsonLib.Parser
meta import JsonLib.Printer
meta import JsonLibVerif.Proofs.Printer.Compress
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

universe u

namespace Verif

open JsonSpec JsonLib JsonLib.Json

/-! ## The characters of one-character string literals

The printer builds its output from `String` literals; the grammar speaks of `List Char`. These
are the conversions used below, all true by reduction. -/

theorem toList_comma : ",".toList = [','] := rfl
theorem toList_colon : ":".toList = [':'] := rfl
theorem toList_lbracket : "[".toList = ['['] := rfl
theorem toList_rbracket : "]".toList = [']'] := rfl
theorem toList_lbrace : "{".toList = ['{'] := rfl
theorem toList_rbrace : "}".toList = ['}'] := rfl

/-! ## Limits and lengths

Every sub-text of the printed text is no longer than the whole, so one bound `N` serves for the
whole induction; a number text is a production within its own length, which is raised to `N`. -/

/-- Raising the bound on the number of fraction digits weakens the limits. -/
theorem weaker_of_le {k N : Nat} (h : k ≤ N) :
    NumberLimits.Weaker ⟨some 0, some k⟩ ⟨some 0, some N⟩ :=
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
    (JsonLib.Json.toText (.arr elems)).toList = ['['] ++ elemsChars elems.toList ++ [']'] := by
  rw [JsonLib.Json.toText_arr]
  simp only [String.toList_append, String.toList_intercalate, Array.toList_map, List.map_map,
    Function.comp_def, toList_comma, toList_lbracket, toList_rbracket, elemsChars]

theorem toList_toText_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    (JsonLib.Json.toText (.obj kvs)).toList = ['{'] ++ membersChars kvs.toList ++ ['}'] := by
  rw [JsonLib.Json.toText_obj]
  simp only [String.toList_append, String.toList_intercalate, List.map_map, Function.comp_def,
    toList_comma, toList_lbrace, toList_rbrace, membersChars]

/-- The text of one member is a `string`, a colon and the text of the value. -/
theorem memberText_of_valueText {L : NumberLimits} {p : String × JsonLib.Json} {c : Content}
    (h : ValueText L p.2.toText.toList c) :
    MemberText L (renderString p.1 ++ ":" ++ p.2.toText).toList (utf16String p.1.toList, c) := by
  obtain ⟨ks, hks, hst⟩ := renderString_stringText p.1 ""
  have e : (renderString p.1 ++ ":" ++ p.2.toText).toList = ks ++ [':'] ++ p.2.toText.toList := by
    rw [String.toList_append, String.toList_append, hks, toList_colon]
    rfl
  rw [e]
  exact .mk hst (.of_char ':') h

/-- From a derivation for each element of a nonempty list of data, a derivation of the
comma-separated join. -/
theorem elementsText_of_forall {L : NumberLimits} : ∀ (l : List JsonLib.Json), l ≠ [] →
    (∀ e ∈ l, ValueText L e.toText.toList e.toValue.content) →
    ElementsText L (elemsChars l) (Value.contents (l.map JsonLib.Json.toValue))
  | [], h, _ => absurd rfl h
  | [e], _, h => by
    rw [elemsChars, List.map_singleton, List.intercalate_singleton]
    exact .single (h e List.mem_cons_self)
  | e :: e' :: l, _, h => by
    rw [elemsChars, List.map_cons, List.map_cons, List.intercalate_cons_cons]
    exact .cons (h e List.mem_cons_self) (.of_char ',')
      (elementsText_of_forall (e' :: l) (List.cons_ne_nil _ _)
        fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- From a derivation for the value of each member of a nonempty list, a derivation of the
comma-separated join. -/
theorem membersText_of_forall {L : NumberLimits} : ∀ (l : List (String × JsonLib.Json)), l ≠ [] →
    (∀ p ∈ l, ValueText L p.2.toText.toList p.2.toValue.content) →
    MembersText L (membersChars l)
      (Value.memberContents (l.map fun p => (p.1.toList, p.2.toValue)))
  | [], h, _ => absurd rfl h
  | [p], _, h => by
    rw [membersChars, List.map_singleton, List.intercalate_singleton]
    exact .single (memberText_of_valueText (h p List.mem_cons_self))
  | p :: p' :: l, _, h => by
    rw [membersChars, List.map_cons, List.map_cons, List.intercalate_cons_cons]
    exact .cons (memberText_of_valueText (h p List.mem_cons_self)) (.of_char ',')
      (membersText_of_forall (p' :: l) (List.cons_ne_nil _ _)
        fun x hx => h x (List.mem_cons_of_mem _ hx))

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

/-- In the value of a well-formed datum the names within every object are distinct. -/
theorem namesDistinct_toValue : ∀ (n : Nat) (j : JsonLib.Json), sizeOf j ≤ n → j.WF →
    j.toValue.NamesDistinct := by
  intro n
  induction n with
  | zero => intro j hsz; exact absurd hsz (by cases j <;> simp)
  | succ n ih =>
    intro j hsz hwf
    match j with
    | .null => rw [JsonLib.Json.toValue_null]; exact .null
    | .bool b => rw [JsonLib.Json.toValue_bool]; exact .bool b
    | .num m => rw [JsonLib.Json.toValue_num]; exact .number _
    | .str s => rw [JsonLib.Json.toValue_str]; exact .string _
    | .arr elems =>
      rw [JsonLib.Json.toValue_arr, Array.toList_map]
      refine .array fun v hv => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
      have h₁ := List.sizeOf_lt_of_mem he
      have h₂ := sizeOf_arr elems
      exact ih e (by omega) ((JsonLib.Json.WF_arr elems).1 hwf e (by simpa using he))
    | .obj kvs =>
      rw [JsonLib.Json.toValue_obj]
      obtain ⟨hkvs, hwf'⟩ := (JsonLib.Json.WF_obj kvs).1 hwf
      refine .object ?_ fun m hm => ?_
      · rw [names, List.map_map]
        exact nodup_names_toList kvs hkvs
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        have h₁ := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList hp
        have h₂ := sizeOf_obj kvs
        exact ih p.2 (by omega) (hwf' p hp)

/-! ## The main induction -/

/-- The text of a datum of size at most `n` and length at most `N` is a `value` production, within the
limits `⟨some 0, some N⟩`, which says the value of the datum. The two bounds are what makes the
statement amenable to induction. -/
theorem toText_valueText_of_sizeOf_le (N : Nat) : ∀ (n : Nat) (j : JsonLib.Json), sizeOf j ≤ n →
    j.toText.length ≤ N → ValueText ⟨some 0, some N⟩ j.toText.toList j.toValue.content := by
  intro n
  induction n with
  | zero => intro j hsz; exact absurd hsz (by cases j <;> simp)
  | succ n ih =>
    intro j hsz hlen
    match j with
    | .null =>
      rw [JsonLib.Json.toText_null, JsonLib.Json.toValue_null]
      exact .null_
    | .bool b =>
      rw [JsonLib.Json.toText_bool, JsonLib.Json.toValue_bool]
      cases b
      · exact .false_
      · exact .true_
    | .num m =>
      rw [JsonLib.Json.toText_num] at hlen ⊢
      rw [JsonLib.Json.toValue_num]
      exact .number ((JsonNumber.toString_numberText m).weaken (weaker_of_le hlen))
    | .str s =>
      rw [JsonLib.Json.toText_str, JsonLib.Json.toValue_str]
      obtain ⟨cs, hcs, hst⟩ := renderString_stringText s ""
      rw [hcs]
      exact .string hst
    | .arr elems =>
      have hsub : ∀ e ∈ elems.toList, ValueText ⟨some 0, some N⟩ e.toText.toList e.toValue.content := by
        intro e hmemL
        refine ih e ?_ ?_
        · have h₁ := List.sizeOf_lt_of_mem hmemL
          have h₂ := sizeOf_arr elems
          omega
        · have hmem : e.toText.toList ∈ elems.toList.map (fun e => e.toText.toList) :=
            List.mem_map_of_mem hmemL
          have := length_le_length_intercalate [','] hmem
          have hlen' := hlen
          rw [← String.length_toList, toList_toText_arr] at hlen'
          simp only [List.length_append, List.length_cons, List.length_nil, elemsChars] at hlen'
          rw [← String.length_toList]
          omega
      rw [toList_toText_arr, JsonLib.Json.toValue_arr, Array.toList_map]
      by_cases hL : elems.toList = []
      · rw [hL]
        exact .array (.empty (.of_char '[') (.of_char ']'))
      · exact .array (.elements (.of_char '[') (elementsText_of_forall _ hL hsub) (.of_char ']'))
    | .obj kvs =>
      have hsub : ∀ p ∈ kvs.toList,
          ValueText ⟨some 0, some N⟩ p.2.toText.toList p.2.toValue.content := by
        intro p hp
        refine ih p.2 ?_ ?_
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
      rw [toList_toText_obj, JsonLib.Json.toValue_obj]
      by_cases hL : kvs.toList = []
      · rw [hL]
        exact .object (.empty (.of_char '{') (.of_char '}'))
      · exact .object (.members (.of_char '{') (membersText_of_forall _ hL hsub) (.of_char '}'))

/-- `compress` writes a JSON text which says the value of the datum, whether or not the datum is
well-formed. The limits record that the text contains no exponent part without minus sign and,
trivially, no more fraction digits than characters. -/
theorem compress_jsonText' (j : JsonLib.Json) :
    JsonTextWithin ⟨some 0, some (compress j).length⟩ (compress j).toList j.toValue.content := by
  rw [show compress j = j.toText from compress_eq_toText j]
  exact ⟨[], j.toText.toList, [], Ws.nil, Ws.nil, by simp,
    toText_valueText_of_sizeOf_le _ (sizeOf j) j (Nat.le_refl _) (Nat.le_refl _)⟩

/-- **T4**, validity of the printer: the text that `compress` writes for a well-formed datum has, in the
strict reading, the value of the datum. -/
theorem compress_strictText' (j : JsonLib.Json) (hj : j.WF) :
    StrictText (compress j).toList j.toValue :=
  strictText_iff.mpr ⟨(compress_jsonText' j).jsonText, namesDistinct_toValue _ j (Nat.le_refl _) hj⟩

/-- How the printer writes numbers: without a positive exponent, and, trivially, with no more fraction digits
than the text has characters. -/
theorem compress_numerals' (j : JsonLib.Json) : ∀ n ∈ numerals (compress j).toList, ∃ neg int frac exp,
    NumberParts n neg int frac exp ∧ exp ≤ 0 ∧ frac.length ≤ (compress j).length := by
  intro n hn
  obtain ⟨hc, hL⟩ := jsonTextWithin_iff.mp (compress_jsonText' j)
  obtain ⟨d, -, hd⟩ := (numerals_denote hc).exists_mem.1 n hn
  obtain ⟨neg, int, frac, exp, h, hfrac, hexp⟩ := hL.number n hn d hd
  refine ⟨neg, int, frac, exp, h, ?_, Limits.within_some.mp hfrac⟩
  have := fun h => Limits.within_some.mp (hexp h)
  omega

/-! ## Spot checks

The shape of the statement is checked against the printer on a few data, parsed from texts by
`JsonLib`'s parser; the checks are evaluated whenever this file is elaborated. -/

#guard ((JsonLib.Json.parse "[1, \"a\\nb\"]").map JsonLib.Json.toText).toOption == some "[1,\"a\\nb\"]"
#guard ((JsonLib.Json.parse "{\"b\":2,\"a\":[]}").map JsonLib.Json.toText).toOption == some "{\"a\":[],\"b\":2}"
#guard ((JsonLib.Json.parse "[[],{},[{}]]").map JsonLib.Json.toText).toOption == some "[[],{},[{}]]"
#guard ((JsonLib.Json.parse "1.500").map JsonLib.Json.toText).toOption == some "1.5"

end Verif

