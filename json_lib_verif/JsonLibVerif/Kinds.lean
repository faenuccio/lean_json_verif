/-
# The kind of an error is true of its node

`Doc.Error.IsTrue e`: what the kind of `e` claims holds of the node of `e`. `FromJsonErrors α` states that this is so for every
error of the reader of `α`, and that the node of the error belongs to the document. The reader is given a value of the document (`Doc.IsValue`), not the name of a
member. There is an instance for each type of
the library; that of a compound type is composed from those of its parts. `fromBytes?_error` brings this to texts, with
the path and the position of `JsonLibVerif.Locate`.

The kind `custom` is for readers written by others, and nothing is claimed for it. The kind `impossible` is never true: the
derived reader of a recursive type contains it for a node that is not inside the one being read (`Doc.Decode.inside`), and
the instance of `FromJsonErrors` proves that this does not occur. So a reader written by hand that can cause it, since it
leaves the node that it was given, has no such instance.

For some kinds the claim is less than the message suggests, since it is about the document and not about the type that was
asked for. `wrongType`: not that all values of the kinds in `expected`, or only these, are accepted. `missingField`: not that the type
needs the field. `unknownField`: only that a member has this name, not that the type has no field of this name. `constructorForm`:
that the name stands there as a string that is a value, or as the name of a member, but not that there is a constructor of this name.

The texts in `wrongType` and `outOfRange` are those that the library writes (`kindsNamed`, `integerTypes`). With another text the
claim is false, so a reader written by hand that invents one has no instance of `FromJsonErrors`; it can use `custom`.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Locate
public import JsonLibVerif.Fixed
public import JsonLib.Canonical

public section

namespace JsonLib

open JsonSpec Internal

/-- The kinds that `wrongType` names as expected. -/
@[expose] def kindsNamed (expected : String) : Option (List JsonKind) :=
  match expected with
  | "Boolean" => some [.bool]
  | "number" => some [.number]
  | "string" => some [.string]
  | "array" => some [.array]
  | "object" => some [.object]
  | "string or object" => some [.string, .object]
  | _ => none

/-- The types that `outOfRange` names. -/
@[expose] def integerTypes : List String :=
  ["Int", "Nat", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize"]

/-- Those of them that can also be written as the string of their digits. -/
@[expose] def typesInStrings : List String := ["UInt64", "USize"]

/-- The integers of the type that an error names. -/
@[expose] def InRange (type : String) (i : Int) : Prop :=
  match type with
  | "Int" => True
  | "Nat" => 0 ≤ i
  | "UInt8" => 0 ≤ i ∧ i < 2 ^ 8
  | "UInt16" => 0 ≤ i ∧ i < 2 ^ 16
  | "UInt32" => 0 ≤ i ∧ i < 2 ^ 32
  | "UInt64" => 0 ≤ i ∧ i < 2 ^ 64
  | "USize" => 0 ≤ i ∧ i < 2 ^ System.Platform.numBits
  | "Int8" => -2 ^ 7 ≤ i ∧ i < 2 ^ 7
  | "Int16" => -2 ^ 15 ≤ i ∧ i < 2 ^ 15
  | "Int32" => -2 ^ 31 ≤ i ∧ i < 2 ^ 31
  | "Int64" => -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  | "ISize" => -2 ^ (System.Platform.numBits - 1) ≤ i ∧ i < 2 ^ (System.Platform.numBits - 1)
  | _ => False

/-- The numbers of the type that an error names. -/
@[expose] def OfType (type : String) (x : Decimal) : Prop := ∃ i : Int, x.toRat = i ∧ InRange type i

namespace Doc

variable {d : Doc}

/-- What the kind of an error says about the node of the error. -/
@[expose] def Error.IsTrue (e : d.Error) : Prop :=
  match e.kind with
  -- the node is of the kind `found`, and that is none of those expected
  | .wrongType expected found => e.node.kind = found ∧ ∃ ks, kindsNamed expected = some ks ∧ found ∉ ks
  -- the node is an object without a member of this name
  | .missingField name => ∃ ms, e.node.Says (.object ms) ∧ d.named name ms = []
  -- the node is a number, and not one of this type; or, for two of the types, the string of the digits of such a number
  | .outOfRange type => (type ∈ integerTypes ∧ ∃ x, e.node.Says (.number x) ∧ ¬ OfType type x) ∨
      type ∈ typesInStrings ∧ ∃ us, ∃ k : Nat, e.node.Says (.string us) ∧ d.options.text us = some (toString k) ∧
        ¬ InRange type k
  -- the option `integers` asks for plain digits, and the node is a number not written so
  | .notPlainInteger type => d.options.integers ≠ .whole ∧ type ∈ integerTypes ∧
      ∃ x, e.node.Says (.number x) ∧ ¬ e.node.WrittenPlain
  -- the node is an integer that needs more than `z` zeros after its coefficient
  | .tooManyZeros z => ∃ x, e.node.Says (.number x) ∧ (∃ i : Int, x.toRat = i) ∧ z < x.exponent.toNat
  -- the node is a number that needs at least one zero after its coefficient as an integer (that the zeros of the value come to
  -- more than the budget is said by the theorems on `decodeWithin?`, `node_decode_within`)
  | .expansionBudget _ => ∃ x : JsonNumber, e.node.num? = .ok x ∧ 0 < x.exp
  -- the node is an array of `found` elements, and that is not the number expected
  | .wrongLength expected found => ∃ cs, e.node.Says (.array cs) ∧ cs.length = found ∧ found ≠ expected
  -- the node is the name of a member of an object, an earlier member has the same name, and the options do not say
  -- which of them to keep
  | .repeatedName name => (d.options.repeatedNames ≠ .keepFirst ∧ d.options.repeatedNames ≠ .keepLast) ∧
      ∃ (n : d.Node) (ms : Array (d.Node × d.Node)), n.allMembers? = .ok ms ∧ ∃ i j, ∃ (hij : i < j) (hj : j < ms.size), e.node = ms[j].1 ∧
        ms[i].1.str? = .ok name ∧ ms[j].1.str? = .ok name
  -- the node is a string or name with a lone surrogate, and the options do not say to replace it
  | .loneSurrogate => d.options.loneSurrogates ≠ .replace ∧ ∃ us, e.node.SaysString us ∧ none ∈ characters us
  -- the node is the name of a member of an object, shown as `name`; which names the type has is not said here, but by `Says.entries_error`
  | .unknownField name => (∃ us, e.node.SaysString us ∧ name = shown us) ∧
      ∃ (n : d.Node) (ms : Array (d.Node × d.Node)), n.allMembers? = .ok ms ∧ ∃ m ∈ ms, e.node = m.1
  -- the node is a string or name, shown as `found`, and not one of those expected
  | .unknownConstructor found expected => ∃ us, e.node.SaysString us ∧ found = shown us ∧
      ∀ s ∈ expected, d.options.text us ≠ some s
  -- the node is an object, and there is no name that all its members have, or it has no members
  | .notOneName => ∃ ms, e.node.Says (.object ms) ∧ (ms = [] ∨ ¬ ∃ name, ∀ m ∈ ms, d.options.text m.1 = some name)
  -- `needed`: `name` was given without arguments, the node is this string, and not the name of a member
  | .constructorForm name true => (∃ us, e.node.Says (.string us) ∧ name = shown us) ∧
      ∀ (k : Nat) (n : d.Node) (ms : Array (d.Node × d.Node)), d.Contains k n → n.allMembers? = .ok ms → ∀ m ∈ ms, e.node ≠ m.1
  -- otherwise it was given with arguments, the node is the name of a member of an object; that a constructor has this name is not
  -- said in either case
  | .constructorForm name false => (∃ us, e.node.SaysString us ∧ name = shown us) ∧
      ∃ (n : d.Node) (ms : Array (d.Node × d.Node)), n.allMembers? = .ok ms ∧ ∃ m ∈ ms, e.node = m.1
  | .impossible => False
  -- the node is a number, and not the shortest form of a float
  | .notCanonical => ∃ y : JsonNumber, e.node.Says (.number y.decimal) ∧ ¬ ∃ x : Float, JsonNumber.ofFloat? x = some y
  | .custom _ => True

/-- The error is true, and its node belongs to the document. -/
structure Error.Holds (e : d.Error) : Prop where
  isTrue : e.IsTrue
  contains : ∃ k, d.Contains k e.node

end Doc

/-- The errors of the reader of `α` are true, for values with fewer than `b` entries from them on. -/
class FromJsonErrorsBelow (b : Nat) (α : Type) [FromJson α] : Prop where
  read_error {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hb : (Internal.Doc.Node.rest n) < b) (hn : d.IsValue n)
    {e : d.Error} : FromJson.read (α := α) n = .error e → e.Holds

/-- The errors of the reader of `α` are true. -/
abbrev FromJsonErrors (α : Type) [FromJson α] : Prop := ∀ b, FromJsonErrorsBelow b α

theorem FromJsonErrorsBelow.mono {α : Type} [FromJson α] {b b' : Nat} (h : FromJsonErrorsBelow b α) (hb : b' ≤ b) :
    FromJsonErrorsBelow b' α := ⟨fun h' hb' => h.read_error h' (by omega)⟩

theorem FromJsonErrors.read_error {α : Type} [FromJson α] [FromJsonErrors α] {d : Doc} {n : d.Node} {c : Content} (h : n.Says c)
    (hn : d.IsValue n) {e : d.Error} : FromJson.read (α := α) n = .error e → e.Holds :=
  FromJsonErrorsBelow.read_error h (Nat.lt_succ_self _) hn

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content} {e : d.Error}

/-! ## Scalars -/

theorem wrongType_holds {β : Type} (hn : d.IsValue n) {expected : String}
    (hk : ∃ ks, kindsNamed expected = some ks ∧ n.kind ∉ ks)
    (he : (n.wrongType expected : Except d.Error β) = .error e) : e.Holds := by
  cases he; exact ⟨⟨rfl, hk⟩, hn.contains⟩

/-- The node is not of the kind with this entry. -/
theorem Says.not_named (h : n.Says c) {k : Nat} (hk : n.code ≠ k) {s : String}
    (hs : (k, s) ∈ [(kNumber, "number"), (kString, "string"), (kArray, "array"), (kObject, "object")]) :
    ∃ ks, kindsNamed s = some ks ∧ n.kind ∉ ks := by
  rw [h.kind]
  rw [h.code] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨_, rfl, ?_⟩ <;> cases c <;>
    first | exact absurd rfl hk | (simp only [kindOfContent]; decide)

theorem Says.num?_holds (h : n.Says c) (hn : d.IsValue n) (he : n.num? = .error e) : e.Holds := by
  unfold Node.num? at he
  split at he
  · cases he
  · next hk => exact wrongType_holds hn (h.not_named hk (by simp)) he

theorem Says.str?_holds (h : n.Says c) (hn : d.IsValue n) (he : n.str? = .error e) : e.Holds := by
  by_cases hk : n.code = kString
  · obtain ⟨us, rfl⟩ : ∃ us, c = .string us := by
      rw [h.code] at hk
      cases c with
      | string us => exact ⟨us, rfl⟩
      | bool b => cases b <;> cases hk
      | _ => cases hk
    have hs := h.saysString
    rw [hs.str?] at he
    split at he
    · cases he
    · next hu =>
      cases he
      obtain ⟨h1, h2⟩ := stringOf_eq_none.1 hu
      exact ⟨⟨h1, us, hs, h2⟩, hn.contains⟩
  · rw [Node.str?, ite_eq_right hk] at he
    exact wrongType_holds hn (h.not_named hk (by simp)) he

theorem Says.bool?_holds (h : n.Says c) (hn : d.IsValue n) (he : n.bool? = .error e) : e.Holds := by
  have hb : ∀ b, c ≠ .bool b := fun b hb => by rw [h.bool?.2 hb] at he; cases he
  have hw : n.bool? = n.wrongType "Boolean" := by
    simp only [Node.bool?, h.code]
    cases c with
    | bool b => exact absurd rfl (hb b)
    | _ => rfl
  rw [hw] at he
  refine wrongType_holds hn ?_ he
  refine ⟨_, rfl, ?_⟩
  rw [h.kind]
  cases c with
  | bool b => exact absurd rfl (hb b)
  | _ => simp only [kindOfContent]; decide

theorem Says.int?_holds (h : n.Says c) (hn : d.IsValue n) (he : n.int? = .error e) : e.Holds := by
  have key := he
  by_cases hw : d.options.integers = .whole
  · rw [int?_whole hw] at he
    split at he
    · split at he
      · cases he
      · next e' _ =>
        cases e' with
        | tooManyZeros k =>
          cases he
          obtain ⟨-, x, rfl, h1, _, h2⟩ := h.int?_tooManyZeros.1 key
          exact ⟨⟨x, h, h1, h2⟩, hn.contains⟩
        | _ =>
          cases he
          obtain ⟨-, x, rfl, h1⟩ := h.int?_outOfRange.1 key
          exact ⟨.inl ⟨by simp [integerTypes], x, h, fun ⟨i, hi, _⟩ => h1 ⟨i, hi⟩⟩, hn.contains⟩
    · next hx => cases he; exact h.num?_holds hn hx
  · rw [int?_plain hw] at he
    unfold Node.intPlain? at he
    split at he
    · split at he
      · split at he <;> cases he
      · cases he
        obtain ⟨hw', x, rfl, h1⟩ := h.int?_notPlain.1 key
        exact ⟨⟨hw', by simp [integerTypes], x, h, h1⟩, hn.contains⟩
    · next hk => exact wrongType_holds hn (h.not_named hk (by simp)) he

theorem Says.nat?_holds (h : n.Says c) (hn : d.IsValue n) (he : n.nat? = .error e) : e.Holds := by
  have key := he
  have range : n.nat? = n.fail (.outOfRange "Nat") → e.Holds := fun e1 => by
    rw [key] at e1; cases e1
    obtain ⟨x, rfl, h1, -⟩ := h.nat?_outOfRange.1 key
    refine ⟨.inl ⟨by simp [integerTypes], x, h, fun ⟨i, hi, h0⟩ => h1 ⟨i.toNat, ?_⟩⟩, hn.contains⟩
    rw [hi, ← Rat.intCast_natCast, Int.toNat_of_nonneg (by simpa [InRange] using h0)]
  by_cases hw : d.options.integers = .whole
  · rw [nat?_whole hw] at he
    split at he
    · split at he
      · cases he
      · next e' _ =>
        cases e' with
        | tooManyZeros k =>
          cases he
          obtain ⟨-, x, rfl, ⟨i, hi⟩, _, h2⟩ := h.nat?_tooManyZeros.1 key
          exact ⟨⟨x, h, ⟨i, by rw [hi, Rat.intCast_natCast]⟩, h2⟩, hn.contains⟩
        | _ => cases he; exact range key
    · next hx => cases he; exact h.num?_holds hn hx
  · rw [nat?_plain hw] at he
    unfold Node.natPlain? at he
    split at he
    · split at he
      · split at he
        · cases he; exact range key
        · cases he
      · cases he
        obtain ⟨hw', x, rfl, h1⟩ := h.nat?_notPlain.1 key
        exact ⟨⟨hw', by simp [integerTypes], x, h, h1⟩, hn.contains⟩
    · next hk => exact wrongType_holds hn (h.not_named hk (by simp)) he

/-- The errors of the number of a node for a reader of integers. -/
theorem Says.intNum?_holds (h : n.Says c) (hn : d.IsValue n) {type : String} (ht : type ∈ integerTypes)
    (he : n.intNum? type = .error e) : e.Holds := by
  obtain ⟨e1, ⟨hk, hw, x, rfl, h1⟩ | ⟨-, h2⟩⟩ := h.intNum?_notPlain he
  · exact ⟨by unfold Error.IsTrue; rw [hk, e1]; exact ⟨hw, ht, x, h, h1⟩, e1 ▸ hn.contains⟩
  · exact h.num?_holds hn h2

/-! ## Arrays -/

theorem Says.foldElems_holds {β : Type} (h : n.Says c) (hn : d.IsValue n) {f : β → d.Node → Except d.Error β}
    (hf : ∀ {x : β} {m : d.Node} {c : Content} {e : d.Error}, m.Says c → (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) → d.IsValue m →
      f x m = .error e → e.Holds) {x : β}
    (he : n.foldElems f x = .error e) : e.Holds := by
  by_cases hk : n.code = kArray
  · obtain ⟨cs, rfl⟩ : ∃ cs, c = .array cs := by
      rw [h.code] at hk
      cases c with
      | array cs => exact ⟨cs, rfl⟩
      | bool b => cases b <;> cases hk
      | _ => cases hk
    obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
    have hns : n.elems? = .ok ns.toArray := by
      rw [Node.elems?, h3, foldlM_push]; simp
    rw [h3] at he
    have key : ∀ {l : List d.Node} {x : β}, (∀ m ∈ l, m ∈ ns) → l.foldlM f x = .error e → e.Holds := by
      intro l
      induction l with
      | nil => intro x _ h; cases h
      | cons m l ih =>
        intro x hl h
        rw [List.foldlM_cons] at h
        cases hm : f x m with
        | error e' =>
          rw [hm] at h; cases h
          have hmem := hl m (by simp)
          obtain ⟨i, hi, e1⟩ := List.mem_iff_getElem.1 hmem
          exact hf (e1 ▸ h2 i hi (by omega)) (h.elems_inside h3 hmem) (hn.element hns (by simpa using hmem)) hm
        | ok y => rw [hm] at h; exact ih (fun m hm => hl m (by simp [hm])) h
    exact key (fun _ h => h) he
  · rw [Node.foldElems, ite_eq_right hk] at he
    exact wrongType_holds hn (h.not_named hk (by simp)) he

/-! ## Members -/

theorem Says.foldMembers_wrongType {β : Type} (h : n.Says c) (hn : d.IsValue n) (hk : n.code ≠ kObject)
    {f : β → d.Node → d.Node → Except d.Error β} {x : β} (he : n.foldMembers f x = .error e) : e.Holds := by
  rw [Node.foldMembers, ite_eq_right hk] at he
  exact wrongType_holds hn (h.not_named hk (by simp)) he

theorem Says.isObject (h : n.Says c) (hk : n.code = kObject) : ∃ ms, c = .object ms := by
  rw [h.code] at hk
  cases c with
  | object ms => exact ⟨ms, rfl⟩
  | bool b => cases b <;> cases hk
  | _ => cases hk

/-- An error of `choose` is true, if `old` is the entry of an earlier member with this name. -/
theorem choose_holds (hn : d.IsValue n) {ms : Array (d.Node × d.Node)} (hms : n.allMembers? = .ok ms)
    (hs : ∀ m ∈ ms, ∃ us, m.1.SaysString us) {name : String}
    {old j : Nat} (hj : j < ms.size) (ho : old ≠ 0 → ∃ i, ∃ h : i < j, ms[i].1.isString name = true)
    (hk : ms[j].1.isString name = true) (he : ms[j].1.choose old ms[j].2 = .error e) : e.Holds := by
  have str : ∀ {i} (hi : i < ms.size), ms[i].1.isString name = true → ms[i].1.str? = .ok name := by
    intro i hi h
    obtain ⟨us, hu⟩ := hs _ (Array.getElem_mem hi)
    rw [hu.str?, hu.isString.1 h]
  unfold choose at he
  split at he
  · cases he
  · next h0 =>
    obtain ⟨i, hi, h1⟩ := ho h0
    split at he
    · cases he
    · next hr =>
      have he : ms[j].1.fail (.repeatedName ((ms[j].1.str?).toOption.getD "")) = (.error e : Except d.Error Nat) := he
      rw [str hj hk] at he
      cases he
      refine ⟨⟨by simp [hr], n, ms, hms, i, j, hi, hj, rfl, str _ h1, str hj hk⟩, ?_⟩
      exact hn.name hms (Array.getElem_mem hj)
    · cases he

theorem Says.names {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) {ns : Array (d.Node × d.Node)}
    (hn : n.allMembers? = .ok ns) : ∀ m ∈ ns, ∃ us, m.1.SaysString us := by
  obtain ⟨_, e, h1, h2⟩ := h.allMembers?
  rw [hn] at e; cases e
  intro m hm
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hm
  exact ⟨_, (h2 j hj (by omega)).1⟩

theorem Says.get?_holds (h : n.Says c) (hn : d.IsValue n) {name : String} (he : n.get? name = .error e) :
    e.Holds := by
  unfold Node.get? at he
  have he : (n.foldMembers (fun old k v => if k.isString name then choose old k v else .ok old) 0) = .error e := by
    simp only [bind, Except.bind] at he
    split at he
    · next h => cases he; exact h
    · cases he
  by_cases hk : n.code = kObject
  · obtain ⟨cs, rfl⟩ := h.isObject hk
    obtain ⟨ms, hms, _, _⟩ := h.allMembers?
    rw [foldMembers_all hms] at he
    have key : ∀ (l : List (d.Node × d.Node)) (j old : Nat), ms.toList.drop j = l →
        (old ≠ 0 → ∃ i, ∃ (h : i < j) (h' : i < ms.size), ms[i].1.isString name = true) →
        l.foldlM (fun old m => if m.1.isString name then choose old m.1 m.2 else .ok old) old = .error e → e.Holds := by
      intro l
      induction l with
      | nil => intro j old _ _ h; cases h
      | cons m l ih =>
        intro j old hl ho h
        have hj : j < ms.size := by
          have := congrArg List.length hl
          simp only [List.length_drop, List.length_cons, Array.length_toList] at this; omega
        rw [List.drop_eq_getElem_cons (by simpa using hj)] at hl
        obtain ⟨hm, hl'⟩ := List.cons.inj hl
        rw [Array.getElem_toList] at hm
        subst hm
        rw [List.foldlM_cons] at h
        split at h
        · next hm =>
          cases hc : ms[j].1.choose old ms[j].2 with
          | error e' =>
            rw [hc] at h; cases h
            exact choose_holds hn hms (h.names hms) hj (fun h0 => by obtain ⟨i, h1, _, h2⟩ := ho h0; exact ⟨i, h1, h2⟩) hm hc
          | ok p => rw [hc] at h; exact ih (j + 1) p hl' (fun _ => ⟨j, by omega, hj, hm⟩) h
        · exact ih (j + 1) old hl' (fun h0 => by obtain ⟨i, h1, h2⟩ := ho h0; exact ⟨i, by omega, h2⟩) h
    exact key _ 0 0 rfl (fun h0 => absurd rfl h0) he
  · exact h.foldMembers_wrongType hn hk he

/-- If `get?` finds no member, the error `missingField` is true. -/
theorem Says.missing_holds (h : n.Says c) (hn : d.IsValue n) {name : String} (hg : n.get? name = .ok none) :
    Error.Holds (d := d) ⟨n, .missingField name⟩ := by
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.get?, Node.foldMembers, ite_eq_right hk] at hg; cases hg
  obtain ⟨cs, rfl⟩ := h.isObject hk
  have ha := h.get? name
  rw [hg] at ha
  refine ⟨⟨cs, h, ?_⟩, hn.contains⟩
  have := Doc.Answers.none ha
  simp only [Doc.step, Doc.select] at this
  generalize d.named name cs = l at this
  cases l with
  | nil => rfl
  | cons x l => split at this <;> first | simp at this | (split at this <;> simp at this)

/-! ## Trees -/

private theorem nodup_of_map {l : List (List Char)} (h : (l.map (Sum.inl (β := Array UInt16))).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

theorem Says.toJson_holds (h : n.Says c) (he : n.toJson = .error e) : e.Holds := by
  have ht : TreeError d e := by
    rcases h.toJson_cases with ⟨_, _, _, h1, _⟩ | ⟨_, e', h1, h2⟩
    · rw [he] at h1; cases h1
    · rw [he] at h1; cases h1; exact h2
  -- every entry is that of a node of the document
  have node : ∀ {p}, p < d.packed.size → ∃ k, d.Contains k (Internal.node d p) := by
    intro p hs
    obtain ⟨c, hc⟩ := d.exists_root_says
    obtain ⟨h1, h2⟩ := contains_entry hc
    exact ⟨_, h2 p (by omega)⟩
  cases ht with
  | @lone T p us hT h hn =>
    have hs : p < d.packed.size := by
      apply Classical.byContradiction; intro hs
      have := h.kind
      rw [Doc.index, ← kindAt_eq, kindAt, entryAt_ge hs] at this; cases this
    have hu : (Internal.node d p).SaysString us := ⟨T, hT, h⟩
    obtain ⟨h1, h2⟩ := stringOf_eq_none.1 (by rw [stringOf_eq, hn]; rfl : d.stringOf us = none)
    exact ⟨⟨h1, us, hu, h2⟩, node hs⟩
  | @repeated T p ms ks hT h ho hk hn =>
    have hs := (h.after 0).2
    obtain ⟨k, hc⟩ := node hs
    have hsays : Node.Says (d := d) (Internal.node d p) (.object ms) := ⟨T, hT, h⟩
    obtain ⟨ns, hns, hsz, hns'⟩ := hsays.allMembers?
    obtain ⟨es, hl, he⟩ := h
    obtain ⟨k₁, r, rfl, hr⟩ := he.object_inv
    have h1 := (container_eq (t := d.packed) ⟨_, hl, he⟩ (.inr rfl) hl).1
    have hl : r <+: d.index.toList.drop (2 * (p + 1)) := prefix_tail (l := [k₁, _]) hl
    have keys : ms.map (fun m => nameKey d.replaces m.1) = ks.map .inl := by
      have : ∀ {ms : List (List UInt16 × Content)} {ks : List (List Char)},
          ms.map (fun m => charsOf d.replaces m.1) = ks.map some → ms.map (fun m => nameKey d.replaces m.1) = ks.map .inl := by
        intro ms
        induction ms with
        | nil => intro ks h; cases ks with | nil => rfl | cons => cases h
        | cons m ms ih =>
          intro ks h
          cases ks with
          | nil => cases h
          | cons k ks =>
            obtain ⟨h1, h2⟩ := List.cons.inj h
            have h1 : charsOf d.replaces m.1 = some k := h1
            rw [List.map_cons, ih h2, nameKey, h1]; rfl
      exact this hk
    cases hq : repeatedName? d.bytes d.replaces d.packed (p + 1) (stopAt d.packed p) {} with
    | none =>
      have := ((repeatedName?_eq_none d.small hT hr hl (by omega)).1 hq).1
      rw [keys] at this
      exact absurd (nodup_of_map this) hn
    | some q =>
      obtain ⟨j, h2, ⟨x, h3, h4⟩, _⟩ := repeatedName?_first d.small hT hr hl (by omega) hq
      have h4 : ∃ i, i < j ∧ (ks.map Sum.inl)[i]? = some x := by
        rcases h4 with h4 | h4
        · cases x <;> simp [Seen] at h4
        · rwa [keys] at h4
      obtain ⟨i, hij, h4⟩ := h4
      rw [keys] at h3
      rw [List.getElem?_map] at h3 h4
      obtain ⟨s, hs3, rfl⟩ := Option.map_eq_some_iff.1 h3
      obtain ⟨s', hs4, e4⟩ := Option.map_eq_some_iff.1 h4
      cases e4
      have hlen : ks.length = ms.length := by simpa using (congrArg List.length hk).symm
      obtain ⟨hj, hs3⟩ := List.getElem?_eq_some_iff.1 hs3
      obtain ⟨hi, hs4⟩ := List.getElem?_eq_some_iff.1 hs4
      have str : ∀ {i} (hi : i < ks.length), ks[i] = s → (ns[i]'(by omega)).1.str? = .ok (String.ofList s) := by
        intro i hi hs
        have e : charsOf d.replaces (ms[i]'(by omega)).1 = some s := by
          have := congrArg (·[i]?) hk
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < ms.length by omega),
            Option.map_some, Option.some.injEq] at this
          rw [this, hs]
        rw [(hns' i (by omega) (by omega)).1.str?, stringOf_eq, e]; rfl
      have hnode : (Internal.node d q) = (ns[j]'(by omega)).1 := by
        obtain ⟨_, rfl⟩ := allMembers?_code hns
        obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h2
        simp only [List.getElem_toArray, List.getElem_map]
        exact congrArg (Internal.node d) h6.symm
      have err : repeatedError d p (stopAt d.packed p) = ⟨(ns[j]'(by omega)).1, .repeatedName (String.ofList s)⟩ := by
        unfold repeatedError
        rw [hq]
        simp only [Option.getD_some]
        rw [hnode, str hj hs3]; rfl
      rw [err]
      exact ⟨⟨ho, Internal.node d p, ns, hns, i, j, hij, by omega, rfl, str hi hs4, str hj hs3⟩, _, hc.name hns (Array.getElem_mem _)⟩

end Doc.Node

/-! ## The types of the library -/

instance {b : Nat} : FromJsonErrorsBelow b Bool where read_error {_ _ _} h _ hn {_} he := h.bool?_holds hn he
instance {b : Nat} : FromJsonErrorsBelow b String where read_error {_ _ _} h _ hn {_} he := h.str?_holds hn he
instance {b : Nat} : FromJsonErrorsBelow b JsonNumber where read_error {_ _ _} h _ hn {_} he := h.num?_holds hn he
instance {b : Nat} : FromJsonErrorsBelow b Int where read_error {_ _ _} h _ hn {_} he := h.int?_holds hn he
instance {b : Nat} : FromJsonErrorsBelow b Nat where read_error {_ _ _} h _ hn {_} he := h.nat?_holds hn he
instance {b : Nat} : FromJsonErrorsBelow b Json where read_error {_ _ _} h _ _ {_} he := h.toJson_holds he

instance {b : Nat} : FromJsonErrorsBelow b Float where
  read_error {d n c} h _ hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · cases he
    · next e' hx =>
      split at he
      · cases he
      · cases he
        unfold Doc.Node.float? at hx
        split at hx
        · cases hx
        · next hx' => cases hx; exact h.num?_holds hn hx'

/-- The errors of the readers of `UInt64` and `USize`. -/
theorem Doc.Node.Says.natOrDigits?_holds {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hn : d.IsValue n) {α : Type}
    {bits : Nat} (hb : 0 < bits) {type : String} (ht : type ∈ integerTypes ∧ type ∈ typesInStrings) {conv : JsonNumber → Option α}
    {f : Nat → α} {g : α → Nat} (hc : ∀ {y x}, conv y = some x ↔ y.decimal.toRat = g x) (hf : ∀ k, k < 2 ^ bits → g (f k) = k)
    (hr : ∀ i, InRange type i → 0 ≤ i ∧ i < 2 ^ bits) {e : d.Error}
    (he : n.natOrDigits? bits type conv f = .error e) : e.Holds := by
  unfold Doc.Node.natOrDigits? at he
  split at he
  · cases he
  · next hx =>
    cases he
    refine ⟨?_, hn.contains⟩
    by_cases hk : n.code = kNumber
    · obtain ⟨y, hy⟩ : ∃ y, n.num? = .ok y := ⟨_, ite_eq_left hk⟩
      cases h.num?_ok.1 hy
      by_cases hp : d.options.integers = .whole ∨ Internal.plainAt d.bytes n.start.toUSize n.endOf.toUSize = true
      · have e : n.notNat type = .outOfRange type := by unfold Doc.Node.notNat; rw [ite_eq_left hk, ite_eq_left hp]
        rw [e]
        have hy' : n.intNum? type = .ok y := by
          unfold Doc.Node.intNum?; rw [ite_eq_left hk, ite_eq_left hp]; unfold Doc.Node.num? at hy; rw [ite_eq_left hk] at hy; exact hy
        rw [hy'] at hx
        refine .inl ⟨ht.1, _, h, ?_⟩
        rintro ⟨i, hi, h2⟩
        have hi' := toNat_bits (hr i h2).1 (hr i h2).2
        have := hc (y := y) (x := f i.toNat) |>.2 (by rw [hi, hf _ hi'.1, ← Rat.intCast_natCast, hi'.2])
        simp only [this] at hx
        cases hx
      · have e : n.notNat type = .notPlainInteger type := by unfold Doc.Node.notNat; rw [ite_eq_left hk, ite_eq_right hp]
        rw [e]
        exact ⟨fun hw => hp (.inl hw), ht.1, _, h, fun hw => hp (.inr (h.plainAt.1.2 hw))⟩
    · have hw : n.num? = n.wrongType "number" := ite_eq_right hk
      have hi : n.intNum? type = n.wrongType "number" := by unfold Doc.Node.intNum?; rw [ite_eq_right hk]
      rw [hi] at hx
      by_cases hs : d.options.digitStrings = true ∧ n.numeral?.isSome
      · have e : n.notNat type = .outOfRange type := by unfold Doc.Node.notNat; rw [ite_eq_right hk, ite_eq_left hs]
        rw [e]
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 hs.2
        obtain ⟨us, k, rfl, h1, rfl⟩ := h.numeral?.1 hs'
        refine .inr ⟨ht.2, us, k, h, h1, fun h2 => ?_⟩
        simp only [Doc.Node.wrongType, Doc.Node.fail, ite_eq_left hs.1] at hx
        cases ((h.natInString? hb).2 ⟨us, k, rfl, h1, by exact_mod_cast (hr _ h2).2, rfl⟩).symm.trans hx
      · have e : n.notNat type = .wrongType "number" n.kind := by unfold Doc.Node.notNat; rw [ite_eq_right hk, ite_eq_right hs]
        rw [e]
        exact (h.num?_holds hn (e := ⟨n, .wrongType "number" n.kind⟩) hw).isTrue

instance {b : Nat} : FromJsonErrorsBelow b UInt64 where
  read_error {_ _ _} h _ hn {_} he := h.natOrDigits?_holds hn (by decide) (by simp [integerTypes, typesInStrings])
    JsonNumber.toUInt64?_eq (fun _ h => UInt64.toNat_ofNat_of_lt' h) (by simp [InRange]) he

instance {b : Nat} : FromJsonErrorsBelow b Int64 where
  read_error {d n c} h _ hn {e} he := by
    rw [read_int64] at he
    split at he
    · next y hy =>
      split at he
      · cases he
      · next hx =>
        cases he
        cases (h.intNum?_ok.1 hy).1
        refine ⟨.inl ⟨by simp [integerTypes], _, h, ?_⟩, hn.contains⟩
        rintro ⟨i, hi, hr⟩
        have hr : -2 ^ 63 ≤ i ∧ i < 2 ^ 63 := by simpa [InRange] using hr
        rw [JsonNumber.toInt64?_eq (u := .ofInt i) |>.2 (by rw [hi, Int64.toInt_ofInt_of_le hr.1 hr.2])] at hx
        cases hx
    · next hx => cases he; exact h.intNum?_holds hn (by simp [integerTypes]) hx

/-- An integer that `intOfBits?` refuses is not in the range of the type. -/
theorem Doc.Node.Says.intOfBits?_holds {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hn : d.IsValue n)
    {α : Type} {bits : Nat} {signed : Bool} {type : String} {f : Int → α} (ht : type ∈ integerTypes)
    (hr : ∀ i, InRange type i → (if signed then -2 ^ bits else 0) ≤ i ∧ i < 2 ^ bits) {e : d.Error}
    (he : (n.intOfBits? bits signed type).map f = .error e) : e.Holds := by
  cases hi : n.intOfBits? bits signed type with
  | ok i => rw [hi] at he; cases he
  | error e' =>
    rw [hi] at he; cases he
    have key := fun i => (h.intOfBits? (bits := bits) (signed := signed) (type := type) (i := i)).2
    rw [hi] at key
    unfold Doc.Node.intOfBits? at hi
    split at hi
    · next hx => cases hi; exact h.intNum?_holds hn ht hx
    · next y hy =>
      obtain ⟨e1, hw⟩ := h.intNum?_ok.1 hy
      cases e1
      have hx : n.fail (α := Int) (.outOfRange type) = .error e := by
        split at hi
        · split at hi
          · cases hi
          · exact hi
        · exact hi
      cases hx
      exact ⟨.inl ⟨ht, _, h, fun ⟨i, h1, h2⟩ => nomatch key i ⟨⟨_, rfl, h1, hr i h2⟩, hw⟩⟩, hn.contains⟩

instance {b : Nat} : FromJsonErrorsBelow b UInt8 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) (natOfBits?_map.symm.trans he)
instance {b : Nat} : FromJsonErrorsBelow b UInt16 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) (natOfBits?_map.symm.trans he)
instance {b : Nat} : FromJsonErrorsBelow b UInt32 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) (natOfBits?_map.symm.trans he)
instance {b : Nat} : FromJsonErrorsBelow b USize where
  read_error {_ _ _} h _ hn {_} he := h.natOrDigits?_holds hn System.Platform.numBits_pos (by simp [integerTypes, typesInStrings])
    JsonNumber.toUSize?_eq (fun _ h => USize.toNat_ofNat_of_lt' h) (by simp [InRange]) he
instance {b : Nat} : FromJsonErrorsBelow b Int8 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) he
instance {b : Nat} : FromJsonErrorsBelow b Int16 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) he
instance {b : Nat} : FromJsonErrorsBelow b Int32 where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) he
instance {b : Nat} : FromJsonErrorsBelow b ISize where
  read_error {_ _ _} h _ hn {_} he := h.intOfBits?_holds hn (by simp [integerTypes]) (by simp [InRange]) he

instance {b : Nat} : FromJsonErrorsBelow b Unit where
  read_error {d n c} h _ hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · next ms hms =>
      split at he
      · next h0 =>
        cases he
        have hm : ms[0] ∈ ms := Array.getElem_mem h0
        obtain ⟨cs, rfl⟩ := h.isObject (Doc.Node.allMembers?_code hms).1
        obtain ⟨ns, hns, h1, h2⟩ := h.allMembers?
        cases hns.symm.trans hms
        have hs := (h2 0 h0 (by omega)).1
        exact ⟨⟨⟨_, hs, Doc.Node.name_shown hs⟩, n, ms, hms, _, hm, rfl⟩, hn.name hms hm⟩
      · cases he
    · next e' hx =>
      cases he
      refine h.foldMembers_wrongType hn (fun hk => ?_) hx
      obtain ⟨cs, rfl⟩ := h.isObject hk
      obtain ⟨_, hns, _⟩ := h.allMembers?
      rw [hns] at hx; cases hx

instance {b : Nat} {α : Type} [FromJson α] [FromJsonErrorsBelow b α] : FromJsonErrorsBelow b (Array α) where
  read_error {d n c} h hb hn {e} he := by
    have he : n.readArray α = .error e := he
    rw [Doc.Node.readArray_eq] at he
    refine h.foldElems_holds hn (fun hm hi hm' he => ?_) he
    unfold pushRead at he
    split at he
    · cases he
    · next hr => cases he; exact FromJsonErrorsBelow.read_error hm (by omega : _ < b) hm' hr

instance {b : Nat} {α : Type} [FromJson α] [FromJsonErrorsBelow b α] : FromJsonErrorsBelow b (List α) where
  read_error {d n c} h hb hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · cases he
    · next hr => cases he; exact FromJsonErrorsBelow.read_error (α := Array α) h hb hn hr

instance {b : Nat} {α : Type} [FromJson α] [FromJsonErrorsBelow b α] : FromJsonErrorsBelow b (Option α) where
  read_error {d n c} h hb hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · cases he
    · split at he
      · cases he
      · next hr => cases he; exact FromJsonErrorsBelow.read_error h hb hn hr

instance {b : Nat} {α : Type} [FromJson α] [FromJsonErrorsBelow b α] : FromJsonErrorsBelow b (Internal.OptionField α) where
  read_error {d n c} h hb hn {e} he := by
    have he : (match FromJson.read (α := α) n with | .ok x => .ok (some x) | .error e => .error e) = Except.error e := he
    split at he
    · cases he
    · next hr => cases he; exact FromJsonErrorsBelow.read_error h hb hn hr

instance {b : Nat} {α β : Type} [FromJson α] [FromJson β] [FromJsonErrorsBelow b α] [FromJsonErrorsBelow b β] :
    FromJsonErrorsBelow b (α × β) where
  read_error {d n c} h hb hn {e} he := by
    simp only [FromJson.read] at he
    split at he
    · next hk =>
      obtain ⟨cs, rfl⟩ : ∃ cs, c = .array cs := by
        rw [h.code] at hk
        cases c with
        | array cs => exact ⟨cs, rfl⟩
        | bool b => cases b <;> cases hk
        | _ => cases hk
      obtain ⟨h1, h2⟩ := h.pair
      obtain ⟨ns, hns, hsz, _⟩ := h.elems?
      split at he
      · next h3 =>
        match cs, h1.1 h3 with
        | [c₁, c₂], _ =>
          obtain ⟨h4, h5⟩ := h2 _ _ rfl
          have h6 := h.rest_lt (m := Internal.node d (n.slot + 1))
              (show n.slot < (Internal.node d (n.slot + 1)).slot by rw [node_slot]; omega)
          have h7 := h.rest_lt (m := Internal.node d (after d.packed (n.slot + 1)))
              (show n.slot < (Internal.node d (after d.packed (n.slot + 1))).slot by
            rw [node_slot, h4.next]; omega)
          have mem : ∀ {p}, p ∈ starts d.packed (n.slot + 1) n.stopSlot → d.IsValue (Internal.node d p) := by
            intro p hp
            refine hn.element hns ?_
            obtain ⟨_, rfl⟩ := Doc.Node.elems?_code hns
            exact List.mem_toArray.2 (List.mem_map.2 ⟨p, hp, rfl⟩)
          have size : ∀ {p : Nat} {c : Content}, Doc.Node.Says (d := d) (Internal.node d p) c → p < d.packed.size ∧ p < after d.packed
              p := by
            rintro p c ⟨T, _, h⟩
            have := h.after 0
            have h8 : 0 < (nodesOf 0 c).length := by cases c <;> simp [nodesOf]
            have h9 : after d.packed p = p + _ := this.1
            exact ⟨this.2, by omega⟩
          have s1 := size h4
          have s2 := size h5
          have e1 : starts d.packed (n.slot + 1) n.stopSlot = (n.slot + 1) :: starts d.packed (after d.packed (n.slot + 1)) n.stopSlot := by
            rw [starts, ite_eq_left h3.1, dite_eq_left ⟨s1.2, s1.1⟩]
          have e2 : after d.packed (n.slot + 1) ∈ starts d.packed (after d.packed (n.slot + 1)) n.stopSlot := by
            rw [starts, ite_eq_left h3.2.1, dite_eq_left ⟨s2.2, s2.1⟩]; simp
          split at he
          · split at he
            · cases he
            · next hr =>
              cases he
              exact FromJsonErrorsBelow.read_error h5 (by omega : _ < b) (mem (by rw [e1]; exact List.mem_cons_of_mem _ e2)) hr
          · next hr => cases he; exact FromJsonErrorsBelow.read_error h4 (by omega : _ < b) (mem (by rw [e1]; simp)) hr
      · next h3 =>
        rw [hns] at he
        cases he
        refine ⟨⟨cs, h, hsz.symm, fun h => h3 (h1.2 (by omega))⟩, hn.contains⟩
    · next hk => exact Doc.Node.wrongType_holds hn (h.not_named hk (by simp)) he

/-! ## From a text -/

/-- **What a decoding error means.** It is the error of a node of the document that the text gives: its kind is true of this
node, and its path and position are those of the node (`Doc.Error.locate`; see `Doc.Contains.leads`,
`Doc.Leads.locate_value`, `Doc.Leads.locate_name` and `Doc.Contains.stands`). -/
theorem fromBytes?_error {α : Type} [FromJson α] [FromJsonErrors α] {a : ByteArray} {o : ReadOptions}
    {e : DecodeError} (h : fromBytes? α a o = .error (.decode e)) :
    ∃ (d : Doc) (e' : d.Error), Doc.parseBytes a o = .ok d ∧ e = e'.locate ∧ e'.Holds := by
  unfold fromBytes? at h
  split at h
  · cases h
  · next d hd =>
    split at h
    · cases h
    · next e' he =>
      cases h
      obtain ⟨c, hc⟩ := d.exists_root_says
      exact ⟨d, e', hd, rfl, FromJsonErrors.read_error hc .root he⟩

end JsonLib
