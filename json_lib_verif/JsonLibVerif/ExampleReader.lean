/-
# Example: readers written by hand and derived, with proofs

`Server` has a required field, a field with a default, and an `Option`. Its reader is written by hand and asks for each
field by itself; the proofs are one step per field. `FastServer`, the same data, has a derived reader, which goes through the
members once, and derived proofs. The same data are right for both. Then: what deriving generates for inductive types. At the
end: what is right for some objects, with a name missing or repeated. The readers are run on such texts in `Examples.lean`.
-/
module

public import JsonLibVerif.Deriving

public section

namespace JsonLib.ExampleReader

open JsonSpec Doc.Node Doc.Decode

structure Server where
  host : String
  port : Nat := 80
  note : Option String
  deriving DecidableEq

/-- What is right for a `Server`: the conjunction over its fields. -/
@[expose] def Server.Right (o : ReadOptions) (c : Content) (s : Server) : Prop :=
  MeansField o c "host" absent s.host ∧ MeansField o c "port" (some 80) s.port ∧ MeansField o c "note" absent s.note

/-! ## Each field by itself -/

instance : FromJson Server where
  read n := do
    return {
      host := ← n.field String "host"
      port := ← n.field Nat "port" (some 80)
      note := ← n.field (Option String) "note" }

instance : JsonMeans Server := ⟨Server.Right, none⟩

instance {b : Nat} : FromJsonSpecBelow b Server where
  reads_ok {_ _ _} h _ {_} hx := by
    obtain ⟨_, h1, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h2, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h3, hx⟩ := bind_ok.1 hx
    cases pure_ok.1 hx
    exact ⟨h.field_ok h1, h.field_ok h2, h.field_ok h3⟩
  reads_exists {_ _ _} h _ hp := by
    rintro ⟨s, h1, h2, h3⟩
    obtain ⟨_, h1⟩ := h.field_exists (default? := none) hp h1
    obtain ⟨_, h2⟩ := h.field_exists (default? := some 80) hp h2
    obtain ⟨_, h3⟩ := h.field_exists (default? := none) hp h3
    exact ⟨_, bind_ok.2 ⟨_, h1, bind_ok.2 ⟨_, h2, bind_ok.2 ⟨_, h3, pure_ok.2 rfl⟩⟩⟩⟩

instance {b : Nat} : FromJsonErrorsBelow b Server where
  read_error {_ _ _} h _ hn {_} he := by
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.field_holds hn he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.field_holds hn he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.field_holds hn he
    exact (pure_error.1 he).elim

/-! ## Derived

In a section with `@[expose]` other modules, too, can unfold what is generated. -/

@[expose] section

/-- The same data, for the derived reader. By default a derived reader refuses unknown members and reads a member of an `Option`
field as the type inside; the two attributes give it the behaviour of the reader written by hand. -/
@[json_allow_unknown, json_null_as_none] structure FastServer extends Server
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- The definition that `FromJsonSpec` generates for a structure. -/
theorem fastServer_right {o : ReadOptions} {c : Content} {s : FastServer} :
    FastServer.Right o c s =
      (MeansField o c "host" absent s.host ∧ MeansField o c "port" (some 80) s.port ∧
        MeansField o c "note" absent s.note) := rfl

/-- The same data are right for the two readers. -/
theorem fastServer_iff {o : ReadOptions} {c : Content} {s : FastServer} :
    Means o c s ↔ Means o c s.toServer := Iff.rfl

inductive Shape where
  | empty
  | circle (radius : Nat) (label : Option String)
  | square : Nat → Shape
  | box : Nat → Nat → Shape
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- The definition that `FromJsonSpec` generates for an inductive type: `"empty"`, `{"circle": {"radius": 1, "label": "a"}}`,
`{"square": 1}`, `{"box": [1, 2]}`. -/
theorem shape_right {o : ReadOptions} {c : Content} {s : Shape} :
    Shape.Right o c s = match s with
      | .empty => Means o c "empty"
      | .circle r l => ∃ c', o.Tagged c "circle" c' ∧ o.Only c' #["radius", "label"] ∧ MeansField o c' "radius" absent r ∧
          MeansField (α := Internal.OptionField String) o c' "label" absent l
      | .square a => ∃ c', o.Tagged c "square" c' ∧ Means o c' a
      | .box a b => ∃ c', o.Tagged c "box" c' ∧ MeansItem o c' 2 0 a ∧ MeansItem o c' 2 1 b := rfl

inductive Tree where
  | leaf
  | node (value : Nat) (children : List Tree)
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- What is right for a recursive type satisfies this equation; it is defined as the least relation that does. -/
theorem tree_right {o : ReadOptions} {c : Content} {t : Tree} :
    Tree.Right o c t = match t with
      | .leaf => Means o c "leaf"
      | .node v ts => ∃ c', o.Tagged c "node" c' ∧ o.Only c' #["value", "children"] ∧ MeansField o c' "value" absent v ∧
          MeansField o c' "children" absent ts := by
  rw [Tree.Right.eq_def]

end

/-! ## What is right, on examples -/

/-- The content of the string `s`, of the number `k`, and a member. -/
@[expose] def str (s : String) : Content := .string (utf16String s.toList)
@[expose] def num (k : Nat) (h : (k : Int) % 10 ≠ 0 ∨ (k : Int) = 0 ∧ (0 : Int) = 0 := by decide) : Content :=
  .number ⟨k, 0, h⟩
@[expose] def mem (s : String) (c : Content) : List UInt16 × Content := (utf16String s.toList, c)

/-- The string for the code units of `s` is `s`, with all options. -/
theorem text_utf16 (o : ReadOptions) (s : String) : o.text (utf16String s.toList) = some s := by
  unfold ReadOptions.text
  rw [characters_utf16String]
  split
  · simp [Function.comp_def]
  · have h (l : List Char) : (l.map some).mapM id = some l := by
      induction l with
      | nil => rfl
      | cons c l ih => simp [ih]
    rw [h]; simp

/-! The members with a given name, computed. -/

theorem named_nil (o : ReadOptions) (name : String) : o.named name [] = [] := rfl

theorem named_mem (o : ReadOptions) (name s : String) (c : Content) (ms : List (List UInt16 × Content)) :
    o.named name (mem s c :: ms) = if s = name then c :: o.named name ms else o.named name ms := by
  unfold ReadOptions.named mem
  rw [List.filter_cons, text_utf16]
  by_cases h : s = name <;> simp [h]

/-- For the content of a string only this string is right, for that of a number only this number. -/
theorem means_str {o : ReadOptions} {s x : String} : Means o (str s) x ↔ x = s := by
  show (∃ us, str s = .string us ∧ o.text us = some x) ↔ _
  simp [str, text_utf16, eq_comm]

theorem means_num {o : ReadOptions} {k x : Nat} {h} : Means o (num k h) x ↔ x = k := by
  show (∃ y, num k h = .number y ∧ y.toRat = x ∧ (o.integers = .whole → JsonNumber.Allows o.maxZeros y.exponent.toNat)) ↔ _
  simp only [num, Content.number.injEq, exists_eq_left']
  simp [Decimal.toRat, JsonNumber.Allows, eq_comm]
  norm_cast

/-- `{"host": "a", "x": null}`: the port has its default, the note is `none`, and the member `x` plays no role. -/
theorem port_absent (o : ReadOptions) (s : Server) :
    Server.Right o (.object [mem "host" (str "a"), mem "x" .null]) s ↔ s = ⟨"a", 80, none⟩ := by
  obtain ⟨r, l, _, _⟩ := o
  cases s; cases r <;>
    simp [Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, eq_comm]

/-- `{"port": 81}`: nothing is right, as the host is required. -/
theorem missing (o : ReadOptions) (s : Server) : ¬ Server.Right o (.object [mem "port" (num 81)]) s := by
  obtain ⟨r, l, _, _⟩ := o
  cases r <;> simp [Server.Right, MeansField, ReadOptions.member, named_mem, named_nil]

/-- `{"port": 81, "host": "a", "port": 82}`. -/
@[expose] def twice : Content := .object [mem "port" (num 81), mem "host" (str "a"), mem "port" (num 82)]

/-- With `keepLast` the last port counts, -/
theorem twice_last (s : Server) : Server.Right {} twice s ↔ s = ⟨"a", 82, none⟩ := by
  cases s
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, means_num,
    eq_comm (a := none)]

/-- with `keepFirst` the first, -/
theorem twice_first (s : Server) :
    Server.Right { repeatedNames := .keepFirst } twice s ↔ s = ⟨"a", 81, none⟩ := by
  cases s
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, means_num,
    eq_comm (a := none)]

/-- and with `keepAll` nothing is right. -/
theorem twice_all (s : Server) : ¬ Server.Right { repeatedNames := .keepAll } twice s := by
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil]

end JsonLib.ExampleReader
