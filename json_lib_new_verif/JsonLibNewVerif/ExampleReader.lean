/-
# Example: readers for a structure, with proofs

`Server` has a required field, a field with a default, and an `Option`. Its reader asks for each field by itself; that of
`FastServer`, the same data, goes through the members once, as deriving is to do. Both have the same `Means`, and for
each the proofs are one step per field. At the end: what is right for some objects, with a name missing or repeated. The
readers are run on such texts in `Examples.lean`.
-/
module

public import JsonLibNewVerif.Fields

public section

namespace JsonLib.ExampleReader

open JsonSpec Doc.Node Doc.Decode

structure Server where
  host : String
  port : Nat := 80
  note : Option String
  deriving DecidableEq

/-- What is right for a `Server`: the conjunction over its fields. -/
@[expose] def Server.Right (o : ReadOptions) (z : Option Nat) (c : Content) (s : Server) : Prop :=
  MeansField o z c "host" none s.host ∧ MeansField o z c "port" (some 80) s.port ∧ MeansField o z c "note" (some none) s.note

/-! ## Each field by itself -/

instance : FromJson Server where
  read n := do
    return {
      host := ← n.field String "host"
      port := ← n.fieldOr Nat "port" (some 80)
      note := ← n.field (Option String) "note" }

instance : FromJsonSpec Server where
  Means := Server.Right
  reads_ok {_ _ _} h {_ _} hx := by
    obtain ⟨_, h1, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h2, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h3, hx⟩ := bind_ok.1 hx
    cases pure_ok.1 hx
    exact ⟨h.field_ok h1, h.fieldOr_ok h2, h.field_ok h3⟩
  reads_exists {_ _ _} h {_} := by
    rintro ⟨s, h1, h2, h3⟩
    obtain ⟨_, h1⟩ := h.field_exists h1
    obtain ⟨_, h2⟩ := h.fieldOr_exists h2
    obtain ⟨_, h3⟩ := h.field_exists h3
    exact ⟨_, bind_ok.2 ⟨_, h1, bind_ok.2 ⟨_, h2, bind_ok.2 ⟨_, h3, pure_ok.2 rfl⟩⟩⟩⟩

instance : FromJsonErrors Server where
  read_error {_ _ _} h hn {_ _} he := by
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.field_holds hn he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.fieldOr_holds hn he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.field_holds hn he
    exact (pure_error.1 he).elim

/-! ## One pass -/

/-- The same data, for the second reader. -/
structure FastServer extends Server

/-- The entries of the values of the fields, 0 for those not found. -/
structure Found where
  host : Nat := 0
  port : Nat := 0
  note : Nat := 0

/-- What the pass does with one member. -/
@[expose] def step {d : Doc} (s : Found) (k v : d.Node) : Except d.Error Found := do
  if k.is "host" then return { s with host := ← k.choose s.host v }
  else if k.is "port" then return { s with port := ← k.choose s.port v }
  else if k.is "note" then return { s with note := ← k.choose s.note v }
  else return s

/-- The names of the fields, each with its place in `Found`. -/
@[expose] def fields : List (String × (Found → Nat)) := [("host", (·.host)), ("port", (·.port)), ("note", (·.note))]

instance : FromJson FastServer where
  read n := do
    let s ← n.foldMembers step {}
    return {
      host := ← n.fieldAt String "host" s.host
      port := ← n.fieldAt Nat "port" s.port (some 80)
      note := ← n.fieldAt (Option String) "note" s.note }

/-- For a member with the name of a field, `step` changes the entry of this field as `choose` says, and no other. -/
theorem slots {d : Doc} : Slots fields (step (d := d)) where
  ok {s s' k v} one h p hp := by
    have h1 := one "host" "port"; have h2 := one "host" "note"; have h3 := one "port" "note"
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [step, bind, Except.bind, pure, Except.pure] at h
    rcases hp with rfl | rfl | rfl <;> simp only [pick] <;> grind
  error {s k v e} h := by
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, pick]
    simp only [step, bind, Except.bind, pure, Except.pure] at h
    grind

/-- At the start no field is found. -/
theorem start : ∀ p ∈ fields, p.2 {} = 0 := by simp [fields]

/-- After the pass, the entries are those of the members that `get?` gives. -/
theorem found {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {s : Found} (hs : n.foldMembers step {} = .ok s) :
    n.get? "host" = .ok (ofEntry d s.host) ∧ n.get? "port" = .ok (ofEntry d s.port) ∧
      n.get? "note" = .ok (ofEntry d s.note) := by
  simpa [fields] using slots.get? h start hs

instance : FromJsonSpec FastServer where
  Means o z c s := s.toServer.Right o z c
  reads_ok {_ _ _} h {_ _} hx := by
    obtain ⟨_, h0, hx⟩ := bind_ok.1 hx
    obtain ⟨g1, g2, g3⟩ := found h h0
    obtain ⟨_, h1, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h2, hx⟩ := bind_ok.1 hx
    obtain ⟨_, h3, hx⟩ := bind_ok.1 hx
    cases pure_ok.1 hx
    exact ⟨h.fieldAt_ok g1 h1, h.fieldAt_ok g2 h2, h.fieldAt_ok g3 h3⟩
  reads_exists {_ _ _} h {_} := by
    rintro ⟨s, h1, h2, h3⟩
    obtain ⟨_, rfl⟩ := h1.isObject
    obtain ⟨_, h0⟩ := slots.exists_ok h start
      (by simpa [fields] using ⟨h.get?_of_means h1, h.get?_of_means h2, h.get?_of_means h3⟩)
    obtain ⟨g1, g2, g3⟩ := found h h0
    obtain ⟨_, h1⟩ := h.fieldAt_exists g1 h1
    obtain ⟨_, h2⟩ := h.fieldAt_exists g2 h2
    obtain ⟨_, h3⟩ := h.fieldAt_exists g3 h3
    exact ⟨_, bind_ok.2 ⟨_, h0, bind_ok.2 ⟨_, h1, bind_ok.2 ⟨_, h2, bind_ok.2 ⟨_, h3, pure_ok.2 rfl⟩⟩⟩⟩⟩

instance : FromJsonErrors FastServer where
  read_error {_ _ _} h hn {_ _} he := by
    rcases bind_error.1 he with he | ⟨_, h0, he⟩
    · exact slots.holds h hn start he
    obtain ⟨g1, g2, g3⟩ := found h h0
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.fieldAt_holds hn g1 he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.fieldAt_holds hn g2 he
    rcases bind_error.1 he with he | ⟨_, _, he⟩
    · exact h.fieldAt_holds hn g3 he
    exact (pure_error.1 he).elim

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
theorem means_str {o : ReadOptions} {z : Option Nat} {s x : String} : Means o z (str s) x ↔ x = s := by
  show (∃ us, str s = .string us ∧ o.text us = some x) ↔ _
  simp [str, text_utf16, eq_comm]

theorem means_num {o : ReadOptions} {z : Option Nat} {k x : Nat} {h} : Means o z (num k h) x ↔ x = k := by
  show (∃ y, num k h = .number y ∧ y.toRat = x ∧ JsonNumber.Allows z y.exponent.toNat) ↔ _
  simp only [num, Content.number.injEq, exists_eq_left']
  simp [Decimal.toRat, JsonNumber.Allows, eq_comm]
  norm_cast

/-- `{"host": "a", "x": null}`: the port has its default, the note is `none`, and the member `x` plays no role. -/
theorem absent (o : ReadOptions) (z : Option Nat) (s : Server) :
    Server.Right o z (.object [mem "host" (str "a"), mem "x" .null]) s ↔ s = ⟨"a", 80, none⟩ := by
  obtain ⟨r, l, _, _⟩ := o
  cases s; cases r <;>
    simp [Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, eq_comm]

/-- `{"port": 81}`: nothing is right, as the host is required. -/
theorem missing (o : ReadOptions) (z : Option Nat) (s : Server) : ¬ Server.Right o z (.object [mem "port" (num 81)]) s := by
  obtain ⟨r, l, _, _⟩ := o
  cases r <;> simp [Server.Right, MeansField, ReadOptions.member, named_mem, named_nil]

/-- `{"port": 81, "host": "a", "port": 82}`. -/
@[expose] def twice : Content := .object [mem "port" (num 81), mem "host" (str "a"), mem "port" (num 82)]

/-- With `keepLast` the last port counts, -/
theorem twice_last (z : Option Nat) (s : Server) : Server.Right {} z twice s ↔ s = ⟨"a", 82, none⟩ := by
  cases s
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, means_num,
    eq_comm (a := none)]

/-- with `keepFirst` the first, -/
theorem twice_first (z : Option Nat) (s : Server) :
    Server.Right { repeatedNames := .keepFirst } z twice s ↔ s = ⟨"a", 81, none⟩ := by
  cases s
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil, means_str, means_num,
    eq_comm (a := none)]

/-- and with `keepAll` nothing is right. -/
theorem twice_all (z : Option Nat) (s : Server) : ¬ Server.Right { repeatedNames := .keepAll } z twice s := by
  simp [twice, Server.Right, MeansField, ReadOptions.member, named_mem, named_nil]

end JsonLib.ExampleReader
