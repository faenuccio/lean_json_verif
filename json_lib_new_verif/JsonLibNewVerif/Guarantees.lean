/-
# The main guarantees

The theorems that `ChallengeNew.lean` states, with their proofs. Each follows in a few lines from a theorem in another file; it
is stated here again under a name of its own, and where possible in simpler words. The explanations are in `ChallengeNew.lean`.
-/
module

public import JsonLibNewVerif.First
public import JsonLibNewVerif.Found
public import JsonLibNewVerif.WriteAscii
public import JsonLibNewVerif.CanonicalError
public import JsonLibNewVerif.Lines
public import JsonLibNewVerif.ExampleTypes

public section

open JsonSpec

namespace JsonLib.Guarantee

/-! ## The parsers -/

theorem doc_conforms (o : ReadOptions) :
    Parser.Conforms (Doc.declaration o) Doc.view (fun a => outcome (Doc.parse a o)) := Doc.parse_conforms o

theorem json_conforms (o : ReadOptions) :
    Parser.Conforms (Json.declaration o) (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o)) :=
  Json.parse_conforms o

theorem doc_enforces (o : ReadOptions) : Parser.Enforces (Doc.declaration o) (fun a => outcome (Doc.parse a o)) :=
  Doc.parse_enforces o

theorem json_enforces (o : ReadOptions) : Parser.Enforces (Json.declaration o) (fun a => outcome (Json.parseBytes a o)) :=
  Json.parse_enforces o

theorem doc_accepts (a : ByteArray) : (∃ d, Doc.parse a = .ok d) ↔ IsJsonBytes a.data.toList ∧ a.size < USize.size := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨_, hb, _⟩ := Doc.parse_says h
    exact ⟨Doc.declaration_isJson.1 (Doc.parse_isJson h), by rw [show a = d.bytes from hb.symm]; exact d.small⟩
  · rintro ⟨⟨c, T, hT, hj⟩, hs⟩
    refine (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨?_, fun _ h => (nomatch h),
      fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
    · intro m hm
      have hm : some (USize.size - 1) = some m := hm
      cases hm
      rw [hT, Array.length_toList]
      show a.size ≤ _; omega
    · show (c.treat? .keepAll).isSome
      rw [Content.treat?_keepAll]; rfl

theorem strings_as_bytes (s : String) (o : ReadOptions) :
    Doc.parseString s o = Doc.parse s.toUTF8 o ∧ Json.parse s o = Json.parseBytes s.toUTF8 o := ⟨rfl, rfl⟩

/-! ## What a document returns -/

theorem doc_root {a : ByteArray} {o : ReadOptions} {d : Doc} {T : List Char} {c : Content} (h : Doc.parse a o = .ok d)
    (hT : (Doc.declaration o).Says a T c) : d.options = o ∧ d.root.Says c :=
  have h' := Doc.parse_says h
  ⟨h'.1, h'.2.2.2 hT⟩

theorem node_string {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {s : String} :
    n.str? = .ok s ↔ ∃ us, c = .string us ∧ d.options.text us = some s := h.str?_ok

theorem node_number {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : JsonNumber} :
    n.num? = .ok x ↔ c = .number x.decimal := h.num?_ok

theorem node_elements {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) :
    ∃ ns, n.elems? = .ok ns ∧ ns.size = cs.length ∧ ∀ i (h : i < ns.size) (h' : i < cs.length), ns[i].Says cs[i] := h.elems?

theorem node_member {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (name : String) :
    match d.options.member c name with
    | some (some c') => ∃ m, n.get? name = .ok (some m) ∧ m.Says c'
    | some none => n.get? name = .ok none
    | none => ∃ e, n.get? name = .error e := by
  have := h.get? name
  rw [Doc.step_name] at this
  unfold Doc.Answers at this
  split at this <;> simp_all

/-! ## Errors of the parsers -/

theorem error_kind {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e) :
    Doc.Reason a o e.kind := Doc.parse_reason h

theorem error_not_json {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e)
    (hn : outcome (Doc.parse a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      (∃ R, IsJsonBytes ((Doc.body a o).data.toList.take i ++ R)) ∧
      (i < (Doc.body a o).size → ∀ R, ¬ IsJsonBytes ((Doc.body a o).data.toList.take (i + 1) ++ R)) ∧
      (i = (Doc.body a o).size → ¬ IsJsonBytes (Doc.body a o).data.toList) := Doc.parse_error h hn

theorem error_found {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e)
    (hn : outcome (Doc.parse a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      e.kind.Found (Doc.body a o) i := Doc.parse_found h hn

theorem error_limit_first {a : ByteArray} {o : ReadOptions} {p : Position} {l : LimitKind} {n : Nat}
    (h : Doc.parse a o = .error ⟨p, .overLimit l n⟩) (hl : l ≠ .bytes) :
    ∃ d i, Doc.parse a o.accepting = .ok d ∧ p.offset = Doc.bodyStart a o + i ∧
      d.OverLimitAt o.limits i (.overLimit l n) ∧ ∀ i' k', d.OverLimitAt o.limits i' k' → i ≤ i' := by
  obtain ⟨d, i, h1, rfl, h3⟩ := Doc.parse_limit_first h hl
  exact ⟨d, i, h1, congrArg (· + i) (Doc.parse_says h1).2.2.1, h3⟩

theorem error_limit_bytes {a : ByteArray} {o : ReadOptions} {p : Position} {n : Nat}
    (h : Doc.parse a o = .error ⟨p, .overLimit .bytes n⟩) : n < (Doc.body a o).size ∧
      (o.limits.maxBytes = some n ∧ p.offset = Doc.bodyStart a o + n ∨ n = USize.size - 1 ∧ p.offset = 0) :=
  have h' := Doc.parse_limit_bytes h
  ⟨h'.1, h'.2.imp (And.imp_right (congrArg Position.offset ·)) (And.imp_right (congrArg Position.offset ·))⟩

theorem error_option_first {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e)
    (hk : (∃ s, e.kind = .repeatedName s) ∨ ∃ u, e.kind = .loneSurrogate u) :
    ∃ d i, Doc.parse a o.accepting = .ok d ∧ e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt o i e.kind ∧ ∀ i' k', d.RefusedAt o i' k' → i ≤ i' := by
  obtain ⟨p, k⟩ := e
  obtain ⟨d, i, h1, h2, h3, h4, _⟩ := Doc.parse_refused_first h
    (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ h => (nomatch h))
  exact ⟨d, i, h1, (congrArg Position.offset h2).trans (congrArg (· + i) (Doc.parse_says h1).2.2.1), h3, h4⟩

theorem error_line {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e) {A : List Char}
    {R : List UInt8} (hA : (Doc.body a o).data.toList = utf8String A ++ R)
    (hp : e.pos.offset = Doc.bodyStart a o + (utf8String A).length) :
    e.pos.line = A.count '\n' + 1 ∧ e.pos.column = (lastLine '\n' A).length + 1 := by
  have key : ∀ i, (Internal.position (Doc.body a o) (Doc.bodyStart a o) i).offset =
      Doc.bodyStart a o + (utf8String A).length →
      (Internal.position (Doc.body a o) (Doc.bodyStart a o) i).line = A.count '\n' + 1 ∧
      (Internal.position (Doc.body a o) (Doc.bodyStart a o) i).column = (lastLine '\n' A).length + 1 := by
    intro i hi
    have hi : Doc.bodyStart a o + i = Doc.bodyStart a o + (utf8String A).length := hi
    obtain rfl : i = Internal.pos A := Nat.add_left_cancel hi
    rw [Internal.position_text hA]
    exact ⟨rfl, rfl⟩
  rw [Doc.parse_eq] at h
  unfold Doc.parseFrom at h
  have go : Doc.parseFrom.go (Doc.body a o) o (Doc.bodyStart a o) = .error e →
      e.pos.line = A.count '\n' + 1 ∧ e.pos.column = (lastLine '\n' A).length + 1 := by
    intro h
    unfold Doc.parseFrom.go at h
    split at h
    · split at h
      · cases h
        unfold Internal.parseError at hp ⊢
        split at hp <;> exact key _ hp
      · split at h <;> cases h
        exact key _ hp
    · cases h
      have : (utf8String A).length = 0 := by
        have hp : 0 = Doc.bodyStart a o + (utf8String A).length := hp
        omega
      obtain rfl : A = [] := by
        cases A with
        | nil => rfl
        | cons c A =>
          have := List.length_pos_iff.2 (Internal.utf8_ne_nil c)
          simp only [utf8String, List.flatMap_cons, List.length_append] at *; omega
      exact ⟨rfl, rfl⟩
  split at h
  · split at h
    · cases h; exact key _ hp
    · exact go h
  · exact go h

theorem json_error {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parse a o = .error e) :
    Json.parseBytes a o = .error e := by
  unfold Json.parseBytes; rw [h]

theorem json_error_option {a : ByteArray} {o : ReadOptions} {d₀ : Doc} {e : ParseError} (h₀ : Doc.parse a o = .ok d₀)
    (h : Json.parseBytes a o = .error e) :
    Doc.Reason a (Json.treeOptions o) e.kind ∧ ∃ d i, Doc.parse a o.accepting = .ok d ∧
      e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt (Json.treeOptions o) i e.kind ∧ ∀ i' k', d.RefusedAt (Json.treeOptions o) i' k' → i ≤ i' := by
  obtain ⟨d, i, h1, h2, h3, h4⟩ := Json.parse_refused_first h fun e' he => by rw [h₀] at he; cases he
  exact ⟨Json.parse_reason h, d, i, h1, (congrArg Position.offset h2).trans
    (congrArg (· + i) (Doc.parse_says h1).2.2.1), h3, h4⟩

/-! ## Writing a tree -/

theorem write_conforms (o : WriteOptions) :
    Generator.Conforms .string (fun j : Json => some j.value.content) (fun j => some (j.write o)) := Json.write_conforms o

theorem writeBytes_conforms (o : WriteOptions) :
    Generator.Conforms .utf8Array (fun j : Json => some j.value.content) (fun j => some (j.writeBytes o)) :=
  Json.writeBytes_conforms o

theorem writeTo_pieces (h : IO.FS.Stream) (j : Json) (o : WriteOptions) :
    ∃ ps : List String, ps.flatMap String.toList = (j.write o).toList ∧ j.writeTo h o = ps.forM h.putStr :=
  Json.writeTo_eq h j o

theorem write_ascii (j : Json) {o : WriteOptions} (ho : o.asciiOnly = true) : ∀ c ∈ (j.write o).toList, c.toNat < 0x80 :=
  Json.write_ascii j ho

theorem equal_iff {a b : Json} : (a == b) = true ↔ Value.Equiv a.value b.value := Json.beq_iff

theorem write_parse (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.write o).utf8ByteSize < USize.size) : ∃ j', Json.parse (j.write o) r = .ok j' ∧ (j' == j) = true :=
  Json.parse_write j o hr hs

/-! ## Floats -/

theorem float_rounds {n : JsonNumber} (h : n.decimal.InBinary64Range) :
    ∃ x, RoundsToBinary64 n.decimal x ∧ floatValue n.toFloat = some x.toRat := JsonNumber.toFloat_rounds h

theorem float_back {x : Float} {n : JsonNumber} (h : JsonNumber.ofFloat? x = some n) (hx : x ≠ -0.0) : n.toFloat = x :=
  JsonNumber.ofFloat?_toFloat h hx

theorem float_shortest {x : Float} {n n' : JsonNumber} (h : JsonNumber.ofFloat? x = some n) (h' : n'.toFloat = x) :
    (∀ k, n'.coeff < 10 ^ k → n.coeff < 10 ^ k) ∧ ∀ v, floatValue x = some v →
      (∀ k, n.coeff < 10 ^ k → n'.coeff < 10 ^ k) → (n.decimal.toRat - v).abs ≤ (n'.decimal.toRat - v).abs :=
  ⟨fun _ => JsonNumber.ofFloat?_shortest h h', fun _ hv hd => (JsonNumber.ofFloat?_nearest h hv h' hd).1⟩

/-! ## The canonical form -/

theorem canonical_json {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v, Value.Equiv v j.value ∧ StrictText s.toList v ∧ CanonicalText v s.toList := by
  obtain ⟨v, h1, h2⟩ := Json.writeCanonical_canonical h
  obtain ⟨w, hw, e⟩ := Json.writeCanonical_ok h
  have h3 := e ▸ Internal.canon?_text j hw 0
  have hj := Json.text_valueText Internal.canonicalSpace_ok false 0 w
  refine ⟨w.value, Internal.canon?_equiv j hw, strictText_iff.2 ⟨?_, Json.value_namesDistinct w⟩, h3⟩
  rw [e]
  exact (show JsonTextWithin .none _ _ from ⟨[], _, [], .nil, .nil, by rw [List.nil_append, List.append_nil], hj⟩).jsonText

theorem canonical_equal {a b : Json} {s t : String} (ha : a.writeCanonical = .ok s) (hb : b.writeCanonical = .ok t) :
    s = t ↔ (a == b) = true := Json.writeCanonical_inj ha hb

theorem canonical_exists {j : Json} : (∃ s, j.writeCanonical = .ok s) ↔
    ∀ x ∈ j.value.content.numbers, ∃ f n, JsonNumber.ofFloat? f = some n ∧ n.decimal = x := Json.writeCanonical_exists

/-! ## Typed data -/

theorem typed_right {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {x : α} (h : fromBytes? α a o = .ok x) :
    ∃ T c, (Doc.declaration o).Says a T c ∧ Means o c x := by
  obtain ⟨T, c, h1, _, _, h2⟩ := fromBytes?_ok h
  exact ⟨T, c, h1, h2⟩

theorem typed_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {T : List Char} {c : Content} (hT : (Doc.declaration o).Says a T c) {d : Doc}
    (hd : Doc.parse a o = .ok d) (hx : ∃ x : α, Means o c x) : ∃ x, fromBytes? α a o = .ok x :=
  have h := (Doc.accepted_iff hT).1 ⟨d, hd⟩
  fromBytes?_exists hT h.1 h.2 hx

theorem typed_parse_error {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {e : ParseError} :
    fromBytes? α a o = .error (.parse e) ↔ Doc.parse a o = .error e := fromBytes?_parse

theorem typed_error {α : Type} [FromJson α] [FromJsonErrors α] {a : ByteArray} {o : ReadOptions}
    {e : DecodeError} (h : fromBytes? α a o = .error (.decode e)) :
    ∃ (d : Doc) (n : d.Node), Doc.parse a o = .ok d ∧ Doc.Error.IsTrue ⟨n, e.kind⟩ ∧
      (∃ A x B, n.Stands A x B ∧ e.pos = some n.position) ∧
      (d.Leads e.path n ∨ ∃ m ms v, d.Leads e.path m ∧ m.allMembers? = .ok ms ∧ (n, v) ∈ ms) := by
  obtain ⟨d, ⟨n, k⟩, hd, rfl, ht, i, hi⟩ := fromBytes?_error h
  obtain ⟨A, x, B, hs, _⟩ := hi.stands
  refine ⟨d, n, hd, ht, ⟨A, x, B, hs, rfl⟩, ?_⟩
  rcases hi.leads with ⟨p, hp⟩ | ⟨p, m, ms, v, hp, hm, hv⟩
  · left; rw [hp.locate_value]; exact hp
  · right
    refine ⟨m, ms, v, ?_, hm, hv⟩
    have := hp.locate_name hm hv k
    simp only at this
    rw [this]; exact hp

theorem typed_write {α : Type} [ToJson α] (x : α) :
    toJsonString x = (toJson x).write ∧ StrictText (toJsonString x).toList (toJson x).value :=
  ⟨toJsonString_eq x, by rw [toJsonString_eq]; exact Json.write_strict _ _⟩

theorem typed_back {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (x : α) {r : ReadOptions}
    (hx : Ok r.maxZeros x) (hr : r.limits = {}) (hs : (toJsonString x).utf8ByteSize < USize.size) :
    fromString? α (toJsonString x) r = .ok x := fromString?_toJsonString x hx hs hr

/-! ## Derived instances -/

theorem derived_right {o : ReadOptions} {c : Content} {x : ExampleTypes.Person} :
    Means o c x ↔ MeansField o c "name" none x.name ∧ MeansField o c "boss" (some none) x.boss ∧
      MeansField o c "team" (some []) x.team := by
  show ExampleTypes.Person.Right o c x ↔ _
  rw [ExampleTypes.Person.Right.eq_def]
  rfl

theorem derived_instances : FromJsonSpec ExampleTypes.Person ∧ FromJsonErrors ExampleTypes.Person ∧
    LawfulJson ExampleTypes.Person := ⟨inferInstance, inferInstance, inferInstance⟩

theorem derived_back (x : ExampleTypes.Person) (hs : (toJsonString x).utf8ByteSize < USize.size) :
    fromString? ExampleTypes.Person (toJsonString x) = .ok x :=
  fromString?_toJsonString_default x (ExampleTypes.person_all_ok x) hs

/-! ## Pieces and lines -/

theorem pieces_document {ps : List ByteArray} {o : ReadOptions} {d : Doc} :
    Reader.read ps o = .ok d ↔ Doc.parse (join ps) o = .ok d := Reader.read_ok

theorem pieces_error {ps : List ByteArray} {o : ReadOptions} (hs : (Doc.body (join ps) o).size < USize.size)
    (hm : ∀ m, o.limits.maxBytes = some m → (Doc.body (join ps) o).size ≤ m) :
    Reader.read ps o = Doc.parse (join ps) o := Reader.read_eq hs hm

theorem lines (ps : List ByteArray) (o : ReadOptions) :
    (LineReader.read ps o).toList = Internal.Line.results o 1 (splitLines (join ps).data.toList) :=
  LineReader.read_eq ps o

theorem lines_position {ps : List ByteArray} {o : ReadOptions} {k : Nat} {r : Except ParseError Doc}
    (h : (k, r) ∈ LineReader.read ps o) :
    (∀ e, r = .error e → e.pos.line = k) ∧ ∀ d, r = .ok d → ∀ n : d.Node, n.position.line = k := LineReader.read_line h

end JsonLib.Guarantee
