module

public import JsonLibVerif.First
public import JsonLibVerif.IndexSize
public import JsonLibVerif.Members
public import JsonLibVerif.Found
public import JsonLibVerif.WriteAscii
public import JsonLibVerif.WriteLayout
public import JsonLibVerif.CanonicalError
public import JsonLibVerif.Forced
public import JsonLibVerif.Lines
public import JsonLibVerif.ExampleTypes
public import JsonLibVerif.Navigate
public import JsonLibVerif.TreeAccess
public import JsonLibVerif.Lookup
public import JsonLibVerif.Pointer
public import JsonLibVerif.PointerSpec
public import JsonLibVerif.StreamPieces
public import JsonLibVerif.StreamMember
public import JsonLibVerif.StreamOthers
public import JsonLibVerif.StreamStop
public import JsonLibVerif.StreamErrors
public import JsonLibVerif.StreamLoop
public import JsonLibVerif.StreamConverse
public import JsonLibVerif.StreamAgreeMember
public import JsonLibVerif.Rfc8785
public import JsonLibVerif.Rfc7396
public import JsonLibVerif.Budget

/-!
# Proofs of the public guarantees

These proofs discharge the statements in `ChallengeLib.lean`. Each uses lemmas from the verification modules.
The [JsonLib guide](../usage/) explains the statements by task and gives the scope of the proofs.
-/

public section

open JsonSpec

namespace JsonLib.Guarantee

/-! ## The parsers -/

theorem doc_conforms (o : ReadOptions) :
    Parser.Conforms (Doc.declaration o) Doc.view (fun a => outcome (Doc.parseBytes a o)) := Doc.parse_conforms o

theorem json_conforms (o : ReadOptions) :
    Parser.Conforms (Json.declaration o) (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o)) :=
  Json.parse_conforms o

theorem doc_enforces (o : ReadOptions) : Parser.Enforces (Doc.declaration o) (fun a => outcome (Doc.parseBytes a o)) :=
  Doc.parse_enforces o

theorem json_enforces (o : ReadOptions) : Parser.Enforces (Json.declaration o) (fun a => outcome (Json.parseBytes a o)) :=
  Json.parse_enforces o

theorem doc_choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { Doc.declaration o with ignoresMark := m, treatment := t }
      Doc.view (fun a => outcome (Doc.parseBytes a o))) : m = o.skipBom ∧ t = o.treatment :=
  Doc.choices_forced ho h

theorem json_choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { Json.declaration o with ignoresMark := m, treatment := t }
      (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o))) :
    m = o.skipBom ∧ t = o.policy.treatment := Json.choices_forced ho h

theorem doc_limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { Doc.declaration o with limits := L } Doc.view (fun a => outcome (Doc.parseBytes a o)))
    (h' : Parser.Enforces { Doc.declaration o with limits := L } (fun a => outcome (Doc.parseBytes a o))) {T : List Char}
    {c : Content} (hT : JsonText T c) (ht : (c.treat? o.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c :=
  Doc.limits_forced h h' hT ht

theorem json_limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { Json.declaration o with limits := L } (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o)))
    (h' : Parser.Enforces { Json.declaration o with limits := L } (fun a => outcome (Json.parseBytes a o))) {T : List Char}
    {c : Content} (hT : JsonText T c) (ht : (c.treat? o.policy.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c :=
  Json.limits_forced h h' hT ht

theorem doc_accepts (a : ByteArray) : (∃ d, Doc.parseBytes a = .ok d) ↔
    (∃ c, JsonBytes a.data.toList c ∧ (c.treat? ⟨none, some .reject⟩).isSome) ∧ a.size < USize.size := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨_, hb, _⟩ := Doc.parse_says h
    obtain ⟨c, T, hT, hj⟩ := Doc.declaration_isJson.1 (Doc.parse_isJson h)
    have hs := Doc.declaration_says.2 ⟨hT, hj⟩
    exact ⟨⟨c, ⟨T, hT, hj⟩, ((Doc.accepted_iff hs).1 ⟨d, h⟩).2⟩, by rw [show a = d.bytes from hb.symm]; exact d.small⟩
  · rintro ⟨⟨c, ⟨T, hT, hj⟩, hr⟩, hs⟩
    refine (Doc.accepted_iff (Doc.declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨?_, fun _ h => (nomatch h),
      fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, hr⟩
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    rw [hT, Array.length_toList]
    show a.size ≤ _; omega

theorem doc_accepts_all (a : ByteArray) :
    (∃ d, Doc.parseBytes a { repeatedNames := .keepAll } = .ok d) ↔ IsJsonBytes a.data.toList ∧ a.size < USize.size := by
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
    Doc.parse s o = Doc.parseBytes s.toUTF8 o ∧ Json.parse s o = Json.parseBytes s.toUTF8 o := ⟨rfl, rfl⟩

/-! ## What a document returns -/

theorem doc_root {a : ByteArray} {o : ReadOptions} {d : Doc} {T : List Char} {c : Content} (h : Doc.parseBytes a o = .ok d)
    (hT : (Doc.declaration o).Says a T c) : d.options = o ∧ d.root.Says c :=
  have h' := Doc.parse_says h
  ⟨h'.1, h'.2.2.2 hT⟩

theorem node_kind {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    n.kind = (match c with
      | .null => .null | .bool _ => .bool | .number _ => .number | .string _ => .string | .array _ => .array
      | .object _ => .object) ∧
    (n.isNull = true ↔ c = .null) ∧ ∀ b, n.bool? = .ok b ↔ c = .bool b := by
  refine ⟨?_, h.isNull, fun _ => h.bool?⟩
  rw [h.kind]; cases c <;> rfl

theorem node_string {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {s : String} :
    n.str? = .ok s ↔ ∃ us, c = .string us ∧ d.options.text us = some s := h.str?_ok

theorem node_units {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {us : Array UInt16} :
    n.units? = .ok us ↔ c = .string us.toList := h.units?_ok

theorem node_number {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : JsonNumber} :
    n.num? = .ok x ↔ c = .number x.decimal := h.num?_ok

theorem node_integer {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    (∀ i : Int, n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ (d.options.integers = .whole →
        (∀ z, d.options.maxZeros = some z → x.exponent.toNat ≤ z) ∧ x.exponent.toNat < 2 ^ 32) ∧
      (d.options.integers ≠ .whole → n.WrittenPlain)) ∧
    ∀ i : Nat, n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ (d.options.integers = .whole →
        (∀ z, d.options.maxZeros = some z → x.exponent.toNat ≤ z) ∧ x.exponent.toNat < 2 ^ 32) ∧
      (d.options.integers ≠ .whole → n.WrittenPlain) :=
  ⟨fun _ => (h.int?_ok).trans (by simp only [Doc.Node.integerOk_iff]), fun _ => (h.nat?_ok).trans (by simp only [Doc.Node.integerOk_iff])⟩

theorem node_integer_limit {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hw : d.options.integers = .whole) {z : Nat}
    (hz : d.options.maxZeros = some z) (hz' : z < 2 ^ 32) {x : Decimal} (hc : c = .number x) :
    ((∃ i : Int, x.toRat = i) → (x.exponent.toNat ≤ z ∧ ∃ i : Int, n.int? = .ok i ∧ x.toRat = i) ∨
        (z < x.exponent.toNat ∧ n.int? = n.fail (.tooManyZeros z))) ∧
    ((∃ i : Nat, x.toRat = i) → (x.exponent.toNat ≤ z ∧ ∃ i : Nat, n.nat? = .ok i ∧ x.toRat = i) ∨
        (z < x.exponent.toNat ∧ n.nat? = n.fail (.tooManyZeros z))) := by
  have hb : Internal.JsonNumber.zeroBound d.options.maxZeros = z := by
    rw [hz]; show min z Internal.JsonNumber.zeroCap = z; unfold Internal.JsonNumber.zeroCap; omega
  have ok : ∀ {x : Decimal}, x.exponent.toNat ≤ z → n.IntegerOk x := fun hle => by
    unfold Doc.Node.IntegerOk; rw [ite_eq_left hw]; unfold JsonNumber.Allows; omega
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · by_cases hle : x.exponent.toNat ≤ z
    · exact .inl ⟨hle, i, h.int?_ok.2 ⟨x, hc, hi, ok hle⟩, hi⟩
    · exact .inr ⟨Nat.lt_of_not_le hle, h.int?_tooManyZeros.2 ⟨hw, x, hc, ⟨i, hi⟩, hb.symm, Nat.lt_of_not_le hle⟩⟩
  · by_cases hle : x.exponent.toNat ≤ z
    · exact .inl ⟨hle, i, h.nat?_ok.2 ⟨x, hc, hi, ok hle⟩, hi⟩
    · exact .inr ⟨Nat.lt_of_not_le hle, h.nat?_tooManyZeros.2 ⟨hw, x, hc, ⟨i, hi⟩, hb.symm, Nat.lt_of_not_le hle⟩⟩

/-- With `integers := .plain`, a number not written in plain digits is refused by `int?` and `nat?`. -/
theorem node_integer_plain {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hw : d.options.integers ≠ .whole)
    {x : Decimal} (hc : c = .number x) (hp : ¬ n.WrittenPlain) :
    n.int? = n.fail (.notPlainInteger "Int") ∧ n.nat? = n.fail (.notPlainInteger "Nat") :=
  ⟨h.int?_notPlain.2 ⟨hw, x, hc, hp⟩, h.nat?_notPlain.2 ⟨hw, x, hc, hp⟩⟩

theorem node_elements {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) :
    ∃ ns, n.elems? = .ok ns ∧ ns.size = cs.length ∧ ∀ i (h : i < ns.size) (h' : i < cs.length), ns[i].Says cs[i] := h.elems?

theorem node_element {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) (i : Nat) :
    match cs[i]? with
    | some c => ∃ m, n.at? i = .ok (some m) ∧ m.Says c
    | none => n.at? i = .ok none := by
  by_cases hi : i < cs.length
  · rw [List.getElem?_eq_getElem hi]; exact (h.at? i).2 hi
  · rw [List.getElem?_eq_none (by omega)]; exact (h.at? i).1 (by omega)

theorem node_members {d : Doc} {n : d.Node} {cs : List (List UInt16 × Content)}
    (h : n.Says (.object cs)) : ∃ ms, n.allMembers? = .ok ms ∧ ms.size = cs.length ∧
      ∀ i (h : i < ms.size) (h' : i < cs.length), ms[i].1.SaysString cs[i].1 ∧ ms[i].2.Says cs[i].2 := h.allMembers?

theorem node_name {d : Doc} {n : d.Node} {us : List UInt16} : n.SaysString us ↔ n.Says (.string us) :=
  ⟨Doc.Node.SaysString.says, Doc.Node.Says.saysString⟩

theorem node_parts {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    ((∃ ns, n.elems? = .ok ns) ↔ ∃ cs, c = .array cs) ∧ (∀ i, (∃ r, n.at? i = .ok r) ↔ ∃ cs, c = .array cs) ∧
    ((∃ ms, n.allMembers? = .ok ms) ↔ ∃ cs, c = .object cs) ∧
    ∀ ms, n.members? = .ok ms → ∃ cs, c = .object cs := by
  have arr : (∃ cs, c = .array cs) ↔ n.code = Internal.kArray := by
    rw [h.code]
    cases c with
    | bool b => cases b <;> simp [Internal.codeOf, Internal.kTrue, Internal.kFalse, Internal.kArray]
    | _ => simp [Internal.codeOf, Internal.kNumber, Internal.kString, Internal.kArray, Internal.kObject, Internal.kNull]
  have obj : (∃ cs, c = .object cs) ↔ n.code = Internal.kObject :=
    ⟨fun ⟨_, e⟩ => by rw [h.code, e]; rfl, h.isObject⟩
  rw [arr, obj, Internal.elems?_starts, Internal.allMembers?_starts]
  refine ⟨?_, fun i => ?_, ?_, fun ms hm => ?_⟩
  · split <;> simp [*, Doc.Node.wrongType, Doc.Node.fail]
  · rw [Doc.Node.at?]; split <;> simp [*, Doc.Node.wrongType, Doc.Node.fail]
  · split <;> simp [*, Doc.Node.wrongType, Doc.Node.fail]
  · obtain ⟨cs, _, rfl, _⟩ := h.members?_ok hm
    exact obj.1 ⟨cs, rfl⟩

theorem node_member {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (name : String) :
    match d.options.member c name with
    | some (some c') => ∃ m, n.get? name = .ok (some m) ∧ m.Says c'
    | some none => n.get? name = .ok none
    | none => ∃ e, n.get? name = .error e := by
  have := h.get? name
  rw [Doc.step_name] at this
  unfold Doc.Answers at this
  split at this <;> simp_all

theorem node_distinct_members {d : Doc} {n : d.Node} {cs : List (List UInt16 × Content)}
    (h : n.Says (.object cs)) :
    (∀ ms, n.members? = .ok ms → (∃ ks : List String, cs.map (fun m => d.options.text m.1) = ks.map some ∧
      ms.toList.map (·.1) = ks.eraseDups) ∧ ∀ k m, (k, m) ∈ ms ↔ n.get? k = .ok (some m)) ∧
    ((∀ m ∈ cs, (d.options.text m.1).isSome) → (∀ k, d.options.member (.object cs) k ≠ none) →
      ∃ ms, n.members? = .ok ms) := by
  refine ⟨fun ms hm => ?_, h.members?_exists⟩
  obtain ⟨_, ks, hc, h1, h2, h3⟩ := h.members?_ok hm
  cases h.unique (hc ▸ h)
  cases hc
  exact ⟨⟨ks, h1, h2⟩, fun k m => (h3 k m).symm⟩

theorem node_find {d : Doc} {n : d.Node} (path : Array PathSegment) (s : PathSegment) :
    n.find? #[] = .ok (some n) ∧
    n.find? (path.push s) = match n.find? path, s with
      | .ok (some m), .name k => m.get? k
      | .ok (some m), .index i => m.at? i
      | .ok none, _ => .ok none
      | .error e, _ => .error e := by
  refine ⟨rfl, ?_⟩
  rw [Doc.Node.find?_push]
  rcases n.find? path with e | _ | m <;> cases s <;> rfl

theorem node_child_tree {d : Doc} {n : d.Node} {c : Content} {j : Json} (h : n.Says c)
    (hj : n.toJson = .ok j) (k : String) (i : Nat) :
    d.options.Gives c j ∧
    (match n.get? k, j.get? k with
      | .ok (some m), some j' => ∃ t, m.toJson = .ok t ∧ (t == j') = true
      | .ok none, none => True
      | .error _, none => ∀ ns vs, j ≠ .obj ns vs
      | _, _ => False) ∧
    (match n.at? i, j.at? i with
      | .ok (some m), some j' => ∃ t, m.toJson = .ok t ∧ (t == j') = true
      | .ok none, none => True
      | .error _, none => ∀ es, j ≠ .arr es
      | _, _ => False) := by
  have h1 := h.get?_toJson hj k
  have h2 := h.at?_toJson hj i
  have e1 := fun e => h.get?_error hj (k := k) (e := e)
  have e2 := fun e => h.at?_error hj (i := i) (e := e)
  unfold Doc.Node.SameResult at h1 h2
  refine ⟨h.gives hj, ?_, ?_⟩
  · generalize n.get? k = x at h1 e1 ⊢
    generalize j.get? k = y at h1 ⊢
    rcases x with _ | _ | _ <;> rcases y with _ | _ <;> first | exact e1 _ rfl | exact h1
  · generalize n.at? i = x at h2 e2 ⊢
    generalize j.at? i = y at h2 ⊢
    rcases x with _ | _ | _ <;> rcases y with _ | _ <;> first | exact e2 _ rfl | exact h2

theorem node_place {d : Doc} {k : Nat} {n : d.Node} (h : d.Contains k n) :
    ∃ A x B, n.Stands A x B ∧ ((∃ c, n.Says c ∧ JsonText x c ∧ (∀ a ∈ x.head?, ¬ IsWs a) ∧ ∀ a ∈ x.getLast?, ¬ IsWs a) ∨
      ∃ us, n.SaysString us ∧ Rfc8259.Matches .string x us) := h.stands

/-! ## Errors of the parsers -/

theorem error_kind {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) :
    Doc.Reason a o e.kind := Doc.parse_reason h

theorem error_not_json {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hn : outcome (Doc.parseBytes a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      (∃ R, IsJsonBytes ((Doc.body a o).data.toList.take i ++ R)) ∧
      (i < (Doc.body a o).size → ∀ R, ¬ IsJsonBytes ((Doc.body a o).data.toList.take (i + 1) ++ R)) ∧
      (i = (Doc.body a o).size → ¬ IsJsonBytes (Doc.body a o).data.toList) := Doc.parse_error h hn

theorem error_found {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hn : outcome (Doc.parseBytes a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      e.kind.Found (Doc.body a o) i := Doc.parse_found h hn

theorem error_limit_first {a : ByteArray} {o : ReadOptions} {p : Position} {l : LimitKind} {n : Nat}
    (h : Doc.parseBytes a o = .error ⟨p, .overLimit l n⟩) (hl : l ≠ .bytes) :
    ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧ p.offset = Doc.bodyStart a o + i ∧
      d.OverLimitAt o.limits i (.overLimit l n) ∧ ∀ i' k', d.OverLimitAt o.limits i' k' → i ≤ i' := by
  obtain ⟨d, i, h1, rfl, h3⟩ := Doc.parse_limit_first h hl
  exact ⟨d, i, h1, congrArg (· + i) (Doc.parse_says h1).2.2.1, h3⟩

theorem error_limit_bytes {a : ByteArray} {o : ReadOptions} {p : Position} {n : Nat}
    (h : Doc.parseBytes a o = .error ⟨p, .overLimit .bytes n⟩) : n < (Doc.body a o).size ∧
      (o.limits.maxBytes = some n ∧ p.offset = Doc.bodyStart a o + n ∨ n = USize.size - 1 ∧ p.offset = 0) :=
  have h' := Doc.parse_limit_bytes h
  ⟨h'.1, h'.2.imp (And.imp_right (congrArg Position.offset ·)) (And.imp_right (congrArg Position.offset ·))⟩

theorem index_size (a : ByteArray) (hs : a.size < USize.size) :
    (Internal.indexText a).entries ≤ a.size ∧ (Internal.indexText a).depth ≤ (Internal.indexText a).entries :=
  Internal.indexText_size a hs

theorem doc_nodes (d : Doc) (e : Nat) (h : (d.node? e).isSome) : e < 2 * d.bytes.size :=
  Doc.node?_lt d e h

theorem error_option_first {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hk : (∃ s, e.kind = .repeatedName s) ∨ ∃ u, e.kind = .loneSurrogate u) :
    ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧ e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt o i e.kind ∧ ∀ i' k', d.RefusedAt o i' k' → i ≤ i' := by
  obtain ⟨p, k⟩ := e
  obtain ⟨d, i, h1, h2, h3, h4, _⟩ := Doc.parse_refused_first h
    (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ h => (nomatch h))
  exact ⟨d, i, h1, (congrArg Position.offset h2).trans (congrArg (· + i) (Doc.parse_says h1).2.2.1), h3, h4⟩

theorem error_line {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) {A : List Char}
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
        next hs _ _ _ _ hi =>
        obtain ⟨j, k, _, hj⟩ := Internal.parseError_eq hs hi (Doc.bodyStart a o)
        rw [hj] at hp ⊢
        exact key _ hp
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

theorem json_error {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) :
    Json.parseBytes a o = .error e := by
  unfold Json.parseBytes; rw [h]

theorem json_error_option {a : ByteArray} {o : ReadOptions} {d₀ : Doc} {e : ParseError} (h₀ : Doc.parseBytes a o = .ok d₀)
    (h : Json.parseBytes a o = .error e) :
    Doc.Reason a (Internal.Json.treeOptions o) e.kind ∧ ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧
      e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt (Internal.Json.treeOptions o) i e.kind ∧ ∀ i' k', d.RefusedAt (Internal.Json.treeOptions o) i' k' → i ≤ i' := by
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

theorem write_layout (j : Json) (o : WriteOptions) : (j.write o).toList = j.layoutText o.layout o.asciiOnly 0 :=
  Json.write_layout j o

theorem equal_iff {a b : Json} : (a == b) = true ↔ Value.Equiv a.value b.value := Json.beq_iff

theorem write_parse (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.write o).utf8ByteSize < USize.size) : ∃ j', Json.parse (j.write o) r = .ok j' ∧ (j' == j) = true :=
  Json.parse_write j o hr hs

/-! ## Floats -/

theorem float_rounds {n : JsonNumber} (h : n.decimal.InBinary64Range) :
    ∃ x, RoundsToBinary64 n.decimal x ∧ floatValue n.toFloat = some x.toRat := JsonNumber.toFloat_rounds h

theorem float_overflow {n : JsonNumber} (h : ¬ n.decimal.InBinary64Range) :
    n.toFloat = if n.neg then -Float.inf else Float.inf := JsonNumber.toFloat_overflow h

theorem float_sign (n : JsonNumber) : n.toFloat.toBits >>> 63 = if n.neg then 1 else 0 := JsonNumber.toFloat_sign n

theorem float_number {x : Float} : (∃ n, JsonNumber.ofFloat? x = some n) ↔ ∃ v, floatValue x = some v := by
  have h := not_congr (JsonNumber.ofFloat?_eq_none (x := x))
  rwa [← ne_eq, ← ne_eq, Option.ne_none_iff_exists', Option.ne_none_iff_exists'] at h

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

theorem canonical_rfc8785 {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v w, Value.Equiv v j.value ∧ Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w s.toList :=
  Json.writeCanonical_rfc8785 h

theorem canonical_strict_read {a : ByteArray} {j : Json}
    (hp : Json.parseBytes a { repeatedNames := .reject, loneSurrogates := .reject } = .ok j) :
    ∃ v, StrictBytes a.data.toList v ∧ Value.Equiv v j.value := by
  obtain ⟨v, hv, he⟩ := Fuzz.parse_value_checker rfl hp
  exact ⟨v, evaluateBytes_iff.1 hv, he⟩

theorem canonical_bytes {a : ByteArray} {j : Json} {s : String}
    (hp : Json.parseBytes a { repeatedNames := .reject, loneSurrogates := .reject } = .ok j)
    (hw : j.writeCanonical = .ok s) : Rfc8785.Canonicalizes a.data.toList (utf8String s.toList) :=
  Json.canonicalizes hp hw

/-! ## Typed data -/

theorem typed_right {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {x : α} (h : fromBytes? α a o = .ok x) :
    ∃ T c, (Doc.declaration o).Says a T c ∧ Means o c x := by
  obtain ⟨T, c, h1, _, _, h2⟩ := fromBytes?_ok h
  exact ⟨T, c, h1, h2⟩

theorem typed_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {T : List Char} {c : Content} (hT : (Doc.declaration o).Says a T c) {d : Doc}
    (hd : Doc.parseBytes a o = .ok d) (hp : d.PlainIntegers) (hx : ∃ x : α, Means o c x) : ∃ x, fromBytes? α a o = .ok x :=
  have h := (Doc.accepted_iff hT).1 ⟨d, hd⟩
  fromBytes?_exists hT h.1 h.2 (fun d' hd' => by rw [hd] at hd'; cases hd'; exact hp) hx

theorem typed_parse_error {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {e : ParseError} :
    fromBytes? α a o = .error (.parse e) ↔ Doc.parseBytes a o = .error e := fromBytes?_parse

theorem typed_error {α : Type} [FromJson α] [FromJsonErrors α] {a : ByteArray} {o : ReadOptions}
    {e : DecodeError} (h : fromBytes? α a o = .error (.decode e)) :
    ∃ (d : Doc) (n : d.Node), Doc.parseBytes a o = .ok d ∧ Doc.Error.IsTrue ⟨n, e.kind⟩ ∧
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
    (hx : Ok r.zerosAllowed x) (hr : r.limits = {}) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) r = .ok d → d.PlainIntegers) :
    fromString? α (toJsonString x) r = .ok x := fromString?_toJsonString x hx hs hr hw

/-! ## Typed data from a node, and lookups by a path -/

/-- A node that `find?` reaches from the root says something. -/
private theorem found_says {d : Doc} {n : d.Node} {p : Array PathSegment} (hn : d.root.find? p = .ok (some n)) :
    ∃ c, n.Says c := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  have ha := hc.find? p
  rw [hn] at ha
  obtain ⟨c', -, hs⟩ := Doc.Node.answers_some.1 ha
  exact ⟨c', hs⟩

/-- A located error that holds, unpacked as in `typed_error`. -/
private theorem located {d : Doc} {e : DecodeError} (h : ∃ e' : d.Error, e = e'.locate ∧ e'.Holds) :
    ∃ m : d.Node, Doc.Error.IsTrue ⟨m, e.kind⟩ ∧ (∃ A x B, m.Stands A x B ∧ e.pos = some m.position) ∧
      (d.Leads e.path m ∨ ∃ m' ms v, d.Leads e.path m' ∧ m'.allMembers? = .ok ms ∧ (m, v) ∈ ms) := by
  obtain ⟨⟨n, k⟩, rfl, ht, i, hi⟩ := h
  obtain ⟨A, x, B, hs, _⟩ := hi.stands
  refine ⟨n, ht, ⟨A, x, B, hs, rfl⟩, ?_⟩
  rcases hi.leads with ⟨p, hp⟩ | ⟨p, m, ms, v, hp, hm, hv⟩
  · left; rw [hp.locate_value]; exact hp
  · right
    refine ⟨m, ms, v, ?_, hm, hv⟩
    have := hp.locate_name hm hv k
    simp only at this
    rw [this]; exact hp

theorem node_decode_right {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) {x : α} (hx : n.decode? α = .ok x) : Means d.options c x :=
  Doc.Node.decode?_ok h hx

theorem node_decode_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) (hp : d.PlainIntegers) (hx : ∃ x : α, Means d.options c x) : ∃ x, n.decode? α = .ok x :=
  Doc.Node.decode?_exists h hp hx

theorem node_decode_error {α : Type} [FromJson α] [FromJsonErrors α] {d : Doc} {n : d.Node}
    {p : Array PathSegment} (hn : d.root.find? p = .ok (some n)) {e : DecodeError} (he : n.decode? α = .error e) :
    ∃ m : d.Node, Doc.Error.IsTrue ⟨m, e.kind⟩ ∧ (∃ A x B, m.Stands A x B ∧ e.pos = some m.position) ∧
      (d.Leads e.path m ∨ ∃ m' ms v, d.Leads e.path m' ∧ m'.allMembers? = .ok ms ∧ (m, v) ∈ ms) :=
  located (by
    obtain ⟨_, hs⟩ := found_says hn
    exact Doc.Node.decode?_error hs (Doc.IsValue.root.find? hn) he)

theorem node_lookup {d : Doc} {n m : d.Node} {p : Array PathSegment} :
    n.lookup? p = some m ↔ n.find? p = .ok (some m) :=
  Doc.Node.lookup?_eq_some

theorem node_decode_at {α : Type} [FromJson α] {d : Doc} {n : d.Node} {p : Array PathSegment} :
    (n.decodeAt? α p = .ok none ↔ n.find? p = .ok none) ∧
    ∀ x : α, n.decodeAt? α p = .ok (some x) ↔ ∃ m, n.find? p = .ok (some m) ∧ m.decode? α = .ok x :=
  ⟨Doc.Node.decodeAt?_none, fun _ => Doc.Node.decodeAt?_some⟩

theorem node_decode_at_error {α : Type} [FromJson α] [FromJsonErrors α] {d : Doc} {n : d.Node}
    {p q : Array PathSegment} (hn : d.root.find? p = .ok (some n)) {e : DecodeError} (he : n.decodeAt? α q = .error e) :
    ∃ m : d.Node, Doc.Error.IsTrue ⟨m, e.kind⟩ ∧ (∃ A x B, m.Stands A x B ∧ e.pos = some m.position) ∧
      (d.Leads e.path m ∨ ∃ m' ms v, d.Leads e.path m' ∧ m'.allMembers? = .ok ms ∧ (m, v) ∈ ms) :=
  located (by
    obtain ⟨_, hs⟩ := found_says hn
    exact Doc.Node.decodeAt?_error hs (Doc.IsValue.root.find? hn) he)

theorem node_decode_within {α : Type} [FromJson α] {d : Doc} {n : d.Node} {b : Nat} :
    (n.zeros ≤ b → n.decodeWithin? α b = n.decode? α) ∧
    (b < n.zeros → ∃ m : d.Node, Doc.Error.IsTrue ⟨m, .expansionBudget b⟩ ∧
      n.decodeWithin? α b = .error (Doc.Error.locate ⟨m, .expansionBudget b⟩)) ∧
    ∀ c : Content, n.Says c → n.zeros = c.zeros :=
  ⟨Doc.Node.decodeWithin?_of_le, Doc.Node.decodeWithin?_of_lt, fun _ h => h.zeros⟩

theorem typed_within {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {b : Nat} :
    (∀ e, fromBytesWithin? α a b o = .error (.parse e) ↔ Doc.parseBytes a o = .error e) ∧
    ∀ d, Doc.parseBytes a o = .ok d →
      (d.root.zeros ≤ b → fromBytesWithin? α a b o = fromBytes? α a o) ∧
      (b < d.root.zeros → ∃ e : DecodeError, fromBytesWithin? α a b o = .error (.decode e) ∧
        e.kind = .expansionBudget b) :=
  ⟨fun _ => fromBytesWithin?_parse, fun _ hd => ⟨fromBytesWithin?_of_le hd, fromBytesWithin?_of_lt hd⟩⟩

/-! ## Derived instances -/

theorem derived_right {o : ReadOptions} {c : Content} {x : ExampleTypes.Person} :
    Means o c x ↔ o.Only c #["name", "boss", "team"] ∧ MeansField o c "name" none x.name ∧
      MeansField (α := Internal.OptionField ExampleTypes.Person) o c "boss" (some none) x.boss ∧
      MeansField o c "team" (some []) x.team := by
  show ExampleTypes.Person.Right o c x ↔ _
  rw [ExampleTypes.Person.Right.eq_def]
  rfl

theorem derived_instances : FromJsonSpec ExampleTypes.Person ∧ FromJsonErrors ExampleTypes.Person ∧
    LawfulJson ExampleTypes.Person := ⟨inferInstance, inferInstance, inferInstance⟩

theorem derived_back (x : ExampleTypes.Person) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? ExampleTypes.Person (toJsonString x) = .ok x :=
  fromString?_toJsonString_default x (ExampleTypes.person_all_ok x) hs hw

/-! ## Pieces and lines -/

theorem pieces_document {ps : List ByteArray} {o : ReadOptions} {d : Doc} :
    Reader.read ps o = .ok d ↔ Doc.parseBytes (join ps) o = .ok d := Reader.read_ok

theorem pieces_error {ps : List ByteArray} {o : ReadOptions} (hs : (Doc.body (join ps) o).size < USize.size)
    (hm : ∀ m, o.limits.maxBytes = some m → (Doc.body (join ps) o).size ≤ m) :
    Reader.read ps o = Doc.parseBytes (join ps) o := Reader.read_eq hs hm

theorem lines (ps : List ByteArray) (o : ReadOptions) :
    (LineReader.read ps o).toList = Internal.Line.results o 1 (splitLines (join ps).data.toList) :=
  LineReader.read_eq ps o

theorem lines_position {ps : List ByteArray} {o : ReadOptions} {k : Nat} {r : Except ParseError Doc}
    (h : (k, r) ∈ LineReader.read ps o) :
    (∀ e, r = .error e → e.pos.line = k) ∧ ∀ d, r = .ok d → ∀ n : d.Node, n.position.line = k := LineReader.read_line h

theorem lines_parallel {β : Type} (a : ByteArray) (f : Nat → Except ParseError Doc → β) (o : ReadOptions)
    (tasks : Nat) : LineReader.readParallel a f o tasks = (LineReader.read [a] o).map fun r => f r.1 r.2 :=
  LineReader.readParallel_eq a f o tasks

theorem slice_bytes {α : Type} [FromJson α] (a : ByteArray) (start stop : Nat) (o : ReadOptions) :
    fromSlice? α a start stop o = fromBytes? α (a.extract start stop) o := rfl

theorem slice_text {α : Type} [inst : FromJson α] {a : ByteArray} {start stop : Nat} {o : ReadOptions}
    {x : α} {e : USize} (hf : Internal.sliceFits a start stop o = true)
    (h : inst.fromText.text o a start.toUSize = .ok x e) (he : e.toNat ≤ stop) (hw : stop ≤ (Internal.skipWs a e).toNat) :
    fromBytes? α (a.extract start stop) o = .ok x := Internal.fromBytes?_of_slice hf h he hw

theorem stream_pieces {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions}
    (hs : (join ps).size < USize.size) : ArrayReader.read α ps o = ArrayReader.read α [join ps] o :=
  ArrayReader.read_join α ps o hs

theorem stream_pieces_fold {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} [FromJson α]
    (f : β → α → m (ForInStep β)) (init : β) {ps : List ByteArray} {o : StreamOptions} (hs : (join ps).size < USize.size) :
    ArrayReader.foldPieces f (ArrayReader.start o) init ps = ArrayReader.foldPieces f (ArrayReader.start o) init [join ps] :=
  ArrayReader.foldPieces_join f o init ps hs

theorem stream_agree {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {xs : Array α}
    {others : Array (String × Json)} (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .ok (xs, others)) :
    ∃ d, Doc.parseBytes (join ps) o.read = .ok d ∧ ∃ (arr : d.Node) (ns : Array d.Node), arr.elems? = .ok ns ∧
      (match o.target with
        | .root => arr = d.root
        | .member name => ∃ ms, d.root.allMembers? = .ok ms ∧
            (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) ∧
      ns.mapM (fun n => fromBytes? α n.source { o.read with
        skipBom := false
        limits := { o.read.limits with
          maxBytes := none
          maxDepth := o.read.limits.maxDepth.map (· - match o.target with | .root => 1 | .member _ => 2) } }) =
        .ok xs := by
  rw [ArrayReader.read_join α ps o hs] at h
  rcases ht : o.target with _ | nm
  · obtain ⟨d, ns, hd, hns, hx⟩ := StreamAccept.read_root_decode hs h ht
    rw [StreamTrace.elemOptions_eq, StreamTrace.outer_root ht] at hx
    exact ⟨d, hd, d.root, ns, hns, rfl, hx⟩
  · obtain ⟨d, ms, arr, ns, hd, hms, harr, hns, hx⟩ := StreamMember.read_member_decode hs h ht
    rw [StreamTrace.elemOptions_eq, StreamTrace.outer_member ht] at hx
    exact ⟨d, hd, arr, ns, hns, ⟨ms, hms, harr⟩, hx⟩

theorem stream_agree_others {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {xs : Array α}
    {others : Array (String × Json)} (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .ok (xs, others)) :
    match o.target with
    | .root => others = #[]
    | .member name => ∃ (d : Doc) (ms : Array (d.Node × d.Node)) (pairs : List (String × Json)),
        Doc.parseBytes (join ps) o.read = .ok d ∧ d.root.allMembers? = .ok ms ∧
        (ms.toList.filter fun m => m.1.str?.toOption != some name).map (fun m => (m.1.str?, fromBytes? Json m.2.source
          { o.read with
            skipBom := false
            limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } })) =
          pairs.map (fun p => (.ok p.1, .ok p.2)) ∧
        others.toList = (pairs.zipIdx.filter fun q => match o.read.repeatedNames with
          | .keepFirst => !(pairs.take q.2).any (·.1 == q.1.1)
          | .keepLast => !(pairs.drop (q.2 + 1)).any (·.1 == q.1.1)
          | _ => true).map (·.1) := by
  rw [ArrayReader.read_join α ps o hs] at h
  exact StreamOthers.read_others hs h

theorem stream_agree_root {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {d : Doc}
    {ns : Array d.Node} {xs : Array α} (hs : (join ps).size < USize.size) (hroot : o.target = .root)
    (hd : Doc.parseBytes (join ps) o.read = .ok d) (hns : d.root.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } }) = .ok xs) :
    ArrayReader.read α ps o = .ok (xs, #[]) := by
  rw [ArrayReader.read_join α ps o hs]
  rw [← StreamTrace.outer_root hroot, ← StreamTrace.elemOptions_eq] at hx
  exact StreamConverse.read_of_doc_root hs hroot hd hns hsize hx

theorem stream_agree_member {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {name : String} {d : Doc}
    {ms : Array (d.Node × d.Node)} {arr : d.Node} {ns : Array d.Node} {xs : Array α} (hs : (join ps).size < USize.size)
    (ht : o.target = .member name) (hd : Doc.parseBytes (join ps) o.read = .ok d) (hms : d.root.allMembers? = .ok ms)
    (hnames : ∀ m ∈ ms, m.1.str?.isOk)
    (harr : (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) (hns : arr.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 2) } }) = .ok xs)
    (hothers : ∀ m ∈ ms, m.1.str?.toOption != some name → (fromBytes? Json m.2.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } }).isOk)
    (hroom : ((ms.toList.filter fun m => m.1.str?.toOption != some name).map
      fun m => m.1.source.size + m.2.source.size).sum ≤ o.maxOtherBytes) :
    ∃ others, ArrayReader.read α ps o = .ok (xs, others) := by
  rw [ArrayReader.read_join α ps o hs]
  rw [← StreamTrace.outer_member ht, ← StreamTrace.elemOptions_eq] at hx
  exact StreamAgreeMember.read_of_doc_member hs ht hd hms hnames harr hns hsize hx hothers hroom

theorem stream_stop {α β : Type} [FromJson α] (f : β → α → Id (ForInStep β)) (init : β) {ps : List ByteArray}
    {o : StreamOptions} {acc : β} {n : Nat} (hs : (join ps).size + 2 < USize.size)
    (h : Id.run (ArrayReader.foldPieces f (ArrayReader.start o) init ps) = .ok (.stopped acc n)) :
    ∃ q p, q ≤ p ∧ p ≤ (join ps).size ∧
      (∀ ps' : List ByteArray, (join ps').size < USize.size → (join ps').extract 0 p = (join ps).extract 0 p →
        Id.run (ArrayReader.foldPieces f (ArrayReader.start o) init ps') = .ok (.stopped acc n)) ∧
      ∃ d, Doc.parseBytes ((join ps).extract 0 q ++ (match o.target with | .root => "]" | .member _ => "]}").toUTF8)
          { o.read with limits := { o.read.limits with maxBytes := none } } = .ok d ∧
        ∃ (arr : d.Node) (ns : Array d.Node) (vs : Array α) (m : d.Node), arr.elems? = .ok ns ∧
          (match o.target with
            | .root => arr = d.root
            | .member name => ∃ ms, d.root.allMembers? = .ok ms ∧
                (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) ∧
          ns.mapM (fun n => fromBytes? α n.source { o.read with
            skipBom := false
            limits := { o.read.limits with
              maxBytes := none
              maxDepth := o.read.limits.maxDepth.map (· - match o.target with | .root => 1 | .member _ => 2) } }) =
            .ok vs ∧ n = vs.size ∧
          (∃ (ys : Array α) (y : α) (a : β), vs = ys.push y ∧
            ys.toList.foldlM (fun b y => match Id.run (f b y) with | .yield b' => some b' | .done _ => none) init =
              some a ∧ Id.run (f a y) = .done acc) ∧
          ns.back? = some m ∧ (∃ A, (join ps).extract 0 q = A ++ m.source) ∧
          (p = q ∨ (p = q + 1 ∧ ∃ b, m.source[0]? = some b ∧ (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39)))) := by
  obtain ⟨q, p, hqp, hp, hfold, d, hd, arr, ns, vs, m, hns, harr, hvs, rest⟩ := StreamStop.stop f init hs h
  rw [StreamTrace.elemOptions_eq] at hvs
  rcases ht : o.target with _ | nm
  · rw [StreamTrace.outer_root ht] at hvs
    simp only [ht] at hd harr ⊢
    exact ⟨q, p, hqp, hp, hfold, d, hd, arr, ns, vs, m, hns, harr, hvs, rest⟩
  · rw [StreamTrace.outer_member ht] at hvs
    simp only [ht] at hd harr ⊢
    exact ⟨q, p, hqp, hp, hfold, d, hd, arr, ns, vs, m, hns, harr, hvs, rest⟩

theorem stream_errors {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {e : ParseError}
    (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .error (.parse e))
    (hk : (∃ x f, e.kind = .unexpected x f) ∨ (∃ b, e.kind = .controlCharacter b) ∨ e.kind = .invalidUtf8 ∨
      ∃ n, e.kind = .overLimit .bytes n) :
    ∃ e', Doc.parseBytes (join ps) o.read = .error e' := by
  rw [ArrayReader.read_join α ps o hs] at h
  cases hd : Doc.parseBytes (join ps) o.read with
  | error e' => exact ⟨e', rfl⟩
  | ok d => exact (StreamErrors.errors_one hs h hk hd).elim

theorem pieces_io (h : IO.FS.Stream) (o : ReadOptions) :
    Doc.parseStream h o = Reader.readSource (h.read 65536) (Reader.start o) := rfl

theorem pieces_source {ps : List ByteArray} (o : ReadOptions) (hp : ∀ p ∈ ps, 0 < p.size) :
    ((Reader.readSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateM (List ByteArray) ByteArray)
      (Reader.start o)).run' ps).run = Reader.read ps o :=
  Reader.readSource_pop (n := Id) (Reader.start o) ps hp

theorem lines_io {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions) (blocks : Bool) :
    Doc.foldLines h f init o blocks =
        LineReader.foldSource (if blocks then h.read 65536 else Internal.readLinePiece h) f (LineReader.start o) init ∧
      ∀ path, Doc.foldLinesOfFile path f init o =
        IO.FS.withFile path .read fun h => Doc.foldLines (.ofHandle h) f init o (blocks := true) := ⟨rfl, fun _ => rfl⟩

theorem lines_source {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {β : Type}
    (f : β → Nat → Except ParseError Doc → m β) (init : β) (o : ReadOptions) {ps : List ByteArray}
    (hp : ∀ p ∈ ps, 0 < p.size) :
    (LineReader.foldSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateT (List ByteArray) m ByteArray) f
      (LineReader.start o) init).run' ps = (LineReader.read ps o).foldlM (fun acc r => f acc r.1 r.2) init :=
  LineReader.foldSource_pop f (LineReader.start o) init ps hp

theorem lines_typed {α β γ : Type} [FromJson α] (h : IO.FS.Stream) (f : β → Nat → Except ReadError α → IO β)
    (init : β) (o : ReadOptions) (blocks : Bool) (a : ByteArray) (g : Nat → Except ReadError α → γ) (tasks : Nat) :
    foldLines α h f init o blocks = Doc.foldLines h (fun acc k r => f acc k (Internal.Line.decode α r)) init o blocks ∧
      (∀ path, foldLinesOfFile α path f init o =
        Doc.foldLinesOfFile path (fun acc k r => f acc k (Internal.Line.decode α r)) init o) ∧
      readLinesParallel α a g o tasks = (LineReader.read [a] o).map fun r => g r.1 (Internal.Line.decode α r.2) :=
  ⟨rfl, fun _ => rfl, LineReader.readParallel_eq a _ o tasks⟩

theorem stream_io {α β : Type} [FromJson α] (h : IO.FS.Stream) (f : β → α → IO (ForInStep β))
    (init : β) (o : StreamOptions) (blockSize : Nat) :
    foldArray α h f init o blockSize =
        ArrayReader.foldSource (h.read (max blockSize 1).toUSize) f (ArrayReader.start o) init ∧
      ∀ path, foldArrayOfFile α path f init o blockSize =
        IO.FS.withFile path .read fun h => foldArray α (.ofHandle h) f init o blockSize := ⟨rfl, fun _ => rfl⟩

theorem stream_source {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {α β : Type}
    [FromJson α] (f : β → α → m (ForInStep β)) (init : β) (o : StreamOptions) {ps : List ByteArray}
    (hp : ∀ p ∈ ps, 0 < p.size) :
    (ArrayReader.foldSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateT (List ByteArray) m ByteArray) f
      (ArrayReader.start o) init).run' ps = ArrayReader.foldPieces f (ArrayReader.start o) init ps :=
  ArrayReader.foldSource_pop f (ArrayReader.start o) init ps hp

theorem pointer_text (p : Pointer) (s : String) :
    Pointer.parse? (toString p) = some p ∧ (Pointer.parse? s = some p → toString p = s) :=
  ⟨Pointer.parse?_toString p, Pointer.toString_parse?⟩

theorem pointer_escapes (ts : Array String) (t : String) :
    toString Pointer.root = "" ∧ toString (⟨ts.push t⟩ : Pointer) = toString (⟨ts⟩ : Pointer) ++ "/" ++
      String.ofList (t.toList.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]) :=
  Pointer.toString_push ts t

theorem pointer_step (j : Json) (ts : Array String) (t : String) :
    j.atPointer? ⟨#[]⟩ = some j ∧
    (j.atPointer? ⟨ts⟩ = none → j.atPointer? ⟨ts.push t⟩ = none) ∧
    ∀ v, j.atPointer? ⟨ts⟩ = some v →
      (∀ es, v = .arr es → (∀ i : Nat, t = toString i → j.atPointer? ⟨ts.push t⟩ = v.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → j.atPointer? ⟨ts.push t⟩ = none)) ∧
      (∀ ns vs, v = .obj ns vs → j.atPointer? ⟨ts.push t⟩ = v.get? t) ∧
      ((∀ es, v ≠ .arr es) → (∀ ns vs, v ≠ .obj ns vs) → j.atPointer? ⟨ts.push t⟩ = none) :=
  Json.atPointer?_step j ts t

theorem pointer_node {d : Doc} (n : d.Node) (ts : Array String) (t : String) :
    (n.atPointer? ⟨#[]⟩ = .ok (some n) ∧
    (∀ e, n.atPointer? ⟨ts⟩ = .error e → n.atPointer? ⟨ts.push t⟩ = .error e) ∧
    (n.atPointer? ⟨ts⟩ = .ok none → n.atPointer? ⟨ts.push t⟩ = .ok none) ∧
    ∀ m, n.atPointer? ⟨ts⟩ = .ok (some m) →
      (m.kind = .array → (∀ i : Nat, t = toString i → n.atPointer? ⟨ts.push t⟩ = m.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → n.atPointer? ⟨ts.push t⟩ = .ok none)) ∧
      (m.kind = .object → n.atPointer? ⟨ts.push t⟩ = m.get? t) ∧
      (m.kind ≠ .array → m.kind ≠ .object → n.atPointer? ⟨ts.push t⟩ = .ok none)) ∧
    ∀ (p : Pointer) (e : d.Error), n.atPointer? p = .error e → d.options.repeatedNames = .keepAll :=
  ⟨Doc.Node.atPointer?_step n ts t, fun _ _ h => Doc.Node.atPointer?_error h⟩

theorem pointer_path {path : Array PathSegment} :
    (∀ (j v : Json), j.find? path = some v → j.atPointer? (Pointer.ofPath path) = some v) ∧
    (∀ (d : Doc) (n m : d.Node), n.find? path = .ok (some m) → n.atPointer? (Pointer.ofPath path) = .ok (some m)) :=
  ⟨fun _ _ h => Json.atPointer?_ofPath h, fun _ _ _ h => Doc.Node.atPointer?_ofPath h⟩

theorem pointer_parse_rfc (s : String) (p : Pointer) :
    (Pointer.parse? s = some p ↔ JsonPointer s.toList (p.tokens.toList.map String.toList)) ∧
    (Pointer.parse? s = none ↔ ¬ IsJsonPointer s.toList) :=
  ⟨Pointer.parse?_eq_some_iff, Pointer.parse?_eq_none_iff⟩

theorem pointer_toString_rfc (p : Pointer) :
    JsonPointer (toString p).toList (p.tokens.toList.map String.toList) :=
  Pointer.jsonPointer_toString p

theorem pointer_tree_rfc (n : Rfc6901.NonUniqueNames) (j : Json) (p : Pointer) :
    Rfc6901.Evaluates n j.value.content (p.tokens.toList.map String.toList)
      (match j.atPointer? p with
        | some v => .value v.value.content
        | none => .nonexistent) :=
  Json.evaluates_atPointer? n j p

theorem pointer_doc_rfc {d : Doc} {m : d.Node} {c : Content} (h : m.Says c)
    (hs : d.options.loneSurrogates ≠ .replace) (p : Pointer) :
    let n : Rfc6901.NonUniqueNames := match d.options.repeatedNames with
      | .keepFirst => .first
      | .keepAll => .fail
      | .keepLast | .reject => .last
    let ts := p.tokens.toList.map String.toList
    match m.atPointer? p with
    | .ok (some m') => ∃ c', m'.Says c' ∧ Rfc6901.Evaluates n c ts (.value c')
    | .ok none => Rfc6901.Evaluates n c ts .nonexistent
    | .error _ => Rfc6901.Evaluates n c ts .nonUnique :=
  Doc.Node.evaluates_atPointer? h hs p

/-! ## Trees: accessors, JSON Merge Patch, and writing typed data with options -/

theorem tree_accessors (j : Json) :
    (∀ b, j.bool? = some b ↔ j = .bool b) ∧ (∀ s, j.str? = some s ↔ j = .str s) ∧
    (∀ es, j.elems? = some es ↔ j = .arr es) ∧
    (j.kind = .null ↔ j = .null) ∧ (j.kind = .bool ↔ ∃ b, j = .bool b) ∧ (j.kind = .number ↔ ∃ x, j = .num x) ∧
    (j.kind = .string ↔ ∃ s, j = .str s) ∧ (j.kind = .array ↔ ∃ es, j = .arr es) ∧
    (j.kind = .object ↔ ∃ ns vs, j = .obj ns vs) :=
  ⟨fun _ => Json.bool?_eq_some, fun _ => Json.str?_eq_some, fun _ => Json.elems?_eq_some, Json.kind_eq j⟩

theorem tree_integer (j : Json) (z : Option Nat) :
    (∀ i : Int, j.int? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧
      (∀ k, z = some k → x.exp.toNat ≤ k) ∧ x.exp.toNat < 2 ^ 32) ∧
    ∀ i : Nat, j.nat? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧
      (∀ k, z = some k → x.exp.toNat ≤ k) ∧ x.exp.toNat < 2 ^ 32 := by
  have e : ∀ k : Nat, JsonNumber.Allows z k ↔ (∀ k', z = some k' → k ≤ k') ∧ k < 2 ^ 32 := fun k => by
    rw [JsonNumber.allows_iff]; unfold Internal.JsonNumber.zeroCap; exact and_congr_right fun _ => by omega
  exact ⟨fun _ => Json.int?_eq_some.trans (by simp only [e]), fun _ => Json.nat?_eq_some.trans (by simp only [e])⟩

theorem merge_patch_replace {target patch : Json} (h : ∀ ns vs, patch ≠ .obj ns vs) :
    target.mergePatch patch = patch :=
  Json.mergePatch_not_obj h

theorem merge_patch (target : Json) (ns : Names) (vs : Array Json) :
    (∃ ns' vs', target.mergePatch (.obj ns vs) = .obj ns' vs') ∧ ∀ k,
      (target.mergePatch (.obj ns vs)).get? k = match (Json.obj ns vs).get? k with
        | none => target.get? k
        | some v => if v.isNull then none else some (((target.get? k).getD .null).mergePatch v) :=
  Json.mergePatch_obj target ns vs

theorem merge_patch_rfc7396 (target patch : Json) :
    (target.mergePatch patch).value = Rfc7396.mergePatch (some target.value) patch.value :=
  Json.mergePatch_rfc7396 patch target

theorem typed_write_options {α : Type} [ToJson α] (x : α) (o : WriteOptions) :
    toJsonString x o = (toJson x).write o :=
  toJsonString_eq x o

end JsonLib.Guarantee
