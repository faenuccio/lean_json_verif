/-
# The parsers conform to RFC 8259

For all options:

* `Doc.parse_conforms`, `Json.parse_conforms`: `Doc.parseBytes` and `Json.parseBytes` are conforming JSON parsers in the
  sense of the specification, each with the choices that its options declare.
* `Doc.parse_enforces`, `Json.parse_enforces`: what is over a limit is refused.
* `Doc.parse_reason`: the kind of an error is true.
* `Doc.parse_error`: where it is reported that a text is not JSON.
-/
module

public import JsonLibVerif.Resume
public import JsonLibVerif.Refuse
public import JsonLibVerif.Position
public import JsonLib.Read
public import JsonSpec.Proofs.Properties

public section

namespace JsonLib
open JsonLib.Internal.Json

open JsonSpec Internal

/-! ## Declarations -/

/-- What `Doc.parseBytes` declares with the options `o`. -/
@[expose] def Doc.declaration (o : ReadOptions) : ParserDeclaration ByteArray where
  encoding := .utf8Array
  ignoresMark := o.skipBom
  limits := o.limit
  treatment := o.treatment

/-- What `Json.parseBytes` declares. A tree has strings of characters and distinct names, so it cannot leave lone
surrogates or repeated names as they are: `onAccess` and `keepAll` refuse them (`ReadOptions.policy`). -/
@[expose] def Json.declaration (o : ReadOptions) : ParserDeclaration ByteArray :=
  { Doc.declaration o with treatment := o.policy.treatment }

/-- An answer in the form of the specification. -/
@[expose] def outcome {D : Type} : Except ParseError D → Outcome D
  | .ok d => .accepted d
  | .error ⟨_, .unexpected ..⟩ | .error ⟨_, .controlCharacter _⟩ | .error ⟨_, .invalidUtf8⟩ => .notJson
  | .error ⟨_, .overLimit ..⟩ | .error ⟨_, .repeatedName _⟩ | .error ⟨_, .loneSurrogate _⟩ => .refused

theorem outcome_accepted {D : Type} {r : Except ParseError D} {d : D} (h : outcome r = .accepted d) : r = .ok d := by
  unfold outcome at h; split at h <;> cases h; rfl

/-- What a document returned by `Doc.parseBytes` says: all that stands in the text, with lone surrogates replaced if the
options say so. The replacement is made here, not in the document, which keeps the text as it is. That the accessors
return what this view says, is shown by `Doc.stringOf_treatment` and `Doc.Node.Says.str?_treat` for strings; names are
compared by `get?` after the same `Doc.stringOf` (`Doc.Node.SaysString.isString`, `Doc.Node.Says.get?`). On all else a
treatment has no influence, except that it may refuse. -/
noncomputable def Doc.view (d : Doc) : Option Content := d.content?.bind (·.treat? d.options.treatment)

/-- The treatment of strings that `Doc.stringOf` follows: that of the options, but with `onAccess` a lone surrogate is
refused, since it has no place in a `String`. -/
@[expose] def ReadOptions.stringTreatment (o : ReadOptions) : Treatment :=
  if o.loneSurrogates = .onAccess then { loneSurrogates := some .reject, repeatedNames := none } else o.treatment

/-- The string of an accessor is the one that the specification's treatment gives. -/
theorem Doc.stringOf_treatment {d : Doc} {us : List UInt16} {s : String} :
    d.stringOf us = some s ↔ d.options.stringTreatment.string us = some (utf16String s.toList) := by
  have key : ∀ x : Option (List Char), x.map String.ofList = some s ↔ x.map utf16String = some (utf16String s.toList) := by
    intro x
    cases x with
    | none => simp
    | some cs =>
      simp only [Option.map_some, Option.some.injEq, utf16String_inj]
      exact ⟨fun h => by rw [← h, String.toList_ofList], fun h => by rw [h, String.ofList_toList]⟩
  unfold Doc.stringOf ReadOptions.stringTreatment ReadOptions.treatment Treatment.string
  cases h : d.options.loneSurrogates with
  | onAccess => exact key _
  | reject => exact key _
  | replace => exact key (some _)

/-- **Strings are returned as the view says**: if what the node says becomes `c'` by the treatment of the options, which
replaces or refuses lone surrogates, then `str?` returns the string of `c'`. -/
theorem Doc.Node.Says.str?_treat {d : Doc} {n : d.Node} {c c' : Content} (h : n.Says c)
    (ho : d.options.loneSurrogates ≠ .onAccess) (hc : c.treat? d.options.treatment = some c') {s : String} :
    n.str? = .ok s ↔ c' = .string (utf16String s.toList) := by
  rw [h.str?_ok]
  simp only [Doc.stringOf_treatment, ReadOptions.stringTreatment, ite_eq_right ho]
  cases c with
  | string us =>
    simp only [Content.treat?, Option.map_eq_some_iff] at hc
    obtain ⟨us', h1, rfl⟩ := hc
    simp [h1]
  | array cs =>
    simp only [Content.treat?, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp
  | object ms =>
    simp only [Content.treat?, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    simp
  | _ => simp only [Content.treat?, Option.some.injEq] at hc; subst hc; simp

/-! ## The byte order mark -/

/-- The text that is read: without a byte order mark that is skipped. -/
@[expose] def Doc.body (a : ByteArray) (o : ReadOptions) : ByteArray :=
  if o.skipBom && a.extract 0 3 == bom then a.extract 3 a.size else a

/-- The number of bytes before it. -/
@[expose] def Doc.bodyStart (a : ByteArray) (o : ReadOptions) : Nat :=
  if o.skipBom && a.extract 0 3 == bom then 3 else 0

namespace Doc

theorem parse_eq (a : ByteArray) (o : ReadOptions) : parseBytes a o = parseFrom (body a o) o (bodyStart a o) := by
  unfold parseBytes body bodyStart
  by_cases hc : (o.skipBom && a.extract 0 3 == bom) = true
  · simp only [hc, ite_true]
    split
    · next n hn =>
      split
      · next h =>
        have hs : n < (a.extract 3 a.size).size := by rw [ByteArray.size_extract]; omega
        rw [parseFrom, hn]
        simp only [ite_eq_left hs]
        have e : ((a.extract 3 (n + 3)).data.toList.take n) = (a.extract 3 a.size).data.toList.take n := by
          simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.take_take]
          congr 1 <;> omega
        rw [position_bytes, position_bytes, e]
      · rfl
    · rfl
  · simp only [hc, Bool.false_eq_true, ite_false]

/-- `parseBytes` as if it skipped the byte order mark before it tested the limit on the size. -/
theorem parseBytes_split (a : ByteArray) (o : ReadOptions) : parseBytes a o =
    if o.skipBom && a.extract 0 3 == bom then parseFrom (a.extract 3 a.size) o 3 else parseFrom a o 0 := by
  rw [parse_eq]; unfold body bodyStart; split <;> rfl

theorem utf8Array_eq {T : List Char} {a : ByteArray} :
    Encoding.utf8Array.encode T = a ↔ utf8String T = a.data.toList := by
  constructor
  · rintro rfl; simp [Encoding.encode]
  · intro h; rw [Encoding.encode, h]

theorem extract_bom {a : ByteArray} : a.extract 0 3 = bom ↔ ∃ r, a.data.toList = byteOrderMark ++ r := by
  have e : a.extract 0 3 = bom ↔ a.data.toList.take 3 = byteOrderMark := by
    rw [ByteArray.ext_iff, ByteArray.data_extract, ← Array.toList_inj, Array.toList_extract, byteOrderMark_eq]
    simp [bom]
  rw [e]
  constructor
  · intro h; exact ⟨a.data.toList.drop 3, by rw [← h, List.take_append_drop]⟩
  · rintro ⟨r, h⟩; rw [h, byteOrderMark_eq]; rfl

/-- The input is the text `T` exactly if the body is. -/
theorem declaration_says {o : ReadOptions} {a : ByteArray} {T : List Char} {c : Content} :
    (declaration o).Says a T c ↔ utf8String T = (body a o).data.toList ∧ JsonText T c := by
  unfold ParserDeclaration.Says declaration body
  simp only [utf8Array_eq]
  have em : utf8String ('﻿' :: T) = byteOrderMark ++ utf8String T := by simp [utf8String, byteOrderMark]
  refine and_congr_left fun hj => ?_
  rw [em]
  by_cases hb : a.extract 0 3 = bom
  · obtain ⟨r, hr⟩ := extract_bom.1 hb
    have hd : (a.extract 3 a.size).data.toList = r := by
      rw [ByteArray.data_extract, Array.toList_extract, hr, byteOrderMark_eq]
      have : a.size = r.length + 3 := by
        rw [show a.size = a.data.toList.length from Array.length_toList.symm, hr, byteOrderMark_eq]; simp
      simp [this]
    have hne : utf8String T ≠ a.data.toList := fun h =>
      not_isJsonBytes_byteOrderMark_append (bs := r) ⟨c, T, h.trans hr, hj⟩
    cases hs : o.skipBom with
    | false => simp
    | true =>
      simp only [hb, beq_self_eq_true, Bool.and_self, ite_true, hd, hne, false_or, true_and]
      rw [hr]; exact List.append_right_inj _
  · have hne : byteOrderMark ++ utf8String T ≠ a.data.toList := fun h => hb (extract_bom.2 ⟨_, h.symm⟩)
    simp [hb, hne]

theorem declaration_isJson {o : ReadOptions} {a : ByteArray} :
    (declaration o).IsJson a ↔ IsJsonBytes (body a o).data.toList := by
  constructor
  · rintro ⟨T, c, h⟩; have h := declaration_says.1 h; exact ⟨c, T, h⟩
  · rintro ⟨c, T, h⟩; exact ⟨T, c, declaration_says.2 h⟩

/-! ## What the options refuse -/

theorem objection?_eq_none {a : ByteArray} {o : ReadOptions} {t : Array Nat} {T : List Char} {c : Content}
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) (h : Entry T 0 (unpack t).toList c) :
    objection? a o t = none ↔ overLimit? a o.limits t = none ∧ (c.treat? o.treatment).isSome := by
  rw [← refused?_eq_none hs hT h]
  unfold objection?
  cases overLimit? a o.limits t with
  | some x => simp
  | none =>
    simp only [true_and]
    split
    · exact Iff.rfl
    · next hr =>
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      cases e : refused? a o t 0 none with
      | none => rfl
      | some x =>
        obtain ⟨i, k⟩ := x
        refine absurd ?_ hr
        rcases refused?_kind e with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]

/-! ## The cases of `Doc.parseBytes` -/

/-- The length is within the limits. -/
@[expose] def SizeOk (a : ByteArray) (o : ReadOptions) : Prop :=
  a.size < USize.size ∧ ∀ n, o.limits.maxBytes = some n → a.size ≤ n

theorem sizeOk_iff {a : ByteArray} {o : ReadOptions} : SizeOk a o ↔ JsonSpec.Limits.within o.limit.size a.size := by
  have := USize.size_pos
  unfold SizeOk JsonSpec.Limits.within ReadOptions.limit
  cases o.limits.maxBytes with
  | none => simp; omega
  | some n => simp; omega

inductive Cases (a : ByteArray) (o : ReadOptions) (offset : Nat) : Except ParseError Doc → Prop
  /-- too long -/
  | size {n : Nat} {p : Position} (h : n < a.size) (h' : o.limits.maxBytes = some n ∨ n = USize.size - 1) :
      Cases a o offset (.error ⟨p, .overLimit .bytes n⟩)
  /-- not JSON -/
  | notJson {i : Nat} {k : Internal.Kind} (h : SizeOk a o) (h' : run a 0 .init = .error (i, k)) :
      Cases a o offset (.error ⟨Internal.position a offset i, convertKind a i k⟩)
  /-- JSON, but refused -/
  | objection {t : Array Nat} {i : Nat} {k : ParseError.Kind} (h : SizeOk a o) (h' : Internal.index a = some t)
      (h'' : objection? a o t = some (i, k)) : Cases a o offset (.error ⟨Internal.position a offset i, k⟩)
  | ok {d : Doc} (h : SizeOk a o) (h' : objection? a o d.packed = none) (hb : d.bytes = a) (ho : d.options = o)
      (hp : d.offset = offset) : Cases a o offset (.ok d)

theorem parseFrom_cases (a : ByteArray) (o : ReadOptions) (offset : Nat) :
    Cases a o offset (parseFrom a o offset) := by
  have go : (∀ n, o.limits.maxBytes = some n → a.size ≤ n) → Cases a o offset (parseFrom.go a o offset) := by
    intro hm
    unfold parseFrom.go
    split
    · next hs =>
      split
      · next hi =>
        obtain ⟨j, k, hr, hj⟩ := parseError_eq hs hi offset
        rw [hj]
        exact .notJson ⟨hs, hm⟩ hr
      · next t hi =>
        replace hi := index_complete hi
        split
        · next h => exact .objection ⟨hs, hm⟩ hi h
        · next h => exact .ok ⟨hs, hm⟩ h rfl rfl rfl
    · next hs => exact .size (by have := USize.size_pos; omega) (.inr rfl)
  unfold parseFrom
  split
  · next n hn =>
    split
    · next h => exact .size h (.inl hn)
    · next h => exact go fun m hm => by rw [hn] at hm; cases hm; omega
  · next hn => exact go fun m hm => by rw [hn] at hm; cases hm

theorem parse_cases (a : ByteArray) (o : ReadOptions) : Cases (body a o) o (bodyStart a o) (parseBytes a o) :=
  parse_eq a o ▸ parseFrom_cases ..

/-- For a JSON text: it is accepted exactly if it is within the limits and the treatment does not refuse it. -/
theorem accepted_iff {o : ReadOptions} {a : ByteArray} {T : List Char} {c : Content}
    (h : (declaration o).Says a T c) : (∃ d, parseBytes a o = .ok d) ↔ o.limit.Admits T c ∧ (c.treat? o.treatment).isSome := by
  obtain ⟨hT, hj⟩ := declaration_says.1 h
  have hl : (utf8String T).length = (body a o).size := by rw [hT, Array.length_toList]; rfl
  have key : ∀ {t}, (body a o).size < USize.size → Internal.index (body a o) = some t →
      (objection? (body a o) o t = none ↔ (JsonSpec.Limits.within o.limit.depth c.depth ∧
        (∀ n ∈ numerals T, ∀ d, Rfc8259.Matches .number n d → o.limit.number n d) ∧
        ∀ us ∈ c.strings, o.limit.string us) ∧ (c.treat? o.treatment).isSome) := fun hs hi => by
    have he := index_entry hs hi hT hj
    rw [objection?_eq_none hs hT he, overLimit?_eq_none hs hT hj he]
  have hc := parse_cases a o
  generalize parseBytes a o = r at hc
  cases hc with
  | size h1 h2 =>
    refine ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨h, _⟩ => ?_⟩
    have := sizeOk_iff.2 (hl ▸ h.size)
    rcases h2 with h2 | rfl
    · have := this.2 _ h2; omega
    · have := this.1; omega
  | notJson h1 h2 =>
    exact absurd ⟨c, T, hT, hj⟩ (not_isJsonBytes h1.1 h2)
  | objection h1 h2 h3 =>
    refine ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨h, h'⟩ => ?_⟩
    rw [(key h1.1 h2).2 ⟨⟨h.depth, h.number, h.string⟩, h'⟩] at h3; cases h3
  | @ok d h1 h2 hb ho hp =>
    refine ⟨fun _ => ?_, fun _ => ⟨d, rfl⟩⟩
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := (key h1.1 (hb ▸ d.valid)).1 h2
    exact ⟨⟨hl ▸ sizeOk_iff.1 h1, h3, h4, h5⟩, h6⟩

/-- A document has been read from a JSON text, and says what this text says. -/
theorem parse_says {o : ReadOptions} {a : ByteArray} {d : Doc} (h : parseBytes a o = .ok d) :
    d.options = o ∧ d.bytes = body a o ∧ d.offset = bodyStart a o ∧
      ∀ {T c}, (declaration o).Says a T c → d.root.Says c := by
  have hc := parse_cases a o
  rw [h] at hc
  cases hc with
  | ok h1 h2 hb ho hp =>
    refine ⟨ho, hb, hp, fun h => d.root_says.2 ?_⟩
    obtain ⟨hT, hj⟩ := declaration_says.1 h
    exact ⟨_, hb ▸ hT, hj⟩

theorem parse_isJson {o : ReadOptions} {a : ByteArray} {d : Doc} (h : parseBytes a o = .ok d) :
    (declaration o).IsJson a := by
  obtain ⟨_, hb, _⟩ := parse_says h
  obtain ⟨c, hc⟩ := d.exists_root_says
  exact declaration_isJson.2 (hb ▸ ⟨c, d.root_says.1 hc⟩)

theorem objection?_eq_some {a : ByteArray} {o : ReadOptions} {t : Array Nat} {i : Nat} {k : ParseError.Kind}
    (e : objection? a o t = some (i, k)) :
    overLimit? a o.limits t = some (i, k) ∨ refused? a o t 0 none = some (i, k) := by
  unfold objection? at e
  split at e
  · next h => cases e; exact .inl h
  · split at e
    · exact .inr e
    · cases e

/-- The text is not JSON if the error says so. -/
theorem parse_truthful {o : ReadOptions} {a : ByteArray} (h : outcome (parseBytes a o) = .notJson) :
    ¬ (declaration o).IsJson a ∧ SizeOk (body a o) o ∧ ∃ i k, run (body a o) 0 .init = .error (i, k) ∧
      parseBytes a o = .error ⟨Internal.position (body a o) (bodyStart a o) i, convertKind (body a o) i k⟩ := by
  have hc := parse_cases a o
  generalize parseBytes a o = r at hc h
  cases hc with
  | size => cases h
  | notJson h1 h2 =>
    refine ⟨fun hj => ?_, h1, _, _, h2, rfl⟩
    exact not_isJsonBytes h1.1 h2 (declaration_isJson.1 hj)
  | objection h1 h2 h3 =>
    obtain ⟨T, c, hT, hj, he⟩ := index_describes h1.1 h2
    rcases objection?_eq_some h3 with h4 | h4
    · rcases overLimit?_eq_some h1.1 hT he h4 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h
    · rcases refused?_kind h4 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h
  | ok => cases h

/-! ## Conformance of `Doc.parseBytes` -/

/-- **`Doc.parseBytes` is a conforming JSON parser**, whatever the options. With the default options it accepts exactly the
JSON texts that are smaller than `USize.size`, and the document says all that the text says, repeated names and
lone surrogates included. -/
theorem parse_conforms (o : ReadOptions) :
    Parser.Conforms (declaration o) view (fun a => outcome (parseBytes a o)) where
  accepts {a T c c'} h hl ht := by
    obtain ⟨d, hd⟩ := (accepted_iff h).2 ⟨hl, by rw [show c.treat? o.treatment = some c' from ht]; rfl⟩
    exact ⟨d, by rw [hd]; rfl⟩
  returns {a T c d} h hd := by
    have hd := outcome_accepted hd
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 ((accepted_iff h).1 ⟨d, hd⟩).2
    obtain ⟨ho, _, _, hr⟩ := parse_says hd
    refine ⟨c', c', hc, ?_, .refl (fun _ => rfl) c'⟩
    rw [view, d.content?_eq.2 (hr h), ho]; exact hc
  extends_ h hd := absurd (parse_isJson (outcome_accepted hd)) h
  truthful h := (parse_truthful h).1

/-- What is over a limit is refused. -/
theorem parse_enforces (o : ReadOptions) : Parser.Enforces (declaration o) (fun a => outcome (parseBytes a o)) := by
  rintro a T c d (h | ⟨_, h, _⟩) hd
  · exact ((accepted_iff h).1 ⟨d, outcome_accepted hd⟩).1
  · exact h.elim

/-! ## Errors -/

/-- What has to be true if an error of the given kind is reported for the input `a`. -/
@[expose] def Reason (a : ByteArray) (o : ReadOptions) : ParseError.Kind → Prop
  | .unexpected .. | .controlCharacter _ | .invalidUtf8 => ¬ (declaration o).IsJson a
  | .overLimit .bytes n => n < (body a o).size ∧ (o.limits.maxBytes = some n ∨ n = USize.size - 1)
  | .overLimit .depth n => o.limits.maxDepth = some n ∧ ∃ T c, (declaration o).Says a T c ∧ n < c.depth
  | .overLimit .digits n => o.limits.maxDigits = some n ∧
      ∃ T c, (declaration o).Says a T c ∧ ∃ m ∈ numerals T, n < digitCount m
  | .overLimit .stringLength n => o.limits.maxStringLength = some n ∧
      ∃ T c, (declaration o).Says a T c ∧ ∃ us ∈ c.strings, n < us.length
  | .loneSurrogate u => o.loneSurrogates = .reject ∧
      ∃ T c, (declaration o).Says a T c ∧ ∃ us ∈ c.strings, FirstLone us u
  | .repeatedName _ => o.repeatedNames = .reject ∧ ∃ T c, (declaration o).Says a T c ∧
      ∃ ms, Within c (.object ms) ∧ ¬ (ms.map fun m => o.treatment.string m.1).Nodup

/-- **The kind of an error is true.** -/
theorem parse_reason {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e) :
    Reason a o e.kind := by
  by_cases hn : outcome (parseBytes a o) = .notJson
  · have := (parse_truthful hn).1
    rw [h] at hn
    obtain ⟨p, k⟩ := e
    cases k <;> first | exact this | cases hn
  have hc := parse_cases a o
  rw [h] at hc hn
  cases hc with
  | size h1 h2 => exact ⟨h1, h2⟩
  | notJson h1 h2 => refine absurd ?_ hn; unfold convertKind; split <;> rfl
  | objection h1 h2 h3 =>
    obtain ⟨T, c, hT, hj, he⟩ := index_describes h1.1 h2
    have hS : (declaration o).Says a T c := declaration_says.2 ⟨hT, hj⟩
    rcases objection?_eq_some h3 with h4 | h4
    · rcases overLimit?_eq_some h1.1 hT he h4 with ⟨n, rfl, h5, h6⟩ | ⟨n, rfl, h5, h6⟩ | ⟨n, rfl, h5, h6⟩ <;>
        exact ⟨h5, T, c, hS, h6⟩
    · rcases refused?_reason h1.1 hT he h4 with ⟨n, rfl, h5, h6⟩ | ⟨n, rfl, h5, h6⟩ <;> exact ⟨h5, T, c, hS, h6⟩

/-- **Where it is reported that a text is not JSON.** Let `i` be the reported offset, not counting a byte order mark
that is skipped. The bytes before `i` can be continued to a JSON text, and with the next byte they cannot; or `i` is
the end of the text, which is not JSON. -/
theorem parse_error {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hn : outcome (parseBytes a o) = .notJson) : ∃ i, e.pos.offset = bodyStart a o + i ∧
      i ≤ (body a o).size ∧ (∃ R, IsJsonBytes ((body a o).data.toList.take i ++ R)) ∧
      (i < (body a o).size → ∀ R, ¬ IsJsonBytes ((body a o).data.toList.take (i + 1) ++ R)) ∧
      (i = (body a o).size → ¬ IsJsonBytes (body a o).data.toList) := by
  obtain ⟨_, _, i, k, hr, he⟩ := parse_truthful hn
  rw [h] at he
  cases he
  exact ⟨i, rfl, run_error hr⟩

end Doc

/-! ## Treatments compared -/

/-- If two treatments agree on strings and the second never refuses repeated names, then it refuses nothing that the
first returns. -/
theorem treat?_isSome_mono {P Q : Treatment} (hl : P.loneSurrogates = Q.loneSurrogates)
    (hr : Q.repeatedNames ≠ some .reject) : ∀ c : Content, (c.treat? P).isSome → (c.treat? Q).isSome := by
  have hs : ∀ us, P.string us = Q.string us := fun us => by unfold Treatment.string; rw [hl]
  have hm : ∀ ms, (Q.members ms).isSome := by
    intro ms
    unfold Treatment.members
    cases h : Q.repeatedNames with
    | none => rfl
    | some r => cases r <;> first | rfl | exact absurd h hr
  intro c
  induction c using Content.inductionOn with
  | null | bool | number => exact fun _ => rfl
  | string us => rw [Content.treat?, Content.treat?, hs]; exact id
  | array es ih =>
    have : (Content.treatElements? P es).isSome → (Content.treatElements? Q es).isSome := by
      induction es with
      | nil => exact fun _ => rfl
      | cons c es ih' =>
        have h1 := ih c (by simp)
        have h2 := ih' fun c hc => ih c (by simp [hc])
        rw [Content.treatElements?, Content.treatElements?]
        revert h1 h2
        cases c.treat? P <;> cases c.treat? Q <;> cases Content.treatElements? P es <;>
          cases Content.treatElements? Q es <;> simp
    simpa only [Content.treat?, Option.isSome_map] using this
  | object ms ih =>
    have : (Content.treatMembers? P ms).isSome → (Content.treatMembers? Q ms).isSome := by
      induction ms with
      | nil => exact fun _ => rfl
      | cons m ms ih' =>
        have h1 := ih m (by simp)
        have h2 := ih' fun c hc => ih c (by simp [hc])
        obtain ⟨k, c⟩ := m
        rw [Content.treatMembers?, Content.treatMembers?, hs]
        revert h1 h2
        cases Q.string k <;> cases c.treat? P <;> cases c.treat? Q <;> cases Content.treatMembers? P ms <;>
          cases Content.treatMembers? Q ms <;> simp
    simp only [Content.treat?, Option.isSome_map]
    cases hP : Content.treatMembers? P ms with
    | none => simp
    | some ms' =>
      obtain ⟨ms'', hQ⟩ := Option.isSome_iff_exists.1 (this (by rw [hP]; rfl))
      rw [hQ]; exact fun _ => hm _

namespace Json

/-- What the tree does not refuse, the document does not refuse. -/
theorem treatment_of_policy {o : ReadOptions} {c : Content} (h : (c.treat? o.policy.treatment).isSome) :
    (c.treat? o.treatment).isSome := by
  by_cases hr : o.repeatedNames = .reject
  · by_cases hl : o.loneSurrogates = .onAccess
    · have e : o.policy.treatment = .strict := by simp [ReadOptions.policy, Policy.treatment, Treatment.strict, hl, hr]
      rw [e] at h
      rw [Content.treat?_of_strict (Option.isSome_iff_ne_none.1 h)]; rfl
    · have e : o.policy.treatment = o.treatment := by
        unfold ReadOptions.policy Policy.treatment ReadOptions.treatment
        cases hl' : o.loneSurrogates <;> first | exact absurd hl' hl | simp [hr]
      rwa [← e]
  · have hn : o.treatment.repeatedNames = none := by simp [ReadOptions.treatment, hr]
    by_cases hl : o.loneSurrogates = .onAccess
    · have e : o.treatment = .keepAll := by simp [ReadOptions.treatment, Treatment.keepAll, hl, hr]
      rw [e, Content.treat?_keepAll]; rfl
    · refine treat?_isSome_mono ?_ (by rw [hn]; simp) c h
      unfold ReadOptions.policy Policy.treatment ReadOptions.treatment
      cases hl' : o.loneSurrogates <;> first | exact absurd hl' hl | rfl

/-- What the tree refuses is found by the search that looks for the place. -/
theorem policy_of_treatment {o : ReadOptions} {c : Content} (h : (c.treat? (treeOptions o).treatment).isSome) :
    (c.treat? o.policy.treatment).isSome := by
  have hl : (treeOptions o).treatment.loneSurrogates = o.policy.treatment.loneSurrogates := by
    unfold ReadOptions.policy Policy.treatment ReadOptions.treatment treeOptions
    cases o.loneSurrogates <;> rfl
  by_cases hr : o.policy.treatment.repeatedNames = some .reject
  · have e : (treeOptions o).treatment = o.policy.treatment := by
      have hr' : (treeOptions o).treatment.repeatedNames = some .reject := by
        revert hr
        unfold ReadOptions.policy Policy.treatment ReadOptions.treatment treeOptions
        cases o.repeatedNames <;> simp
      generalize (treeOptions o).treatment = P at *
      generalize o.policy.treatment = Q at *
      cases P; cases Q; simp_all
    rwa [← e]
  · exact treat?_isSome_mono hl hr c h

theorem value?_isSome {p : Policy} {c : Content} : (c.treat? p.treatment).isSome = (c.value? p).isSome := by
  rw [Content.treat?_ofPolicy, Option.isSome_map]

/-! ## The names of a tree are distinct -/

theorem nodup_names_zip {α β : Type} : ∀ {ks : List α} {vs : List β}, ks.Nodup → (names (ks.zip vs)).Nodup
  | [], _, _ | _ :: _, [], _ => by simp [names]
  | k :: ks, v :: vs, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => h1 ?_, nodup_names_zip h2⟩
    obtain ⟨⟨k', _⟩, hm, e⟩ := List.mem_map.1 hm
    have e : k' = k := e
    exact e ▸ (List.of_mem_zip hm).1

mutual
theorem value_namesDistinct : ∀ j : Json, j.value.NamesDistinct
  | .null => .null
  | .bool b => .bool b
  | .number .. => .number _
  | .str _ => .string _
  | .arr ⟨es⟩ => .array (values_namesDistinct es)
  | .obj names ⟨vs⟩ => .object (nodup_names_zip (nodup_toList.2 names.distinct))
      fun ⟨_, _⟩ hm => values_namesDistinct vs _ (List.of_mem_zip hm).2
theorem values_namesDistinct : ∀ (js : List Json), ∀ v ∈ values js, v.NamesDistinct
  | [], _, h => nomatch h
  | j :: js, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact value_namesDistinct j
    · exact values_namesDistinct js v h
end

/-! ## The cases of `Json.parseBytes` -/

/-- An error of `Json.parseBytes` is one of `Doc.parseBytes`, or it is a refusal by the options of the tree. -/
theorem parseBytes_cases (a : ByteArray) (o : ReadOptions) :
    (∃ e, Doc.parseBytes a o = .error e ∧ parseBytes a o = .error e) ∨
    (∃ d j, Doc.parseBytes a o = .ok d ∧ d.root.toJson = .ok j ∧ parseBytes a o = .ok j) ∨
    ∃ d c p k, Doc.parseBytes a o = .ok d ∧ d.root.Says c ∧ c.value? o.policy = none ∧
      parseBytes a o = .error ⟨p, k⟩ ∧ outcome (D := Json) (.error ⟨p, k⟩) = .refused ∧
      Doc.Reason a (treeOptions o) k := by
  unfold parseBytes
  split
  · next e h => exact .inl ⟨e, h, rfl⟩
  · next d h =>
    split
    · next j hj => exact .inr (.inl ⟨d, j, h, hj, rfl⟩)
    · next e he =>
      obtain ⟨c, hc⟩ := d.exists_root_says
      have hv := hc.toJson_error.1 ⟨e, he⟩
      rw [(Doc.parse_says h).1] at hv
      obtain ⟨T, hT, hj⟩ := d.root_says.1 hc
      have hE := index_entry d.small d.valid hT hj
      refine .inr (.inr ?_)
      split
      · next i k hr =>
        have hS : (Doc.declaration (treeOptions o)).Says a T c :=
          Doc.declaration_says (o := o).2 ⟨(Doc.parse_says h).2.1 ▸ hT, hj⟩
        refine ⟨d, c, _, k, h, hc, hv, rfl, ?_⟩
        rcases refused?_reason d.small hT hE hr with ⟨u, rfl, h1, h2⟩ | ⟨s, rfl, h1, h2⟩
        · exact ⟨rfl, h1, T, c, hS, h2⟩
        · exact ⟨rfl, h1, T, c, hS, h2⟩
      · next hr =>
        have := policy_of_treatment ((refused?_eq_none d.small hT hE).1 hr)
        rw [value?_isSome, hv] at this; cases this

theorem declaration_says {o : ReadOptions} {a : ByteArray} {T : List Char} {c : Content} :
    (declaration o).Says a T c ↔ (Doc.declaration o).Says a T c := Iff.rfl

/-- **`Json.parseBytes` is a conforming JSON parser**, whatever the options: it returns the value of the text under the
policy that the options declare, with exact numbers. -/
theorem parse_conforms (o : ReadOptions) :
    Parser.Conforms (declaration o) (fun j => some j.value.content) (fun a => outcome (parseBytes a o)) where
  accepts {a T c c'} h hl ht := by
    have ht : c.treat? o.policy.treatment = some c' := ht
    have hs : (c.treat? o.policy.treatment).isSome := by rw [ht]; rfl
    obtain ⟨d, hd⟩ := (Doc.accepted_iff h).2 ⟨hl, treatment_of_policy hs⟩
    rcases parseBytes_cases a o with ⟨e, h1, _⟩ | ⟨_, j, _, _, h1⟩ | ⟨d', c₁, _, _, h1, h2, h3, _⟩
    · rw [hd] at h1; cases h1
    · exact ⟨j, by rw [h1]; rfl⟩
    · cases h2.unique ((Doc.parse_says h1).2.2.2 h)
      rw [value?_isSome, h3] at hs; cases hs
  returns {a T c j} h hj := by
    have hj := outcome_accepted hj
    rcases parseBytes_cases a o with ⟨_, _, h1⟩ | ⟨d, j', h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
    · rw [hj] at h1; cases h1
    · rw [hj] at h3; cases h3
      obtain ⟨ho, _, _, hr⟩ := Doc.parse_says h1
      obtain ⟨v, hv, he⟩ := (hr h).toJson_ok h2
      rw [ho] at hv
      refine ⟨v.content, j.value.content, ?_, rfl, ?_⟩
      · show c.treat? o.policy.treatment = _
        rw [Content.treat?_ofPolicy, hv]; rfl
      · exact (Value.content_matches_iff (Content.value?_namesDistinct hv) j.value_namesDistinct).2 he
    · rw [hj] at h1; cases h1
  extends_ {a j} h hj := by
    have hj := outcome_accepted hj
    rcases parseBytes_cases a o with ⟨_, _, h1⟩ | ⟨d, j', h1, _, _⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
    · rw [hj] at h1; cases h1
    · exact absurd (Doc.parse_isJson h1) h
    · rw [hj] at h1; cases h1
  truthful {a} h := by
    rcases parseBytes_cases a o with ⟨e, h1, h2⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1, h2, _⟩
    · refine (Doc.parse_truthful (o := o) ?_).1
      rw [h1]; rw [h2] at h
      obtain ⟨p, k⟩ := e
      cases k <;> first | rfl | cases h
    · rw [h1] at h; cases h
    · rw [h1, h2] at h; cases h

/-- **The order of members** in the tree of a text: in each object that of the first occurrences of the names. (The value of the
tree, `parse_conforms`, is the same for every order.) -/
theorem parse_ordered {a : ByteArray} {o : ReadOptions} {j : Json} {T : List Char} {c : Content} (h : parseBytes a o = .ok j)
    (hT : (declaration o).Says a T c) : Ordered o.policy c j := by
  rcases parseBytes_cases a o with ⟨_, _, h1⟩ | ⟨d, j', h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
  · rw [h] at h1; cases h1
  · rw [h] at h3; cases h3
    obtain ⟨ho, _, _, hr⟩ := Doc.parse_says h1
    exact ho ▸ (hr hT).toJson_ordered h2
  · rw [h] at h1; cases h1

/-- What is over a limit is refused. -/
theorem parse_enforces (o : ReadOptions) : Parser.Enforces (declaration o) (fun a => outcome (parseBytes a o)) := by
  rintro a T c j (h | ⟨_, h, _⟩) hj
  · have hj := outcome_accepted hj
    rcases parseBytes_cases a o with ⟨_, _, h1⟩ | ⟨d, _, h1, _, _⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
    · rw [hj] at h1; cases h1
    · exact ((Doc.accepted_iff h).1 ⟨d, h1⟩).1
    · rw [hj] at h1; cases h1
  · exact h.elim

/-! ## Errors -/

/-- **The kind of an error is true**, for the options that a tree is read with: `onAccess` and `keepAll` mean
`reject` (`treeOptions`). -/
theorem parse_reason {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e) :
    Doc.Reason a (treeOptions o) e.kind := by
  rcases parseBytes_cases a o with ⟨e', h1, h2⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1, _, h2⟩
  · rw [h] at h2; cases h2
    have hr := Doc.parse_reason h1
    obtain ⟨p, k⟩ := e
    cases k with
    | unexpected | controlCharacter | invalidUtf8 => exact hr
    | overLimit w => cases w <;> exact hr
    | loneSurrogate u => exact ⟨by simp [treeOptions, hr.1], hr.2⟩
    | repeatedName s =>
      obtain ⟨h3, T, c, h4, ms, h5, h6⟩ := hr
      refine ⟨by simp [treeOptions, h3], T, c, h4, ms, h5, fun hn => h6 ?_⟩
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn ⊢
      refine hn.imp fun hne he => hne ?_
      revert he
      unfold Treatment.string ReadOptions.treatment treeOptions
      cases o.loneSurrogates with
      | onAccess => intro he; rw [Option.some.inj he]
      | reject | replace => exact id
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1; exact h2

/-- **Where it is reported that a text is not JSON**: as for `Doc.parse_error`. -/
theorem parse_error {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hn : outcome (parseBytes a o) = .notJson) : Doc.parseBytes a o = .error e ∧ outcome (Doc.parseBytes a o) = .notJson := by
  rcases parseBytes_cases a o with ⟨e', h1, h2⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1, h2, _⟩
  · rw [h] at h2 hn; cases h2
    refine ⟨h1, ?_⟩
    rw [h1]
    obtain ⟨p, k⟩ := e
    cases k <;> first | rfl | cases hn
  · rw [h] at h1; cases h1
  · rw [h1, h2] at hn; cases hn

end Json

/-! ## Strings

The theorems above are for bytes. Here they are stated in terms of the characters of a string, in one line each. -/

/-- The text that stands in `s`: all its characters, but without a byte order mark at the start if the options skip it. -/
@[expose] def ReadOptions.textIn (o : ReadOptions) (s : String) : List Char :=
  match o.skipBom with
  | false => s.toList
  | true => match s.toList with
    | '\uFEFF' :: T => T
    | T => T

theorem toUTF8_eq (s : String) : s.toUTF8.data.toList = utf8String s.toList := (utf8String_toList s).symm

/-- The input `s.toUTF8` is the text that stands in `s`, and no other. -/
theorem Doc.declaration_says_string {o : ReadOptions} {s : String} {T : List Char} {c : Content} :
    (declaration o).Says s.toUTF8 T c ↔ T = o.textIn s ∧ JsonText T c := by
  have hm : ∀ T' : List Char, ¬ JsonText ('\uFEFF' :: T') c := fun T' h =>
    not_isJsonBytes_byteOrderMark_append (bs := utf8String T') ⟨c, '\uFEFF' :: T', by simp [utf8String, byteOrderMark], h⟩
  unfold ParserDeclaration.Says declaration ReadOptions.textIn
  simp only [utf8Array_eq, toUTF8_eq, utf8String_inj]
  refine and_congr_left fun hj => ?_
  cases o.skipBom with
  | false => simp
  | true =>
    simp only [true_and]
    split
    · next T' e =>
      rw [e]
      constructor
      · rintro (rfl | h)
        · exact absurd hj (hm _)
        · exact (List.cons.inj h).2
      · rintro rfl; exact .inr rfl
    · next h =>
      constructor
      · rintro (h' | h')
        · exact h'
        · exact absurd h'.symm (h _)
      · exact .inl

/-- Without limits every text is admitted that is smaller than the memory that a machine can address. -/
theorem ReadOptions.admits_of_no_limits {o : ReadOptions} (ho : o.limits = {}) {T : List Char} {c : Content}
    (h : (utf8String T).length < USize.size) : o.limit.Admits T c := by
  unfold ReadOptions.limit
  rw [ho]
  refine ⟨?_, fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  intro m hm
  have hm : some (USize.size - 1) = some m := hm
  cases hm
  omega

theorem ReadOptions.textIn_length (o : ReadOptions) (s : String) :
    (utf8String (o.textIn s)).length ≤ s.utf8ByteSize := by
  have e : (utf8String s.toList).length = s.utf8ByteSize := by rw [utf8String_toList]; simp
  rw [← e]
  unfold ReadOptions.textIn
  split
  · exact Nat.le_refl _
  · split
    · next h => rw [h]; simp [utf8String]
    · exact Nat.le_refl _

/-- **What `Doc.parse` accepts** is JSON, within the limits and not refused by the options; the document says what the
text says. -/
theorem Doc.parse_ok {s : String} {o : ReadOptions} {d : Doc} (h : parse s o = .ok d) :
    ∃ c, JsonText (o.textIn s) c ∧ o.limit.Admits (o.textIn s) c ∧ (c.treat? o.treatment).isSome ∧ d.root.Says c := by
  obtain ⟨T, c, hT⟩ := parse_isJson h
  obtain ⟨rfl, hj⟩ := declaration_says_string.1 hT
  obtain ⟨h1, h2⟩ := (accepted_iff hT).1 ⟨d, h⟩
  exact ⟨c, hj, h1, h2, (parse_says h).2.2.2 hT⟩

/-- **`Doc.parse` accepts** every JSON text within the limits that the options do not refuse. -/
theorem Doc.parse_exists {s : String} {o : ReadOptions} {c : Content} (h : JsonText (o.textIn s) c)
    (hl : o.limit.Admits (o.textIn s) c) (ht : (c.treat? o.treatment).isSome) : ∃ d, parse s o = .ok d :=
  (accepted_iff (declaration_says_string.2 ⟨rfl, h⟩)).2 ⟨hl, ht⟩

/-- **What `Json.parse` accepts** is JSON and within the limits; the tree has the value of the text under the policy of the
options (`ReadOptions.policy`). -/
theorem Json.parse_ok {s : String} {o : ReadOptions} {j : Json} (h : parse s o = .ok j) :
    ∃ c v, JsonText (o.textIn s) c ∧ o.limit.Admits (o.textIn s) c ∧ c.value? o.policy = some v ∧ v.Equiv j.value := by
  rcases parseBytes_cases s.toUTF8 o with ⟨_, _, h1⟩ | ⟨d, j', h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
  · cases h.symm.trans h1
  · cases h.symm.trans h3
    obtain ⟨c, hj, hl, _, hs⟩ := Doc.parse_ok h1
    obtain ⟨v, hv, he⟩ := hs.toJson_ok h2
    exact ⟨c, v, hj, hl, (Doc.parse_says h1).1 ▸ hv, he⟩
  · cases h.symm.trans h1

/-- **`Json.parse` accepts** every JSON text within the limits that has a value under the policy of the options. -/
theorem Json.parse_exists {s : String} {o : ReadOptions} {c : Content} (h : JsonText (o.textIn s) c)
    (hl : o.limit.Admits (o.textIn s) c) (hv : (c.value? o.policy).isSome) : ∃ j, parse s o = .ok j := by
  have ht : (c.treat? o.policy.treatment).isSome := by rw [value?_isSome]; exact hv
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨j, hj⟩ := (parse_conforms o).accepts (Doc.declaration_says_string.2 ⟨rfl, h⟩) hl hc
  exact ⟨j, outcome_accepted hj⟩

end JsonLib
