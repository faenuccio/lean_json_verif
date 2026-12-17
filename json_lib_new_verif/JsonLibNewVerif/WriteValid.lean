/-
# What is written is JSON

`Json.text_valueText`: the text of the model is a value of the grammar and says exactly what the tree means, whatever
whitespace is inserted. `write_strict`, `write_conforms` and their counterparts for bytes and for appending: the same for
the functions of the library, for every tree and all options.
-/
module

public import JsonLibNewVerif.WriteText
public import JsonLibNewVerif.Conforms
public import JsonLibNew.Write
-- `Nat.digitChar` and the operations of `IO` are not exposed
import all Init.Data.Repr
import all Init.System.ST
import all Init.System.IO

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

/-! ## Strings -/

/-- `Nat.digitChar` of a value below 16 is a hexadecimal digit of that value. -/
theorem digitChar_hexDig : ∀ d < 16, IsHexDig (Nat.digitChar d) ∧ hexVal (Nat.digitChar d) = d := by
  intro d hd; revert d; decide

theorem unitText_uEscape {n : Nat} (h : n < 65536) : UEscape (unitText n) n := by
  obtain ⟨ha, ha'⟩ := digitChar_hexDig (n / 4096) (by omega)
  obtain ⟨hb, hb'⟩ := digitChar_hexDig (n / 256 % 16) (by omega)
  obtain ⟨hc, hc'⟩ := digitChar_hexDig (n / 16 % 16) (by omega)
  obtain ⟨hd, hd'⟩ := digitChar_hexDig (n % 16) (by omega)
  exact ⟨_, _, _, _, rfl, ha, hb, hc, hd, by rw [JsonSpec.hex4, ha', hb', hc', hd']; omega⟩

theorem unitText_units : ∀ us : List UInt16, CharsText (us.flatMap fun u => unitText u.toNat) us
  | [] => .nil
  | u :: us => by
    have := CharsText.unicode (unitText_uEscape u.toNat_lt) (unitText_units us)
    rwa [UInt16.ofNat_toNat] at this

theorem charsText_one {cs : List Char} {us : List UInt16} (h : CharText cs us) : CharsText cs us := by
  simpa using CharsText.cons h .nil

/-- What is written for a character stands for this character. -/
theorem escapedText_charsText (ascii : Bool) (c : Char) : CharsText (escapedText ascii c) (utf16 c) := by
  unfold escapedText
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h1 h2 h3 =>
    split
    · exact unitText_units _
    · exact charsText_one (.unescaped ⟨h3, h1, h2⟩)
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  split
  · next h => subst h; exact charsText_one (.escape (by decide))
  · rw [utf16_of_lt (by omega)]
    exact charsText_one (.unicode (unitText_uEscape (by omega)))

theorem charsText_concat {cs ds : List Char} {us vs : List UInt16} (h : CharsText cs us) (h' : CharsText ds vs) :
    CharsText (cs ++ ds) (us ++ vs) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => rw [List.append_assoc, List.append_assoc]; exact .cons h ih

theorem stringText_stringText (ascii : Bool) (s : String) : StringText (stringText ascii s) (utf16String s.toList) := by
  refine ⟨s.toList.flatMap (escapedText ascii), rfl, ?_⟩
  induction s.toList with
  | nil => exact .nil
  | cons c cs ih => exact charsText_concat (escapedText_charsText ascii c) ih

/-! ## Values -/

/-- Nothing but whitespace is inserted. -/
structure Space.Ok (sp : Space) : Prop where
  first : ∀ d, Ws (sp.first d).toList
  next : ∀ d, Ws (sp.next d).toList
  last : ∀ d, Ws (sp.last d).toList
  colon : Ws sp.colon.toList

theorem structural {c : Char} {w : List Char} (h : Ws w) : Structural c (c :: w) := ⟨[], w, rfl, .nil, h⟩

theorem structural_end {c : Char} {w : List Char} (h : Ws w) : Structural c (w ++ [c]) := ⟨w, [], rfl, h, .nil⟩

end Internal

variable {sp : Space}

mutual
/-- **The text of a tree says what the tree means**, whatever whitespace is inserted. -/
theorem Json.text_valueText (hs : sp.Ok) (ascii : Bool) (d : Nat) :
    ∀ j : Json, ValueText .none (j.text sp ascii d) j.value.content
  | .null => .null_
  | .bool true => .true_
  | .bool false => .false_
  | .num n => .number (numberText_numberText n sp.js)
  | .str s => .string (stringText_stringText ascii s)
  | .arr ⟨[]⟩ => .array (.empty (.of_char '[') (.of_char ']'))
  | .arr ⟨v :: vs⟩ => by
    obtain ⟨cs, w, e, h, hw⟩ := Json.elementsText_elementsText hs ascii (d + 1) true (v :: vs) (by simp)
    rw [Json.text, e]
    have := ArrayText.elements (structural (c := '[') (hs.first (d + 1))) h (structural_end hw)
    exact .array (by simpa [Space.before] using this)
  | .obj ns ⟨vs⟩ => by
    by_cases hk : ns.keys.toList ≠ [] ∧ vs ≠ []
    · obtain ⟨cs, w, e, h, hw⟩ := Json.membersText_membersText hs ascii (d + 1) true vs ns.keys.toList hk.1 hk.2
      rw [Json.text, e]
      have := ObjectText.members (structural (c := '{') (hs.first (d + 1))) h (structural_end hw)
      exact .object (by simpa [Space.before] using this)
    · have e : Json.text sp ascii d (.obj ns ⟨vs⟩) = ['{'] ++ ['}'] ∧
          (Json.obj ns ⟨vs⟩).value = .object [] := by
        rw [Json.text, Json.value]
        cases vs with
        | nil => exact ⟨by simp [Json.membersText, Space.closing], by simp [Json.values]⟩
        | cons v vs =>
          have : ns.keys.toList = [] := Classical.byContradiction fun h => hk ⟨h, by simp⟩
          rw [this]
          exact ⟨by simp [Json.membersText, Space.closing], by simp⟩
      rw [e.1, e.2]
      exact .object (.empty (.of_char '{') (.of_char '}'))

theorem Json.elementsText_elementsText (hs : sp.Ok) (ascii : Bool) (d : Nat) (first : Bool) :
    ∀ vs : List Json, vs ≠ [] → ∃ cs w, Json.elementsText sp ascii d first vs = sp.before d first ++ cs ++ (w ++ [']']) ∧
      ElementsText .none cs (Value.contents (Json.values vs)) ∧ Ws w
  | [], h => absurd rfl h
  | [v], _ => ⟨v.text sp ascii d, (sp.last (d - 1)).toList, by simp [Json.elementsText, Space.closing],
      .single (Json.text_valueText hs ascii d v), hs.last _⟩
  | v :: v' :: vs, _ => by
    obtain ⟨cs, w, e, h, hw⟩ := Json.elementsText_elementsText hs ascii d false (v' :: vs) (by simp)
    refine ⟨v.text sp ascii d ++ (',' :: (sp.next d).toList) ++ cs, w, ?_,
      .cons (Json.text_valueText hs ascii d v) (structural (hs.next d)) h, hw⟩
    rw [Json.elementsText, e]
    simp [Space.before]

theorem Json.membersText_membersText (hs : sp.Ok) (ascii : Bool) (d : Nat) (first : Bool) :
    ∀ (vs : List Json) (ks : List String), ks ≠ [] → vs ≠ [] →
      ∃ cs w, Json.membersText sp ascii d first ks vs = sp.before d first ++ cs ++ (w ++ ['}']) ∧
        MembersText .none cs (Value.memberContents ((ks.map String.toList).zip (Json.values vs))) ∧ Ws w
  | [], _, _, h | _ :: _, [], h, _ => absurd rfl h
  | v :: vs, k :: ks, _, _ => by
    have hm := MemberText.mk (stringText_stringText ascii k) (structural (c := ':') hs.colon)
      (Json.text_valueText hs ascii d v)
    by_cases hk : ks ≠ [] ∧ vs ≠ []
    · obtain ⟨cs, w, e, h, hw⟩ := Json.membersText_membersText hs ascii d false vs ks hk.1 hk.2
      refine ⟨_, w, ?_, .cons hm (structural (hs.next d)) h, hw⟩
      rw [Json.membersText, e]
      simp [Space.before]
    · refine ⟨stringText ascii k ++ ':' :: sp.colon.toList ++ v.text sp ascii d, (sp.last (d - 1)).toList, ?_, ?_,
        hs.last _⟩
      · rw [Json.membersText]
        cases vs with
        | nil => simp [Json.membersText, Space.closing]
        | cons v vs =>
          have : ks = [] := Classical.byContradiction fun h => hk ⟨h, by simp⟩
          simp [this, Json.membersText, Space.closing]
      · have : (ks.map String.toList).zip (Json.values vs) = [] := by
          cases vs with
          | nil => simp [Json.values]
          | cons v vs =>
            have : ks = [] := Classical.byContradiction fun h => hk ⟨h, by simp⟩
            simp [this]
        rw [List.map_cons, Json.values, List.zip_cons_cons, this]
        exact .single hm
end

/-! ## The functions of the library -/

private theorem est_lawful (ε σ : Type) : LawfulMonad (EST ε σ) := .mk'
  (id_map := fun x => by
    funext w; show EST.bind x (fun a => EST.pure (id a)) w = x w
    unfold EST.bind; cases x w <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext w; show EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    unfold EST.bind; cases x w <;> rfl)

/-- The laws of a monad hold for `IO`. -/
theorem io_lawful : LawfulMonad IO := est_lawful IO.Error IO.RealWorld

theorem Layout.space_ok (l : Layout) : l.space.Ok := by
  have nil : Ws "".toList := by intro c h; simp at h
  cases l with
  | compact => exact ⟨fun _ => nil, fun _ => nil, fun _ => nil, nil⟩
  | indent w =>
    have line : ∀ n, Ws (lineAt n).toList := by
      intro n c h
      rw [lineAt, pushMany_toList] at h
      rcases List.mem_append.1 h with h | h
      · exact .inr (.inr (.inl (by simpa using h)))
      · exact .inl (List.eq_of_mem_replicate h)
    exact ⟨fun _ => line _, fun _ => line _, fun _ => line _, by intro c h; exact .inl (by simpa [space] using h)⟩

namespace Json

theorem writeValue_toList (sp : Space) (ascii : Bool) (j : Json) (out : String) :
    (Id.run (writeValue pure sp ascii j out)).toList = out.toList ++ j.text sp ascii 0 := by
  obtain ⟨ps, s, h, e, h'⟩ := writeValue_yields (m := Id) (put := fun _ => ()) (silent := True) (sp := sp) (ascii := ascii)
    (flush := pure) (fun s => .pure s) j out
  rw [h trivial] at e h'
  rw [e, ← h']; rfl

/-- The text is that of the model. -/
theorem write_toList (j : Json) (o : WriteOptions) : (j.write o).toList = j.text o.layout.space o.asciiOnly 0 := by
  rw [write, writeValue_toList]; simp

/-- **What is written is a JSON text, and says exactly what the tree means**, for every tree and all options. -/
theorem write_jsonText (j : Json) (o : WriteOptions) : JsonText (j.write o).toList j.value.content := by
  rw [write_toList]
  have := Json.text_valueText (o.layout.space_ok) o.asciiOnly 0 j
  exact (show JsonTextWithin .none _ _ from ⟨[], _, [], .nil, .nil, by rw [List.nil_append, List.append_nil], this⟩).jsonText

/-- **Theorem 7.** In the strict reading the text has the value of the tree: no name is repeated and no surrogate stands
alone. -/
theorem write_strict (j : Json) (o : WriteOptions) : StrictText (j.write o).toList j.value :=
  strictText_iff.2 ⟨write_jsonText j o, value_namesDistinct j⟩

theorem writeBytes_strict (j : Json) (o : WriteOptions) : StrictBytes (j.writeBytes o).data.toList j.value := by
  obtain ⟨c, h, hv⟩ := write_strict j o
  exact ⟨c, ⟨_, utf8String_toList _, h⟩, hv⟩

/-- `appendTo` appends what `write` returns without options. -/
theorem appendTo_eq (j : Json) (out : String) : j.appendTo out = out ++ j.write := by
  rw [← toList_inj, String.toList_append, write_toList, appendTo, writeValue_toList]

theorem treat?_value (j : Json) : j.value.content.treat? .strict = some j.value.content := by
  rw [show Treatment.strict = Policy.strict.treatment from rfl, Content.treat?_ofPolicy,
    (value_namesDistinct j).value?_content, Option.map_some]

/-- **`write` is a conforming JSON generator**, whatever the options. It writes every tree, with its numbers exactly. -/
theorem write_conforms (o : WriteOptions) :
    Generator.Conforms .string (fun j : Json => some j.value.content) (fun j => some (j.write o)) where
  writes {j s} h := by
    cases h
    exact ⟨_, _, _, (String.ofList_toList : String.ofList (j.write o).toList = _), write_jsonText j o, rfl, treat?_value j, Content.Matches.refl (fun _ => rfl) _⟩
  total _ _ := ⟨_, rfl⟩

theorem writeBytes_conforms (o : WriteOptions) :
    Generator.Conforms .utf8Array (fun j : Json => some j.value.content) (fun j => some (j.writeBytes o)) where
  writes {j b} h := by
    cases h
    exact ⟨_, _, _, Doc.utf8Array_eq.2 (utf8String_toList _), write_jsonText j o, rfl, treat?_value j,
      Content.Matches.refl (fun _ => rfl) _⟩
  total _ _ := ⟨_, rfl⟩

/-- **`writeTo` writes the text of `write`**, in pieces, in order, and nothing else. -/
theorem writeTo_eq (h : IO.FS.Stream) (j : Json) (o : WriteOptions) :
    ∃ ps : List String, ps.flatMap String.toList = (j.write o).toList ∧ j.writeTo h o = ps.forM h.putStr := by
  have := io_lawful
  obtain ⟨ps, s, _, e, h'⟩ := writeValue_yields (m := IO) (put := h.putStr) (silent := False) (sp := o.layout.space)
    (ascii := o.asciiOnly) (flush := fun out => if 65536 < out.utf8ByteSize then do h.putStr out; return "" else return out)
    (fun s => by
      split
      · exact ⟨[s], "", fun h => h.elim, by simp, by simp⟩
      · exact .pure s) j ""
  refine ⟨ps ++ [s], by rw [write_toList]; simpa using h', ?_⟩
  unfold writeTo
  simp only
  rw [e]
  simp [List.forM_append]

end Json

end JsonLib
