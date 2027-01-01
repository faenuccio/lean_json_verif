/-
# The text that is written

`Json.text` is the model of the writer: a recursive function to characters, with the whitespace between the parts as a
parameter. `writeValue_yields`: the loop with its stack writes exactly this text, all at once or in pieces.
-/
module

public import JsonLibVerif.WriteNumber
public import JsonLibVerif.Tree
-- Not needed to compile. Without it Lean generates some lemmas about `writeValue` here a second time, with other proofs, and
-- `lake comparator` does not accept two versions.
public import JsonLib.Internal.Append

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

/-! ## Strings -/

@[expose] def unitText (n : Nat) : List Char :=
  ['\\', 'u', Nat.digitChar (n / 4096), Nat.digitChar (n / 256 % 16), Nat.digitChar (n / 16 % 16), Nat.digitChar (n % 16)]

/-- One character of a string. -/
@[expose] def escapedText (ascii : Bool) (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if 0x20 ≤ c.toNat then
    if ascii ∧ 0x80 ≤ c.toNat then (utf16 c).flatMap fun u => unitText u.toNat else [c]
  else if c = '\n' then ['\\', 'n']
  else if c = '\t' then ['\\', 't']
  else if c = '\r' then ['\\', 'r']
  else if c = '\x08' then ['\\', 'b']
  else if c = '\x0c' then ['\\', 'f']
  else unitText c.toNat

/-- A string with its quotation marks. -/
@[expose] def stringText (ascii : Bool) (s : String) : List Char :=
  '"' :: s.toList.flatMap (escapedText ascii) ++ ['"']

theorem pushUnit_toList (out : String) (n : Nat) : (pushUnit out n).toList = out.toList ++ unitText n := by
  simp [pushUnit, unitText, String.toList_append, String.toList_push]

theorem pushEscaped_toList (ascii : Bool) (out : String) (c : Char) :
    (pushEscaped ascii out c).toList = out.toList ++ escapedText ascii c := by
  have hc := (toNat_range c).2
  unfold pushEscaped escapedText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · simp
  split
  · simp
  split
  · split
    · unfold utf16
      split
      · next h => simp [pushUnit_toList, UInt16.toNat_ofNat', Nat.mod_eq_of_lt h]
      · next h =>
        simp [pushUnit_toList, UInt16.toNat_ofNat',
          Nat.mod_eq_of_lt (show 0xD800 + (c.toNat - 0x10000) / 0x400 < 65536 by omega),
          Nat.mod_eq_of_lt (show 0xDC00 + (c.toNat - 0x10000) % 0x400 < 65536 by omega)]
    · simp
  repeat' split
  all_goals simp [pushUnit_toList]

theorem allCopied_spec {ascii : Bool} {s : String} {i : Nat} (h : allCopied ascii s i = true) :
    ∀ b ∈ s.toByteArray.data.toList.drop i, isCopied ascii b = true := by
  fun_induction allCopied ascii s i with
  | case1 i hi ih =>
    rw [Bool.and_eq_true] at h
    have hi' : i < s.toByteArray.data.toList.length := by
      rw [Array.length_toList]; exact hi
    rw [List.drop_eq_getElem_cons hi']
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb
  | case2 i hi =>
    intro b hb
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hi)] at hb
    cases hb

theorem isCopied_iff {ascii : Bool} {b : UInt8} :
    isCopied ascii b = true ↔ 0x20 ≤ b.toNat ∧ b.toNat ≠ 0x22 ∧ b.toNat ≠ 0x5C ∧ (ascii = true → b.toNat < 0x80) := by
  have h1 : b ≠ 0x22 ↔ b.toNat ≠ 0x22 := by rw [ne_eq, ← UInt8.toNat_inj]; rfl
  have h2 : b ≠ 0x5C ↔ b.toNat ≠ 0x5C := by rw [ne_eq, ← UInt8.toNat_inj]; rfl
  unfold isCopied
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, h1, h2, UInt8.le_iff_toNat_le,
    UInt8.lt_iff_toNat_lt]
  cases ascii <;> simp [and_assoc]

/-- A character whose bytes are all copied stands for itself. -/
theorem escapedText_copied {ascii : Bool} {c : Char} (h : ∀ b ∈ utf8 c, isCopied ascii b = true) :
    escapedText ascii c = [c] := by
  have hc := (toNat_range c).2
  simp only [isCopied_iff] at h
  by_cases hn : c.toNat < 0x80
  · have hb := h (.ofNat c.toNat) (by unfold utf8; simp only; rw [ite_eq_left (by omega)]; simp)
    rw [UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)] at hb
    unfold escapedText
    rw [ite_eq_right (by rintro rfl; exact hb.2.1 rfl), ite_eq_right (by rintro rfl; exact hb.2.2.1 rfl),
      ite_eq_left hb.1, ite_eq_right (by omega)]
  · have ha : ascii = false := by
      cases ascii with
      | false => rfl
      | true =>
        exfalso
        unfold utf8 at h
        simp only at h
        rw [ite_eq_right (by omega)] at h
        repeat' split at h
        all_goals
          have h := (h _ List.mem_cons_self).2.2.2 trivial
          rw [UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)] at h
          omega
    unfold escapedText
    rw [ite_eq_right (by rintro rfl; exact hn (by decide)), ite_eq_right (by rintro rfl; exact hn (by decide)),
      ite_eq_left (by omega), ite_eq_right (by simp [ha])]

theorem foldl_pushEscaped (ascii : Bool) (cs : List Char) (out : String) :
    (cs.foldl (pushEscaped ascii) out).toList = out.toList ++ cs.flatMap (escapedText ascii) := by
  induction cs generalizing out with
  | nil => simp
  | cons c cs ih => rw [List.foldl_cons, ih, pushEscaped_toList]; simp

theorem pushString_toList (ascii : Bool) (out s : String) :
    (pushString ascii out s).toList = out.toList ++ stringText ascii s := by
  unfold pushString stringText
  simp only
  split
  · next h =>
    have h := allCopied_spec h
    rw [List.drop_zero, ← utf8String_toList] at h
    have e : s.toList.flatMap (escapedText ascii) = s.toList := by
      generalize s.toList = cs at h
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        rw [utf8String, List.flatMap_cons] at h
        rw [List.flatMap_cons, escapedText_copied fun b hb => h b (List.mem_append_left _ hb),
          ih fun b hb => h b (List.mem_append_right _ hb)]
        rfl
    rw [e]; simp
  · rw [String.toList_push, String.foldl_eq_foldl_toList, foldl_pushEscaped]; simp

end Internal

/-! ## The model -/

namespace Internal.Space

variable (sp : Space)

/-- What stands before an element at depth `d`. -/
@[expose] def before (d : Nat) (first : Bool) : List Char :=
  if first then (sp.first d).toList else ',' :: (sp.next d).toList

/-- The end of an array or object with elements at depth `d`; `first`: there are none. -/
@[expose] def closing (d : Nat) (first : Bool) (c : Char) : List Char :=
  (if first then [] else (sp.last (d - 1)).toList) ++ [c]

end Internal.Space

mutual
/-- The text of a tree, whose elements stand at depth `d + 1`. -/
@[expose] def Json.text (sp : Space) (ascii : Bool) (d : Nat) : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .number n c x h => numberText ⟨n, c, x, h⟩ sp.js sp.zeros
  | .str s => stringText ascii s
  | .arr ⟨es⟩ => '[' :: Json.elementsText sp ascii (d + 1) true es
  | .obj ns ⟨vs⟩ => '{' :: Json.membersText sp ascii (d + 1) true ns.keys.toList vs

/-- The elements of an array and its end. -/
@[expose] def Json.elementsText (sp : Space) (ascii : Bool) (d : Nat) (first : Bool) : List Json → List Char
  | [] => sp.closing d first ']'
  | v :: vs => sp.before d first ++ Json.text sp ascii d v ++ Json.elementsText sp ascii d false vs

/-- The members of an object and its end. -/
@[expose] def Json.membersText (sp : Space) (ascii : Bool) (d : Nat) (first : Bool) (ks : List String) :
    List Json → List Char
  | [] => sp.closing d first '}'
  | v :: vs => match ks with
    | [] => sp.closing d first '}'
    | k :: ks => sp.before d first ++ stringText ascii k ++ ':' :: sp.colon.toList ++ Json.text sp ascii d v ++
        Json.membersText sp ascii d false ks vs
end

@[simp] theorem Json.text_num (sp : Space) (ascii : Bool) (d : Nat) (n : JsonNumber) :
    (Json.num n).text sp ascii d = numberText n sp.js sp.zeros := by
  cases n; rfl

namespace Internal

variable {sp : Space} {ascii : Bool}

/-- The elements from `i` on and the end. -/
@[expose] def tailText (sp : Space) (ascii : Bool) (isObject : Bool) (ns : Array String) (vs : Array Json) (i d : Nat) :
    List Char :=
  if isObject then Json.membersText sp ascii d (i = 0) (ns.toList.drop i) (vs.toList.drop i)
  else Json.elementsText sp ascii d (i = 0) (vs.toList.drop i)

/-- What is written after an array or object at depth `d`. -/
@[expose] def Around.text (sp : Space) (ascii : Bool) : Around → Nat → List Char
  | .nil, _ => []
  | .cons o ns vs i rest, d => tailText sp ascii o ns vs i d ++ rest.text sp ascii (d - 1)

/-! ## The loop -/

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The action puts some pieces of text and returns the rest; together they are `t`. If it is `silent`, there are no
pieces. -/
@[expose] def Yields (put : String → m Unit) (silent : Prop) (act : m String) (t : List Char) : Prop :=
  ∃ (ps : List String) (last : String), (silent → ps = []) ∧
    act = (do ps.forM put; return last) ∧ ps.flatMap String.toList ++ last.toList = t

variable {put : String → m Unit} {silent : Prop}

theorem Yields.pure (s : String) : Yields put silent (pure s) s.toList := ⟨[], s, fun _ => rfl, by simp, by simp⟩

theorem Yields.bind {a : m String} {f : String → m String} {x y : List Char} (h : Yields put silent a x)
    (hf : ∀ s : String, ∀ p, x = p ++ s.toList → Yields put silent (f s) (s.toList ++ y)) :
    Yields put silent (a >>= f) (x ++ y) := by
  obtain ⟨ps, s, h1, rfl, rfl⟩ := h
  obtain ⟨qs, t, h2, e, h3⟩ := hf s _ rfl
  refine ⟨ps ++ qs, t, fun h => by rw [h1 h, h2 h]; rfl, ?_, ?_⟩
  · simp [e, List.forM_append]
  · rw [List.flatMap_append, List.append_assoc, h3, List.append_assoc]

theorem pushScalar_toList {out : String} {j : Json} {d : Nat} (ha : ∀ es, j ≠ .arr es) (ho : ∀ ns vs, j ≠ .obj ns vs) :
    (pushScalar ascii sp.js sp.zeros out j).toList = out.toList ++ j.text sp ascii d := by
  cases j with
  | arr es => exact absurd rfl (ha es)
  | obj ns vs => exact absurd rfl (ho ns vs)
  | bool b => cases b <;> simp [pushScalar, Json.text]
  | num n => obtain ⟨neg, c, x, h⟩ := n; exact pushNumber_toList out ⟨neg, c, x, h⟩ sp.js sp.zeros
  | str s => exact pushString_toList ascii out s
  | null => simp [pushScalar, Json.text]

theorem writeFrom_yields {flush : String → m String} (hf : ∀ s, Yields put silent (flush s) s.toList) :
    ∀ (n : Nat) {isObject : Bool} {names : Array String} {values : Array Json} {i depth : Nat} {rest : Around}
      {out : String}, sizeOf (values.toList.drop i) + rest.remaining ≤ n →
      Yields put silent (writeFrom flush sp ascii isObject names values i depth rest out)
        (out.toList ++ (tailText sp ascii isObject names values i depth ++ rest.text sp ascii (depth - 1))) := by
  intro n
  induction n with
  | zero =>
    intro o names values i depth rest out h
    have : 0 < sizeOf (values.toList.drop i) := by cases values.toList.drop i <;> simp <;> omega
    omega
  | succ n ih =>
    intro o names values i depth rest out hn
    rw [writeFrom]
    refine (hf out).bind fun out _ _ => ?_
    split
    · next h =>
      have hs := sizeOf_drop h.1
      have hd : values.toList.drop i = values[i] :: values.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using h.1)]; simp
      -- the text of one element
      have e : out.toList ++ (tailText sp ascii o names values i depth ++ rest.text sp ascii (depth - 1)) =
          (let out := if i = 0 then out ++ sp.first depth else out.push ',' ++ sp.next depth
            if o then (pushString ascii out (names.getD i "")).push ':' ++ sp.colon else out).toList ++
          (values[i].text sp ascii depth ++
            (tailText sp ascii o names values (i + 1) depth ++ rest.text sp ascii (depth - 1))) := by
        have e1 : (if i = 0 then out ++ sp.first depth else out.push ',' ++ sp.next depth).toList =
            out.toList ++ sp.before depth (i = 0) := by
          unfold Space.before; split <;> simp [*]
        unfold tailText
        rw [hd]
        cases o with
        | false => simp [Json.elementsText, e1]
        | true =>
          have hk : i < names.size := h.2.resolve_left (by simp)
          have : names.toList.drop i = names.getD i "" :: names.toList.drop (i + 1) := by
            rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp [hk]
          simp [Json.membersText, this, e1, pushString_toList]
      rw [e]
      simp only
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs ⊢
        have := ih (isObject := false) (names := #[]) (values := es) (i := 0) (depth := depth + 1)
          (rest := .cons o names values (i + 1) rest) (out := out'.push '[') (by
            obtain ⟨es⟩ := es
            simp [Around.remaining] at hs ⊢; omega)
        obtain ⟨es⟩ := es
        simpa [tailText, Json.text, Around.text] using this
      · next ns vs hes =>
        rw [hes] at hs ⊢
        have := ih (isObject := true) (names := ns.keys) (values := vs) (i := 0) (depth := depth + 1)
          (rest := .cons o names values (i + 1) rest) (out := out'.push '{') (by
            obtain ⟨vs⟩ := vs
            simp [Around.remaining] at hs ⊢; omega)
        obtain ⟨vs⟩ := vs
        simpa [tailText, Json.text, Around.text] using this
      · next h1 h2 =>
        have := ih (isObject := o) (names := names) (values := values) (i := i + 1) (depth := depth)
          (rest := rest) (out := pushScalar ascii sp.js sp.zeros out' values[i]) (by omega)
        rwa [pushScalar_toList (sp := sp) (d := depth) h1 h2, List.append_assoc] at this
    · next h =>
      have e : out.toList ++ tailText sp ascii o names values i depth =
          ((if i = 0 then out else out ++ sp.last (depth - 1)).push (if o then '}' else ']')).toList := by
        have e1 : ∀ c, ((if i = 0 then out else out ++ sp.last (depth - 1)).push c).toList =
            out.toList ++ sp.closing depth (i = 0) c := by
          intro c; unfold Space.closing; split <;> simp [*]
        rw [e1]
        unfold tailText
        cases o with
        | false =>
          have : values.toList.drop i = [] := List.drop_eq_nil_of_le (by simp at h ⊢; exact h)
          simp [this, Json.elementsText]
        | true =>
          by_cases hv : i < values.size
          · have hd : values.toList.drop i = values[i] :: values.toList.drop (i + 1) := by
              rw [List.drop_eq_getElem_cons (by simpa using hv)]; simp
            have : names.toList.drop i = [] := List.drop_eq_nil_of_le (by simp [hv] at h ⊢; exact h)
            simp [this, hd, Json.membersText]
          · have : values.toList.drop i = [] := List.drop_eq_nil_of_le (by simp at hv ⊢; exact hv)
            simp [this, Json.membersText]
      rw [← List.append_assoc, e]
      simp only
      generalize String.push _ _ = out'
      split
      · simpa [Around.text] using Yields.pure (put := put) (silent := silent) out'
      · next o ns vs i' rest =>
        exact ih (by simp only [Around.remaining] at hn; omega)

/-- **The loop writes the text of the model.** -/
theorem writeValue_yields {flush : String → m String} (hf : ∀ s, Yields put silent (flush s) s.toList) (j : Json)
    (out : String) : Yields put silent (writeValue flush sp ascii j out) (out.toList ++ j.text sp ascii 0) := by
  unfold writeValue
  split
  · next es =>
    have := writeFrom_yields (sp := sp) (ascii := ascii) hf _ (isObject := false) (names := #[]) (values := es) (i := 0)
      (depth := 1) (rest := .nil) (out := out.push '[') (Nat.le_refl _)
    obtain ⟨es⟩ := es
    simpa [tailText, Json.text, Around.text] using this
  · next ns vs =>
    have := writeFrom_yields (sp := sp) (ascii := ascii) hf _ (isObject := true) (names := ns.keys) (values := vs) (i := 0)
      (depth := 1) (rest := .nil) (out := out.push '{') (Nat.le_refl _)
    obtain ⟨vs⟩ := vs
    simpa [tailText, Json.text, Around.text] using this
  · next h1 h2 =>
    rw [← pushScalar_toList (sp := sp) (d := 0) h1 h2]
    exact .pure _

end Internal

end JsonLib
