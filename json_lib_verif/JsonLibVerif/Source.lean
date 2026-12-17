/-
# The text of a node

Every value and every name of a document stands somewhere in its text. `Doc.Node.Stands n A x B`: the text is
`A ++ x ++ B`, and `x` is the part of it that belongs to the node `n`. `Says.stands` and `SaysString.stands` say what `x` is: alone
it is a JSON text that says the same as the node, without whitespace at its ends. `start`, `source` and
`position` are then read off: `n.start` is the number of bytes before `x`, `n.source` is `x`, and `n.position` is
the line and column of its first character.

That two nodes that say the same are not confused follows from `Contains.start_lt`: the nodes of a document, values
and names, in the order of the text have increasing starts.
-/
module

public import JsonLibVerif.Position
public import JsonLibVerif.First
import JsonSpec.Proofs.Numerals

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

/-! ## The end of a string -/

section

variable {a : ByteArray} {i : USize} {esc : Bool} {R : List UInt8}

theorem Rest.uget {b : UInt8} {bs : List UInt8} (h : Rest a i (b :: bs)) :
    ∃ hl : i < a.usize, a.uget i (lt_size hl) = b := by
  have hl := h.lt (by simp)
  have := h.byteAt_zero
  rw [Internal.byteAt, dite_eq_left hl] at this
  exact ⟨hl, this⟩

theorem stringEnd_plain {b : UInt8} {bs : List UInt8} (h : Rest a i (b :: bs)) (hb : isPlain b = true) :
    stringEnd a i esc = stringEnd a (i + 1) esc := by
  obtain ⟨hl, e⟩ := h.uget
  have hp : plainEnd a i = plainEnd a (i + 1) := by rw [plainEnd, dite_eq_left hl, e, ite_eq_left hb]
  have h1 := le_plainEnd a i
  have h2 := le_plainEnd a (i + 1)
  rw [stringEnd, stringEnd, hp]
  rw [hp] at h1
  generalize plainEnd a (i + 1) = j at h1 h2
  dsimp only
  split
  · next hj =>
    have e1 : ∀ x : Nat, (if i < escapeEnd a (j + 1) then x else 0) = if i + 1 < escapeEnd a (j + 1) then x else 0 := by
      intro x
      rw [ite_later h1 (.next hj (later_escapeEnd _)), ite_later h2 (.next hj (later_escapeEnd _))]
    have e2 : ∀ x : Nat, (if i < utf8End a (j + 1) (a.uget j (lt_size hj)) then x else 0) =
        if i + 1 < utf8End a (j + 1) (a.uget j (lt_size hj)) then x else 0 := by
      intro x
      rw [ite_later h1 (.next hj (later_utf8End _ _)), ite_later h2 (.next hj (later_utf8End _ _))]
    simp only [e1, e2]
  · rfl

theorem plainEnd_special {b : UInt8} {bs : List UInt8} (h : Rest a i (b :: bs)) (hb : isPlain b = false) :
    plainEnd a i = i := by
  obtain ⟨hl, e⟩ := h.uget
  rw [plainEnd, dite_eq_left hl, e, hb]; rfl

theorem Rest.lt_of_ne {j : USize} {bs bs' : List UInt8} (h : Rest a i (bs ++ bs')) (h' : Rest a j bs') (hb : bs ≠ []) :
    i < j := h.lt_of_length h' (by
      have := List.length_pos_iff.2 hb
      rw [List.length_append]; omega)

theorem utf8Rest_eq : ∀ {n : Nat} {lo hi : UInt8} {q : List UInt8} {i : USize}, Completes n lo hi q →
    Rest a i (q ++ R) → Rest a (utf8Rest a i lo hi n) R
  | 0, lo, hi, _, i, ⟨b, rfl, h1, h2⟩, h => by
    obtain ⟨hl, e⟩ := Rest.uget (bs := R) h
    rw [utf8Rest, dite_eq_left hl]
    simp only [e, h1, h2, and_self, ite_true]
    exact Rest.succ (b := b) h
  | n + 1, lo, hi, _, i, ⟨b, q, rfl, h1, h2, hq⟩, h => by
    obtain ⟨hl, e⟩ := Rest.uget (bs := q ++ R) h
    rw [utf8Rest, dite_eq_left hl]
    simp only [e, h1, h2, and_self, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact utf8Rest_eq hq (Rest.succ (b := b) h)

theorem hexEnd_eq : ∀ {q : List UInt8} {i : USize}, (∀ b ∈ q, isHex b = true) → Rest a i (q ++ R) →
    Rest a (hexEnd a i q.length) R
  | [], i, _, h => by rw [List.length_nil, hexEnd]; exact h
  | b :: q, i, hq, h => by
    obtain ⟨hl, e⟩ := Rest.uget (bs := q ++ R) h
    rw [List.length_cons, hexEnd, dite_eq_left hl, e, ite_eq_left (hq b (by simp))]
    exact hexEnd_eq (fun b hb => hq b (by simp [hb])) (Rest.succ (b := b) h)

/-- Inside a string, one `char` of the grammar further. -/
theorem stringEnd_char {x : List Char} {u : List UInt16} (hx : CharText x u) (h : Rest a i (utf8String x ++ R)) :
    ∃ j esc', Rest a j R ∧ stringEnd a i esc = stringEnd a j esc' := by
  have after_escape : ∀ {bs : List UInt8} {k : USize}, Rest a i (0x5C :: bs ++ R) → escapeEnd a (i + 1) = k → Rest a k R →
      stringEnd a i esc = stringEnd a k true := by
    intro bs k h hk hr
    obtain ⟨hl, e⟩ := Rest.uget (bs := bs ++ R) h
    rw [stringEnd, plainEnd_special (bs := bs ++ R) h rfl]
    simp only [hl, dite_true, e, show ((0x5C : UInt8) = 0x22) = False by decide, ite_false, ite_true, hk,
      h.lt_of_ne hr (by simp)]
  have e1 : utf8 '\\' = [0x5C] := byte '\\'
  cases hx with
  | @unescaped c hu =>
    rw [utf8String_singleton] at h
    obtain ⟨h1, h2, h3⟩ := hu
    have h2 : c.toNat ≠ 34 := fun h => h2 (Char.toNat_inj.1 h)
    have h3 : c.toNat ≠ 92 := fun h => h3 (Char.toNat_inj.1 h)
    rcases completes_utf8Lead (Rfc3629.utf8Char_utf8 c) with ⟨b, hb, hlt⟩ | ⟨b, q, n, lo, hi, e, hb, hl, hq⟩
    · have hc : c.toNat < 128 := by
        obtain ⟨c', hc, e⟩ := ascii b hlt
        have : c = c' := by simpa using utf8String_inj.1 (by simp [utf8String, hb, hc] : utf8String [c] = utf8String [c'])
        rw [this]; omega
      rw [utf8_of_lt hc] at h
      have hp : isPlain (UInt8.ofNat c.toNat) = true := by
        simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ← UInt8.toNat_inj,
          UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, toNat_ofNat_char hc]
        exact ⟨⟨⟨h1, hc⟩, h2⟩, h3⟩
      exact ⟨i + 1, esc, Rest.succ h, stringEnd_plain h hp⟩
    · rw [e] at h
      have hp : isPlain b = false := by
        have : ¬ b < 0x80 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 hb
        simp [isPlain, this]
      have n1 : b ≠ 0x22 := by rintro rfl; simp at hb
      have n2 : b ≠ 0x5C := by rintro rfl; simp at hb
      have n3 : ¬ b < 0x20 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 (Nat.le_trans (by decide) hb)
      obtain ⟨hl', e'⟩ := Rest.uget (bs := q ++ R) h
      have hr : Rest a (utf8End a (i + 1) b) R := by
        rw [utf8End, hl]; exact utf8Rest_eq hq (Rest.succ (b := b) h)
      refine ⟨_, esc, hr, ?_⟩
      rw [stringEnd, plainEnd_special (bs := q ++ R) h hp]
      simp only [hl', dite_true, e', n1, n2, n3, ite_false, h.lt_of_ne hr (by simp), ite_true]
  | @escape e c hs =>
    have key : ∃ b, utf8 e = [b] ∧ isSimpleEscape b = true := by
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        exact ⟨_, byte _, rfl⟩
    obtain ⟨b, hb, hs⟩ := key
    have ex : utf8String ['\\', e] = [0x5C, b] := by simp [utf8String, hb, e1]
    rw [ex] at h
    have h1 := Rest.succ (b := 0x5C) (bs := b :: R) h
    obtain ⟨hl, e2⟩ := h1.uget
    exact ⟨_, true, h1.succ, after_escape h (by rw [escapeEnd, dite_eq_left hl]; simp only [e2, hs, ite_true]) h1.succ⟩
  | @unicode cs n hu =>
    obtain ⟨x, y, z, w, rfl, hx, hy, hz, hw, _⟩ := hu
    have key : ∀ {c}, IsHexDig c → ∃ b, utf8 c = [b] ∧ isHex b = true := by
      intro c h
      have h := isHexDig_iff.1 h
      exact ⟨_, utf8_of_lt (by omega), isHex_toNat.2 (by rw [toNat_ofNat_char (by omega)]; exact h)⟩
    obtain ⟨x', ex, hx⟩ := key hx
    obtain ⟨y', ey, hy⟩ := key hy
    obtain ⟨z', ez, hz⟩ := key hz
    obtain ⟨w', ew, hw⟩ := key hw
    have e2 : utf8 'u' = [0x75] := byte 'u'
    have e3 : utf8String ['\\', 'u', x, y, z, w] = 0x5C :: 0x75 :: [x', y', z', w'] := by
      simp [utf8String, e1, e2, ex, ey, ez, ew]
    rw [e3] at h
    have h1 := Rest.succ (b := 0x5C) (bs := 0x75 :: [x', y', z', w'] ++ R) h
    obtain ⟨hl, e4⟩ := Rest.uget (bs := [x', y', z', w'] ++ R) h1
    have hr := hexEnd_eq (q := [x', y', z', w']) (by simp [hx, hy, hz, hw]) (Rest.succ (b := 0x75) h1)
    refine ⟨_, true, hr, after_escape h ?_ hr⟩
    rw [escapeEnd, dite_eq_left hl]
    simp only [e4, show isSimpleEscape 0x75 = false by decide, Bool.false_eq_true, ite_false, ite_true]
    rfl

/-- The end of a string is found, from the byte after the quotation mark that opens it. -/
theorem stringEnd_eq {B : List Char} {us : List UInt16} (hB : CharsText B us) : ∀ {i : USize} {esc : Bool},
    Rest a i (utf8String B ++ 0x22 :: R) → stringEnd a i esc / 2 = i.toNat + (utf8String B).length + 1 := by
  induction hB with
  | nil =>
    intro i esc h
    have h : Rest a i (0x22 :: R) := h
    obtain ⟨hl, e⟩ := h.uget
    rw [stringEnd, plainEnd_special h rfl]
    simp only [hl, dite_true, e, ite_true, toNat_succ hl, utf8String_nil, List.length_nil]
    have := Bool.toNat_lt esc; omega
  | @cons x x' _ _ hx _ ih =>
    intro i esc h
    rw [utf8String_append, List.append_assoc] at h
    obtain ⟨j, esc', hj, e⟩ := stringEnd_char (esc := esc) hx h
    have h1 := h.size; have h2 := hj.size
    rw [List.length_append] at h1
    rw [e, ih hj, utf8String_append, List.length_append]
    omega

end

/-! ## The end of an array or object -/

/-- Counting the brackets of `V`: the search that comes to `V` with `m` open brackets goes on behind it with `n`. -/
structure Crosses (d : Doc) (V : List Char) (m n : Nat) : Prop where
  run : ∀ {i fuel : Nat} {R : List UInt8}, d.bytes.data.toList.drop i = utf8String V ++ R →
    (utf8String V ++ R).length ≤ fuel → ∃ fuel', R.length ≤ fuel' ∧
      Doc.Node.stop.close (d := d) i m fuel = Doc.Node.stop.close (d := d) (i + (utf8String V).length) n fuel'

namespace Crosses

variable {d : Doc}

theorem nil {m : Nat} : Crosses d [] m m := ⟨fun {_ fuel _} _ hf => ⟨fuel, by simpa using hf, rfl⟩⟩

theorem append {V V' : List Char} {m n k : Nat} (h : Crosses d V m n) (h' : Crosses d V' n k) :
    Crosses d (V ++ V') m k := by
  refine ⟨fun {i fuel R} hd hf => ?_⟩
  rw [utf8String_append, List.append_assoc] at hd hf
  obtain ⟨f1, h1, e1⟩ := h.run hd hf
  obtain ⟨f2, h2, e2⟩ := h'.run (by rw [← List.drop_drop, hd, List.drop_left]) h1
  exact ⟨f2, h2, by rw [e1, e2, utf8String_append, List.length_append, Nat.add_assoc]⟩

theorem byte_at {i : Nat} {b : UInt8} {R : List UInt8} (hd : d.bytes.data.toList.drop i = b :: R) :
    d.bytes[i]?.getD 0 = b := by
  have hl : i < d.bytes.data.toList.length := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at this; omega
  rw [List.drop_eq_getElem_cons hl] at hd
  have h' : i < d.bytes.size := by rw [Array.length_toList] at hl; exact hl
  rw [getElem?_pos d.bytes i h']
  have : d.bytes[i] = d.bytes.data.toList[i] := (Array.getElem_toList _).symm
  rw [Option.getD_some, this]; exact (List.cons.inj hd).1

/-- An ASCII character that is neither a bracket nor a quotation mark. -/
theorem other {c : Char} {m : Nat} (hc : c.toNat < 128) (h : c ∉ ['"', '[', ']', '{', '}']) : Crosses d [c] m m := by
  refine ⟨fun {i fuel R} hd hf => ?_⟩
  rw [utf8String_singleton, utf8_of_lt hc] at hd hf ⊢
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  refine ⟨fuel, by simpa using hf, ?_⟩
  have key : ∀ x ∈ ['"', '[', ']', '{', '}'], UInt8.ofNat c.toNat ≠ UInt8.ofNat x.toNat := by
    intro x hx e
    have hx' : x.toNat < 128 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    have : c.toNat = x.toNat := by rw [← toNat_ofNat_char hc, e, toNat_ofNat_char hx']
    exact h (Char.toNat_inj.1 this ▸ hx)
  have k1 : UInt8.ofNat c.toNat ≠ 0x22 := key '"' (by simp)
  have k2 : UInt8.ofNat c.toNat ≠ 0x5B := key '[' (by simp)
  have k3 : UInt8.ofNat c.toNat ≠ 0x5D := key ']' (by simp)
  have k4 : UInt8.ofNat c.toNat ≠ 0x7B := key '{' (by simp)
  have k5 : UInt8.ofNat c.toNat ≠ 0x7D := key '}' (by simp)
  rw [Doc.Node.stop.close]
  simp only [byte_at (R := R) hd, k1, k2, k3, k4, k5, or_self, ite_false]
  rfl

theorem others {V : List Char} {m : Nat} (h : ∀ c ∈ V, c.toNat < 128 ∧ c ∉ ['"', '[', ']', '{', '}']) :
    Crosses d V m m := by
  induction V with
  | nil => exact .nil
  | cons c V ih => exact .append (V := [c]) (.other (h c (by simp)).1 (h c (by simp)).2) (ih fun c hc => h c (by simp [hc]))

theorem ws {w : List Char} {m : Nat} (h : Ws w) : Crosses d w m m :=
  .others fun c hc => by rcases h c hc with rfl | rfl | rfl | rfl <;> decide

theorem opens {o : Char} {m : Nat} (ho : o = '[' ∨ o = '{') : Crosses d [o] m (m + 1) := by
  have hb : utf8 o = [UInt8.ofNat o.toNat] := byte o (by rcases ho with rfl | rfl <;> decide)
  refine ⟨fun {i fuel R} hd hf => ?_⟩
  rw [utf8String_singleton, hb] at hd hf ⊢
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  refine ⟨fuel, by simpa using hf, ?_⟩
  rw [Doc.Node.stop.close]
  simp only [byte_at (R := R) hd]
  rcases ho with rfl | rfl <;> rfl

theorem closes {c : Char} {m : Nat} (hc : c = ']' ∨ c = '}') : Crosses d [c] (m + 2) (m + 1) := by
  have hb : utf8 c = [UInt8.ofNat c.toNat] := byte c (by rcases hc with rfl | rfl <;> decide)
  refine ⟨fun {i fuel R} hd hf => ?_⟩
  rw [utf8String_singleton, hb] at hd hf ⊢
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  refine ⟨fuel, by simpa using hf, ?_⟩
  rw [Doc.Node.stop.close]
  simp only [byte_at (R := R) hd]
  rcases hc with rfl | rfl <;> simp [Char.toNat]

theorem string {K : List Char} {us : List UInt16} {m : Nat} (hK : StringText K us) : Crosses d K m m := by
  obtain ⟨B, rfl, hB⟩ := hK
  have e : utf8 '"' = [0x22] := byte '"'
  have eK : utf8String ('"' :: B ++ ['"']) = 0x22 :: (utf8String B ++ [0x22]) := by
    rw [List.cons_append, ← List.singleton_append, utf8String_append, utf8String_append, utf8String_singleton, e]; rfl
  refine ⟨fun {i fuel R} hd hf => ?_⟩
  rw [eK] at hd hf ⊢
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hf
  refine ⟨fuel, by omega, ?_⟩
  rw [Doc.Node.stop.close]
  simp only [byte_at hd, ite_true]
  have hs := congrArg List.length hd
  simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons, List.length_nil] at hs
  change d.bytes.size - i = _ at hs
  have hsm := d.small
  have hi : (i + 1).toUSize.toNat = i + 1 := by
    rw [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)
  have hr : Rest d.bytes (i + 1).toUSize (utf8String B ++ 0x22 :: R) := by
    refine ⟨hsm, ?_, by rw [hi]; omega⟩
    rw [hi, ← List.drop_drop, hd]; simp
  rw [stringEnd_eq hB hr, hi]
  congr 1
  simp only [List.length_cons, List.length_append, List.length_nil]; omega

end Crosses

/-- An array or object: between its first and its last bracket every other bracket is closed. -/
@[expose] def Bracketed (d : Doc) (o c : Char) (V : List Char) : Prop :=
  ∃ w y w', V = w ++ o :: (y ++ c :: w') ∧ Ws w ∧ Ws w' ∧ ∀ m, Crosses d y (m + 1) (m + 1)

theorem Bracketed.passes {d : Doc} {o c : Char} {V : List Char} (h : Bracketed d o c V) (ho : o = '[' ∨ o = '{')
    (hc : c = ']' ∨ c = '}') (m : Nat) : Crosses d V (m + 1) (m + 1) := by
  obtain ⟨w, y, w', rfl, hw, hw', hy⟩ := h
  exact (Crosses.ws hw).append (.append (V := [o]) (.opens ho) ((hy (m + 1)).append (.append (V := [c]) (.closes hc) (.ws hw'))))

theorem bracketed_empty {d : Doc} {o c : Char} {b e : List Char} (hb : Structural o b) (he : Structural c e) :
    Bracketed d o c (b ++ e) := by
  obtain ⟨w, w₁, rfl, hw, hw₁⟩ := hb
  obtain ⟨w₂, w', rfl, hw₂, hw'⟩ := he
  exact ⟨w, w₁ ++ w₂, w', by simp only [List.append_assoc, List.cons_append], hw, hw', fun m => (Crosses.ws hw₁).append (.ws hw₂)⟩

theorem bracketed_full {d : Doc} {o c : Char} {b y e : List Char} (hb : Structural o b) (he : Structural c e)
    (hy : ∀ m, Crosses d y (m + 1) (m + 1)) : Bracketed d o c (b ++ y ++ e) := by
  obtain ⟨w, w₁, rfl, hw, hw₁⟩ := hb
  obtain ⟨w₂, w', rfl, hw₂, hw'⟩ := he
  exact ⟨w, w₁ ++ (y ++ w₂), w', by simp, hw, hw', fun m => (Crosses.ws hw₁).append ((hy m).append (.ws hw₂))⟩

theorem passes_structural {d : Doc} {c : Char} {s : List Char} (h : Structural c s) (hc : c = ',' ∨ c = ':') (m : Nat) :
    Crosses d s m m := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := h
  exact (Crosses.ws hw).append (.append (V := [c]) (.other (by rcases hc with rfl | rfl <;> decide)
    (by rcases hc with rfl | rfl <;> decide)) (.ws hw'))

theorem numberChar_other {c : Char} (h : IsNumberChar c) : c.toNat < 128 ∧ c ∉ ['"', '[', ']', '{', '}'] := by
  have hn : c.toNat < 128 := by
    rcases h with h | h
    · have := isDigit_iff.1 h; omega
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hn, fun hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

mutual
theorem passes_value {d : Doc} {V : List Char} {c : Content} : ValueText .none V c → ∀ m, Crosses d V (m + 1) (m + 1)
  | .false_, _ => .others (by decide)
  | .null_, _ => .others (by decide)
  | .true_, _ => .others (by decide)
  | .number h, _ => .others fun c hc => numberChar_other (h.numberChars.1 c hc)
  | .string h, _ => .string h
  | .array h, m => (bracketed_array h).passes (.inl rfl) (.inl rfl) m
  | .object h, m => (bracketed_object h).passes (.inr rfl) (.inr rfl) m
theorem bracketed_array {d : Doc} {V : List Char} {cs : List Content} : ArrayText .none V cs → Bracketed d '[' ']' V
  | .empty hb he => bracketed_empty hb he
  | .elements hb h he => bracketed_full hb he (passes_elements h)
theorem passes_elements {d : Doc} {V : List Char} {cs : List Content} : ElementsText .none V cs →
    ∀ m, Crosses d V (m + 1) (m + 1)
  | .single h, m => passes_value h m
  | .cons h hs h', m => ((passes_value h m).append (passes_structural hs (.inl rfl) _)).append (passes_elements h' m)
theorem bracketed_object {d : Doc} {V : List Char} {ms : List (List UInt16 × Content)} :
    ObjectText .none V ms → Bracketed d '{' '}' V
  | .empty hb he => bracketed_empty hb he
  | .members hb h he => bracketed_full hb he (passes_members h)
theorem passes_members {d : Doc} {V : List Char} {ms : List (List UInt16 × Content)} : MembersText .none V ms →
    ∀ m, Crosses d V (m + 1) (m + 1)
  | .single h, m => passes_member h m
  | .cons h hs h', m => ((passes_member h m).append (passes_structural hs (.inl rfl) _)).append (passes_members h' m)
theorem passes_member {d : Doc} {V : List Char} {x : List UInt16 × Content} : MemberText .none V x →
    ∀ m, Crosses d V (m + 1) (m + 1)
  | .mk hk hs h, m => ((Crosses.string hk).append (passes_structural hs (.inr rfl) _)).append (passes_value h m)
end

/-- The search for the end of an array or object finds it. -/
theorem close_eq {d : Doc} {o c : Char} {A x B : List Char} (hT : d.HasText (A ++ o :: (x ++ [c]) ++ B))
    (hb : Bracketed d o c (o :: (x ++ [c]))) (ho : o = '[' ∨ o = '{') (hc : c = ']' ∨ c = '}') :
    Doc.Node.stop.close (d := d) (pos A) 0 d.bytes.size = pos (A ++ o :: (x ++ [c])) := by
  obtain ⟨w, y, w', e, hw, hw', hy⟩ := hb
  have no : ¬ IsWs o ∧ ¬ IsWs c := by rcases ho with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  cases w with
  | cons v w => exact absurd (by rw [(List.cons.inj e).1]; exact hw v (by simp)) no.1
  | nil =>
    have e := (List.cons.inj e).2
    cases List.eq_nil_or_concat w' with
    | inr h =>
      obtain ⟨w₁, v, rfl⟩ := h
      have e : x ++ [c] = (y ++ c :: w₁) ++ [v] := by simpa using e
      have := (List.append_inj' e rfl).2
      exact absurd (by rw [(List.cons.inj this).1]; exact hw' v (by simp)) no.2
    | inl h =>
      subst h
      obtain ⟨rfl, _⟩ := List.append_inj' e rfl
      have hd : d.bytes.data.toList.drop (pos A) = utf8String ([o] ++ x) ++ (utf8String [c] ++ utf8String B) := by
        rw [← hT, ← utf8String_append, ← utf8String_append, List.append_assoc A, utf8String_append, pos, List.drop_left]
        simp
      have hl : (utf8String ([o] ++ x) ++ (utf8String [c] ++ utf8String B)).length ≤ d.bytes.size := by
        rw [← hd, List.length_drop, Array.length_toList]; exact Nat.sub_le _ _
      obtain ⟨f, hf, e1⟩ := (Crosses.append (Crosses.opens (d := d) (m := 0) ho) (hy 0)).run hd hl
      have hcb : utf8 c = [UInt8.ofNat c.toNat] := byte c (by rcases hc with rfl | rfl <;> decide)
      rw [utf8String_singleton, hcb] at hf hd
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have hd' : d.bytes.data.toList.drop (pos A + (utf8String ([o] ++ x)).length) = UInt8.ofNat c.toNat :: utf8String B := by
        rw [← List.drop_drop, hd, List.drop_left]; rfl
      have hlen : pos (A ++ o :: (x ++ [c])) = pos A + (utf8String ([o] ++ x)).length + 1 := by
        rw [show A ++ o :: (x ++ [c]) = A ++ ([o] ++ x) ++ [c] by simp, pos_append, pos_append]
        simp [pos, utf8String_singleton, hcb]
      rw [e1, Doc.Node.stop.close, hlen]
      simp only [Crosses.byte_at hd']
      rcases hc with rfl | rfl <;> simp [Char.toNat]

/-! ## The text of an entry -/

/-- The text of a value alone, without whitespace around it. -/
@[expose] def Trimmed (x : List Char) : Prop := (∀ c ∈ x.head?, ¬ IsWs c) ∧ ∀ c ∈ x.getLast?, ¬ IsWs c

theorem trimmed_of_ends {o c : Char} {y : List Char} (ho : ¬ IsWs o) (hc : ¬ IsWs c) : Trimmed (o :: (y ++ [c])) := by
  constructor
  · intro d hd; cases hd; exact ho
  · intro d hd
    rw [← List.cons_append, List.getLast?_concat] at hd
    cases hd; exact hc

theorem trimmed_number {x : List Char} {e : Decimal} (h : NumberText .none x e) : Trimmed x := by
  have key : ∀ {c}, c ∈ x → ¬ IsWs c := by
    intro c hc hw
    have := h.numberChars.1 c hc
    rcases hw with rfl | rfl | rfl | rfl <;> revert this <;> decide
  exact ⟨fun c hc => key (List.mem_of_mem_head? hc), fun c hc => key (List.mem_of_getLast? hc)⟩

end Internal

namespace Doc.Node

variable {d : Doc} {n : d.Node}

/-- The text of the document is `A ++ x ++ B`, and the part `x` is that of the node `n`: `start`, `source` and `position` name
this part. -/
structure Stands (n : d.Node) (A x B : List Char) : Prop where
  /-- The document is `A`, `x` and `B`, one after the other. -/
  text : d.HasText (A ++ x ++ B)
  /-- `start` is the number of bytes before `x`. -/
  start : n.start = (utf8String A).length
  /-- `source` is `x`. -/
  source : n.source.data.toList = utf8String x
  /-- `position` is the place of the first character of `x`: the offset in the input, the number of line ends before it
  plus one, and the number of characters after the last of them plus one. -/
  position : n.position = ⟨d.offset + (utf8String A).length, d.above + (A.count '\n' + 1), (lastLine '\n' A).length + 1⟩

theorem stands_of {A x B : List Char} (hT : d.HasText (A ++ x ++ B)) (h1 : n.start = pos A) (h2 : n.stop = pos (A ++ x)) :
    n.Stands A x B where
  text := hT
  start := h1
  source := by
    have e : (n.source).data.toList = (d.bytes.data.toList.drop n.start).take (n.stop - n.start) := by
      rw [Node.source, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    rw [e, ← hT, h1, h2, pos_append, Nat.add_sub_cancel_left, List.append_assoc, utf8String_append]
    unfold pos
    rw [List.drop_left, utf8String_append, List.take_left]
  position := by
    rw [Node.position, h1]
    simp only
    rw [position_text (R := utf8String (x ++ B)) (by rw [← utf8String_append, ← List.append_assoc]; exact hT.symm)]
    rfl

private theorem stands_string {A x B : List Char} {us : List UInt16} (hT : d.HasText (A ++ x ++ B))
    (h1 : entryAt d.index n.entry = 8 * pos A + kString)
    (h2 : entryAt d.index (n.entry + 1) = 2 * pos (A ++ x) + (decide ('\\' ∈ x)).toNat)
    (_ : Rfc8259.Matches .string x us) : n.Stands A x B := by
  have hk : n.code = kString := by rw [n.code_eq, h1]; simp [kString]
  refine stands_of hT (by rw [n.start_eq, h1]; simp only [kString]; omega) ?_
  have := Bool.toNat_lt (decide ('\\' ∈ x))
  rw [stop]
  simp only [hk, ite_true]
  rw [Node.second_eq (n.code_eq.symm.trans hk), h2]; omega

/-- **Where a name stands** (or a value that is a string): the text of the node is a string of the grammar with the code
units that the node says. -/
theorem SaysString.stands {us : List UInt16} (h : n.SaysString us) :
    ∃ A x B, n.Stands A x B ∧ Rfc8259.Matches .string x us := by
  obtain ⟨T, hT, A, x, B, rfl, hx, h1, h2⟩ := h
  exact ⟨A, x, B, stands_string hT h1 h2 hx, hx⟩

/-- **Where a value stands**: the text of the node, which `start`, `source` and `position` name, is by itself a JSON text that
says what the node says, and it neither begins nor ends with whitespace. -/
theorem Says.stands {c : Content} (h : n.Says c) : ∃ A x B, n.Stands A x B ∧ JsonText x c ∧ Trimmed x := by
  obtain ⟨T, hT, es, hl, h⟩ := h
  have e1 : n.code = codeOf c := n.code_eq.trans (EntryAt.code ⟨es, hl, h⟩)
  have h0 := (entryAt_prefix hl (i := 0) (by have := h.two_le; omega)).2
  have h1 := (entryAt_prefix hl (i := 1) (by have := h.two_le; omega)).2
  simp only [Nat.add_zero] at h0
  have text : ∀ {x c}, ValueText .none x c → JsonText x c := fun hx =>
    jsonText_iff.2 ⟨[], _, [], ws_nil, ws_nil, by simp, hx⟩
  -- a literal or number
  have leaf : ∀ {A x B : List Char} {k : Nat} {c : Content}, T = A ++ x ++ B → k < 8 → k ≠ kString → k ≠ kArray → k ≠ kObject →
      entryAt d.index n.entry = 8 * pos A + k → entryAt d.index (n.entry + 1) = pos (A ++ x) → ValueText .none x c →
      Trimmed x → ∃ A x B, n.Stands A x B ∧ JsonText x c ∧ Trimmed x := by
    rintro A x B k c rfl hk n1 n2 n3 h0 h1 hx ht
    have hc : n.code = k := by rw [n.code_eq, h0]; omega
    refine ⟨A, x, B, stands_of hT (by rw [n.start_eq, h0]; omega) ?_, text hx, ht⟩
    rw [stop]
    simp only [hc, n1, n2, n3, or_self, ite_false]
    exact (endAt_eq (t := d.packed) (p := n.slot) (by rw [show entryAt (unpack d.packed) (2 * n.slot) = _ from h0]; omega)
        (by rw [show entryAt (unpack d.packed) (2 * n.slot) = _ from h0]; omega)
      (by rw [show entryAt (unpack d.packed) (2 * n.slot) = _ from h0]; omega)).trans h1
  have container : ∀ {A x B : List Char} {o e : Char} {k : Nat} {c : Content}, T = A ++ o :: (x ++ [e]) ++ B →
      (o = '[' ∨ o = '{') → (e = ']' ∨ e = '}') → (k = kArray ∨ k = kObject) → entryAt d.index n.entry = 8 * pos A + k →
      ValueText .none (o :: (x ++ [e])) c → Bracketed d o e (o :: (x ++ [e])) →
      ∃ A x B, n.Stands A x B ∧ JsonText x c ∧ Trimmed x := by
    rintro A x B o e k c rfl ho he hk h0 hx hb
    have hk' : k < 8 ∧ k ≠ kString := by rcases hk with rfl | rfl <;> decide
    have hc : n.code = k := by rw [n.code_eq, h0]; omega
    have hs : n.start = pos A := by rw [n.start_eq, h0]; omega
    refine ⟨A, _, B, stands_of hT hs ?_, text hx, trimmed_of_ends (by rcases ho with rfl | rfl <;> decide)
      (by rcases he with rfl | rfl <;> decide)⟩
    rw [stop]
    simp only [hc, hk'.2, hk, ite_true, ite_false, hs]
    exact close_eq hT hb ho he
  cases h with
  | null => exact leaf rfl (by decide) (by decide) (by decide) (by decide) h0 h1 .null_ (by unfold Trimmed; decide)
  | true_ => exact leaf rfl (by decide) (by decide) (by decide) (by decide) h0 h1 .true_ (by unfold Trimmed; decide)
  | false_ => exact leaf rfl (by decide) (by decide) (by decide) (by decide) h0 h1 .false_ (by unfold Trimmed; decide)
  | number _ hx =>
    have hx := Rfc8259.matches_number_iff.1 hx
    exact leaf rfl (by decide) (by decide) (by decide) (by decide) h0 h1 (.number hx) (trimmed_number hx)
  | string _ hs =>
    obtain ⟨A, x, B, rfl, hx, rfl, rfl⟩ := hs
    have hx' := Rfc8259.matches_string_iff.1 hx
    refine ⟨A, x, B, stands_string hT h0 h1 hx, text (.string hx'), ?_⟩
    obtain ⟨y, rfl, _⟩ := hx'
    exact trimmed_of_ends (by decide) (by decide)
  | array hx _ =>
    cases hx with
    | array ha => exact container rfl (.inl rfl) (.inl rfl) (.inl rfl) h0 (.array ha) (bracketed_array ha)
  | object hx _ =>
    cases hx with
    | object ha => exact container rfl (.inr rfl) (.inr rfl) (.inr rfl) h0 (.object ha) (bracketed_object ha)

/-- The part of the text that belongs to a node is determined. -/
theorem Stands.unique {A x B A' x' B' : List Char} (h : n.Stands A x B) (h' : n.Stands A' x' B') :
    A = A' ∧ x = x' ∧ B = B' := by
  have e := utf8String_inj.1 (h.text.trans h'.text.symm)
  cases utf8String_inj.1 (h.source.symm.trans h'.source)
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e⟩ := cut_unique e (h.start.symm.trans h'.start)
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_left e)⟩

end Doc.Node

/-- Every node of a document says something: it is a value or the name of a member. -/
theorem Doc.Contains.says {d : Doc} {k : Nat} {m : d.Node} (h : d.Contains k m) :
    (∃ c, m.Says c) ∨ ∃ us, m.SaysString us := by
  obtain ⟨T, c, hT, hj, he⟩ := index_describes d.small d.valid
  obtain ⟨i, hi, e, _⟩ := h.index (d.root_says.2 ⟨T, hT, hj⟩)
  have := (walk_lists (p := 0) he (by rw [Nat.mul_zero, List.drop_zero]; exact List.prefix_refl _) 0).2 i hi
  generalize (nodesOf 0 c)[i].2 = x at this
  rw [Nat.zero_add, ← e] at this
  cases x with
  | name us => exact .inr ⟨us, T, hT, this⟩
  | value c => exact .inl ⟨c, T, hT, this⟩

/-- **Every node of a document stands in its text**: at `start`, at `position`, and with the text `source`. So wherever a
theorem about errors gives the place `m.start` of a node `m`, it is the first byte of the text of a value or of a
name. -/
theorem Doc.Contains.stands {d : Doc} {k : Nat} {m : d.Node} (h : d.Contains k m) : ∃ A x B, m.Stands A x B ∧
    ((∃ c, m.Says c ∧ JsonText x c ∧ Trimmed x) ∨ ∃ us, m.SaysString us ∧ Rfc8259.Matches .string x us) := by
  rcases h.says with ⟨c, hc⟩ | ⟨us, hu⟩
  · obtain ⟨A, x, B, h1, h2⟩ := hc.stands
    exact ⟨A, x, B, h1, .inl ⟨c, hc, h2⟩⟩
  · obtain ⟨A, x, B, h1, h2⟩ := hu.stands
    exact ⟨A, x, B, h1, .inr ⟨us, hu, h2⟩⟩

/-- Nodes that come later in the document, values or names, start later in the text. An array or object comes before
what is in it, and a name before its value. -/
theorem Doc.Contains.start_lt {d : Doc} {k : Nat} {m m' : d.Node} (h : d.Contains k m') (hlt : m.entry < m'.entry) :
    m.start < m'.start :=
  index_ordered d.small d.valid h.lt (by unfold Node.entry at hlt; omega)

end JsonLib
