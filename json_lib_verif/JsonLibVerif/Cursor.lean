/-
# The cursor reads what the document holds

`JsonLib.Internal.Cursor` reads a value of a known shape in one pass over the text. This module proves that where a reader
built from its steps reads a whole text, `Doc.parseBytes` accepts the text, and the document holds what the reader read.

The laws are those of the readers from the text (`JsonLib.Internal.FromText`): a `TextLaw` relates a reader to the indexer
`go` and to a decoder on the nodes of every document of the text. Here a law may say more than "the decoder gives the value":
a `TextProp` relates a reader to any property of the node and the value, so that an object reader can say which members the
object has. The steps of an object are composed in the style of the cursor, continuation by continuation: a `MemberLaw` says
what the rest of an object reader does from a place between two members (`At`, from `JsonLib.Internal.FromFields`), as a
description `D` of the members from that place to the end of the object. `field_law`, `optField_law` and `close_law` build
these descriptions, and `obj_law` turns one into a `TextProp` of the object.

* values: `natAt_law` and `intAt_law` (the reads `nat?` and `int?`), `natsAt_law` and `listAt_law` (as `FromJson` reads a
  list), `exact_law` (`isString`), `skip_law`, and the laws of `FromText` for strings and Booleans (`textProp_of_law`);
* names: `key_eq`: where `key` answers, it answers as `nameAt` does, also for a `plainName` compared byte for byte; the end
  of such a name, computed in `USize`, is its end in `Nat` (`rawNameFrom_eq`, `rawStringFrom_eq`);
* the whole text: `line_whole`: where `line` reads the whole text (and so the options `fit`), `Doc.parseBytes` gives a
  document whose root has the property of the reader; `fits_iff` says what `fits` tests, field by field;
* an example: `demo_law` and `demo_whole`, for a record of five members, one of them optional.

The descriptions name the members by their entries: the member at the entry `p` has its name at `p` and its value at `p + 1`,
and the next member begins after the entries of that value. They are member by member, against the decoder of each field on
its node, with the order of the members and the list of all of them; they say nothing of a decoder of the whole record, such
as a derived `FromJson` (with distinct names the two agree, but no theorem here says so). They do not say that a member that
`optField` found absent is missing from the object; the description of the rest says which members follow. The laws hold for
readers whose `first` flags are `true` exactly for the first member of an object, as `At` demands.

What is not proved: `line` on a line inside a larger text (for a reader that ends by `stop`, the bytes from `stop` on are read
only as terminators or white space, so that they can only cause a refusal, which the tests and the fuzzing of a caller check);
`keyAt` and the comparisons of names it serves (`Name.is`).
-/
module

public import JsonLib

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal

/-! ## Names compared byte for byte -/

theorem uget_eq {a : ByteArray} {i : USize} (h : i < a.usize) : a.uget i (lt_size h) = a[i.toNat]'(lt_size h) := rfl

theorem usize_toNat_lt {a : ByteArray} (hs : a.size < USize.size) {n : Nat} (h : n < a.size) : n.toUSize.toNat = n :=
  USize.toNat_ofNat_of_lt' (by omega)

/-- `plainEnd` runs over plain bytes to the first byte that is not. -/
theorem plainEnd_run {a : ByteArray} : ∀ (n : Nat) {i k : USize}, k.toNat = i.toNat + n →
    (∀ m, i.toNat ≤ m → m < k.toNat → ∃ h : m < a.size, isPlain a[m] = true) →
    ∀ (hk : k < a.usize), isPlain (a.uget k (lt_size hk)) = false → plainEnd a i = k
  | 0, i, k, e, _, hk, hb => by
    have : k = i := USize.toNat_inj.1 (by omega)
    subst this
    rw [plainEnd, dite_eq_left hk, ite_eq_right (by simp [hb])]
  | n + 1, i, k, e, hp, hk, hb => by
    obtain ⟨hi, hbi⟩ := hp i.toNat (Nat.le_refl _) (by omega)
    have hiu : i < a.usize := by
      rw [USize.lt_iff_toNat_lt] at hk ⊢; omega
    rw [plainEnd, dite_eq_left hiu, ite_eq_left (by rw [uget_eq hiu]; exact hbi)]
    exact plainEnd_run n (by rw [toNat_succ hiu]; omega)
      (fun m h1 h2 => hp m (by rw [toNat_succ hiu] at h1; omega) h2) hk hb

/-- The bytes of `s` stand at `p`, where `equalFrom` says so. -/
theorem bytes_of_equalFrom {a : ByteArray} {s : String} {p : USize} (hs : a.size < USize.size) (h : equalFrom a p s 0 = true)
    (hn : p.toNat + s.utf8ByteSize ≤ a.size) :
    ∀ m (hm : m < s.utf8ByteSize), ∃ h : p.toNat + m < a.size, a[p.toNat + m] = s.toByteArray[m]'(by simpa using hm) := by
  intro m hm
  have hlt : p.toNat + m < a.size := by omega
  refine ⟨hlt, ?_⟩
  have := equalFrom_get h hs m (Nat.zero_le _) hm (by simpa using hlt)
  simp only [Nat.sub_zero] at this
  rw [getElem?_pos a _ hlt, getElem?_pos s.toByteArray _ (by simpa using hm)] at this
  exact Option.some.inj this

theorem plain_bytes {s : String} (hp : plainName s = true) :
    ∀ m (h : m < s.toByteArray.size), isPlain s.toByteArray[m] = true := by
  intro m h
  simp only [plainName, Array.all_eq_true] at hp
  exact hp m h

/-- A plain name `s` at `p`, followed by a quote at `n`: the string from `p` ends there, without escapes. -/
theorem stringEnd_plain {a : ByteArray} {s : String} {p : USize} {n : Nat} (hs : a.size < USize.size) (hp : plainName s = true)
    (hn : n = p.toNat + s.utf8ByteSize) (hlt : n < a.size) (hq : a[n] = 0x22) (he : equalFrom a p s 0 = true) :
    stringEnd a p false = 2 * (n + 1) := by
  have hnu : n.toUSize.toNat = n := usize_toNat_lt hs hlt
  have hk : n.toUSize < a.usize := by
    rw [USize.lt_iff_toNat_lt, hnu]; simpa [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs] using hlt
  have hb : a.uget n.toUSize (lt_size hk) = 0x22 := by rw [uget_eq hk]; simp only [hnu]; exact hq
  have hpl : plainEnd a p = n.toUSize := by
    refine plainEnd_run s.utf8ByteSize (by rw [hnu]; omega) (fun m h1 h2 => ?_) hk (by rw [hb]; decide)
    rw [hnu] at h2
    obtain ⟨hm, hv⟩ := bytes_of_equalFrom hs he (by omega) (m - p.toNat) (by omega)
    refine ⟨by omega, ?_⟩
    have e : p.toNat + (m - p.toNat) = m := by omega
    simp only [e] at hv
    rw [hv]; exact plain_bytes hp _ _
  rw [stringEnd, hpl, dite_eq_left hk, ite_eq_left hb, toNat_succ hk, hnu]
  simp

theorem toUSize_succ_nat {a : ByteArray} (hs : a.size < USize.size) {n : Nat} (h : n < a.size) :
    (n + 1).toUSize = n.toUSize + 1 := by
  apply USize.toNat_inj.1
  have h1 : (n + 1).toUSize.toNat = n + 1 := USize.toNat_ofNat_of_lt' (by omega)
  have hk : n.toUSize < a.usize := by
    rw [USize.lt_iff_toNat_lt, usize_toNat_lt hs h]; simpa [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs] using h
  rw [h1, toNat_succ hk, usize_toNat_lt hs h]

theorem add_mod_size {x y S : Nat} (hx : x < S) (hy : y < S) : (x + y) % S = if x + y < S then x + y else x + y - S := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The end `q + 1 + m` of a name computed in `USize`, as `rawNameFrom` and `rawStringFrom` do: where `a.size < USize.size`,
their test (`m` below the size of `a`, no wrap around, below the size of `a`) is that the end in `Nat` is below the size of `a`,
and then the two ends are the same. -/
theorem raw_end {a : ByteArray} (hs : a.size < USize.size) (q : USize) (m : Nat) :
    ((m < a.size ∧ q < q + 1 + m.toUSize ∧ q + 1 + m.toUSize < a.usize) ↔ q.toNat + 1 + m < a.size) ∧
    (q.toNat + 1 + m < a.size → q + 1 + m.toUSize = (q.toNat + 1 + m).toUSize) := by
  have hq := q.toNat_lt_size
  have ha : a.usize.toNat = a.size := by simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs]
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  have hk : ∀ hm : m < USize.size, (q + 1 + m.toUSize).toNat =
      if q.toNat + 1 < USize.size then
        (if q.toNat + 1 + m < USize.size then q.toNat + 1 + m else q.toNat + 1 + m - USize.size)
      else m := by
    intro hm
    rw [USize.toNat_add, USize.toNat_add, h1, Nat.toUSize, USize.toNat_ofNat_of_lt' hm]
    have e : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
    simp only [e]
    by_cases c1 : q.toNat + 1 < USize.size
    · simp only [c1, ↓reduceIte, Nat.mod_eq_of_lt c1, add_mod_size c1 hm]
    · rw [show q.toNat + 1 = USize.size by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hm, ite_eq_right
        (Nat.lt_irrefl _)]
  constructor
  · constructor
    · rintro ⟨hm, hlt, hka⟩
      have hm' : m < USize.size := by omega
      rw [USize.lt_iff_toNat_lt, hk hm'] at hlt
      rw [USize.lt_iff_toNat_lt, hk hm', ha] at hka
      by_cases c1 : q.toNat + 1 < USize.size <;> by_cases c2 : q.toNat + 1 + m < USize.size <;>
        simp only [c1, c2, ↓reduceIte] at hlt hka <;> omega
    · intro h
      have hm' : m < USize.size := by omega
      have c1 : q.toNat + 1 < USize.size := by omega
      have c2 : q.toNat + 1 + m < USize.size := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [USize.lt_iff_toNat_lt, hk hm']; simp only [c1, c2, ↓reduceIte]; omega
      · rw [USize.lt_iff_toNat_lt, hk hm', ha]; simp only [c1, c2, ↓reduceIte]; omega
  · intro h
    have hm' : m < USize.size := by omega
    have c1 : q.toNat + 1 < USize.size := by omega
    have c2 : q.toNat + 1 + m < USize.size := by omega
    apply USize.toNat_inj.1
    rw [hk hm', Nat.toUSize, USize.toNat_ofNat_of_lt' c2]; simp only [c1, c2, ↓reduceIte]

theorem uget_of_toNat {a : ByteArray} {n : Nat} : ∀ (i : USize) (h : i.toNat < a.size), i.toNat = n →
    ∃ hn : n < a.size, a.uget i h = a[n] := by
  intro i h e; subst e; exact ⟨h, rfl⟩

/-- `rawNameFrom`, with its end in `Nat`. -/
theorem rawNameFrom_eq {a : ByteArray} (hs : a.size < USize.size) (q : USize) (s : String) :
    rawNameFrom a q s =
      if h : q.toNat + 1 + s.utf8ByteSize < a.size then
        if a[q.toNat + 1 + s.utf8ByteSize] = 0x22 ∧ equalFrom a (q + 1) s 0 then
          let c := skipWs a ((q.toNat + 1 + s.utf8ByteSize).toUSize + 1)
          if hc : c < a.usize then
            if a.uget c (lt_size hc) = 0x3A then c + 1 else 0
          else 0
        else 0
      else 0 := by
  obtain ⟨hiff, heq⟩ := raw_end hs q s.utf8ByteSize
  unfold rawNameFrom
  dsimp only
  by_cases hn : q.toNat + 1 + s.utf8ByteSize < a.size
  · rw [dite_eq_left (hiff.2 hn), dite_eq_left hn]
    have hu : (q.toNat + 1 + s.utf8ByteSize).toUSize.toNat = q.toNat + 1 + s.utf8ByteSize := usize_toNat_lt hs hn
    simp only [heq hn, (uget_of_toNat _ (by rw [hu]; exact hn) hu).2]
  · rw [dite_eq_right (mt hiff.1 hn), dite_eq_right hn]

/-- `rawStringFrom`, with its end in `Nat`. -/
theorem rawStringFrom_eq {a : ByteArray} (hs : a.size < USize.size) (j : USize) (s : String) :
    rawStringFrom a j s =
      if h : j.toNat + 1 + s.utf8ByteSize < a.size then
        if a[j.toNat + 1 + s.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) s 0 then (j.toNat + 1 + s.utf8ByteSize).toUSize + 1
        else 0
      else 0 := by
  obtain ⟨hiff, heq⟩ := raw_end hs j s.utf8ByteSize
  unfold rawStringFrom
  dsimp only
  by_cases hn : j.toNat + 1 + s.utf8ByteSize < a.size
  · rw [dite_eq_left (hiff.2 hn), dite_eq_left hn]
    have hu : (j.toNat + 1 + s.utf8ByteSize).toUSize.toNat = j.toNat + 1 + s.utf8ByteSize := usize_toNat_lt hs hn
    simp only [heq hn, (uget_of_toNat _ (by rw [hu]; exact hn) hu).2]
  · rw [dite_eq_right (mt hiff.1 hn), dite_eq_right hn]

/-- `rawNameFrom` is `nameFrom` for a plain name, where it answers. -/
theorem nameFrom_raw {a : ByteArray} {i : USize} {s : String} (hs : a.size < USize.size) (hp : plainName s = true)
    (hq : skipWs a i < a.usize) (hb : a.uget (skipWs a i) (lt_size hq) = 0x22) (h : rawNameFrom a (skipWs a i) s ≠ 0) :
    nameFrom a i s = rawNameFrom a (skipWs a i) s := by
  rw [rawNameFrom_eq hs] at h ⊢
  dsimp only at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hn =>
  split at h
  case isFalse => exact absurd rfl h
  next hc =>
  rw [dite_eq_left hn, ite_eq_left hc]
  have hv := stringEnd_plain hs hp (p := skipWs a i + 1) (n := (skipWs a i).toNat + 1 + s.utf8ByteSize)
    (by rw [toNat_succ hq]) hn hc.1 hc.2
  have he : (stringEnd a (skipWs a i + 1) false / 2).toUSize = ((skipWs a i).toNat + 1 + s.utf8ByteSize).toUSize + 1 := by
    rw [hv, show 2 * ((skipWs a i).toNat + 1 + s.utf8ByteSize + 1) / 2 = (skipWs a i).toNat + 1 + s.utf8ByteSize + 1 by omega,
      toUSize_succ_nat hs hn]
  have hlt : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize := by
    rw [he, USize.lt_iff_toNat_lt, ← toUSize_succ_nat hs hn, USize.toNat_ofNat_of_lt' (by omega)]
    have := le_skipWs a i; omega
  have hname : nameIs a (skipWs a i) (stringEnd a (skipWs a i + 1) false) s = true := by
    simp only [nameIs, hv, Bool.and_eq_true, beq_iff_eq, toNat_succ hq]
    refine ⟨⟨by omega, by omega⟩, hc.2⟩
  simp only [nameFrom, memberFrom]
  rw [dite_eq_left hq, ite_eq_left hb, ite_eq_left ⟨hlt, hname⟩, he]

/-- Where `key` answers, it answers as `nameAt` does. -/
theorem key_eq {a : ByteArray} {cur : USize} {first : Bool} {s : String} (hs : a.size < USize.size)
    (h : key a cur first s ≠ 0) : key a cur first s = nameAt a cur first s := by
  by_cases hp : plainName s = true
  case neg => simp only [key, hp, Bool.false_eq_true, ite_false]
  simp only [key, hp, ite_true] at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hj =>
  simp only [nameAt, memberAt]
  rw [dite_eq_left hj]
  cases first with
  | true =>
    simp only [Bool.true_or, ite_true, dite_eq_left hj] at h ⊢
    by_cases hb : a.uget (skipWs a cur) (lt_size hj) = 0x22
    case neg => rw [ite_eq_right hb] at h; exact absurd rfl h
    rw [ite_eq_left hb] at h ⊢
    have hw : skipWs a (skipWs a cur) = skipWs a cur := by
      rw [skipWs, dite_eq_left hj, ite_eq_right (by rw [hb]; decide)]
    have hnb : ¬ a.uget (skipWs a cur) (lt_size hj) = 0x7D := by rw [hb]; decide
    rw [ite_eq_right hnb]
    have hq' : skipWs a (skipWs a cur) < a.usize := by rw [hw]; exact hj
    have hb' : a.uget (skipWs a (skipWs a cur)) (lt_size hq') = 0x22 := by simp only [hw]; exact hb
    have h' : rawNameFrom a (skipWs a (skipWs a cur)) s ≠ 0 := by simp only [hw]; exact h
    rw [nameFrom_raw hs hp hq' hb' h', hw]
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    case isFalse => exact absurd rfl h
    next hf =>
    split at h
    case isFalse => exact absurd rfl h
    next hq =>
    split at h
    case isFalse => exact absurd rfl h
    next hb =>
    rw [ite_eq_left hf, dite_eq_left hq, ite_eq_left hb, dite_eq_left hj,
      ite_eq_left (beq_iff_eq.mp hf), nameFrom_raw hs hp hq hb h]

/-! ## Laws of readers -/

/-- A reader `f` whose value has the property `P` of the node it read, in every document of the text: as a `TextLaw`, but with
any property in place of "the decoder gives the value". -/
structure TextProp {α : Type} (P : (d : Doc) → d.Node → α → Prop) (f : TextReader α) : Prop where
  holds : ∀ {o : ReadOptions} {a : ByteArray} {i e : USize} {x : α}, f o a i = .ok x e → a.size < USize.size →
    ∀ t : Array Nat, ∃ t' : Array Nat, Grows a i t t' ∧ (∀ st, go a .value i t st = go a .after e t' st) ∧
      ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t.size → P d (node d t.size) x

/-- A `TextLaw` is a `TextProp`: the decoder gives the value. -/
theorem textProp_of_law {α : Type} {read : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (h : TextLaw read f) :
    TextProp (fun _ n x => read n = .ok x) f :=
  ⟨fun hf hs t => h.holds hf hs t⟩

/-- A reader that answers as one with a law, where it answers, has the law. -/
theorem textLaw_of_imp {α : Type} {read : {d : Doc} → d.Node → d.Decode α} {f g : TextReader α} (hg : TextLaw read g)
    (h : ∀ {o a i x e}, f o a i = .ok x e → g o a i = .ok x e) : TextLaw read f :=
  ⟨fun hf hs t => hg.holds (h hf) hs t⟩

/-! ## Numbers written as digits -/

theorem fraction_plain {a : ByteArray} {d : USize}
    (h : (if hd : d < a.usize then
      (if a.uget d (lt_size hd) = 0x2E ∨ a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45 then (0 : USize) else d)
      else d) ≠ 0) : fraction? a d = d := by
  unfold fraction?
  by_cases hd : d < a.usize
  · rw [dite_eq_left hd] at h ⊢
    by_cases hc : a.uget d (lt_size hd) = 0x2E ∨ a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45
    · rw [ite_eq_left hc] at h; exact absurd rfl h
    · have h1 : ¬ a.uget d (lt_size hd) = 0x2E := fun e => hc (.inl e)
      have h2 : ¬ (a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45) := fun e => hc (.inr e)
      dsimp only
      rw [ite_eq_right h1, exponent?, dite_eq_left hd]
      dsimp only
      rw [ite_eq_right h2]
  · rw [dite_eq_right hd]

theorem plain_val {a : ByteArray} {d : USize}
    (h : (if hd : d < a.usize then
      (if a.uget d (lt_size hd) = 0x2E ∨ a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45 then (0 : USize) else d)
      else d) ≠ 0) :
    (if hd : d < a.usize then
      (if a.uget d (lt_size hd) = 0x2E ∨ a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45 then (0 : USize) else d)
      else d) = d := by
  by_cases hd : d < a.usize
  · rw [dite_eq_left hd] at h ⊢
    by_cases hc : a.uget d (lt_size hd) = 0x2E ∨ a.uget d (lt_size hd) = 0x65 ∨ a.uget d (lt_size hd) = 0x45
    · rw [ite_eq_left hc] at h; exact absurd rfl h
    · rw [ite_eq_right hc]
  · rw [dite_eq_right hd]

/-- Where `plainEnd?` answers, it is the end of the integer, which has no fraction or exponent. -/
theorem integerEnd_plain {a : ByteArray} {j : USize} (hj : j < a.usize) (hd : isDigit (a.uget j (lt_size hj)) = true)
    (h : plainEnd? a j (a.uget j (lt_size hj)) ≠ 0) : integerEnd a j = plainEnd? a j (a.uget j (lt_size hj)) := by
  unfold plainEnd? at h ⊢
  dsimp only at h ⊢
  rw [integerEnd, dite_eq_left hj]
  dsimp only
  by_cases h0 : a.uget j (lt_size hj) = 0x30
  · simp only [h0, ↓reduceIte] at h ⊢; exact (fraction_plain h).trans (plain_val h).symm
  · simp only [h0, hd, ↓reduceIte] at h ⊢; exact (fraction_plain h).trans (plain_val h).symm

theorem ne_zero_of_lt {i e : USize} (h : i < e) : e ≠ 0 := by
  intro h0; rw [h0, USize.lt_iff_toNat_lt] at h; simp at h

/-- Where `natAt` reads a number, `natFromText` reads the same. -/
theorem natAt_text {o : ReadOptions} {a : ByteArray} {i : USize} {x : Nat} {e : USize} (h : natAt o a i = .ok x e) :
    natFromText o a i = .ok x e := by
  simp only [natAt] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hd =>
  split at h
  case isFalse => cases h
  next hie =>
  simp only [natFromText]
  rw [dite_eq_left hj, ite_eq_left hd, integerEnd_plain hj hd (ne_zero_of_lt hie), ite_eq_left hie]
  exact h

/-- Where `intAt` reads a number, `intFromText` reads the same. -/
theorem intAt_text {o : ReadOptions} {a : ByteArray} {i : USize} {x : Int} {e : USize} (h : intAt o a i = .ok x e) :
    intFromText o a i = .ok x e := by
  unfold intAt at h
  dsimp only at h
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h; cases h
  rw [dite_eq_left hj] at h
  generalize hK : (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = K at h
  split at h
  case isFalse => cases h
  next hk =>
  split at h
  case isFalse => cases h
  next hc =>
  split at h
  case isFalse => cases h
  next hie =>
  have hd : a.uget (skipWs a i) (lt_size hj) = 0x2D ∨ isDigit (a.uget (skipWs a i) (lt_size hj)) = true := by
    by_cases hm : a.uget (skipWs a i) (lt_size hj) = 0x2D
    · exact .inl hm
    · rw [ite_eq_right hm] at hK
      subst hK
      exact .inr hc
  subst hK
  simp only [intFromText, numberEnd, hj, hd, integerEnd_plain hk hc (ne_zero_of_lt hie), hie, ↓reduceIte, ↓reduceDIte]
  exact h

/-- `natAt` reads what `Doc.Node.nat?` reads. -/
theorem natAt_law : TextLaw (fun n => n.nat?) natAt := textLaw_of_imp natFromText_law natAt_text

/-- `intAt` reads what `Doc.Node.int?` reads. -/
theorem intAt_law : TextLaw (fun n => n.int?) intAt := textLaw_of_imp intFromText_law intAt_text

/-- An array of values read by a reader with a law against `FromJson.read`, as a list, is read as `FromJson` reads it. -/
theorem listAt_law {α : Type} [FromJson α] {f : TextReader α} (hf : TextLaw (FromJson.read (α := α)) f) :
    TextLaw (FromJson.read (α := List α)) (listAt f) :=
  TextLaw.map (arrayFromText_law hf readStep_pushes readArray_eq) Array.toList
    (fun n xs h => by simp only [FromJson.read, show n.readArray α = .ok xs from h])

/-- `natsAt` reads an array of natural numbers as `FromJson` reads a `List Nat`. -/
theorem natsAt_law : TextLaw (FromJson.read (α := List Nat)) natsAt := listAt_law (f := natAt) natAt_law

/-! ## Any value, and a given string -/

/-- `skip` reads a value. -/
theorem skip_law : TextProp (fun _ _ _ => True) skip := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [skip] at h
  split at h
  case isTrue => cases h
  next he =>
  cases h
  obtain ⟨t', hg, hgo⟩ := (skipFrom_spec hs _).1 rfl he t
  exact ⟨t', hg, hgo, fun _ _ _ _ => trivial⟩

/-! ## Objects, member by member -/

/-- What the rest of an object reader does from a place between two members: where `k` reads from `cur`, after the `{` if
`first`, to the end `e` of the object, the indexer reads the object to `e` too (`Closed`), with the entries of the members
before kept, and in every document of the text the members from the entry `tk.size` to the end of the object, `t'.size`, are as
`D` describes them, with the value of `k`. -/
def MemberLaw {β : Type} (o : ReadOptions) (a : ByteArray) (first : Bool) (k : USize → TextResult β)
    (D : (d : Doc) → Nat → Nat → β → Prop) : Prop :=
  ∀ {cur : USize} {y : β} {e i0 : USize} {t0 tk : Array Nat}, k cur = .ok y e → a.size < USize.size →
    At a i0 t0 cur first tk → ∃ t' : Array Nat, Closed a i0 t0 e t' ∧ tk.size ≤ t'.size ∧
      (∀ q, t0.size < q → q < tk.size → entryAt t' q = entryAt tk q) ∧
      ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t0.size → D d tk.size t'.size y

/-- No member from `p` to the end `stop`, and the value `x`. -/
def CloseD {β : Type} (x : β) (_ : Doc) (p stop : Nat) (y : β) : Prop := p = stop ∧ y = x

/-- From `p`: a member named `s` whose value has the property `P` of a value `x`, and after it the members that `Dk x`
describes. -/
def FieldD {α β : Type} (P : (d : Doc) → d.Node → α → Prop) (s : String)
    (Dk : α → (d : Doc) → Nat → Nat → β → Prop)
    (d : Doc) (p stop : Nat) (y : β) : Prop :=
  p + 1 < stop ∧ (node d p).isString s = true ∧
    ∃ x, P d (node d (p + 1)) x ∧ Dk x d (p + 1 + sizeAt d.packed (p + 1)) stop y

/-- From `p`: either a member named `s`, as `FieldD` with `Dk (some x)` after it, or the members that `Dk none` describes. -/
def OptFieldD {α β : Type} (P : (d : Doc) → d.Node → α → Prop) (s : String)
    (Dk : Option α → (d : Doc) → Nat → Nat → β → Prop) (d : Doc) (p stop : Nat) (y : β) : Prop :=
  (p + 1 < stop ∧ (node d p).isString s = true ∧
    ∃ x, P d (node d (p + 1)) x ∧ Dk (some x) d (p + 1 + sizeAt d.packed (p + 1)) stop y) ∨ Dk none d p stop y

/-- `close`: the object ends here, and the value is `x`. -/
theorem close_law {β : Type} {o : ReadOptions} {a : ByteArray} {first : Bool} (x : β) :
    MemberLaw o a first (fun cur => close a cur x) (CloseD x) := by
  intro cur y e i0 t0 tk h hs hat
  simp only [close] at h
  by_cases hc : closeObj a cur = 0
  · rw [ite_eq_left hc] at h; cases h
  rw [ite_eq_right hc] at h
  cases h
  simp only [closeObj] at hc ⊢
  have h' := hc
  simp only [closeAt] at h'
  split at h'
  case isFalse => exact absurd rfl h'
  next hj =>
  split at h'
  case isFalse => exact absurd rfl h'
  next hcb =>
  have hv : closeAt a cur = skipWs a cur + 1 := by simp only [closeAt]; rw [dite_eq_left hj, ite_eq_left hcb]
  obtain ⟨hj0, hb, hlt0, hkeep0⟩ := hat.base
  have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep0 _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
  refine ⟨setRest tk t0.size (tk.size - t0.size), closed_at hat hlt0 hk ?_, by simp,
    fun q h1 _ => by rw [entryAt_setRest_ne (by omega)], fun _ _ _ _ => ⟨by simp, rfl⟩⟩
  intro st
  rw [hv]
  cases hat with
  | first => exact go_objectEmpty rfl hj0 hb rfl hj hcb
  | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]

/-- A member named `s`, whose value `r` reads, then the rest `k'`. -/
theorem member_step {α β : Type} {P : (d : Doc) → d.Node → α → Prop} {r : TextReader α} (hr : TextProp P r)
    {o : ReadOptions} {a : ByteArray} {s : String} {k' : USize → TextResult β} {D' : (d : Doc) → Nat → Nat → β → Prop}
    (hk : MemberLaw o a false k' D') {cur : USize} {first : Bool} {i0 : USize} {t0 tk : Array Nat} {x : α} {e1 : USize}
    {y : β} {e : USize} (hs : a.size < USize.size) (hat : At a i0 t0 cur first tk) (hp : nameAt a cur first s ≠ 0)
    (hx : r o a (nameAt a cur first s) = .ok x e1) (h : k' e1 = .ok y e) :
    ∃ t' : Array Nat, Closed a i0 t0 e t' ∧ tk.size ≤ t'.size ∧
      (∀ q, t0.size < q → q < tk.size → entryAt t' q = entryAt tk q) ∧
      ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t0.size →
        tk.size + 1 < t'.size ∧ (node d tk.size).isString s = true ∧ P d (node d (tk.size + 1)) x ∧
          D' d (tk.size + 1 + sizeAt d.packed (tk.size + 1)) t'.size y := by
  obtain ⟨y0, hgo0, hname⟩ := nameAt_spec hat hp hs
  obtain ⟨hj, hb, hlt0, hkeep0⟩ := hat.base
  obtain ⟨t2, hg, hgo2, hr2⟩ := hr.holds hx hs (tk.push y0)
  have l2 := hg.lt
  simp only [Array.size_push] at l2
  have hat2 : At a i0 t0 e1 false t2 := .next hj hb (by omega)
    (fun q hq => by rw [hg.keep q (by simp only [Array.size_push]; omega), entryAt_push_lt (by omega), hkeep0 q hq])
    (fun st => by rw [hgo0, hgo2])
  obtain ⟨t', hcl, hle', hkeep', hD⟩ := hk h hs hat2
  have hsz : sizeAt t' (tk.size + 1) = t2.size - (tk.size + 1) := by
    rw [sizeAt_congr (hkeep' _ (by omega) (by omega)), show tk.size + 1 = (tk.push y0).size by simp, hg.size]
  refine ⟨t', hcl, by omega, fun q h1 h2 => by
    rw [hkeep' q h1 (by omega), hg.keep q (by simp only [Array.size_push]; omega), entryAt_push_lt h2],
    fun d hd ho hh => ?_⟩
  have hh2 : Holds d t2 (tk.size + 1) := holds_mono hh (by omega) (by omega) fun q h1 h2 => hkeep' q (by omega) h2
  have hpx := hr2 d hd ho (by simpa using hh2)
  rw [Array.size_push] at hpx
  have hsd : sizeAt d.packed (tk.size + 1) = t2.size - (tk.size + 1) := by
    rw [sizeAt_congr (hh.2 _ (by omega) (by omega)), hsz]
  refine ⟨by omega, hname d tk.size hd ?_, hpx, by
    rw [hsd, show tk.size + 1 + (t2.size - (tk.size + 1)) = t2.size by omega]; exact hD d hd ho hh⟩
  rw [hh.2 _ (by omega) (by omega), hkeep' _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl]

/-- `field`: the next member is named `s`, its value has the property `P` of the value `r` reads, and the rest is as `k`
says. -/
theorem field_law {α β : Type} {P : (d : Doc) → d.Node → α → Prop} {r : TextReader α} (hr : TextProp P r)
    {o : ReadOptions} {a : ByteArray} {first : Bool} {s : String} {k : α → USize → TextResult β}
    {Dk : α → (d : Doc) → Nat → Nat → β → Prop} (hk : ∀ x, MemberLaw o a false (k x) (Dk x)) :
    MemberLaw o a first (fun cur => field r o a cur first s k) (FieldD P s Dk) := by
  intro cur y e i0 t0 tk h hs hat
  simp only [field] at h
  split at h
  case isTrue => cases h
  next hp =>
  split at h
  case h_2 => cases h
  next x e1 hx =>
  have hp' : nameAt a cur first s ≠ 0 := by rw [← key_eq hs hp]; exact hp
  rw [key_eq hs hp] at hx
  obtain ⟨t', hcl, hle, hkeep, hD⟩ := member_step hr (hk x) hs hat hp' hx h
  exact ⟨t', hcl, hle, hkeep, fun d hd ho hh => by
    obtain ⟨h1, h2, h3, h4⟩ := hD d hd ho hh; exact ⟨h1, h2, x, h3, h4⟩⟩

/-- `optField`: as `field_law` where the next member is named `s`; otherwise the rest, from the same place, is as `k none`
says. -/
theorem optField_law {α β : Type} {P : (d : Doc) → d.Node → α → Prop} {r : TextReader α} (hr : TextProp P r)
    {o : ReadOptions} {a : ByteArray} {first : Bool} {s : String} {k : Option α → USize → Bool → TextResult β}
    {Dk : Option α → (d : Doc) → Nat → Nat → β → Prop}
    (hnone : MemberLaw o a first (fun c => k none c first) (Dk none))
    (hsome : ∀ x, MemberLaw o a false (fun c => k (some x) c false) (Dk (some x))) :
    MemberLaw o a first (fun cur => optField r o a cur first s k) (OptFieldD P s Dk) := by
  intro cur y e i0 t0 tk h hs hat
  simp only [optField] at h
  split at h
  case isTrue =>
    obtain ⟨t', hcl, hle, hkeep, hD⟩ := hnone h hs hat
    exact ⟨t', hcl, hle, hkeep, fun d hd ho hh => .inr (hD d hd ho hh)⟩
  next hp =>
  split at h
  case h_2 => cases h
  next x e1 hx =>
  have hp' : nameAt a cur first s ≠ 0 := by rw [← key_eq hs hp]; exact hp
  rw [key_eq hs hp] at hx
  obtain ⟨t', hcl, hle, hkeep, hD⟩ := member_step hr (hsome x) hs hat hp' hx h
  exact ⟨t', hcl, hle, hkeep, fun d hd ho hh => by
    obtain ⟨h1, h2, h3, h4⟩ := hD d hd ho hh; exact .inl ⟨h1, h2, x, h3, h4⟩⟩

/-- An object reader: the node is an object, and its members, from the entry after its own to its end, are as `D` describes
them. -/
theorem obj_law {β : Type} {k : ReadOptions → ByteArray → USize → TextResult β}
    {D : (d : Doc) → Nat → Nat → β → Prop}
    (hk : ∀ o a, MemberLaw o a true (k o a) D) :
    TextProp (fun d n y => n.code = kObject ∧ D d (n.slot + 1) (n.slot + 1 + n.entriesInside) y)
      (fun o a i => obj a i (k o a)) := by
  refine ⟨fun {o a i e y} h hs t => ?_⟩
  simp only [obj] at h
  split at h
  case isTrue => cases h
  next hp =>
  have hp' := hp
  simp only [openObj] at hp'
  split at hp'
  case isFalse => exact absurd rfl hp'
  next hj =>
  split at hp'
  case isFalse => exact absurd rfl hp'
  next hb =>
  have hv : openObj a i = skipWs a i + 1 := by simp only [openObj]; rw [dite_eq_left hj, ite_eq_left hb]
  rw [hv] at h
  have hat := At.first (t0 := t) hj hb
  obtain ⟨t', hcl, hle, -, hD⟩ := hk o a h hs hat
  refine ⟨t', hcl.grows, hcl.go, fun d hd ho hh => ?_⟩
  have e0 : entryAt d.packed t.size = entryAt t' t.size := hh.2 t.size (Nat.le_refl _) hcl.grows.lt
  have hcode : (node d t.size).code = kObject := by
    simp only [Doc.Node.code, node_slot, kindAt, e0]; have := hcl.kind; simp only [kindAt] at this; exact this
  have hin : (node d t.size).entriesInside = t'.size - (t.size + 1) := by
    simp only [Doc.Node.entriesInside, node_slot, e0, hcl.rest]; omega
  simp only [Array.size_push] at hle hD
  refine ⟨hcode, ?_⟩
  rw [hin, node_slot, show t.size + 1 + (t'.size - (t.size + 1)) = t'.size by omega]
  exact hD d hd ho hh

/-! ## A given string -/

/-- Where `stringIs` answers, it answers as the indexer reads the string: its end, and it is `s`. -/
theorem stringIs_spec {a : ByteArray} {i : USize} {s : String} (hs : a.size < USize.size) (h : stringIs a i s ≠ 0) :
    ∃ hj : skipWs a i < a.usize, a.uget (skipWs a i) (lt_size hj) = 0x22 ∧
      i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧
      textIs a (skipWs a i) (stringEnd a (skipWs a i + 1) false) s = true ∧
      stringIs a i s = (stringEnd a (skipWs a i + 1) false / 2).toUSize := by
  have h0 := h
  simp only [stringIs] at h0
  split at h0
  case isFalse => exact absurd rfl h0
  next hj =>
  split at h0
  case isFalse => exact absurd rfl h0
  next hb =>
  refine ⟨hj, hb, ?_⟩
  split at h0
  next hp =>
    rw [rawStringFrom_eq hs] at h0
    split at h0
    case isFalse => exact absurd rfl h0
    next hn =>
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    have hv := stringEnd_plain hs hp (p := skipWs a i + 1) (n := (skipWs a i).toNat + 1 + s.utf8ByteSize)
      (by rw [toNat_succ hj]) hn hc.1 hc.2
    have he : (stringEnd a (skipWs a i + 1) false / 2).toUSize = ((skipWs a i).toNat + 1 + s.utf8ByteSize).toUSize + 1 := by
      rw [hv, show 2 * ((skipWs a i).toNat + 1 + s.utf8ByteSize + 1) / 2 = (skipWs a i).toNat + 1 + s.utf8ByteSize + 1 by omega,
        toUSize_succ_nat hs hn]
    have hlt : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize := by
      rw [he, USize.lt_iff_toNat_lt, ← toUSize_succ_nat hs hn, USize.toNat_ofNat_of_lt' (by omega)]
      have := le_skipWs a i; omega
    refine ⟨hlt, ?_, ?_⟩
    · simp only [textIs, hv, Bool.and_eq_true, beq_iff_eq, toNat_succ hj]
      exact ⟨⟨by omega, by omega⟩, hc.2⟩
    · simp only [stringIs, rawStringFrom_eq hs]
      rw [dite_eq_left hj, ite_eq_left hb, ite_eq_left hp, dite_eq_left hn, ite_eq_left hc, he]
  next hp =>
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    refine ⟨hc.1, hc.2, ?_⟩
    simp only [stringIs]
    rw [dite_eq_left hj, ite_eq_left hb, ite_eq_right hp, ite_eq_left hc]

/-- `exact s` reads a string that is `s`. -/
theorem exact_law (s : String) : TextProp (fun _ n _ => n.isString s = true) (exact s) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [exact] at h
  split at h
  case isTrue => cases h
  next he0 =>
  cases h
  obtain ⟨hj, hb, hie, htx, heq⟩ := stringIs_spec hs he0
  rw [heq]
  have hv : stringEnd a (skipWs a i + 1) false % 2 = 0 := by
    simp only [textIs, Bool.and_eq_true, beq_iff_eq] at htx; exact htx.1.1
  obtain ⟨he, hje, -⟩ := string_end hs hj hie
  have k := decode_string (T := t.push (stringEntry (skipWs a i) ((stringEnd a (skipWs a i + 1) false / 2).toUSize)
    (stringEnd a (skipWs a i + 1) false))) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) he hje
  refine ⟨_, grows_scalar hj (by rw [k.1, byteKind, ite_eq_left hb]) (by rw [k.1]; decide),
    fun st => go_string rfl hj hb rfl rfl hie, fun d hd _ hh => ?_⟩
  show (node d t.size).isString s = true
  rw [name_entry hs hj hie hv d t.size hd (holds_scalar hh) s]
  exact htx

/-! ## The whole text -/

/-- What `fits` tests, field by field: none of the four limits, no lone surrogate or repeated name to refuse, no byte order mark
to skip, and positions in a `USize`. -/
theorem fits_iff {o : ReadOptions} {a : ByteArray} :
    fits o a = true ↔
      o.limits.maxBytes = none ∧ o.limits.maxDepth = none ∧ o.limits.maxDigits = none ∧ o.limits.maxStringLength = none ∧
      o.loneSurrogates ≠ .reject ∧ o.repeatedNames ≠ .reject ∧ o.skipBom = false ∧ a.size < USize.size := by
  rcases o with ⟨rn, ls, ⟨b, d, g, st⟩, bom⟩
  cases rn <;> cases ls <;>
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none, ne_eq,
      reduceCtorEq, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, and_true, and_false, false_and, true_and,
      and_assoc]

theorem directFits_of_fits {o : ReadOptions} {a : ByteArray} (h : fits o a = true) : directFits a o = true := by
  obtain ⟨hb, hd, hg, hst, hls, hrn, hbom, hs⟩ := fits_iff.1 h
  have hl : o.limits = {} := by
    rcases hlim : o.limits with ⟨_, _, _, _⟩
    simp only [hlim] at hb hd hg hst
    subst hb hd hg hst
    rfl
  simp [directFits, hl, hls, hrn, hbom, hs]

/-- Where `line` reads the whole text (which it does only with options that `fits`), `Doc.parseBytes` accepts the text, and the
root of the document has the property of the reader with the value read. -/
theorem line_whole {α : Type} {P : (d : Doc) → d.Node → α → Prop} {f : TextReader α} (hf : TextProp P f)
    {o : ReadOptions} {a : ByteArray} {x : α} (h : line f o a 0 a.usize = some x) :
    ∃ d : Doc, Doc.parseBytes a o = .ok d ∧ P d d.root x := by
  simp only [line, lineUnchecked] at h
  split at h
  case isFalse => cases h
  next hfits =>
  split at h
  case h_2 => cases h
  next x' e hx =>
  split at h
  case isFalse => cases h
  next hends =>
  cases h
  have hend : ¬ skipWs a e < a.usize := by
    simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at hends
    intro hlt
    have := hends.2
    rw [USize.le_iff_toNat_le] at this; rw [USize.lt_iff_toNat_lt] at hlt; omega
  have hfit := directFits_of_fits hfits
  simp only [directFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨⟨hl, hls⟩, hrn⟩, hbom⟩, hs⟩ := hfit
  obtain ⟨T, -, hgo, hread⟩ := hf.holds hx hs (Array.mkEmpty (reserved a.size))
  have hidx : indexText a = .complete T := by rw [indexText, hgo .nil, go_textEnd hend]; simp
  have hobj : objection? a o T = none := by
    simp [objection?, overLimit?, hl, earlier, hls, hrn]
  refine ⟨⟨a, T, o, 0, 0, hs, by rw [Internal.index, hidx]⟩, ?_, ?_⟩
  · rw [Doc.parseBytes, hbom]
    simp only [Bool.false_eq_true, ite_false]
    unfold Doc.parseFrom
    rw [hl]
    show Doc.parseFrom.go a o 0 = _
    unfold Doc.parseFrom.go
    rw [dite_eq_left hs]
    split
    · next heq => rw [hidx] at heq; cases heq
    · next t heq =>
      rw [hidx] at heq; cases heq
      rw [hobj]
  · have := hread ⟨a, T, o, 0, 0, hs, by rw [Internal.index, hidx]⟩ rfl rfl ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    rw [Doc.root]
    simpa using this

/-! ## An example: a record of five members -/

/-- The record of the example. -/
structure Demo where
  a : Nat
  b : String
  c : List Nat
  d : Option Bool
  e : Int

/-- The members of the example, from after the `{`: `"a"`, `"b"`, `"c"`, an optional `"d"` and `"e"`, in this order. -/
def demoBody (o : ReadOptions) (t : ByteArray) : USize → TextResult Demo := fun p =>
  field natAt o t p true "a" fun a p =>
  field stringFromText o t p false "b" fun b p =>
  field natsAt o t p false "c" fun c p =>
  optField boolFromText o t p false "d" fun d p _ =>
  field intAt o t p false "e" fun e p =>
  close t p ⟨a, b, c, d, e⟩

/-- The reader of the example. -/
def demo : TextReader Demo := fun o t i => obj t i (demoBody o t)

/-- What the reader of the example reads: an object whose members are, in order, `"a"` with a natural number, `"b"` with a
string, `"c"` with an array of natural numbers, `"d"` with a Boolean or no such member, and `"e"` with an integer, and nothing
else; the values read are those that the decoders read on the nodes. -/
theorem demo_law : TextProp (fun d n y => n.code = kObject ∧
    FieldD (fun _ n x => n.nat? = .ok x) "a" (fun a =>
    FieldD (fun _ n x => n.str? = .ok x) "b" (fun b =>
    FieldD (fun _ n x => FromJson.read (α := List Nat) n = .ok x) "c" (fun c =>
    OptFieldD (fun _ n x => n.bool? = .ok x) "d" (fun dd =>
    FieldD (fun _ n x => n.int? = .ok x) "e" (fun e =>
    CloseD (Demo.mk a b c dd e))))))
      d (n.slot + 1) (n.slot + 1 + n.entriesInside) y) demo :=
  obj_law (k := demoBody) fun o t => by
    refine field_law (textProp_of_law natAt_law) fun a => ?_
    refine field_law (textProp_of_law stringFromText_law) fun b => ?_
    refine field_law (textProp_of_law natsAt_law) fun c => ?_
    refine optField_law (textProp_of_law boolFromText_law) ?_ fun dd => ?_
    · refine field_law (textProp_of_law intAt_law) fun e => ?_
      exact close_law _
    · refine field_law (textProp_of_law intAt_law) fun e => ?_
      exact close_law _

/-- Where the reader of the example reads a whole text, `Doc.parseBytes` accepts it, and its root is as `demo_law` says. -/
theorem demo_whole {o : ReadOptions} {a : ByteArray} {y : Demo} (h : line demo o a 0 a.usize = some y) :
    ∃ d : Doc, Doc.parseBytes a o = .ok d ∧ d.root.code = kObject ∧
    FieldD (fun _ n x => n.nat? = .ok x) "a" (fun a =>
    FieldD (fun _ n x => n.str? = .ok x) "b" (fun b =>
    FieldD (fun _ n x => FromJson.read (α := List Nat) n = .ok x) "c" (fun c =>
    OptFieldD (fun _ n x => n.bool? = .ok x) "d" (fun dd =>
    FieldD (fun _ n x => n.int? = .ok x) "e" (fun e =>
    CloseD (Demo.mk a b c dd e))))))
      d (d.root.slot + 1) (d.root.slot + 1 + d.root.entriesInside) y := by
  obtain ⟨d, h1, h2⟩ := line_whole demo_law h
  exact ⟨d, h1, h2⟩

end JsonLib.Internal.Cursor
