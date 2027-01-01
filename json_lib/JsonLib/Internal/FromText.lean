/-
# Typed data straight from the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

A reader from the text (`TextReader`) reads a value of a type from a position of the text, without the index, and gives the
value and the position after it, or gives up. Each instance of `FromJson` carries one (`FromText`), with a law (`TextLaw`) that
relates it to `FromJson.read`; the instance of low priority gives up at once. `fromBytes?` is compiled as `fromBytesFast?`, which
tries the reader from the text first (`parseBytes_of_text`) and takes the way of the index wherever it gives up.

The law is stated as `direct_go` of `JsonLib.Internal.DirectProof` states what `direct` does: by the steps of the indexer `go`. Where
the reader gives `ok x e` from `i`, the text from `i` to `e` is one value: `go` in the mode `.value` at `i` comes to the same as `go`
in the mode `.after` at `e`, with the entries of the value appended (`Grows`), whatever the arrays and objects around it. In every
document of the text whose index holds these entries (`Holds`), `read` gives `x` at the first of them. So the laws compose: the
reader of an array applies the law of the elements from one element to the next.
-/
module

public import JsonLib.Internal.DirectProof

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

universe u

/-- A value and the position after it, or nothing: the reader gave up. One object, with the position not boxed. -/
inductive TextResult (α : Type u) where
  | ok (x : α) (stop : USize)
  | fail

/-- A reader from the text: the options, the text and a position. -/
abbrev TextReader (α : Type u) : Type u := ReadOptions → ByteArray → USize → TextResult α

/-- The kind of the entry that `go` writes for a value that begins with the byte `b`. -/
def byteKind (b : UInt8) : Nat :=
  if b = 0x22 then kString else if b = 0x5B then kArray else if b = 0x7B then kObject
  else if b = 0x6E then kNull else if b = 0x74 then kTrue else if b = 0x66 then kFalse else kNumber

/-- `t'` is `t` with the entries of one value after it, which begins at `skipWs a i`. -/
structure Grows (a : ByteArray) (i : USize) (t t' : Array Nat) : Prop where
  lt : t.size < t'.size
  keep : ∀ q < t.size, entryAt t' q = entryAt t q
  size : sizeAt t' t.size = t'.size - t.size
  kind : ∃ h : skipWs a i < a.usize, kindAt t' t.size = byteKind (a.uget (skipWs a i) (lt_size h))

/-- No object among the entries of `t` from `p` to `r` has a repeated name, as `repeatedName?` finds one with `replace` for lone
surrogates, and each of them ends by `r`. -/
def Fresh (a : ByteArray) (replace : Bool) (t : Array Nat) (p r : Nat) : Prop :=
  ∀ q, p ≤ q → q < r → kindAt t q = kObject → stopAt t q ≤ r ∧ repeatedName? a replace t (q + 1) (stopAt t q) {} = none

/-- `Grows`, and if the options refuse repeated names, the value has none (`Fresh`): so that the document is not refused. -/
structure GrowsR (o : ReadOptions) (a : ByteArray) (i : USize) (t t' : Array Nat) : Prop extends Grows a i t t' where
  fresh : o.repeatedNames = .reject → Fresh a (o.loneSurrogates == .replace) t' t.size t'.size

/-- The index of `d` holds the entries of `t'` from `p` on. -/
def Holds (d : Doc) (t' : Array Nat) (p : Nat) : Prop :=
  t'.size ≤ d.packed.size ∧ ∀ q, p ≤ q → q < t'.size → entryAt d.packed q = entryAt t' q

/-- What a reader from the text does: see the head of this module. -/
structure TextLaw {α : Type u} (read : {d : Doc} → d.Node → d.Decode α) (f : TextReader α) : Prop where
  holds : ∀ {o : ReadOptions} {a : ByteArray} {i e : USize} {x : α}, f o a i = .ok x e → a.size < USize.size →
    ∀ t : Array Nat, ∃ t' : Array Nat, GrowsR o a i t t' ∧ (∀ st, go a .value i t st = go a .after e t' st) ∧
      ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t.size → read (node d t.size) = .ok x

/-- `b` is the part of `a` from `s` on, of the size of `b`: the bytes of `b` are those of `a` from `s`, as `a.extract s stop`
is (`JsonLib.Internal.TextWindow`). -/
structure Win (a b : ByteArray) (s : USize) : Prop where
  small : a.size < USize.size
  le : s.toNat + b.size ≤ a.size
  get : ∀ k (h : k < b.size), b[k] = a[s.toNat + k]'(by omega)

/-- A reader that reads in a window as in the text where it ends inside the window: its end is not before where it starts, nor
beyond the text, and in the window `b` of `a` from `s` it reads the same value, with the positions shifted by `s`. So it reads a
line inside a larger text as it reads a copy of the line (`fromSlice?`). -/
structure Local {α : Type u} (f : TextReader α) : Prop where
  bound : ∀ {o : ReadOptions} {a : ByteArray} {i e : USize} {x : α}, f o a i = .ok x e → a.size < USize.size →
    i.toNat ≤ e.toNat ∧ e.toNat ≤ a.size
  win : ∀ {o : ReadOptions} {a b : ByteArray} {s i e : USize} {x : α}, Win a b s → s.toNat ≤ i.toNat → f o a i = .ok x e →
    e.toNat ≤ s.toNat + b.size → f o b (i - s) = .ok x (e - s)

/-- A reader from the text for `α`, with its law against the reader `read` of an instance of `FromJson`, and the proof that it
reads in a window as in the text (`Local`). -/
class FromText (α : Type u) (read : {d : Doc} → d.Node → d.Decode α) : Type u where
  text : TextReader α
  law : TextLaw read text
  loc : Local text

/-- A reader that gives up at once obeys every law. -/
theorem TextLaw.fail {α : Type u} (read : {d : Doc} → d.Node → d.Decode α) : TextLaw read fun _ _ _ => .fail :=
  ⟨fun h => by cases h⟩

/-- A reader that gives up at once reads in every window as in the text. -/
theorem Local.fail {α : Type u} : Local (α := α) fun _ _ _ => .fail where
  bound h := by cases h
  win _ _ h := by cases h

/-- The reader of every instance of `FromJson` that has no other: it gives up at once, and the index is made. -/
instance (priority := low) FromText.giveUp {α : Type u} {read : {d : Doc} → d.Node → d.Decode α} : FromText α read :=
  ⟨fun _ _ _ => .fail, TextLaw.fail read, Local.fail⟩

/-! ## No repeated names -/

theorem sizeAt_congr {s t : Array Nat} {p : Nat} (h : entryAt s p = entryAt t p) : sizeAt s p = sizeAt t p := by
  simp only [sizeAt, h]


theorem repeatedName?_past {a : ByteArray} {replace : Bool} {t : Array Nat} {p stop : Nat} {seen : NameSet} (h : stop ≤ p) :
    repeatedName? a replace t p stop seen = none := by
  unfold repeatedName?
  rw [dite_eq_right (by omega)]

theorem repeatedName?_congr {a : ByteArray} {replace : Bool} {t t' : Array Nat} (p stop : Nat) (seen : NameSet)
    (hs : stop ≤ t.size) (hs' : stop ≤ t'.size) (he : ∀ q, p ≤ q → q < stop → entryAt t' q = entryAt t q) :
    repeatedName? a replace t' p stop seen = repeatedName? a replace t p stop seen := by
  by_cases hp : p < stop
  · have e0 := he p (Nat.le_refl _) hp
    have hstep : ∀ seen' : NameSet,
        (if _ : p < after t' (p + 1) then repeatedName? a replace t' (after t' (p + 1)) stop seen' else none) =
        (if _ : p < after t (p + 1) then repeatedName? a replace t (after t (p + 1)) stop seen' else none) := by
      intro seen'
      by_cases h1 : p + 1 < stop
      · have e1 : after t' (p + 1) = after t (p + 1) := by
          simp only [after]; rw [sizeAt_congr (he (p + 1) (by omega) h1)]
        rw [e1]
        by_cases h2 : p < after t (p + 1)
        · rw [dite_eq_left h2, dite_eq_left h2]
          exact repeatedName?_congr _ stop seen' hs hs' fun q hq hq' => he q (by simp only [after] at h2 hq; omega) hq'
        · rw [dite_eq_right h2, dite_eq_right h2]
      · have k1 : stop ≤ after t' (p + 1) := by simp only [after]; omega
        have k2 : stop ≤ after t (p + 1) := by simp only [after]; omega
        rw [repeatedName?_past k1, repeatedName?_past k2]
        split <;> split <;> rfl
    conv => lhs; unfold repeatedName?
    conv => rhs; unfold repeatedName?
    rw [dite_eq_left ⟨hp, by omega⟩, dite_eq_left ⟨hp, by omega⟩]
    simp only [startAt, stringAt, e0]
    split
    · next s hs =>
      by_cases hm : s ∈ seen.strings
      · simp only [hm, ite_true]
      · simp only [hm, ite_false]; exact hstep _
    · next hs =>
      by_cases hm : units a (firstOf (entryAt t p) >>> 3 + 1).toUSize
          ((2 * (firstOf (entryAt t p) >>> 3) + restOf (entryAt t p)) / 2 - 1).toUSize ∈ seen.others
      · simp only [hm, ite_true]
      · simp only [hm, ite_false]; exact hstep _
  · rw [repeatedName?_past (by omega), repeatedName?_past (by omega)]
termination_by stop - p
decreasing_by simp only [after] at *; omega

theorem Fresh.empty {a : ByteArray} {replace : Bool} {t : Array Nat} {p : Nat} : Fresh a replace t p p :=
  fun _ h1 h2 => absurd h2 (by omega)

theorem Fresh.append {a : ByteArray} {replace : Bool} {t : Array Nat} {p m r : Nat} (h1 : Fresh a replace t p m)
    (h2 : Fresh a replace t m r) (hm : m ≤ r) : Fresh a replace t p r := fun q hp hq hk => by
  by_cases hqm : q < m
  · obtain ⟨hs, hn⟩ := h1 q hp hqm hk
    exact ⟨by omega, hn⟩
  · exact h2 q (by omega) hq hk

theorem Fresh.congr {a : ByteArray} {replace : Bool} {t t' : Array Nat} {p r : Nat} (h : Fresh a replace t p r)
    (hr : r ≤ t.size) (hr' : r ≤ t'.size) (he : ∀ q, p ≤ q → q < r → entryAt t' q = entryAt t q) :
    Fresh a replace t' p r := fun q hp hq hk => by
  have e := he q hp hq
  have hk' : kindAt t q = kObject := by simpa only [kindAt, e] using hk
  obtain ⟨hs, hn⟩ := h q hp hq hk'
  have es : stopAt t' q = stopAt t q := by simp only [stopAt, e]
  refine ⟨by omega, ?_⟩
  rw [es, repeatedName?_congr _ _ _ (by omega) (by omega) fun q' h1 h2 => he q' (by omega) (by omega)]
  exact hn

/-- An object without repeated names before others without them. -/
theorem Fresh.head {a : ByteArray} {replace : Bool} {t : Array Nat} {p r : Nat}
    (hk : kindAt t p = kObject → stopAt t p ≤ r ∧ repeatedName? a replace t (p + 1) (stopAt t p) {} = none)
    (h : Fresh a replace t (p + 1) r) : Fresh a replace t p r := fun q hp hq hq' => by
  by_cases e : q = p
  · subst e; exact hk hq'
  · exact h q (by omega) hq hq'

/-- An entry that is no object before others without repeated names. -/
theorem Fresh.cons {a : ByteArray} {replace : Bool} {t : Array Nat} {p r : Nat} (hk : kindAt t p ≠ kObject)
    (h : Fresh a replace t (p + 1) r) : Fresh a replace t p r := fun q hp hq hq' => by
  by_cases e : q = p
  · subst e; exact absurd hq' hk
  · exact h q (by omega) hq hq'

theorem Fresh.one {a : ByteArray} {replace : Bool} {t : Array Nat} {p : Nat} (hk : kindAt t p ≠ kObject) :
    Fresh a replace t p (p + 1) :=
  Fresh.cons hk Fresh.empty

/-- Where the options keep lone surrogates and the index has no repeated name if they refuse them, nothing is refused. -/
theorem refused?_fresh {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hls : o.loneSurrogates ≠ .reject)
    (hf : o.repeatedNames = .reject → Fresh a (o.loneSurrogates == .replace) t 0 t.size) :
    ∀ (p : Nat) (found : Option (Nat × ParseError.Kind)), found = none → refused? a o t p found = none := by
  intro p found hfd
  unfold refused?
  split
  · next hp =>
    rw [refused?_fresh hls hf (p + 1) _ ?_]
    subst hfd
    simp only [earlier]
    split
    · rw [ite_eq_right (by cases h : o.loneSurrogates <;> simp_all)]
    · split
      · next hk =>
        split
        · next hr =>
          rw [(hf (by simpa using hr) p (Nat.zero_le _) hp hk).2]; rfl
        · rfl
      · rfl
  · exact hfd
termination_by p => t.size - p

/-! ## The whole text -/

/-- Where a reader from the text reads the whole text, `Doc.parseBytes` gives a document in which `read` gives the same. -/
theorem parseBytes_of_text {α : Type u} {read : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw read f)
    {a : ByteArray} {o : ReadOptions} {x : α} {e : USize} (hfit : textFits a o = true) (h : f o a 0 = .ok x e)
    (hend : ¬ skipWs a e < a.usize) : ∃ d : Doc, Doc.parseBytes a o = .ok d ∧ read d.root = .ok x := by
  simp only [textFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨hl, hls⟩, hbom⟩, hs⟩ := hfit
  obtain ⟨T, hgr, hgo, hread⟩ := hf.holds h hs (Array.mkEmpty (reserved a.size))
  have hidx : indexText a = .complete T := by rw [indexText, hgo .nil, go_textEnd hend]; simp
  have hobj : objection? a o T = none := by
    have hr := refused?_fresh (a := a) (o := o) (t := T) hls (fun hr => by simpa using hgr.fresh hr) 0 none rfl
    simp [objection?, overLimit?, hl, earlier, hr]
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

/-- `parseBytes_of_text`, also for the document with any number of lines above it, as a line of JSON Lines has: `read` does
not look at the lines above, where it reads a value that the reader from the text read. -/
theorem parseBytes_of_text_above {α : Type u} {read : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw read f)
    {a : ByteArray} {o : ReadOptions} {x : α} {e : USize} (hfit : textFits a o = true) (h : f o a 0 = .ok x e)
    (hend : ¬ skipWs a e < a.usize) :
    ∃ d : Doc, Doc.parseBytes a o = .ok d ∧ ∀ k, read ({ d with above := k } : Doc).root = .ok x := by
  simp only [textFits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨hl, hls⟩, hbom⟩, hs⟩ := hfit
  obtain ⟨T, hgr, hgo, hread⟩ := hf.holds h hs (Array.mkEmpty (reserved a.size))
  have hidx : indexText a = .complete T := by rw [indexText, hgo .nil, go_textEnd hend]; simp
  have hobj : objection? a o T = none := by
    have hr := refused?_fresh (a := a) (o := o) (t := T) hls (fun hr => by simpa using hgr.fresh hr) 0 none rfl
    simp [objection?, overLimit?, hl, earlier, hr]
  refine ⟨⟨a, T, o, 0, 0, hs, by rw [Internal.index, hidx]⟩, ?_, fun k => ?_⟩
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
  · have := hread ⟨a, T, o, 0, k, hs, by rw [Internal.index, hidx]⟩ rfl rfl ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    rw [Doc.root]
    simpa using this

/-! ## Values that are not arrays or objects -/

section
variable {a : ByteArray} {i : USize} {t : Array Nat}

theorem sizeAt_scalar {t : Array Nat} {p : Nat} (h : ¬ (kindAt t p = kArray ∨ kindAt t p = kObject)) : sizeAt t p = 1 := by
  unfold sizeAt; simp only [kindAt] at h; rw [ite_eq_right h]

/-- One entry appended, of the kind of the first byte, and neither an array nor an object. -/
theorem grows_scalar {y : Nat} (h : skipWs a i < a.usize) (hk : kindAt (t.push y) t.size = byteKind (a.uget (skipWs a i) (lt_size h)))
    (hn : ¬ (kindAt (t.push y) t.size = kArray ∨ kindAt (t.push y) t.size = kObject)) : Grows a i t (t.push y) where
  lt := by simp
  keep q hq := entryAt_push_lt hq
  size := by rw [sizeAt_scalar hn]; simp
  kind := ⟨h, hk⟩

/-- One entry appended, of the kind of the first byte, and neither an array nor an object: with no repeated name. -/
theorem growsR_scalar {o : ReadOptions} {a : ByteArray} {i : USize} {t : Array Nat} {y : Nat} (h : skipWs a i < a.usize)
    (hk : kindAt (t.push y) t.size = byteKind (a.uget (skipWs a i) (lt_size h)))
    (hn : ¬ (kindAt (t.push y) t.size = kArray ∨ kindAt (t.push y) t.size = kObject)) : GrowsR o a i t (t.push y) where
  toGrows := grows_scalar h hk hn
  fresh _ := by
    simp only [Array.size_push]
    exact Fresh.one fun e => hn (.inr e)

theorem holds_scalar {d : Doc} {y : Nat} (h : Holds d (t.push y) t.size) : entryAt d.packed t.size = y := by
  rw [h.2 t.size (Nat.le_refl _) (by simp), entryAt_push, ite_eq_left rfl]

theorem kindAt_push_self (y : Nat) : kindAt (t.push y) t.size = y &&& 7 := by
  rw [kindAt, entryAt_push, ite_eq_left rfl]

theorem le_of_literal {j e : USize} {r : List UInt8} {x : UInt8} (hj : j < a.usize) (he : literalEnd a (j + 1) (x :: r) = e)
    (hie : i < e) : j.toNat ≤ e.toNat := by
  have h1 : (j + 1).toNat < e.toNat := later_lt (he ▸ later_literalEnd _ _ _) hie
  have h2 := toNat_succ hj
  omega

end

/-! ### Strings -/

/-- A string. -/
@[inline] def stringFromText : TextReader String := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x22 then
      let v := stringEnd a (j + 1) false
      let e := (v / 2).toUSize
      if i < e then
        match scanned? a (o.loneSurrogates == .replace) (j + 1) v rfl with
        | some s => .ok s e
        | none => .fail
      else .fail
    else .fail
  else .fail

theorem stringFromText_law : TextLaw (fun n => n.str?) stringFromText := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [stringFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case isFalse => cases h
  next hie =>
  split at h
  case h_2 => cases h
  next s hsome =>
  cases h
  obtain ⟨he, hje, -⟩ := string_end hs hj hie
  have k := decode_string (T := t.push (stringEntry (skipWs a i) ((stringEnd a (skipWs a i + 1) false / 2).toUSize)
    (stringEnd a (skipWs a i + 1) false))) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) he hje
  refine ⟨_, growsR_scalar hj (by rw [k.1, byteKind, ite_eq_left hb]) (by rw [k.1]; decide), fun st => go_string rfl hj hb rfl rfl hie,
    fun d hd ho hh => ?_⟩
  have k' := decode_string (T := d.packed) (p := t.size) (holds_scalar hh) he hje
  simp only [Doc.Node.str?, Doc.Node.code, Doc.Node.start, Doc.Node.second, node_slot, k'.1, k'.2.1, k'.2.2,
    toUSize_succ]
  rw [hd, Doc.replaces, ho, ← scanned?_eq _ _ _ _ rfl, hsome]
  rfl

/-! ### `true` and `false` -/

/-- `true` or `false`. -/
@[inline] def boolFromText : TextReader Bool := fun _ a i =>
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x74 then
      let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
      if i < e then .ok true e else .fail
    else if b = 0x66 then
      let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
      if i < e then .ok false e else .fail
    else .fail
  else .fail

theorem boolFromText_law : TextLaw (fun n => n.bool?) boolFromText := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [boolFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  · next hb =>
    split at h
    case isFalse => cases h
    next hie =>
    cases h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x72, 0x75, 0x65]) 5))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_five]; decide) hje
    refine ⟨_, growsR_scalar hj (by rw [k.1, toNat_five, byteKind, hb]; decide) (by rw [k.1, toNat_five]; decide),
      fun st => go_true rfl hj hb rfl hie, fun d hd ho hh => ?_⟩
    have k' := decode_scalar (T := d.packed) (p := t.size) (holds_scalar hh) (by rw [toNat_five]; decide) hje
    simp only [Doc.Node.bool?, Doc.Node.code, node_slot, k'.1, toNat_five]
    rfl
  · next hb1 =>
    split at h
    case isFalse => cases h
    next hb =>
    split at h
    case isFalse => cases h
    next hie =>
    cases h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x61, 0x6C, 0x73, 0x65]) 6))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_six]; decide) hje
    refine ⟨_, growsR_scalar hj (by rw [k.1, toNat_six, byteKind, hb]; decide) (by rw [k.1, toNat_six]; decide),
      fun st => go_false rfl hj hb rfl hie, fun d hd ho hh => ?_⟩
    have k' := decode_scalar (T := d.packed) (p := t.size) (holds_scalar hh) (by rw [toNat_six]; decide) hje
    simp only [Doc.Node.bool?, Doc.Node.code, node_slot, k'.1, toNat_six]
    rfl

/-! ### Numbers -/

theorem byteKind_number {b : UInt8} (hd : b = 0x2D ∨ isDigit b = true) : byteKind b = kNumber := by
  have h1 : b ≠ 0x22 := by rintro rfl; revert hd; decide
  have h2 : b ≠ 0x5B := by rintro rfl; revert hd; decide
  have h3 : b ≠ 0x7B := by rintro rfl; revert hd; decide
  have h4 : b ≠ 0x6E := by rintro rfl; revert hd; decide
  have h5 : b ≠ 0x74 := by rintro rfl; revert hd; decide
  have h6 : b ≠ 0x66 := by rintro rfl; revert hd; decide
  simp [byteKind, h1, h2, h3, h4, h5, h6]

/-- A number: one step of `go`, and what the entry says. -/
theorem number_step {o : ReadOptions} {a : ByteArray} {i e : USize} {t : Array Nat} (hj : skipWs a i < a.usize)
    (hd : a.uget (skipWs a i) (lt_size hj) = 0x2D ∨ isDigit (a.uget (skipWs a i) (lt_size hj)) = true)
    (he : integerEnd a (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) = e) (hie : i < e) :
    GrowsR o a i t (t.push (scalarEntry (skipWs a i) e 0)) ∧
      (∀ st, go a .value i t st = go a .after e (t.push (scalarEntry (skipWs a i) e 0)) st) ∧
      ∀ d : Doc, Holds d (t.push (scalarEntry (skipWs a i) e 0)) t.size →
        kindAt d.packed t.size = kNumber ∧ startAt d.packed t.size = (skipWs a i).toNat ∧ endAt d.packed t.size = e.toNat := by
  have hje : (skipWs a i).toNat ≤ e.toNat := by
    have h1 := later_lt (he ▸ later_integerEnd _) hie
    have h2 := toNat_succ hj
    split at h1 <;> omega
  have hb1 : a.uget (skipWs a i) (lt_size hj) ≠ 0x22 := by intro h; rw [h] at hd; revert hd; decide
  have hb2 : a.uget (skipWs a i) (lt_size hj) ≠ 0x5B := by intro h; rw [h] at hd; revert hd; decide
  have hb3 : a.uget (skipWs a i) (lt_size hj) ≠ 0x7B := by intro h; rw [h] at hd; revert hd; decide
  have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) e 0)) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl])
    (by rw [toNat_zero']; decide) hje
  refine ⟨growsR_scalar hj (by rw [k.1, toNat_zero', byteKind_number hd]) (by rw [k.1, toNat_zero']; decide),
    fun st => go_number rfl hj hb1 hb2 hb3 hd he hie, fun d hh => ?_⟩
  have k' := decode_scalar (T := d.packed) (p := t.size) (holds_scalar hh) (by rw [toNat_zero']; decide) hje
  rw [toNat_zero'] at k'
  exact k'

theorem num?_number {d : Doc} {p : Nat} {j e : USize} (k : kindAt d.packed p = kNumber ∧ startAt d.packed p = j.toNat ∧
    endAt d.packed p = e.toNat) : (node d p).num? = .ok (number d.bytes j e) := by
  simp only [Doc.Node.num?, Doc.Node.code, Doc.Node.start, Doc.Node.endOf, node_slot, k.1, k.2.1, k.2.2, toUSize_toNat]
  rfl

/-- The end of a number that begins at `j` with the byte `b`. -/
@[inline] def numberEnd (a : @& ByteArray) (j : USize) (b : UInt8) : USize := integerEnd a (if b = 0x2D then j + 1 else j)

/-- `toNatUpTo?`, for the numbers that `natWord` does not compute as a word. -/
@[noinline] def natFromTextSlow (o : ReadOptions) (a : @& ByteArray) (j e : USize) : TextResult Nat :=
  match (number a j e).toNatUpTo? o.maxZeros with
  | .ok n => .ok n e
  | .error _ => .fail

/-- A natural number in plain digits, for those that `plainWordAt` does not compute as a word. -/
@[noinline] def natPlainSlow (a : @& ByteArray) (j e : USize) : TextResult Nat :=
  if plainAt a j e ∧ byteAt a j ≠ 0x2D then .ok (digits a j e) e else .fail

/-- The natural number from `j` to `e`: with `integers := .whole` as a word where it fits; with `integers := .plain` only if it is
written in plain digits, in one pass where it has at most 18 digits (`plainWordAt`). -/
@[inline] def natWord (o : ReadOptions) (a : @& ByteArray) (j e : USize) : TextResult Nat :=
  if o.integers = .whole then
    if wordZeros o.maxZeros ∧ e - j ≤ 18 then
      let w := wordAt a j e
      if w < 0x8000000000000000 then .ok w.toNat e else natFromTextSlow o a j e
    else natFromTextSlow o a j e
  else
    let w := plainWordAt a j e
    if w < 0x8000000000000000 then .ok w.toNat e else natPlainSlow a j e

theorem natWord_spec {o : ReadOptions} {a : ByteArray} {j e e' : USize} {x : Nat} (h : natWord o a j e = .ok x e') :
    e' = e ∧ (o.integers = .whole → (number a j e).toNatUpTo? o.maxZeros = .ok x) ∧
      (o.integers ≠ .whole → plainAt a j e = true ∧ byteAt a j ≠ 0x2D ∧ digits a j e = x) := by
  have slow : natFromTextSlow o a j e = .ok x e' → e' = e ∧ (number a j e).toNatUpTo? o.maxZeros = .ok x := by
    intro h
    simp only [natFromTextSlow] at h
    split at h
    · next n hn => cases h; exact ⟨rfl, hn⟩
    · cases h
  unfold natWord at h
  by_cases hwh : o.integers = .whole
  · rw [ite_eq_left hwh] at h
    suffices e' = e ∧ (number a j e).toNatUpTo? o.maxZeros = .ok x from ⟨this.1, fun _ => this.2, fun h => absurd hwh h⟩
    by_cases hc : wordZeros o.maxZeros = true ∧ e - j ≤ 18
    · rw [ite_eq_left hc] at h
      dsimp only at h
      by_cases hw : wordAt a j e < 0x8000000000000000
      · rw [ite_eq_left hw] at h
        cases h
        exact ⟨rfl, toNat?_word (n := number a j e) rfl hw hc.1⟩
      · rw [ite_eq_right hw] at h
        exact slow h
    · rw [ite_eq_right hc] at h
      exact slow h
  · rw [ite_eq_right hwh] at h
    dsimp only at h
    split at h
    · next hw =>
      cases h
      have hne : plainWordAt a j e ≠ noWord := fun e' => by rw [e'] at hw; exact absurd hw (by decide)
      obtain ⟨hp, -⟩ := plainWordAt_spec hne
      obtain ⟨-, hv, hn⟩ := plainWordAt_value hne
      have hb : byteAt a j ≠ 0x2D := fun e' => hn e' hw
      exact ⟨rfl, fun h => absurd h hwh, fun _ => ⟨hp, hb, (hv hb).1.symm⟩⟩
    · unfold natPlainSlow at h
      split at h
      · next hp => cases h; exact ⟨rfl, fun h => absurd h hwh, fun _ => ⟨hp.1, hp.2, rfl⟩⟩
      · cases h

/-- A natural number: digits, as a word where it fits. -/
@[inline] def natFromText : TextReader Nat := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    if isDigit (a.uget j (lt_size h)) then
      let e := integerEnd a j
      if i < e then natWord o a j e else .fail
    else .fail
  else .fail

theorem natFromText_law : TextLaw (fun n => n.nat?) natFromText := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [natFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hd =>
  split at h
  case isFalse => cases h
  next hie =>
  obtain ⟨rfl, hx, hx'⟩ := natWord_spec h
  have hne : a.uget (skipWs a i) (lt_size hj) ≠ 0x2D := by intro h; rw [h] at hd; revert hd; decide
  have hend : integerEnd a (if a.uget (skipWs a i) (lt_size hj) = 0x2D then skipWs a i + 1 else skipWs a i) =
      integerEnd a (skipWs a i) := by rw [ite_eq_right hne]
  obtain ⟨hg, hgo, hk⟩ := number_step (t := t) hj (.inr hd) hend hie
  refine ⟨_, hg, hgo, fun d hd' ho hh => ?_⟩
  by_cases hwh : o.integers = .whole
  · simp only [Doc.Node.nat?, num?_number (hk d hh), hd', ho, hx hwh, hwh, ite_true]
  · obtain ⟨hp, hn, hv⟩ := hx' hwh
    have k := hk d hh
    simp only [Doc.Node.nat?, ho, hwh, ite_false, Doc.Node.natPlain?, Doc.Node.code, Doc.Node.start, Doc.Node.endOf, node_slot,
      k.1, k.2.1, k.2.2, toUSize_toNat, hd', hp, hn, hv, ite_true]

/-- `toIntUpTo?`, for the numbers that `intWord` does not compute as a word. -/
@[noinline] def intFromTextSlow (o : ReadOptions) (a : @& ByteArray) (j e : USize) : TextResult Int :=
  match (number a j e).toIntUpTo? o.maxZeros with
  | .ok n => .ok n e
  | .error _ => .fail

/-- The integer of plain digits from `j` to `e`. -/
@[inline] def plainInt (a : @& ByteArray) (j e : USize) : Int :=
  if byteAt a j = 0x2D then -(digits a (j + 1) e : Int) else (digits a j e : Int)

/-- An integer in plain digits, for those that `plainWordAt` does not compute as a word. -/
@[noinline] def intPlainSlow (a : @& ByteArray) (j e : USize) : TextResult Int :=
  if plainAt a j e then .ok (plainInt a j e) e else .fail

/-- The integer from `j` to `e`, as for `natWord`. -/
@[inline] def intWord (o : ReadOptions) (a : @& ByteArray) (j e : USize) : TextResult Int :=
  if o.integers = .whole then
    if wordZeros o.maxZeros ∧ e - j ≤ 18 then
      let w := wordAt a j e
      if w = noWord then intFromTextSlow o a j e else .ok w.toInt64.toInt e
    else intFromTextSlow o a j e
  else
    let w := plainWordAt a j e
    if w = noWord then intPlainSlow a j e else .ok w.toInt64.toInt e

theorem intWord_spec {o : ReadOptions} {a : ByteArray} {j e e' : USize} {x : Int} (h : intWord o a j e = .ok x e') :
    e' = e ∧ (o.integers = .whole → (number a j e).toIntUpTo? o.maxZeros = .ok x) ∧
      (o.integers ≠ .whole → plainAt a j e = true ∧ plainInt a j e = x) := by
  have slow : intFromTextSlow o a j e = .ok x e' → e' = e ∧ (number a j e).toIntUpTo? o.maxZeros = .ok x := by
    intro h
    simp only [intFromTextSlow] at h
    split at h
    · next n hn => cases h; exact ⟨rfl, hn⟩
    · cases h
  unfold intWord at h
  by_cases hwh : o.integers = .whole
  · rw [ite_eq_left hwh] at h
    suffices e' = e ∧ (number a j e).toIntUpTo? o.maxZeros = .ok x from ⟨this.1, fun _ => this.2, fun h => absurd hwh h⟩
    by_cases hc : wordZeros o.maxZeros = true ∧ e - j ≤ 18
    · rw [ite_eq_left hc] at h
      dsimp only at h
      by_cases hw : wordAt a j e = noWord
      · rw [ite_eq_left hw] at h
        exact slow h
      · rw [ite_eq_right hw] at h
        cases h
        exact ⟨rfl, toInt?_word (n := number a j e) rfl hw hc.1⟩
    · rw [ite_eq_right hc] at h
      exact slow h
  · rw [ite_eq_right hwh] at h
    dsimp only at h
    split at h
    · unfold intPlainSlow at h
      split at h
      · next hp => cases h; exact ⟨rfl, fun h => absurd h hwh, fun _ => ⟨hp, rfl⟩⟩
      · cases h
    · next hne =>
      cases h
      obtain ⟨hp, -⟩ := plainWordAt_spec hne
      exact ⟨rfl, fun h => absurd h hwh, fun _ => ⟨hp, (plainWordAt_value hne).1.symm⟩⟩

/-- An integer, as a word where it fits. -/
@[inline] def intFromText : TextReader Int := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x2D ∨ isDigit b then
      let e := numberEnd a j b
      if i < e then intWord o a j e else .fail
    else .fail
  else .fail

theorem intFromText_law : TextLaw (fun n => n.int?) intFromText := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [intFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hd =>
  split at h
  case isFalse => cases h
  next hie =>
  obtain ⟨rfl, hx, hx'⟩ := intWord_spec h
  simp only [numberEnd] at hx hx' hie ⊢
  obtain ⟨hg, hgo, hk⟩ := number_step (t := t) hj hd rfl hie
  refine ⟨_, hg, hgo, fun d hd' ho hh => ?_⟩
  by_cases hwh : o.integers = .whole
  · simp only [Doc.Node.int?, num?_number (hk d hh), hd', ho, hx hwh, hwh, ite_true]
  · obtain ⟨hp, hv⟩ := hx' hwh
    have k := hk d hh
    simp only [Doc.Node.int?, ho, hwh, ite_false, Doc.Node.intPlain?, Doc.Node.code, Doc.Node.start, Doc.Node.endOf, node_slot,
      k.1, k.2.1, k.2.2, toUSize_toNat, hd', hp, ite_true, ← hv, plainInt]
    split <;> rfl

/-- The string at `j` (its quote), with the second number `v`, is `s`, without escapes. -/
@[inline] def textIs (a : @& ByteArray) (j : USize) (v : Nat) (s : @& String) : Bool :=
  v % 2 == 0 && v / 2 - 1 - (j + 1).toNat == s.utf8ByteSize && equalFrom a (j + 1) s 0

/-- The float for which the string at `j` stands, as `Doc.Node.floatNamed?`: `"Infinity"`, `"-Infinity"` or `"NaN"`. -/
@[inline] def namedFloat (a : @& ByteArray) (j : USize) (v : Nat) : Option Float :=
  if textIs a j v "Infinity" then some Float.inf
  else if textIs a j v "-Infinity" then some (-Float.inf)
  else if textIs a j v "NaN" then some Float.nan
  else none

theorem namedFloat_even {a : ByteArray} {j : USize} {v : Nat} {x : Float} (h : namedFloat a j v = some x) : v % 2 = 0 := by
  unfold namedFloat textIs at h
  split at h
  · next h' => simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.1.1
  split at h
  · next h' => simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.1.1
  split at h
  · next h' => simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.1.1
  cases h

/-- A float: a number, or one of the strings `"Infinity"`, `"-Infinity"` and `"NaN"` without escapes. -/
@[inline] def floatFromText : TextReader Float := fun _ a i =>
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x2D ∨ isDigit b then
      let e := numberEnd a j b
      if i < e then .ok (floatAt a j e) e else .fail
    else if b = 0x22 then
      let v := stringEnd a (j + 1) false
      let e := (v / 2).toUSize
      if i < e then
        match namedFloat a j v with
        | some x => .ok x e
        | none => .fail
      else .fail
    else .fail
  else .fail

theorem floatFromText_law {read : {d : Doc} → d.Node → d.Decode Float}
    (hread : ∀ {d : Doc} (n : d.Node), n.code = kNumber → read n = .ok (number d.bytes n.start.toUSize n.endOf.toUSize).toFloat)
    (hnamed : ∀ {d : Doc} (n : d.Node) (x : Float), n.code = kString →
      (∀ s, n.isString s = textIs d.bytes n.start.toUSize n.second s) →
      namedFloat d.bytes n.start.toUSize n.second = some x → read n = .ok x) :
    TextLaw read floatFromText := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [floatFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  · next hd =>
    split at h
    case isFalse => cases h
    next hie =>
    cases h
    simp only [numberEnd] at hie ⊢
    obtain ⟨hg, hgo, hk⟩ := number_step (t := t) hj hd rfl hie
    refine ⟨_, hg, hgo, fun d hd' ho hh => ?_⟩
    have k := hk d hh
    show read (node d t.size) = _
    rw [hread _ (by simp only [Doc.Node.code, node_slot, k.1])]
    simp only [Doc.Node.start, Doc.Node.endOf, node_slot, k.2.1, k.2.2, toUSize_toNat, hd']
    rfl
  · split at h
    case isFalse => cases h
    next hb =>
    split at h
    case isFalse => cases h
    next hie =>
    split at h
    case h_2 => cases h
    next y hy =>
    cases h
    have h0 := namedFloat_even hy
    obtain ⟨he, hje, -⟩ := string_end hs hj hie
    have k := decode_string (T := t.push (stringEntry (skipWs a i) ((stringEnd a (skipWs a i + 1) false / 2).toUSize)
      (stringEnd a (skipWs a i + 1) false))) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) he hje
    refine ⟨_, growsR_scalar hj (by rw [k.1, byteKind, ite_eq_left hb]) (by rw [k.1]; decide), fun st => go_string rfl hj hb rfl rfl hie,
      fun d hd ho hh => ?_⟩
    have k' := decode_string (T := d.packed) (p := t.size) (holds_scalar hh) he hje
    have hst : (node d t.size).start.toUSize = skipWs a i := by
      simp only [Doc.Node.start, node_slot, k'.2.1, toUSize_toNat]
    have hsec : (node d t.size).second = stringEnd a (skipWs a i + 1) false := by
      simp only [Doc.Node.second, node_slot, k'.2.2]
    refine hnamed _ x (by simp only [Doc.Node.code, node_slot, k'.1]) (fun s => ?_) (by rw [hst, hsec, hd]; exact hy)
    simp only [Doc.Node.isString, stringIs, textIs, hsec, hd, Doc.Node.start, node_slot, k'.2.1, toUSize_succ, h0,
      ite_true, beq_self_eq_true, Bool.true_and, toUSize_toNat]

/-! ## `null` or a value -/

theorem byteKind_null {b : UInt8} (h : byteKind b = kNull) : b = 0x6E := by
  unfold byteKind at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · assumption
  split at h; · cases h
  split at h; · cases h
  cases h

/-- `null`, or a value of the reader `f`, which ends after the white space before it: so the reader reads in a window as in the
text (`optionFromText_local`) whatever `f` does at the end of the window. -/
@[inline] def optionFromText {α : Type u} (f : TextReader α) : TextReader (Option α) := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x6E then
      let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
      if i < e then .ok none e else .fail
    else
      match f o a i with
      | .ok x e => if j < e then .ok (some x) e else .fail
      | .fail => .fail
  else .fail

theorem optionFromText_law {α : Type u} {rd : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw rd f)
    {read : {d : Doc} → d.Node → d.Decode (Option α)}
    (hnull : ∀ {d : Doc} (n : d.Node), n.isNull = true → read n = .ok none)
    (hsome : ∀ {d : Doc} (n : d.Node) (x : α), n.isNull = false → rd n = .ok x → read n = .ok (some x)) :
    TextLaw read (optionFromText f) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [optionFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  · next hb =>
    split at h
    case isFalse => cases h
    next hie =>
    cases h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x75, 0x6C, 0x6C]) 4))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_four]; decide) hje
    refine ⟨_, growsR_scalar hj (by rw [k.1, toNat_four, byteKind, hb]; decide) (by rw [k.1, toNat_four]; decide),
      fun st => go_null rfl hj hb rfl hie, fun d hd ho hh => ?_⟩
    have k' := decode_scalar (T := d.packed) (p := t.size) (holds_scalar hh) (by rw [toNat_four]; decide) hje
    exact hnull _ (by simp only [Doc.Node.isNull, Doc.Node.code, node_slot, k'.1, toNat_four]; rfl)
  · next hb =>
    split at h
    · next y e' hy =>
      split at h
      case isFalse => cases h
      cases h
      obtain ⟨t', hg, hgo, hr⟩ := hf.holds hy hs t
      refine ⟨t', hg, hgo, fun d hd ho hh => ?_⟩
      have hk : kindAt d.packed t.size ≠ kNull := by
        obtain ⟨hj', hk⟩ := hg.kind
        intro e
        rw [kindAt, hh.2 t.size (Nat.le_refl _) hg.lt, ← kindAt, hk] at e
        exact hb (byteKind_null e)
      exact hsome _ y (by simp only [Doc.Node.isNull, Doc.Node.code, node_slot, beq_eq_false_iff_ne]; exact hk) (hr d hd ho hh)
    · cases h

/-- A reader whose values are mapped by `g`. -/
@[inline] def TextReader.map {α β : Type u} (g : α → β) (f : TextReader α) : TextReader β := fun o a i =>
  match f o a i with
  | .ok x e => .ok (g x) e
  | .fail => .fail

theorem TextLaw.map {α β : Type u} {rd : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw rd f) (g : α → β)
    {read : {d : Doc} → d.Node → d.Decode β}
    (hread : ∀ {d : Doc} (n : d.Node) (x : α), rd n = .ok x → read n = .ok (g x)) :
    TextLaw read (f.map g) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [TextReader.map] at h
  split at h
  · next y e' hy =>
    cases h
    obtain ⟨t', hg, hgo, hr⟩ := hf.holds hy hs t
    exact ⟨t', hg, hgo, fun d hd ho hh => hread _ y (hr d hd ho hh)⟩
  · cases h

/-! ## Arrays -/

theorem holds_mono {d : Doc} {t t' : Array Nat} {p p' : Nat} (h : Holds d t' p) (hp : p ≤ p') (hs : t.size ≤ t'.size)
    (hk : ∀ q, p' ≤ q → q < t.size → entryAt t' q = entryAt t q) : Holds d t p' :=
  ⟨by have := h.1; omega, fun q h1 h2 => by rw [h.2 q (by omega) (by omega), hk q h1 h2]⟩

/-- The elements of an array from `i` on, after `acc`. -/
@[specialize] def elemsFromText {α : Type} (f : TextReader α) (o : ReadOptions) (a : @& ByteArray) (i : USize) (acc : Array α) :
    TextResult (Array α) :=
  match f o a i with
  | .ok x e =>
    if h : skipWs a e < a.usize then
      if hi : i < skipWs a e + 1 then
        if a.uget (skipWs a e) (lt_size h) = 0x2C then elemsFromText f o a (skipWs a e + 1) (acc.push x)
        else if a.uget (skipWs a e) (lt_size h) = 0x5D then .ok (acc.push x) (skipWs a e + 1)
        else .fail
      else .fail
    else .fail
  | .fail => .fail
termination_by a.size - i.toNat
decreasing_by
  have := toNat_succ h
  have := lt_size h
  have := USize.lt_iff_toNat_lt.1 hi
  omega

/-- `step` decodes an element as `rd` does, and appends it. -/
def Pushes {α : Type} (rd : {d : Doc} → d.Node → d.Decode α) (step : (d : Doc) → Array α → Nat → d.Decode (Array α)) : Prop :=
  ∀ {d : Doc} {xs : Array α} {q : Nat} {x : α}, rd (node d q) = .ok x → step d xs q = .ok (xs.push x)

theorem foldFrom_step {α : Type} {rd : {d : Doc} → d.Node → d.Decode α} {step : (d : Doc) → Array α → Nat → d.Decode (Array α)}
    (hs : Pushes rd step) {d : Doc} {p left k : Nat} {acc : Array α} {x : α}
    (hk : sizeAt d.packed p = k) (h0 : 0 < k) (hl : k ≤ left) (hp : p < d.packed.size) (hx : rd (node d p) = .ok x) :
    Doc.Node.foldFrom d.packed (step d) p left acc = Doc.Node.foldFrom d.packed (step d) (p + k) (left - k) (acc.push x) := by
  rw [Doc.Node.foldFrom]
  simp only [show 0 < left by omega, ite_true, hk, h0, hp, and_self, dite_true, hs hx]

theorem foldFrom_zero {α : Type} {step : (d : Doc) → Array α → Nat → d.Decode (Array α)} {d : Doc} {p : Nat} {acc : Array α} :
    Doc.Node.foldFrom d.packed (step d) p 0 acc = .ok acc := by
  rw [Doc.Node.foldFrom]; simp

theorem elemsFromText_law {α : Type} {rd : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw rd f)
    {step : (d : Doc) → Array α → Nat → d.Decode (Array α)} (hst : Pushes rd step) {o : ReadOptions} {a : ByteArray} (hs : a.size < USize.size) {i : USize} {acc xs : Array α} {e : USize}
    (h : elemsFromText f o a i acc = .ok xs e) (t : Array Nat) (p : Nat) :
    ∃ t1 : Array Nat, t.size < t1.size ∧ (∀ q < t.size, entryAt t1 q = entryAt t q) ∧
      (o.repeatedNames = .reject → Fresh a (o.loneSurrogates == .replace) t1 t.size t1.size) ∧
      (∀ st, go a .value i t (.array p st) = go a .after e (setRest t1 p (t1.size - p)) st) ∧
      ∀ d : Doc, d.bytes = a → d.options = o → Holds d t1 t.size →
        Doc.Node.foldFrom d.packed (step d) t.size (t1.size - t.size) acc = .ok xs := by
  induction i, acc using elemsFromText.induct f o a generalizing t with
  | case1 i acc x e1 hy hj hi hb ih =>
    rw [elemsFromText, hy] at h
    simp only [dite_eq_left hj, dite_eq_left hi] at h
    have hb' : a.uget (skipWs a e1) (lt_size hj) = 0x2C := hb
    rw [ite_eq_left hb'] at h
    obtain ⟨t2, hg, hgo, hr⟩ := hf.holds hy hs t
    obtain ⟨t1, hlt, hkeep, hfr1, hgo1, hfold⟩ := ih h t2
    refine ⟨t1, by have := hg.lt; omega, fun q hq => by rw [hkeep q (by have := hg.lt; omega), hg.keep q hq],
      fun hr => (hg.fresh hr).congr (Nat.le_refl _) (by omega) (fun q _ h2 => hkeep q h2) |>.append (hfr1 hr) (by omega),
      fun st => by rw [hgo, go_arrayNext rfl hj hb', hgo1], fun d hd ho hh => ?_⟩
    have hh2 : Holds d t2 t.size := holds_mono hh (Nat.le_refl _) (by omega) fun q _ h2 => hkeep q h2
    have hk : sizeAt d.packed t.size = t2.size - t.size := by
      rw [sizeAt_congr (hh2.2 t.size (Nat.le_refl _) hg.lt), hg.size]
    rw [foldFrom_step hst hk (by have := hg.lt; omega) (by omega) (by have := hh2.1; have := hg.lt; omega) (hr d hd ho hh2)]
    have e1 : t.size + (t2.size - t.size) = t2.size := by have := hg.lt; omega
    have e2 : t1.size - t.size - (t2.size - t.size) = t1.size - t2.size := by have := hg.lt; omega
    rw [e1, e2]
    exact hfold d hd ho (holds_mono hh (by have := hg.lt; omega) (Nat.le_refl _) fun _ _ _ => rfl)
  | case2 i acc x e1 hy hj hi hb hb2 =>
    rw [elemsFromText, hy] at h
    simp only [dite_eq_left hj, dite_eq_left hi] at h
    have hb' : ¬ a.uget (skipWs a e1) (lt_size hj) = 0x2C := hb
    have hb2' : a.uget (skipWs a e1) (lt_size hj) = 0x5D := hb2
    rw [ite_eq_right hb', ite_eq_left hb2'] at h
    cases h
    obtain ⟨t2, hg, hgo, hr⟩ := hf.holds hy hs t
    refine ⟨t2, hg.lt, hg.keep, hg.fresh, fun st => by rw [hgo, go_arrayClose rfl hj hb2'], fun d hd ho hh => ?_⟩
    have hk : sizeAt d.packed t.size = t2.size - t.size := by
      rw [sizeAt_congr (hh.2 t.size (Nat.le_refl _) hg.lt), hg.size]
    rw [foldFrom_step hst hk (by have := hg.lt; omega) (Nat.le_refl _) (by have := hh.1; have := hg.lt; omega) (hr d hd ho hh),
      Nat.sub_self, Doc.Node.foldFrom]
    simp
  | case3 i acc x e1 hy hj hi hb hb2 =>
    rw [elemsFromText, hy] at h
    simp only [dite_eq_left hj, dite_eq_left hi] at h
    rw [ite_eq_right hb, ite_eq_right hb2] at h
    cases h
  | case4 i acc x e1 hy hj hi =>
    rw [elemsFromText, hy] at h
    simp only [dite_eq_left hj, dite_eq_right hi] at h
    cases h
  | case5 i acc x e1 hy hj =>
    rw [elemsFromText, hy] at h
    simp only [dite_eq_right hj] at h
    cases h
  | case6 i acc hy =>
    rw [elemsFromText, hy] at h
    cases h

/-- An array, closed after the entries of its elements. -/
theorem closed_array {t t1 : Array Nat} {j : USize} (hlt : t.size < t1.size)
    (hk : entryAt t1 t.size = openEntry j 2) :
    kindAt (setRest t1 t.size (t1.size - t.size)) t.size = kArray ∧
      restOf (entryAt (setRest t1 t.size (t1.size - t.size)) t.size) = t1.size - t.size ∧
      sizeAt (setRest t1 t.size (t1.size - t.size)) t.size = t1.size - t.size := by
  have k1 : kindAt (setRest t1 t.size (t1.size - t.size)) t.size = kArray := by
    rw [kindAt_setRest, kindAt, hk]
    have := kindAt_openEntry t (i := j) (k := 2) (by rw [toNat_two]; decide)
    rw [kindAt, entryAt_push, ite_eq_left rfl, toNat_two] at this
    exact this
  have k2 : restOf (entryAt (setRest t1 t.size (t1.size - t.size)) t.size) = t1.size - t.size := by
    rw [entryAt_setRest hlt, ite_eq_left rfl, restOf_pack (firstOf_lt _)]
  refine ⟨k1, k2, ?_⟩
  unfold sizeAt
  simp only [kindAt] at k1
  rw [ite_eq_left (.inl k1), k2]

/-- An array of values of the reader `f`. -/
@[inline] def arrayFromText {α : Type} (f : TextReader α) : TextReader (Array α) := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x5B then
      let k := skipWs a (j + 1)
      if h' : k < a.usize then
        if a.uget k (lt_size h') = 0x5D then .ok #[] (k + 1)
        else elemsFromText f o a k (Array.emptyWithCapacity 8)
      else .fail
    else .fail
  else .fail

theorem arrayFromText_law {α : Type} {rd : {d : Doc} → d.Node → d.Decode α} {f : TextReader α} (hf : TextLaw rd f)
    {step : (d : Doc) → Array α → Nat → d.Decode (Array α)} (hst : Pushes rd step) {read : {d : Doc} → d.Node → d.Decode (Array α)}
    (hread : ∀ {d : Doc} (n : d.Node), n.code = kArray →
      read n = Doc.Node.foldFrom d.packed (step d) (n.slot + 1) n.entriesInside #[]) :
    TextLaw read (arrayFromText f) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [arrayFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case isFalse => cases h
  next hk =>
  have hb2 : byteKind (a.uget (skipWs a i) (lt_size hj)) = kArray := by rw [byteKind, hb]; decide
  split at h
  · next hb' =>
    cases h
    have hlt : t.size < (t.push (openEntry (skipWs a i) 2)).size := by simp
    obtain ⟨k1, k2, k3⟩ := closed_array (j := skipWs a i) hlt (by rw [entryAt_push, ite_eq_left rfl])
    refine ⟨_, ⟨⟨by simp, fun q hq => by rw [entryAt_setRest_ne (by omega), entryAt_push_lt hq], by rw [k3]; simp,
      ⟨hj, by rw [k1, hb2]⟩⟩, fun _ => by
        have := Fresh.one (a := a) (replace := o.loneSurrogates == .replace) (t := setRest (t.push (openEntry (skipWs a i) 2))
          t.size ((t.push (openEntry (skipWs a i) 2)).size - t.size)) (p := t.size) (by rw [k1]; decide)
        simpa using this⟩, fun st => go_arrayEmpty rfl hj hb rfl hk hb', fun d hd ho hh => ?_⟩
    have he : entryAt d.packed t.size = entryAt (setRest (t.push (openEntry (skipWs a i) 2)) t.size
        ((t.push (openEntry (skipWs a i) 2)).size - t.size)) t.size := hh.2 t.size (Nat.le_refl _) (by simp)
    show read (node d t.size) = _
    rw [hread _ (by simp only [Doc.Node.code, node_slot, kindAt, he]; simp only [kindAt] at k1; exact k1)]
    simp only [Doc.Node.entriesInside, node_slot]
    rw [he, k2, show (t.push (openEntry (skipWs a i) 2)).size - t.size - 1 = 0 by simp]
    exact foldFrom_zero
  · next hb' =>
    rw [Array.emptyWithCapacity_eq] at h
    have hlt : t.size < (t.push (openEntry (skipWs a i) 2)).size := by simp
    obtain ⟨t1, hlt1, hkeep, hfr, hgo, hfold⟩ := elemsFromText_law hf hst hs h (t.push (openEntry (skipWs a i) 2)) t.size
    simp only [Array.size_push] at hlt1
    obtain ⟨k1, k2, k3⟩ := closed_array (j := skipWs a i) (t := t) (t1 := t1) (by omega)
      (by rw [hkeep t.size (by simp), entryAt_push, ite_eq_left rfl])
    refine ⟨_, ⟨⟨by rw [size_setRest t1 t.size (t1.size - t.size)]; omega, fun q hq => by
        rw [entryAt_setRest_ne (by omega), hkeep q (by simp; omega), entryAt_push_lt hq], by rw [k3, size_setRest t1 t.size (t1.size - t.size)],
      ⟨hj, by rw [k1, hb2]⟩⟩, fun hr => by
        rw [size_setRest]
        refine Fresh.cons (by rw [k1]; decide) ?_
        have := (hfr hr).congr (t' := setRest t1 t.size (t1.size - t.size)) (Nat.le_refl _) (by simp)
          (fun q h1 _ => entryAt_setRest_ne (by simp at h1; omega))
        simpa using this⟩, fun st => by rw [go_arrayOpen rfl hj hb rfl hk hb', hgo], fun d hd ho hh => ?_⟩
    have he : entryAt d.packed t.size = entryAt (setRest t1 t.size (t1.size - t.size)) t.size :=
      hh.2 t.size (Nat.le_refl _) (by simp; omega)
    show read (node d t.size) = _
    rw [hread _ (by simp only [Doc.Node.code, node_slot, kindAt, he]; simp only [kindAt] at k1; exact k1)]
    simp only [Doc.Node.entriesInside, node_slot, he, k2]
    have e1 : t1.size - t.size - 1 = t1.size - (t.push (openEntry (skipWs a i) 2)).size := by simp; omega
    rw [e1, show t.size + 1 = (t.push (openEntry (skipWs a i) 2)).size by simp]
    refine hfold d hd ho ⟨by have := hh.1; simp at this; simp; omega, fun q h1 h2 => ?_⟩
    simp only [Array.size_push] at h1
    rw [hh.2 q (by omega) (by simp; omega), entryAt_setRest_ne (by omega)]

/-! ## Pairs -/

/-- An array of two values, of the readers `f` and `g`. -/
@[inline] def pairFromText {α β : Type} (f : TextReader α) (g : TextReader β) : TextReader (α × β) := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x5B then
      let k := skipWs a (j + 1)
      if h' : k < a.usize then
        if a.uget k (lt_size h') = 0x5D then .fail
        else
          match f o a k with
          | .ok x e1 =>
            let c := skipWs a e1
            if hc : c < a.usize then
              if a.uget c (lt_size hc) = 0x2C then
                match g o a (c + 1) with
                | .ok y e2 =>
                  let m := skipWs a e2
                  if hm : m < a.usize then
                    if a.uget m (lt_size hm) = 0x5D then .ok (x, y) (m + 1) else .fail
                  else .fail
                | .fail => .fail
              else .fail
            else .fail
          | .fail => .fail
      else .fail
    else .fail
  else .fail

theorem pairFromText_law {α β : Type} {rd1 : {d : Doc} → d.Node → d.Decode α} {rd2 : {d : Doc} → d.Node → d.Decode β}
    {f : TextReader α} {g : TextReader β} (hf : TextLaw rd1 f) (hg : TextLaw rd2 g)
    {read : {d : Doc} → d.Node → d.Decode (α × β)}
    (hread : ∀ {d : Doc} (n : d.Node), n.code = kArray → n.slot + 1 < n.stopSlot → after d.packed (n.slot + 1) < n.stopSlot →
      after d.packed (after d.packed (n.slot + 1)) = n.stopSlot → ∀ (x : α) (y : β), rd1 (node d (n.slot + 1)) = .ok x →
      rd2 (node d (after d.packed (n.slot + 1))) = .ok y → read n = .ok (x, y)) :
    TextLaw read (pairFromText f g) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [pairFromText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case isFalse => cases h
  next hk =>
  split at h
  · cases h
  next hb' =>
  split at h
  case h_2 => cases h
  next x1 e1 hx1 =>
  split at h
  case isFalse => cases h
  next hc =>
  split at h
  case isFalse => cases h
  next hcb =>
  split at h
  case h_2 => cases h
  next y1 e2 hy1 =>
  split at h
  case isFalse => cases h
  next hm =>
  split at h
  case isFalse => cases h
  next hmb =>
  cases h
  have hb2 : byteKind (a.uget (skipWs a i) (lt_size hj)) = kArray := by rw [byteKind, hb]; decide
  obtain ⟨t2, g1, go1, r1⟩ := hf.holds hx1 hs (t.push (openEntry (skipWs a i) 2))
  obtain ⟨t3, g2, go2, r2⟩ := hg.holds hy1 hs t2
  have l1 := g1.lt
  have l2 := g2.lt
  simp only [Array.size_push] at l1
  have hk3 : ∀ q < (t.push (openEntry (skipWs a i) 2)).size, entryAt t3 q = entryAt (t.push (openEntry (skipWs a i) 2)) q :=
    fun q hq => by rw [g2.keep q (by simp at hq; omega), g1.keep q hq]
  obtain ⟨k1, k2, k3⟩ := closed_array (j := skipWs a i) (t := t) (t1 := t3) (by omega)
    (by rw [hk3 t.size (by simp), entryAt_push, ite_eq_left rfl])
  refine ⟨_, ⟨⟨by rw [size_setRest t3 t.size (t3.size - t.size)]; omega, fun q hq => by
      rw [entryAt_setRest_ne (by omega), hk3 q (by simp; omega), entryAt_push_lt hq],
      by rw [k3, size_setRest t3 t.size (t3.size - t.size)], ⟨hj, by rw [k1, hb2]⟩⟩, fun hr => by
        rw [size_setRest]
        refine Fresh.cons (by rw [k1]; decide) ?_
        have f1 := (g1.fresh hr).congr (t' := t3) (Nat.le_refl _) (by omega) (fun q _ h2 => g2.keep q h2)
        have f12 := f1.append (g2.fresh hr) (by omega)
        simp only [Array.size_push] at f12
        have := f12.congr (t' := setRest t3 t.size (t3.size - t.size)) (Nat.le_refl _) (by simp)
          (fun q h1 _ => entryAt_setRest_ne (by omega))
        simpa using this⟩,
    fun st => by rw [go_arrayOpen rfl hj hb rfl hk hb', go1, go_arrayNext rfl hc hcb, go2, go_arrayClose rfl hm hmb],
    fun d hd ho hh => ?_⟩
  have he : ∀ q, t.size ≤ q → q < t3.size → entryAt d.packed q = entryAt (setRest t3 t.size (t3.size - t.size)) q :=
    fun q h1 h2 => hh.2 q h1 (by simp; omega)
  have hsz := hh.1
  simp only [size_setRest] at hsz
  have e0 := he t.size (Nat.le_refl _) (by omega)
  have e1 : (t.push (openEntry (skipWs a i) 2)).size = t.size + 1 := by simp
  have h2 : Holds d t2 (t.size + 1) := ⟨by omega, fun q h1 h2 => by
    rw [he q (by omega) (by omega), entryAt_setRest_ne (by omega), g2.keep q h2]⟩
  have h3 : Holds d t3 t2.size := ⟨by omega, fun q h1 h2 => by
    rw [he q (by omega) h2, entryAt_setRest_ne (by omega)]⟩
  have a1 : after d.packed (t.size + 1) = t2.size := by
    rw [after, sizeAt_congr (h2.2 (t.size + 1) (Nat.le_refl _) (by omega)), ← e1, g1.size]; omega
  have a2 : after d.packed t2.size = t3.size := by
    rw [after, sizeAt_congr (h3.2 t2.size (Nat.le_refl _) (by omega)), g2.size]; omega
  have stop : (node d t.size).stopSlot = t3.size := by
    simp only [Doc.Node.stopSlot, node_slot, stopAt, e0, k2]; omega
  have hx1' : rd1 (node d (t.size + 1)) = .ok x1 := by rw [← e1]; exact r1 d hd ho (e1 ▸ h2)
  have hy1' : rd2 (node d t2.size) = .ok y1 := r2 d hd ho h3
  exact hread _ (by simp only [Doc.Node.code, node_slot, kindAt, e0]; simp only [kindAt] at k1; exact k1)
    (by rw [stop, node_slot]; omega) (by rw [stop, node_slot, a1]; omega) (by rw [stop, node_slot, a1, a2]) x1 y1
    (by rw [node_slot]; exact hx1') (by rw [node_slot, a1]; exact hy1')

end JsonLib.Internal
