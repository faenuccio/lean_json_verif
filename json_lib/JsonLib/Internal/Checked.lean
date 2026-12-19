/-
# Strings of a document are checked once

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The indexer finds the end of every string with `stringEnd`, which looks at every byte (`go_strings`). So the end of a string in the
index is what `stringEnd` gives, and a string without escapes is valid UTF-8 (`stringEnd_valid`): it is read without a second check
(`Doc.Node.strChecked?`).
-/
module

public import JsonLib.Internal.Entries
public import JsonLib.Internal.Valid
public import JsonLib.Doc

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- Every string or name of `t` ends where `stringEnd` says. -/
def StringsEnd (a : ByteArray) (t : Array Nat) : Prop :=
  ∀ p, kindAt t p = kString → stringAt t p = stringEnd a (startAt t p + 1).toUSize false

/-- The open arrays and objects have entries of `t`, of these kinds. -/
def OpenIn (t : Array Nat) (st : Stack) : Prop :=
  ∀ o, st.Has o → o < t.size ∧ (kindAt t o = kArray ∨ kindAt t o = kObject)

section
variable {a : ByteArray} {t : Array Nat} {st : Stack}

theorem kindAt_push_lt {x p : Nat} (h : p < t.size) : kindAt (t.push x) p = kindAt t p := by
  rw [kindAt, kindAt, entryAt_push_lt h]

theorem stringsEnd_push {x : Nat} (hs : StringsEnd a t) (hx : kindAt (t.push x) t.size = kString →
    stringAt (t.push x) t.size = stringEnd a (startAt (t.push x) t.size + 1).toUSize false) : StringsEnd a (t.push x) := by
  intro p hp
  by_cases e : p = t.size
  · subst e; exact hx hp
  · have q : entryAt (t.push x) p = entryAt t p := by rw [entryAt_push, ite_eq_right e]
    simp only [kindAt, stringAt, startAt, q] at hp ⊢
    exact hs p hp

theorem stringsEnd_other {x : Nat} (hs : StringsEnd a t) (hk : kindAt (t.push x) t.size ≠ kString) :
    StringsEnd a (t.push x) :=
  stringsEnd_push hs fun h => absurd h hk

theorem stringsEnd_string {j e : USize} {v : Nat} (hs : StringsEnd a t) (hv' : stringEnd a (j + 1) false = v)
    (hv : e.toNat = v / 2) (hje : j.toNat ≤ e.toNat) : StringsEnd a (t.push (stringEntry j e v)) := by
  refine stringsEnd_push hs fun _ => ?_
  obtain ⟨hf, hr⟩ := stringEntry_parts hv hje
  have h1 : startAt (t.push (stringEntry j e v)) t.size = j.toNat := by
    simp only [startAt, entryAt_push, ite_true, hf, Nat.shiftRight_eq_div_pow, kString]; omega
  have h2 : stringAt (t.push (stringEntry j e v)) t.size = v := by
    simp only [stringAt, entryAt_push, ite_true, hf, hr, Nat.shiftRight_eq_div_pow, kString]; omega
  rw [h1, h2, ← hv']
  congr 1
  simp [Nat.toUSize, USize.ofNat_add]

theorem stringsEnd_setRest {o n : Nat} (hs : StringsEnd a t) (hk : kindAt t o ≠ kString) : StringsEnd a (setRest t o n) := by
  intro p hp
  rw [kindAt_setRest] at hp
  have e : p ≠ o := fun e => hk (e ▸ hp)
  by_cases ho : o < t.size
  · have q : entryAt (setRest t o n) p = entryAt t p := by rw [entryAt_setRest ho, ite_eq_right e]
    simp only [stringAt, startAt, q]
    exact hs p hp
  · rw [setRest, dite_eq_right ho]; exact hs p hp

theorem openIn_push {x : Nat} (h : OpenIn t st) : OpenIn (t.push x) st := fun o ho => by
  obtain ⟨h1, h2⟩ := h o ho
  rw [kindAt_push_lt h1]
  exact ⟨by simp; omega, h2⟩

theorem openIn_enter {j k : USize} (h : OpenIn t st) (hk : k.toNat = kArray ∨ k.toNat = kObject) :
    OpenIn (t.push (openEntry j k)) (.array t.size st) ∧ OpenIn (t.push (openEntry j k)) (.object t.size st) := by
  have hk8 : k.toNat < 8 := by rcases hk with e | e <;> rw [e] <;> decide
  have this : ∀ o, o = t.size ∨ st.Has o → o < (t.push (openEntry j k)).size ∧
      (kindAt (t.push (openEntry j k)) o = kArray ∨ kindAt (t.push (openEntry j k)) o = kObject) := by
    intro o ho
    rcases ho with e | ho
    · subst e; rw [kindAt_openEntry t hk8]; exact ⟨by simp, hk⟩
    · exact openIn_push h o ho
  exact ⟨this, this⟩

theorem openIn_setRest {o n : Nat} (h : OpenIn t st) : OpenIn (setRest t o n) st := fun q hq => by
  obtain ⟨h1, h2⟩ := h q hq
  rw [kindAt_setRest]
  refine ⟨?_, h2⟩
  unfold setRest; split <;> simp_all

theorem openIn_close {o n : Nat} {st' : Stack} (h : OpenIn t st') (hs : ∀ q, st.Has q → st'.Has q) (ho : st'.Has o) :
    OpenIn (setRest t o n) st ∧ kindAt t o ≠ kString := by
  refine ⟨openIn_setRest fun q hq => h q (hs q hq), ?_⟩
  obtain ⟨_, h2⟩ := h o ho
  rcases h2 with e | e <;> rw [e] <;> decide

private theorem lit0 : (0 : USize).toNat = 0 := toNat_kind (n := 0) (by decide)
private theorem lit2 : (2 : USize).toNat = 2 := toNat_kind (n := 2) (by decide)
private theorem lit3 : (3 : USize).toNat = 3 := toNat_kind (n := 3) (by decide)
private theorem lit4 : (4 : USize).toNat = 4 := toNat_kind (n := 4) (by decide)
private theorem lit5 : (5 : USize).toNat = 5 := toNat_kind (n := 5) (by decide)
private theorem lit6 : (6 : USize).toNat = 6 := toNat_kind (n := 6) (by decide)

private theorem later_lt' {s e i : USize} (hL : Later a s e) (hie : i < e) : s.toNat < e.toNat := by
  rcases hL with h | h
  · subst h; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · exact h.1

theorem kindAt_scalar {j e k : USize} (hk : k.toNat < 8) (hje : j.toNat ≤ e.toNat) :
    kindAt (t.push (scalarEntry j e k)) t.size = k.toNat := by
  rw [kindAt, entryAt_push, ite_eq_left rfl, kind_eq, (scalarEntry_parts hk hje).1]; omega

private theorem string_end' (hs : a.size < USize.size) {i j : USize} (hj : j < a.usize)
    (hie : i < (stringEnd a (j + 1) false / 2).toUSize) :
    (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 ∧
      j.toNat ≤ (stringEnd a (j + 1) false / 2).toUSize.toNat := by
  have h1 := toNat_succ hj
  rcases stringEnd_le (a := a) (j + 1) false with h | h
  · rw [h] at hie; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · have e : (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 :=
      USize.toNat_ofNat_of_lt' (by omega)
    exact ⟨e, by omega⟩

/-- From `i` on, the indexer keeps the ends of the strings as `stringEnd` gives them. -/
theorem go_strings (hsz : a.size < USize.size) {m : Mode} {i : USize} {T : Array Nat} :
    StringsEnd a t → OpenIn t st → go a m i t st = .complete T → StringsEnd a T := by
  fun_induction go a m i t st with
  | case1 i t st j h b _ v e hie ih =>
    intro hs ho hg
    obtain ⟨h1, h2⟩ := string_end' hsz h hie
    exact ih (stringsEnd_string hs rfl h1 h2) (openIn_push ho) hg
  | case3 i t st j h b _ _ k hk o t' _ ih =>
    intro hs ho hg
    have K : kindAt t' t.size ≠ kString := by rw [kindAt_openEntry t (by rw [lit2]; decide), lit2]; decide
    exact ih (stringsEnd_setRest (stringsEnd_other hs K) K) (openIn_setRest (openIn_push ho)) hg
  | case4 i t st j h b _ _ k hk o t' _ ih =>
    intro hs ho hg
    have K : kindAt t' t.size ≠ kString := by rw [kindAt_openEntry t (by rw [lit2]; decide), lit2]; decide
    exact ih (stringsEnd_other hs K) (openIn_enter ho (.inl (lit2))).1 hg
  | case6 i t st j h b _ _ _ k hk o t' _ ih =>
    intro hs ho hg
    have K : kindAt t' t.size ≠ kString := by rw [kindAt_openEntry t (by rw [lit3]; decide), lit3]; decide
    exact ih (stringsEnd_setRest (stringsEnd_other hs K) K) (openIn_setRest (openIn_push ho)) hg
  | case7 i t st j h b _ _ _ k hk o t' _ ih =>
    intro hs ho hg
    have K : kindAt t' t.size ≠ kString := by rw [kindAt_openEntry t (by rw [lit3]; decide), lit3]; decide
    exact ih (stringsEnd_other hs K) (openIn_enter ho (.inr (lit3))).2 hg
  | case9 i t st j h b _ _ _ hb e hie ih =>
    intro hs ho hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (if b = 0x2D then j + 1 else j).toNat < e.toNat := later_lt' (later_integerEnd _) hie
      have h2 := toNat_succ h
      split at h1 <;> omega
    exact ih (stringsEnd_other hs (by rw [kindAt_scalar (by rw [lit0]; decide) hje, lit0]; decide)) (openIn_push ho) hg
  | case11 i t st j h b _ _ _ _ _ e hie ih =>
    intro hs ho hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt' (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    exact ih (stringsEnd_other hs (by rw [kindAt_scalar (by rw [lit4]; decide) hje, lit4]; decide)) (openIn_push ho) hg
  | case13 i t st j h b _ _ _ _ _ _ e hie ih =>
    intro hs ho hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt' (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    exact ih (stringsEnd_other hs (by rw [kindAt_scalar (by rw [lit5]; decide) hje, lit5]; decide)) (openIn_push ho) hg
  | case15 i t st j h b _ _ _ _ _ _ _ e hie ih =>
    intro hs ho hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 : (j + 1).toNat < e.toNat := later_lt' (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    exact ih (stringsEnd_other hs (by rw [kindAt_scalar (by rw [lit6]; decide) hje, lit6]; decide)) (openIn_push ho) hg
  | case18 i t st j h b _ v e hie c hc _ ih =>
    intro hs ho hg
    obtain ⟨h1, h2⟩ := string_end' hsz h hie
    exact ih (stringsEnd_string hs rfl h1 h2) (openIn_push ho) hg
  | case24 i t j h b o st' _ ih => intro hs ho hg; exact ih hs ho hg
  | case25 i t j h b o st' _ _ ih =>
    intro hs ho hg
    obtain ⟨B, K⟩ := openIn_close ho (fun q hq => .inr hq) (.inl rfl)
    exact ih (stringsEnd_setRest hs K) B hg
  | case27 i t j h b o st' _ ih => intro hs ho hg; exact ih hs ho hg
  | case28 i t j h b o st' _ _ ih =>
    intro hs ho hg
    obtain ⟨B, K⟩ := openIn_close ho (fun q hq => .inr hq) (.inl rfl)
    exact ih (stringsEnd_setRest hs K) B hg
  | _ =>
    intro hs ho hg
    cases hg <;> exact hs

end

/-- The strings of an index end where `stringEnd` says. -/
theorem index_strings {a : ByteArray} {t : Array Nat} (hs : a.size < USize.size) (h : index a = some t) : StringsEnd a t := by
  have hg : go a .value 0 (Array.mkEmpty (reserved a.size)) .nil = .complete t := by
    unfold index indexText at h
    cases hg : go a .value 0 (Array.mkEmpty (reserved a.size)) .nil <;> simp_all
  refine go_strings hs (fun p hp => ?_) (fun o ho => by simp [Stack.Has] at ho) hg
  simp [kindAt, entryAt, kString] at hp

end JsonLib.Internal

namespace JsonLib

open Internal

/-- A string of a document ends where `stringEnd` says. -/
theorem Doc.stringEnd_eq (d : Doc) (p : Nat) (h : kindAt d.packed p = kString) :
    stringEnd d.bytes (startAt d.packed p + 1).toUSize false = stringAt d.packed p :=
  (index_strings d.small d.valid p h).symm

namespace Doc.Node

variable {d : Doc}

theorem stringEnd_node (n : d.Node) (h : n.code = kString) : stringEnd d.bytes (n.start + 1).toUSize false = n.second :=
  Doc.stringEnd_eq d n.slot h

/-- `str?`, as it is compiled: a string without escapes is not checked a second time. -/
@[inline] def strChecked? (n : d.Node) : Except d.Error String :=
  if h : n.code = kString then
    match scanned? d.bytes d.replaces (n.start + 1).toUSize n.second (stringEnd_node n h) with
    | some s => .ok s
    | none => n.fail .loneSurrogate
  else n.wrongType "string"

@[csimp] theorem str?_checked : @str? = @strChecked? := by
  funext d n
  unfold str? strChecked?
  split
  · next h => rw [scanned?_eq _ _ _ _ (stringEnd_node n h)]; rfl
  · rfl

end Doc.Node

end JsonLib
