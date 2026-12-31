/-
# The size of the index

`indexText_size`: the indexer keeps at most one entry for each byte of the text, whether the text is JSON or not, and at most
as many open arrays and objects as entries. Each entry is pushed at the first byte of its token, and the indexer goes on after
that byte, so the entries never outnumber the bytes read (`go_size`, whose induction keeps the bounds as an invariant of each
step). What is stated is the index returned; since the indexer never removes an entry (`setRest` changes one in place), no index
it holds on the way is larger.

This is about the definitions: how much memory an entry and an open array take in the compiled program is said in
`json_lib/README.md` ("Options and untrusted input") and, for the routine in C, in `docs/documentation/routines.md`.
-/
module

public import JsonLib.Internal.Ends
public import JsonLib.Doc

public section

namespace JsonLib.Internal

/-- The number of open arrays and objects. -/
@[expose] def Stack.depth : Stack → Nat
  | .nil => 0
  | .array _ r => r.depth + 1
  | .object _ r => r.depth + 1

/-- The number of entries of the index that the indexer returns, for a text that is JSON and for one that is not. -/
@[expose] def Indexed.entries : Indexed → Nat
  | .complete t => t.size
  | .stopped _ _ t _ => t.size

/-- The number of arrays and objects that are open where the indexer stops; 0 for a text that is JSON. -/
@[expose] def Indexed.depth : Indexed → Nat
  | .complete _ => 0
  | .stopped _ _ _ st => st.depth

section
variable {a : ByteArray}

private theorem later_le {s e i : USize} (hL : Later a s e) (hie : i < e) : s.toNat < e.toNat ∧ e.toNat ≤ a.size := by
  rcases hL with h | h
  · subst h; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · exact h

private theorem string_le (hs : a.size < USize.size) {i j : USize} (hj : j < a.usize)
    (hie : i < (stringEnd a (j + 1) false / 2).toUSize) :
    j.toNat < (stringEnd a (j + 1) false / 2).toUSize.toNat ∧ (stringEnd a (j + 1) false / 2).toUSize.toNat ≤ a.size := by
  have h1 := toNat_succ hj
  rcases stringEnd_le (a := a) (j + 1) false with h | h
  · rw [h] at hie; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · have e : (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 :=
      USize.toNat_ofNat_of_lt' (by omega)
    omega

/-- What `go_size` says of a result `r`, for an index `t` to begin with. -/
abbrev SizeBounded (a : ByteArray) (t : Array Nat) (r : Indexed) : Prop :=
  t.size ≤ r.entries ∧ r.entries ≤ a.size ∧ r.depth ≤ r.entries

private theorem bounded_of_le {t t' : Array Nat} {r : Indexed} (hle : t.size ≤ t'.size) (h : SizeBounded a t' r) :
    SizeBounded a t r :=
  ⟨Nat.le_trans hle h.1, h.2⟩

/-- From `i` on, the indexer adds at most one entry for each byte, and keeps at most as many open arrays and objects as
entries. -/
theorem go_size (hsz : a.size < USize.size) {m : Mode} {i : USize} {t : Array Nat} {st : Stack} :
    i.toNat ≤ a.size → t.size ≤ i.toNat → st.depth ≤ t.size → SizeBounded a t (go a m i t st) := by
  fun_induction go a m i t st with
  | case1 i t st j h b _ v e hie ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    obtain ⟨h1, h2⟩ := string_le hsz h hie
    have h1' : j.toNat < e.toNat := h1
    have h2' : e.toNat ≤ a.size := h2
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih h2' (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case3 i t st j h b _ _ k hk o t' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hjk : (j + 1).toNat ≤ k.toNat := le_skipWs a (j + 1)
    have := toNat_succ h; have := toNat_succ hk; have := lt_size hk
    exact bounded_of_le (by simp only [t', size_setRest, Array.size_push]; omega)
      (ih (by omega) (by simp only [t', size_setRest, Array.size_push]; omega)
        (by simp only [t', size_setRest, Array.size_push]; omega))
  | case4 i t st j h b _ _ k hk o t' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hjk : (j + 1).toNat ≤ k.toNat := le_skipWs a (j + 1)
    have := toNat_succ h; have := lt_size hk
    exact bounded_of_le (by simp only [t', Array.size_push]; omega)
      (ih (by omega) (by simp only [t', Array.size_push]; omega) (by simp only [t', Array.size_push, Stack.depth]; omega))
  | case6 i t st j h b _ _ _ k hk o t' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hjk : (j + 1).toNat ≤ k.toNat := le_skipWs a (j + 1)
    have := toNat_succ h; have := toNat_succ hk; have := lt_size hk
    exact bounded_of_le (by simp only [t', size_setRest, Array.size_push]; omega)
      (ih (by omega) (by simp only [t', size_setRest, Array.size_push]; omega)
        (by simp only [t', size_setRest, Array.size_push]; omega))
  | case7 i t st j h b _ _ _ k hk o t' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hjk : (j + 1).toNat ≤ k.toNat := le_skipWs a (j + 1)
    have := toNat_succ h; have := lt_size hk
    exact bounded_of_le (by simp only [t', Array.size_push]; omega)
      (ih (by omega) (by simp only [t', Array.size_push]; omega) (by simp only [t', Array.size_push, Stack.depth]; omega))
  | case9 i t st j h b _ _ _ hb e hie ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hL : Later a (if b = 0x2D then j + 1 else j) e := later_integerEnd _
    have ⟨h1, h2⟩ := later_le hL hie
    have := toNat_succ h
    have hje : j.toNat < e.toNat := by split at h1 <;> omega
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih h2 (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case11 i t st j h b _ _ _ _ _ e hie ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hL : Later a (j + 1) e := later_literalEnd _ _ _
    have ⟨h1, h2⟩ := later_le hL hie
    have := toNat_succ h
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih h2 (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case13 i t st j h b _ _ _ _ _ _ e hie ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hL : Later a (j + 1) e := later_literalEnd _ _ _
    have ⟨h1, h2⟩ := later_le hL hie
    have := toNat_succ h
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih h2 (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case15 i t st j h b _ _ _ _ _ _ _ e hie ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have hL : Later a (j + 1) e := later_literalEnd _ _ _
    have ⟨h1, h2⟩ := later_le hL hie
    have := toNat_succ h
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih h2 (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case18 i t st j h b _ v e hie c hc _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    obtain ⟨h1, h2⟩ := string_le hsz h hie
    have h1' : j.toNat < e.toNat := h1
    have hec : e.toNat ≤ c.toNat := le_skipWs a e
    have := toNat_succ hc; have := lt_size hc
    exact bounded_of_le (by simp only [Array.size_push]; omega)
      (ih (by omega) (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega))
  | case24 i t j h b o st' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have := toNat_succ h; have := lt_size h
    exact ih (by omega) (by omega) hd
  | case25 i t j h b o st' _ _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have := toNat_succ h; have := lt_size h
    simp only [Stack.depth] at hd
    exact bounded_of_le (by simp only [size_setRest]; omega)
      (ih (by omega) (by simp only [size_setRest]; omega) (by simp only [size_setRest]; omega))
  | case27 i t j h b o st' _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have := toNat_succ h; have := lt_size h
    exact ih (by omega) (by omega) hd
  | case28 i t j h b o st' _ _ ih =>
    intro hi ht hd
    have hj : i.toNat ≤ j.toNat := le_skipWs a i
    have := toNat_succ h; have := lt_size h
    simp only [Stack.depth] at hd
    exact bounded_of_le (by simp only [size_setRest]; omega)
      (ih (by omega) (by simp only [size_setRest]; omega) (by simp only [size_setRest]; omega))
  | _ =>
    intro hi ht hd
    simp only [SizeBounded, Indexed.entries, Indexed.depth, Stack.depth] at hd ⊢
    omega

/-- The indexer keeps at most one entry for each byte of the text, and at most as many open arrays and objects as entries, for
a text that is JSON and for one that is not. -/
theorem indexText_size (a : ByteArray) (hsz : a.size < USize.size) :
    (indexText a).entries ≤ a.size ∧ (indexText a).depth ≤ (indexText a).entries := by
  have h := go_size (m := .value) (i := 0) (t := Array.mkEmpty (reserved a.size)) (st := .nil) hsz
    (by simp only [USize.toNat_zero, Nat.zero_le]) (by simp only [Array.mkEmpty, Array.size, List.length_nil, USize.toNat_zero, Nat.le_refl])
    (by simp only [Stack.depth, Nat.zero_le])
  cases hg : go a .value 0 (Array.mkEmpty (reserved a.size)) .nil with
  | complete t =>
    rw [hg] at h
    simp only [indexText, hg, SizeBounded, Indexed.entries, Indexed.depth, tight_eq] at h ⊢
    omega
  | stopped m i t st =>
    rw [hg] at h
    simp only [indexText, hg, SizeBounded, Indexed.entries, Indexed.depth] at h ⊢
    omega

end

end JsonLib.Internal

namespace JsonLib
open Internal

/-- A document has at most one node for each byte of its text: the entries of its nodes are the even numbers below twice the
number of nodes (`Doc.node?`). -/
theorem Doc.node?_lt (d : Doc) (e : Nat) (h : (d.node? e).isSome) : e < 2 * d.bytes.size := by
  have hv := d.valid
  have hs := (indexText_size d.bytes d.small).1
  unfold Internal.index at hv
  split at hv
  · next t ht =>
    cases hv
    rw [ht] at hs
    simp only [Indexed.entries] at hs
    unfold JsonLib.Doc.node? at h
    split at h
    · next hn => omega
    · simp only [Option.isSome_none, Bool.false_eq_true] at h
  · cases hv

end JsonLib
