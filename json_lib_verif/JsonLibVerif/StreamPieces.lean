/-
# One array, element by element: however the text is cut

Feeding the piece `a ++ b` is feeding `a`, then `b` (`feed_append`), with the bytes of a byte order mark read one by one and the
limit `maxBytes` applied at the same byte whatever the cuts. So `foldPieces` from the start gives the same result for the pieces
as for the text in one piece (`foldPieces_join`), and `read` gives the same elements and other members, or the same error
(`read_join`).
-/
module

public import JsonLibVerif.StreamAppend

public section

namespace JsonLib.ArrayReader

open Internal Internal.Stream

/-- The first byte of `piece` is read alone, as part of a byte order mark: the condition of `feed`. -/
@[expose] def StartsBom (r : ArrayReader) (piece : ByteArray) : Prop :=
  0 < piece.size ∧ r.options.read.skipBom = true ∧
    (r.phase.isBom || (r.phase = .start && r.pos = 0 && piece[0]? = some 0xEF)) = true

/-- The end of a piece cut at the limit `maxBytes = some n`: the text goes on beyond the limit. -/
@[expose] def overLimit {β : Type} {m : Type → Type} [Monad m] (n : Nat) :
    Except StreamError (Fed β) → m (Except StreamError (Fed β))
  | .ok (.more r _) => pure (.error (.parse ⟨r.lines.at r.pos, .overLimit .bytes n⟩))
  | x => pure x

theorem Inside.append_right {U R : ByteArray} {base : Nat} {r : ArrayReader} (h : Inside U base r) :
    Inside (U ++ R) base r where
  mark_ge := h.mark_ge
  mark_le := h.mark_le
  pos_le := by rw [ByteArray.size_append]; have := h.pos_le; omega
  bom_le := h.bom_le
  lines := by rw [h.lines, advance_append_left R 0 (by have := h.mark_le; have := h.pos_le; omega)]
  buf := fun hk => by
    obtain ⟨h1, h2, h3, h4⟩ := h.buf hk
    refine ⟨by rw [h1, extract_append_within h.pos_le], h2, h3, fun h5 => ?_⟩
    rw [h4 h5, posOf_append_within (by have := h.mark_le; have := h.pos_le; omega)]
  bom := h.bom
  scan := h.scan

/-- Leaving an empty piece changes nothing at a piece boundary. -/
theorem leave_empty {T : ByteArray} {r : ArrayReader} (hr : Ready T r) : r.leave ByteArray.empty r.pos = r := by
  have hp := hr.inside.pos_eq
  have hi : Inside (T ++ ByteArray.empty ++ ByteArray.empty) T.size r := by
    rw [ByteArray.append_empty, ByteArray.append_empty]; exact hr.inside
  obtain ⟨h1, -, -, -⟩ := leave_ready (a := ByteArray.empty) (b := ByteArray.empty) hi (by rw [hp]; rfl)
  rw [ByteArray.append_empty] at h1
  have hm : r.mark ≤ T.size + ByteArray.empty.size := by have := hr.inside.mark_eq; simp only [ByteArray.size_empty]; omega
  rw [hp]
  exact ready_ext hr h1 (by rw [leave_eq_moved hm]; exact moved_core _ _ _ _)

section
variable {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))

/-- A piece that starts or continues a byte order mark: its first byte is read alone. -/
theorem feed_bom {r : ArrayReader} {piece : ByteArray} {acc : β}
    (h : StartsBom r piece) :
    feed f r piece acc =
      feedFrom f (piece.extract 0 1) r.pos 0 r acc >>= andThen (fun r acc => feed f r (piece.extract 1 piece.size) acc) := by
  rw [feed.eq_def]
  split
  · rfl
  · exact absurd h ‹_›

/-- With no byte order mark to look for and no `maxBytes`, `feed` reads the whole piece from where the reader stands. -/
theorem feed_none {r : ArrayReader} {piece : ByteArray} {acc : β}
    (h : ¬ StartsBom r piece)
    (hm : r.options.read.limits.maxBytes = none) : feed f r piece acc = feedFrom f piece r.pos 0 r acc := by
  rw [feed.eq_def]
  split
  · exact absurd ‹_› h
  · simp only [hm]

/-- With `maxBytes`, a piece that fits in what is left is read whole, as with no limit. -/
theorem feed_fits {r : ArrayReader} {piece : ByteArray} {acc : β} {n : Nat}
    (h : ¬ StartsBom r piece)
    (hm : r.options.read.limits.maxBytes = some n) (hle : piece.size ≤ n + r.bomBytes - r.pos) :
    feed f r piece acc = feedFrom f piece r.pos 0 r acc := by
  rw [feed.eq_def]
  split
  · exact absurd ‹_› h
  · simp only [hm, hle, ↓reduceIte]

/-- With `maxBytes`, a piece that does not fit is read up to the limit; if the reader still wants more there, the result is
the error `overLimit`. -/
theorem feed_over {r : ArrayReader} {piece : ByteArray} {acc : β} {n : Nat}
    (h : ¬ StartsBom r piece)
    (hm : r.options.read.limits.maxBytes = some n) (hlt : ¬ piece.size ≤ n + r.bomBytes - r.pos) :
    feed f r piece acc = feedFrom f (piece.extract 0 (n + r.bomBytes - r.pos)) r.pos 0 r acc >>= overLimit n := by
  rw [feed.eq_def]
  split
  · exact absurd ‹_› h
  · simp only [hm, hlt, ↓reduceIte]
    rfl

/-- An empty piece leaves the reader as it is. -/
theorem feed_empty {T : ByteArray} {r : ArrayReader} {acc : β} (hr : Ready T r) :
    feed f r ByteArray.empty acc = pure (.ok (.more r acc)) := by
  have h : ¬ StartsBom r ByteArray.empty := by simp [StartsBom, ByteArray.size_empty]
  cases hm : r.options.read.limits.maxBytes with
  | none => rw [feed_none f h hm, feedFrom_end f (by simp), leave_empty hr]
  | some n => rw [feed_fits f h hm (by simp), feedFrom_end f (by simp), leave_empty hr]

theorem startsBom_append {r : ArrayReader} {a b : ByteArray} (ha : 0 < a.size) : StartsBom r (a ++ b) ↔ StartsBom r a := by
  have h0 : (a ++ b)[0]? = a[0]? := by
    rw [getElem?_pos (a ++ b) 0 (by rw [ByteArray.size_append]; omega), getElem?_pos a 0 ha,
      ByteArray.getElem_append_left ha]
  unfold StartsBom
  rw [h0, ByteArray.size_append]
  constructor <;> (rintro ⟨_, h2, h3⟩; exact ⟨by omega, h2, h3⟩)

theorem startsBom_rank {r : ArrayReader} {p : ByteArray} (h : StartsBom r p) : r.phase.rank = 0 := by
  obtain ⟨-, -, h3⟩ := h
  cases hq : r.phase <;> simp_all [Phase.isBom, Phase.rank]

theorem noBom_of_not {r : ArrayReader} {a : ByteArray} (h : ¬ StartsBom r a) (ha : 0 < a.size)
    (hb : r.phase.isBom = true → r.options.read.skipBom = true) : NoBom r a 0 := by
  refine ⟨?_, fun hs hst hp0 h0 hEF => h ⟨ha, hs, ?_⟩⟩
  · cases hq : r.phase.isBom
    · rfl
    · exact absurd ⟨ha, hb hq, by simp [hq]⟩ h
  · simp [hst, hp0, getElem?_pos a 0 h0, hEF]

theorem not_startsBom_next {T a b : ByteArray} {r : ArrayReader} (hr : Ready (T ++ a) r) (hb : r.phase.isBom = false)
    (hT : 0 < (T ++ a).size) : ¬ StartsBom r b := fun ⟨_, _, h3⟩ => by
  simp only [hb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h3
  have := hr.inside.pos_eq
  omega

theorem extract_append_tail {a b : ByteArray} (ha : 0 < a.size) :
    (a ++ b).extract 1 (a ++ b).size = a.extract 1 a.size ++ b := by
  rw [ByteArray.extract_eq_extract_append_extract a.size (by omega) (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append]

theorem extract_append_head {a b : ByteArray} {k : Nat} (hk : a.size ≤ k) :
    (a ++ b).extract 0 k = a ++ b.extract 0 (k - a.size) := by
  have e : a.extract 0 k = a := by
    have := ByteArray.extract_zero_max_size (a := a) (i := k); rwa [Nat.max_eq_left hk] at this
  rw [ByteArray.extract_append, e, Nat.zero_sub]

end

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))

/-- `feed_append` for a first piece of at most `n` bytes. -/
theorem feed_append_le (n : Nat) : ∀ {T a b : ByteArray} {r : ArrayReader} (acc : β), a.size ≤ n →
    (T ++ a ++ b).size < USize.size → Ready T r → (r.phase.isBom = true → r.options.read.skipBom = true) →
    feed f r (a ++ b) acc = feed f r a acc >>= andThen (fun r acc => feed f r b acc) := by
  induction n with
  | zero =>
    intro T a b r acc ha _ hr _
    have : a = ByteArray.empty := ByteArray.size_eq_zero_iff.1 (by omega)
    subst this
    rw [ByteArray.empty_append, feed_empty f hr, pure_bind]
    rfl
  | succ n ih =>
  intro T a b r acc ha hs hr hb
  by_cases ha0 : a.size = 0
  · have : a = ByteArray.empty := ByteArray.size_eq_zero_iff.1 ha0
    subst this
    rw [ByteArray.empty_append, feed_empty f hr, pure_bind]
    rfl
  have hpos : 0 < a.size := by omega
  have hp := hr.inside.pos_eq
  have hW : (T ++ a ++ b).size = T.size + a.size + b.size := by simp only [ByteArray.size_append]
  by_cases hc : StartsBom r a
  · -- the first byte is read alone, then the rest of the piece
    have hk0 := startsBom_rank hc
    rw [feed_bom f ((startsBom_append hpos).2 hc), feed_bom f hc, extract_append_within hpos, extract_append_tail hpos, hp]
    have hE : (a.extract 0 1).size = 1 := by rw [ByteArray.size_extract]; omega
    have hU : Inside (T ++ a.extract 0 1) T.size r := hr.inside.append_right
    have hpU : r.pos < (T ++ a.extract 0 1).size := by rw [ByteArray.size_append]; omega
    rw [feedFrom_byte f (by omega : 0 < (a.extract 0 1).size) hk0]
    cases h1 : stepByte r (a.extract 0 1)[0] (r.posIn (a.extract 0 1) T.size r.pos) with
    | error e => simp only [pure_bind, andThen]
    | ok r' =>
      have hByte : (T ++ a.extract 0 1)[r.pos]'hpU = (a.extract 0 1)[0] := by
        rw [ByteArray.getElem_append_right (by omega)]; simp only [hp, Nat.sub_self]
      obtain ⟨hi1, hp1⟩ := stepByte_inside hU hk0 hpU hByte h1
      obtain ⟨fo, -, fbom⟩ := stepByte_fields h1
      simp only
      rw [feedFrom_end f (by omega : ¬ 0 + 1 < (a.extract 0 1).size), pure_bind, pure_bind]
      simp only [andThen]
      have hi2 : Inside (T ++ a.extract 0 1 ++ ByteArray.empty) T.size r' := hi1.append_right
      obtain ⟨hR, hph, hop, -⟩ := leave_ready hi2 (by omega)
      refine ih (T := T ++ a.extract 0 1) (a := a.extract 1 a.size) (b := b) acc
        (by rw [ByteArray.size_extract]; omega) (by simp only [ByteArray.size_append, ByteArray.size_extract]; omega) hR
        (fun hb' => ?_)
      rw [hph] at hb'
      rw [hop, fo]
      rcases fbom hb' with h | ⟨_, _, _, h⟩
      · exact hb h
      · exact h
  -- no byte order mark: the piece is read in one go, up to the limit
  have hnb := noBom_of_not hc hpos hb
  have hc' : ¬ StartsBom r (a ++ b) := fun h => hc ((startsBom_append hpos).1 h)
  have hT : 0 < (T ++ a).size := by rw [ByteArray.size_append]; omega
  have hR : ∀ b' : ByteArray, Inside (T ++ a ++ b') T.size r := fun b' => by
    rw [ByteArray.append_assoc]; exact hr.inside.append_right
  cases hm : r.options.read.limits.maxBytes with
  | none =>
    rw [feed_none f hc' hm, feed_none f hc hm, hp, ← bind_pure (feedFrom f (a ++ b) T.size 0 r acc)]
    exact feedFrom_append f (o := r.options) (B := r.bomBytes) ⟨hs, fun _ => rfl, fun _ _ => rfl,
      fun r' acc' h1 h2 h3 _ => by rw [feed_none f (not_startsBom_next h1 h2 hT) (h3 ▸ hm), h1.inside.pos_eq, bind_pure]⟩
      acc (hR b) hp rfl rfl hnb
  | some n' =>
    by_cases h1 : (a ++ b).size ≤ n' + r.bomBytes - r.pos
    · have h1' : a.size ≤ n' + r.bomBytes - r.pos := by rw [ByteArray.size_append] at h1; omega
      rw [feed_fits f hc' hm h1, feed_fits f hc hm h1', hp, ← bind_pure (feedFrom f (a ++ b) T.size 0 r acc)]
      exact feedFrom_append f (o := r.options) (B := r.bomBytes) ⟨hs, fun _ => rfl, fun _ _ => rfl,
        fun r' acc' h2 h3 h4 h5 => by
          have := h2.inside.pos_eq
          rw [feed_fits f (not_startsBom_next h2 h3 hT) (h4 ▸ hm)
            (by rw [h5, this, ByteArray.size_append]; rw [ByteArray.size_append] at h1; omega), this, bind_pure]⟩
        acc (hR b) hp rfl rfl hnb
    by_cases h2 : a.size ≤ n' + r.bomBytes - r.pos
    · rw [feed_over f hc' hm h1, feed_fits f hc hm h2, hp, extract_append_head (by omega)]
      have hs' : (T ++ a ++ b.extract 0 (n' + r.bomBytes - T.size - a.size)).size < USize.size := by
        simp only [ByteArray.size_append, ByteArray.size_extract] at hs ⊢; omega
      exact feedFrom_append f (o := r.options) (B := r.bomBytes) (b := b.extract 0 (n' + r.bomBytes - T.size - a.size))
        (K := overLimit n') (g := fun r acc => feed f r b acc)
        ⟨hs', fun _ => rfl, fun _ _ => rfl, fun r' acc' h3 h4 h5 h6 => by
          have := h3.inside.pos_eq
          rw [feed_over f (not_startsBom_next h3 h4 hT) (h5 ▸ hm)
            (by rw [h6, this, ByteArray.size_append]; rw [ByteArray.size_append] at h1; omega), this, h6,
            ByteArray.size_append, ← Nat.sub_sub]⟩
        acc (hR _) hp rfl rfl hnb
    · rw [feed_over f hc' hm h1, feed_over f hc hm h2, hp, extract_append_within (by omega), bind_assoc]
      congr 1
      funext x
      rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩ <;> simp only [overLimit, andThen, pure_bind]

/-- Feeding the piece `a ++ b` to a reader that has read the text `T`, up to a piece boundary, is feeding `a`, then `b` from
where `a` ends, if the bytes are fewer than `USize.size`. -/
theorem feed_append {T a b : ByteArray} {r : ArrayReader} (acc : β) (hs : (T ++ a ++ b).size < USize.size) (hr : Ready T r)
    (hb : r.phase.isBom = true → r.options.read.skipBom = true) :
    feed f r (a ++ b) acc = feed f r a acc >>= andThen (fun r acc => feed f r b acc) :=
  feed_append_le f _ acc (Nat.le_refl _) hs hr hb

theorem foldPieces_merge (o : StreamOptions) (acc : β) {p q : ByteArray} (ps : List ByteArray)
    (hs : (p ++ q).size < USize.size) :
    foldPieces f (start o) acc (p :: q :: ps) = foldPieces f (start o) acc ((p ++ q) :: ps) := by
  have := feed_append f (T := ByteArray.empty) (a := p) (b := q) (r := start o) acc
    (by rw [ByteArray.empty_append]; exact hs) (ready_start o) (fun h => by cases h)
  simp only [foldPieces]
  rw [this, bind_assoc]
  congr 1
  funext x
  rcases x with e | ⟨r', acc'⟩ | ⟨acc', k⟩ <;> simp only [andThen, pure_bind]

theorem foldPieces_cons (o : StreamOptions) (acc : β) :
    ∀ (ps : List ByteArray) (p : ByteArray), (p ++ join ps).size < USize.size →
      foldPieces f (start o) acc (p :: ps) = foldPieces f (start o) acc [p ++ join ps]
  | [], p, _ => by simp only [join, ByteArray.append_empty]
  | q :: ps, p, hs => by
    have hs' : (p ++ q ++ join ps).size < USize.size := by rw [ByteArray.append_assoc]; exact hs
    rw [foldPieces_merge f o acc ps (by simp only [ByteArray.size_append] at hs' ⊢; omega),
      foldPieces_cons o acc ps (p ++ q) hs', ByteArray.append_assoc]
    rfl

/-- However a text is cut into pieces, `foldPieces` from the start gives the same result as for the text in one piece, in any
lawful monad: the same calls of `f`, in the same order, and the same end. The bytes must be fewer than `USize.size`. -/
theorem foldPieces_join (o : StreamOptions) (acc : β) (ps : List ByteArray) (hs : (join ps).size < USize.size) :
    foldPieces f (start o) acc ps = foldPieces f (start o) acc [join ps] := by
  cases ps with
  | nil =>
    simp only [join, foldPieces]
    rw [feed_empty f (ready_start o), pure_bind]
  | cons p ps => exact foldPieces_cons f o acc ps p hs

/-- However a text is cut into pieces, `read` gives the same elements and other members, or the same error, as for the text in
one piece, if the bytes are fewer than `USize.size`. -/
theorem read_join (α : Type) [FromJson α] (ps : List ByteArray) (o : StreamOptions) (hs : (join ps).size < USize.size) :
    read α ps o = read α [join ps] o := by
  unfold read
  rw [foldPieces_join _ o _ ps hs]

end

end JsonLib.ArrayReader
