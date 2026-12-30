/-
# JSON Lines

`LineReader.read_eq`: wherever a text is cut into pieces, `LineReader` gives for each of its lines what `Doc.parseBytes` gives for
this line alone, and leaves out the lines that are only whitespace.
`read_line`: the positions, those of decoding included, have the number of the line in the text as their line.
-/
module

public import JsonLibVerif.Reader
public import JsonLib.Lines

public section

namespace JsonLib

open Internal

/-- The lines of a text. There is always a last one, which is empty if the text is empty or ends in 0x0A. -/
@[expose] def splitLines : List UInt8 → List (List UInt8)
  | [] => [[]]
  | c :: cs =>
    if c = 0x0A then [] :: splitLines cs
    else match splitLines cs with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

theorem splitLines_append {l : List UInt8} (h : 0x0A ∉ l) (rest : List UInt8) :
    splitLines (l ++ 0x0A :: rest) = l :: splitLines rest := by
  induction l with
  | nil => rw [List.nil_append, splitLines, ite_eq_left rfl]
  | cons c l ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, splitLines, ite_eq_right (Ne.symm h.1), ih h.2]

theorem splitLines_single {l : List UInt8} (h : 0x0A ∉ l) : splitLines l = [l] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.mem_cons, not_or] at h
    rw [splitLines, ite_eq_right (Ne.symm h.1), ih h.2]

/-- No line contains 0x0A, and with this byte between them the lines are the text. Only one list of lines is like this
(`splitLines_unique`). -/
theorem splitLines_spec (s : List UInt8) : (∀ l ∈ splitLines s, 0x0A ∉ l) ∧ [0x0A].intercalate (splitLines s) = s := by
  induction s with
  | nil => simp [splitLines, List.intercalate]
  | cons c s ih =>
    rw [splitLines]
    obtain ⟨h1, h2⟩ := ih
    split
    · next e =>
      refine ⟨fun l hl => ?_, ?_⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact List.not_mem_nil
        · exact h1 l hl
      · cases hs : splitLines s with
        | nil => cases s <;> simp only [splitLines] at hs <;> (try split at hs) <;> (try split at hs) <;> cases hs
        | cons l ls => rw [hs] at h2; subst e; simpa [List.intercalate] using h2
    · next hc =>
      split
      · next e => cases s <;> simp only [splitLines] at e <;> (try split at e) <;> (try split at e) <;> cases e
      · next l ls e =>
        rw [e] at h1 h2
        refine ⟨fun m hm => ?_, ?_⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · rw [List.mem_cons, not_or]; exact ⟨Ne.symm hc, h1 l List.mem_cons_self⟩
          · exact h1 m (List.mem_cons_of_mem _ hm)
        · cases ls <;> simp_all [List.intercalate]

theorem splitLines_unique : ∀ {ls : List (List UInt8)}, ls ≠ [] → (∀ l ∈ ls, 0x0A ∉ l) →
    splitLines ([0x0A].intercalate ls) = ls
  | [], h, _ => absurd rfl h
  | [l], _, h => by
    simpa [List.intercalate] using splitLines_single (h l List.mem_cons_self)
  | l :: m :: ls, _, h => by
    have := splitLines_unique (ls := m :: ls) (List.cons_ne_nil _ _) fun l hl => h l (List.mem_cons_of_mem _ hl)
    have e : [0x0A].intercalate (l :: m :: ls) = l ++ 0x0A :: [0x0A].intercalate (m :: ls) := by simp [List.intercalate]
    rw [e, splitLines_append (h l List.mem_cons_self), this]

namespace Internal

theorem extract_toList (a : ByteArray) (i j : Nat) :
    (a.extract i j).data.toList = (a.data.toList.drop i).take (j - i) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem lineEnd_spec {a : ByteArray} {i : Nat} (hi : i ≤ a.size) :
    0x0A ∉ (a.data.toList.drop i).take (lineEnd a i - i) ∧
    (lineEnd a i < a.size → a.data.toList.drop i =
      (a.data.toList.drop i).take (lineEnd a i - i) ++ 0x0A :: a.data.toList.drop (lineEnd a i + 1)) ∧
    (¬ lineEnd a i < a.size → a.data.toList.drop i = (a.data.toList.drop i).take (lineEnd a i - i)) := by
  fun_induction lineEnd a i with
  | case1 i h e =>
    have hd : a.data.toList.drop i = 0x0A :: a.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < a.data.toList.length from h)]
      exact congrArg (· :: _) e
    simp only [Nat.sub_self, List.take_zero, List.nil_append]
    exact ⟨List.not_mem_nil, fun _ => hd, fun hn => absurd h hn⟩
  | case2 i h hn ih =>
    obtain ⟨h1, h2, h3⟩ := ih h
    have hd : a.data.toList.drop i = a[i] :: a.data.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (show i < a.data.toList.length from h)
    have hl := le_lineEnd a (i + 1)
    have e : lineEnd a (i + 1) - i = (lineEnd a (i + 1) - (i + 1)) + 1 := by omega
    rw [hd, e, List.take_succ_cons]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [List.mem_cons, not_or]; exact ⟨Ne.symm hn, h1⟩
    · rw [List.cons_append, ← h2 h]
    · rw [← h3 h]
  | case3 i h =>
    have : a.data.toList.drop i = [] := List.drop_eq_nil_of_le (show a.size ≤ i by omega)
    simp only [this, List.take_nil]
    exact ⟨List.not_mem_nil, fun h' => absurd h' h, fun _ => trivial⟩

theorem blankFrom_iff {a : ByteArray} {i : Nat} :
    blankFrom a i = true ↔ ∀ b ∈ a.data.toList.drop i, isWs b = true := by
  fun_induction blankFrom a i with
  | case1 i h e ih =>
    rw [ih, List.drop_eq_getElem_cons (show i < a.data.toList.length from h)]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h => ⟨e, h⟩, fun h => h.2⟩
  | case2 i h e =>
    rw [List.drop_eq_getElem_cons (show i < a.data.toList.length from h)]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h => (by cases h), fun h => absurd h.1 e⟩
  | case3 i h =>
    rw [List.drop_eq_nil_of_le (show a.size ≤ i by omega)]
    exact ⟨fun _ b hb => (by cases hb), fun _ => rfl⟩

namespace Line

/-- What is kept of a line. -/
def kept (o : ReadOptions) (l : List UInt8) : ByteArray :=
  match o.limits.maxBytes with
  | none => ⟨l.toArray⟩
  | some n => ⟨(l.take (n + 4)).toArray⟩

theorem join_eq (a b : ByteArray) : join a b = a ++ b := by
  unfold join; split
  · next h =>
    apply ByteArray.ext
    rw [ByteArray.data_append, Array.size_eq_zero_iff.1 (show a.data.size = 0 from h), Array.empty_append]
  · rfl

theorem extend_kept {o : ReadOptions} {l : List UInt8} {a : ByteArray} {i j : Nat} :
    extend o (kept o l) a i j = kept o (l ++ (a.data.toList.drop i).take (j - i)) := by
  cases e : o.limits.maxBytes with
  | none =>
    simp only [extend, join_eq, kept, e]
    apply ByteArray.ext; apply Array.toList_inj.1
    simp only [ByteArray.data_append, Array.toList_append, extract_toList]
  | some n =>
    simp only [extend, join_eq, kept, e]
    have : (ByteArray.mk (l.take (n + 4)).toArray).size = min (n + 4) l.length := by
      show (l.take (n + 4)).toArray.size = _
      rw [List.size_toArray, List.length_take]
    apply ByteArray.ext; apply Array.toList_inj.1
    rw [this]
    simp only [ByteArray.data_append, Array.toList_append, extract_toList, List.take_append, List.take_take]
    congr 2
    omega

theorem options_limits {o : ReadOptions} {k : Nat} : (options o k).limits = o.limits := by
  unfold options; split <;> rfl

/-- The bytes that are kept decide what the line gives. -/
theorem parse_cut {o : ReadOptions} {n : Nat} (hn : o.limits.maxBytes = some n) {a b : ByteArray} (h : n + 4 ≤ a.size) :
    Doc.parseBytes (a ++ b) o = Doc.parseBytes a o ∧ skipped o (a ++ b) = false ∧ skipped o a = false := by
  obtain ⟨e1, e2⟩ := Reader.extract_append (a := a) (b := b) (by omega)
  have over : ∀ {m}, n < m → Reading.tooLong? o m = some n := fun h => by
    unfold Reading.tooLong?; rw [hn]; exact ite_eq_left h
  have key : ∀ {c d : ByteArray} {offset}, n < c.size →
      Doc.parseFrom (c ++ d) o offset = Doc.parseFrom c o offset := fun {c d offset} h => by
    unfold Doc.parseFrom
    rw [hn]
    simp only
    rw [ite_eq_left h, ite_eq_left (by rw [ByteArray.size_append]; omega), position_append (Nat.le_of_lt h)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Doc.parseBytes_split, Doc.parseBytes_split]
    rw [e1, e2, key (by rw [ByteArray.size_extract]; omega), key (by omega)]
  · unfold skipped
    simp only
    rw [over (by rw [ByteArray.size_append]; split <;> omega)]; rfl
  · unfold skipped
    simp only
    rw [over (by split <;> omega)]; rfl

theorem result?_kept {o : ReadOptions} {k : Nat} {l : List UInt8} : result? o k (kept o l) = result? o k ⟨l.toArray⟩ := by
  unfold kept
  split
  · rfl
  · next n e =>
    by_cases h : l.length ≤ n + 4
    · rw [List.take_of_length_le h]
    · have e' : (⟨l.toArray⟩ : ByteArray) = ⟨(l.take (n + 4)).toArray⟩ ++ ⟨(l.drop (n + 4)).toArray⟩ := by
        apply ByteArray.ext; apply Array.toList_inj.1
        simp only [ByteArray.data_append, Array.toList_append, List.take_append_drop]
      have hs : n + 4 ≤ (ByteArray.mk (l.take (n + 4)).toArray).size := by
        show _ ≤ (l.take (n + 4)).toArray.size
        rw [List.size_toArray, List.length_take]; omega
      obtain ⟨h1, h2, h3⟩ := parse_cut (o := options o k) (by rw [options_limits]; exact e)
        (b := ⟨(l.drop (n + 4)).toArray⟩) hs
      unfold result?
      simp only
      rw [e', h1, h2, h3]

/-- What the lines `ls` give, if the first has the number `k`. -/
@[expose] def results (o : ReadOptions) : Nat → List (List UInt8) → List (Nat × Except ParseError Doc)
  | _, [] => []
  | k, l :: ls => (result? o k ⟨l.toArray⟩).toList ++ results o (k + 1) ls

theorem mem_results {o : ReadOptions} {ls : List (List UInt8)} {k m : Nat} {r : Except ParseError Doc} :
    (m, r) ∈ results o k ls ↔ ∃ i l, m = k + i ∧ ls[i]? = some l ∧ skipped (options o m) ⟨l.toArray⟩ = false ∧
      place m (Doc.parseBytes ⟨l.toArray⟩ (options o m)) = r := by
  induction ls generalizing k with
  | nil => simp [results]
  | cons l ls ih =>
    rw [results, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, l', rfl, h⟩)
      · rw [Option.mem_toList] at h
        unfold result? at h
        simp only at h
        split at h
        · cases h
        · next hs => cases h; exact ⟨0, l, rfl, rfl, by simpa using hs, rfl⟩
      · exact ⟨i + 1, l', by omega, by simpa using h.1, h.2⟩
    · rintro ⟨i, l', rfl, h1, h2, h3⟩
      cases i with
      | zero =>
        cases h1
        left
        rw [Option.mem_toList]
        unfold result?
        simp only [Nat.add_zero] at h2 h3 ⊢
        rw [h2, h3]; rfl
      | succ i => exact .inr ⟨i, l', by omega, by simpa using h1, h2, h3⟩

/-- **The lines that are left out**: whitespace only, after a byte order mark that is skipped, and not over the limit. -/
theorem skipped_iff {o : ReadOptions} {a : ByteArray} : skipped o a = true ↔
    (∀ m, o.limits.maxBytes = some m → (Doc.body a o).size ≤ m) ∧ ∀ b ∈ (Doc.body a o).data.toList, isWs b = true := by
  unfold skipped Doc.body
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, blankFrom_iff]
  have hl : ∀ m, Reading.tooLong? o m = none ↔ ∀ n, o.limits.maxBytes = some n → m ≤ n := fun m => by
    unfold Reading.tooLong?
    split
    · next k e => rw [e]; simp
    · next e => rw [e]; simp
  rw [hl]
  split
  · rw [extract_toList, ByteArray.size_extract, Nat.min_self, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]
  · simp

end Line

end Internal

namespace LineReader

theorem put_toList {out : Array (Nat × Except ParseError Doc)} {r : Option (Nat × Except ParseError Doc)} :
    (Line.put out r).toList = out.toList ++ r.toList := by
  cases r <;> simp [Line.put]

theorem feedFrom_spec {o : ReadOptions} {piece : ByteArray} {i k : Nat} {l : List UInt8}
    {out : Array (Nat × Except ParseError Doc)} (hi : i ≤ piece.size) (hl : 0x0A ∉ l) :
    ∃ out' k' l', feedFrom o piece i k (Line.kept o l) out = (out', ⟨o, k', Line.kept o l'⟩) ∧ 0x0A ∉ l' ∧
      ∀ rest, out.toList ++ Line.results o k (splitLines (l ++ (piece.data.toList.drop i ++ rest))) =
        out'.toList ++ Line.results o k' (splitLines (l' ++ rest)) := by
  obtain ⟨h1, h2, h3⟩ := lineEnd_spec hi
  have hl' : 0x0A ∉ l ++ (piece.data.toList.drop i).take (lineEnd piece i - i) := by
    rw [List.mem_append]; exact fun h => h.elim hl h1
  rw [feedFrom]
  simp only [Line.extend_kept, Line.result?_kept]
  generalize (piece.data.toList.drop i).take (lineEnd piece i - i) = s at *
  by_cases h : lineEnd piece i < piece.size
  · rw [dite_eq_left h]
    have : piece.size - (lineEnd piece i + 1) < piece.size - i := by have := le_lineEnd piece i; omega
    have e0 : (.empty : ByteArray) = Line.kept o [] := by unfold Line.kept; split <;> rfl
    rw [e0]
    obtain ⟨out', k', l', e, hl'', ih⟩ := feedFrom_spec (o := o) (k := k + 1) (l := [])
      (out := Line.put out (Line.result? o k ⟨(l ++ s).toArray⟩)) (show lineEnd piece i + 1 ≤ piece.size from h) List.not_mem_nil
    refine ⟨out', k', l', e, hl'', fun rest => ?_⟩
    rw [← ih rest, put_toList, h2 h, List.append_assoc, List.cons_append, ← List.append_assoc, splitLines_append hl',
      Line.results, List.nil_append, List.append_assoc]
  · rw [dite_eq_right h]
    refine ⟨out, k, _, rfl, hl', fun rest => ?_⟩
    rw [← h3 h, List.append_assoc]
termination_by piece.size - i

theorem readFrom_spec {o : ReadOptions} : ∀ {ps : List ByteArray} {k : Nat} {l : List UInt8}
    {out : Array (Nat × Except ParseError Doc)}, 0x0A ∉ l → (readFrom ⟨o, k, Line.kept o l⟩ out ps).toList =
      out.toList ++ Line.results o k (splitLines (l ++ (join ps).data.toList))
  | [], k, l, out, h => by
    rw [readFrom, finish, Line.result?_kept, join, show (ByteArray.empty).data.toList = [] from rfl, List.append_nil,
      splitLines_single h, Line.results, Line.results, List.append_nil, Array.toList_append, Option.toList_toArray]
  | p :: ps, k, l, out, h => by
    obtain ⟨out', k', l', e, h', hr⟩ := feedFrom_spec (o := o) (piece := p) (k := k) (out := #[]) (Nat.zero_le _) h
    rw [readFrom, feed, e]
    simp only
    rw [readFrom_spec h', Array.toList_append, List.append_assoc, ← hr, join, ByteArray.data_append, Array.toList_append]
    simp

/-- **Wherever the text is cut**, each line gives what `Doc.parseBytes` gives for it alone, and the results are in the order of the
lines. -/
theorem read_eq (ps : List ByteArray) (o : ReadOptions) :
    (read ps o).toList = Line.results o 1 (splitLines (join ps).data.toList) := by
  have e0 : (.empty : ByteArray) = Line.kept o [] := by unfold Line.kept; split <;> rfl
  rw [read, start, e0, readFrom_spec List.not_mem_nil]
  simp

/-- The same for one result: `r` is given for the line `k`, counted from 1, exactly if this line is not left out and `r` is
what `Doc.parseBytes` gives for it, with `k` as the line of its positions (`read_line`). -/
theorem mem_read {ps : List ByteArray} {o : ReadOptions} {k : Nat} {r : Except ParseError Doc} :
    (k, r) ∈ read ps o ↔ ∃ i l, k = i + 1 ∧ (splitLines (join ps).data.toList)[i]? = some l ∧
      Line.skipped (Line.options o k) ⟨l.toArray⟩ = false ∧
      Line.place k (Doc.parseBytes ⟨l.toArray⟩ (Line.options o k)) = r := by
  rw [← Array.mem_toList_iff, read_eq, Line.mem_results]
  simp only [Nat.add_comm 1]

/-- In a text without 0x0A every place is in line 1. -/
theorem position_line {a : ByteArray} (h : 0x0A ∉ a.data.toList) (offset i : Nat) : (position a offset i).line = 1 := by
  rw [position_bytes]
  simp only [List.count_eq_zero.2 fun h' => h (List.mem_of_mem_take h')]

theorem parse_line {a : ByteArray} {o : ReadOptions} (h : 0x0A ∉ a.data.toList) :
    (∀ e, Doc.parseBytes a o = .error e → e.pos.line = 1) ∧ ∀ d, Doc.parseBytes a o = .ok d → 0x0A ∉ d.bytes.data.toList := by
  have key : ∀ {a : ByteArray} {offset}, 0x0A ∉ a.data.toList → (∀ e, Doc.parseFrom a o offset = .error e → e.pos.line = 1) ∧
      ∀ d, Doc.parseFrom a o offset = .ok d → 0x0A ∉ d.bytes.data.toList := by
    intro a offset h
    have go : (∀ e, Doc.parseFrom.go a o offset = .error e → e.pos.line = 1) ∧
        ∀ d, Doc.parseFrom.go a o offset = .ok d → 0x0A ∉ d.bytes.data.toList := by
      unfold Doc.parseFrom.go
      split
      · next hs =>
        split
        · next hi =>
          obtain ⟨j, k, _, hj⟩ := parseError_eq hs hi offset
          rw [hj]
          exact ⟨fun e h' => by cases h'; exact position_line h _ _, fun d h' => by cases h'⟩
        · split <;> refine ⟨fun e h' => ?_, fun d h' => ?_⟩ <;> cases h' <;> first | exact position_line h _ _ | exact h
      · exact ⟨fun e h' => by cases h'; rfl, fun d h' => by cases h'⟩
    unfold Doc.parseFrom
    split
    · split
      · exact ⟨fun e h' => by cases h'; exact position_line h _ _, fun d h' => by cases h'⟩
      · exact go
    · exact go
  rw [Doc.parseBytes_split]
  split
  · refine key fun h' => h ?_
    rw [extract_toList] at h'
    exact List.mem_of_mem_drop (List.mem_of_mem_take h')
  · exact key h

/-- **Every position is in the line of the file**: that of an error, and those of the nodes of a document, and so those of the
errors of decoding. -/
theorem read_line {ps : List ByteArray} {o : ReadOptions} {k : Nat} {r : Except ParseError Doc} (h : (k, r) ∈ read ps o) :
    (∀ e, r = .error e → e.pos.line = k) ∧ ∀ d, r = .ok d → ∀ n : d.Node, n.position.line = k := by
  obtain ⟨i, l, rfl, hl, _, rfl⟩ := mem_read.1 h
  have hl : 0x0A ∉ (⟨l.toArray⟩ : ByteArray).data.toList := by
    simpa using (splitLines_spec _).1 l (List.mem_of_getElem? hl)
  obtain ⟨h1, h2⟩ := parse_line (o := Line.options o (i + 1)) hl
  cases hp : Doc.parseBytes ⟨l.toArray⟩ (Line.options o (i + 1)) with
  | error e =>
    refine ⟨fun e' h' => ?_, fun d h' => by cases h'⟩
    cases h'
    show i + 1 - 1 + e.pos.line = i + 1
    rw [h1 e hp]; omega
  | ok d =>
    refine ⟨fun e' h' => (by cases h'), fun d' h' n => ?_⟩
    cases h'
    show i + 1 - 1 + (position d.bytes d.offset _).line = i + 1
    rw [position_line (h2 d hp)]; omega

end LineReader

/-- **`foldFrom` gives `f` what `feed` gives**, in the same order. `Doc.foldLines` calls it, in `IO`, whose laws
are `io_lawful`. -/
theorem LineReader.foldFrom_eq {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} {f : β → Nat → Except ParseError Doc → m β}
    {o : ReadOptions} {piece : ByteArray} {i number : Nat} {line : ByteArray} {acc : β} :
    foldFrom f o piece i number line acc = do
      let rs := feedFrom o piece i number line #[]
      let acc ← rs.1.foldlM (fun acc r => f acc r.1 r.2) acc
      return (acc, rs.2) := by
  have key : ∀ (out : Array (Nat × Except ParseError Doc)) (acc : β),
      (do let acc ← (feedFrom o piece i number line out).1.foldlM (fun acc r => f acc r.1 r.2) acc
          return (acc, (feedFrom o piece i number line out).2)) =
        out.foldlM (fun acc r => f acc r.1 r.2) acc >>= foldFrom f o piece i number line := by
    intro out acc
    fun_induction feedFrom o piece i number line out with
    | case1 i number line out j line' h _ ih =>
      rw [ih]
      rw [show foldFrom f o piece i number line = _ from funext fun acc => by rw [foldFrom, dite_eq_left h]]
      cases e : Line.result? o number line' with
      | none => rfl
      | some r => simp [Line.put]; rfl
    | case2 i number line out j line' h =>
      rw [show foldFrom f o piece i number line = _ from funext fun acc => by rw [foldFrom, dite_eq_right h]]
  simpa using (key #[] acc).symm

/-- The same for `foldPiece` and `feed`. -/
theorem LineReader.foldPiece_eq {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} {f : β → Nat → Except ParseError Doc → m β}
    {r : LineReader} {piece : ByteArray} {acc : β} :
    r.foldPiece f piece acc = do
      let acc ← (r.feed piece).1.foldlM (fun acc r => f acc r.1 r.2) acc
      return (acc, (r.feed piece).2) := foldFrom_eq

/-! ## Several tasks -/

theorem splitLines_ne_nil (s : List UInt8) : splitLines s ≠ [] := by
  cases s with
  | nil => simp [splitLines]
  | cons c s =>
    rw [splitLines]; split
    · exact List.cons_ne_nil _ _
    · split <;> exact List.cons_ne_nil _ _

/-- A text with 0x0A between two parts has the lines of the first part and then those of the second. -/
theorem splitLines_newline (x y : List UInt8) : splitLines (x ++ 0x0A :: y) = splitLines x ++ splitLines y := by
  induction x with
  | nil => simp [splitLines]
  | cons c x ih =>
    rw [List.cons_append, splitLines, splitLines, ih]
    by_cases hc : c = 0x0A
    · simp only [hc, ite_true, List.cons_append]
    · simp only [hc, ite_false]
      obtain ⟨l, ls, e⟩ := List.exists_cons_of_ne_nil (splitLines_ne_nil x)
      rw [e]; rfl

theorem length_splitLines (s : List UInt8) : (splitLines s).length = s.count 0x0A + 1 := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [splitLines]
    by_cases hc : c = 0x0A
    · subst hc; simp [ih]
    · simp only [hc, ite_false]
      obtain ⟨l, ls, e⟩ := List.exists_cons_of_ne_nil (splitLines_ne_nil s)
      rw [e] at ih ⊢
      simp only [List.length_cons] at ih ⊢
      rw [List.count_cons_of_ne hc, ih]

namespace Internal

namespace Line

theorem results_append (o : ReadOptions) : ∀ (k : Nat) (ls ms : List (List UInt8)),
    results o k (ls ++ ms) = results o k ls ++ results o (k + ls.length) ms
  | k, [], ms => by simp [results]
  | k, l :: ls, ms => by
    rw [List.cons_append, results, results, results_append o (k + 1) ls ms, List.append_assoc, List.length_cons,
      show k + 1 + ls.length = k + (ls.length + 1) by omega]

/-- An empty line gives nothing. -/
theorem result?_nil (o : ReadOptions) (k : Nat) : result? o k ⟨#[]⟩ = none := by
  have hb : ∀ i, blankFrom ⟨#[]⟩ i = true := fun i => by
    rw [blankFrom, dite_eq_right (show ¬ i < (⟨#[]⟩ : ByteArray).size from Nat.not_lt_zero i)]
  have ht : ∀ (o' : ReadOptions) (m : Nat), m = 0 → (Reading.tooLong? o' m).isNone = true := by
    intro o' m h; subst h; unfold Reading.tooLong?; split
    · next n _ => simp
    · rfl
  unfold result? skipped
  simp only [hb, Bool.and_true]
  rw [ht _ _ (by show 0 - _ = 0; omega)]
  rfl

theorem results_nil (o : ReadOptions) (k : Nat) : results o k [[]] = [] := by
  simp [results, result?_nil]

/-- **A text can be cut after 0x0A**: the lines of the second part are those of the whole that follow, numbered on. -/
theorem results_cut (o : ReadOptions) (k : Nat) (x r : List UInt8) :
    results o k (splitLines (x ++ 0x0A :: r)) =
      results o k (splitLines (x ++ [0x0A])) ++ results o (k + (x ++ [0x0A]).count 0x0A) (splitLines r) := by
  rw [splitLines_newline, splitLines_newline, results_append, results_append, length_splitLines, show splitLines [] = [[]] from rfl,
    results_nil, List.append_nil, List.count_append]
  simp

end Line

theorem take_drop_split {a : ByteArray} {i e : Nat} (hi : i ≤ a.size) (h : lineEnd a i < e) (he : e ≤ a.size) :
    (a.data.toList.drop i).take (e - i) =
      (a.data.toList.drop i).take (lineEnd a i - i) ++ 0x0A :: (a.data.toList.drop (lineEnd a i + 1)).take (e - (lineEnd a i + 1)) := by
  obtain ⟨-, h2, -⟩ := lineEnd_spec hi
  have hl := le_lineEnd a i
  have hd := h2 (by omega)
  have hT : ((a.data.toList.drop i).take (lineEnd a i - i)).length = lineEnd a i - i := by simp; omega
  generalize (a.data.toList.drop i).take (lineEnd a i - i) = T at hd hT ⊢
  rw [hd, List.take_append, List.take_of_length_le (by omega), hT,
    show e - i - (lineEnd a i - i) = (e - (lineEnd a i + 1)) + 1 by omega, List.take_succ_cons]

theorem take_drop_none {a : ByteArray} {i e : Nat} (hi : i ≤ a.size) (h : e ≤ lineEnd a i) :
    0x0A ∉ (a.data.toList.drop i).take (e - i) := by
  obtain ⟨h1, -, -⟩ := lineEnd_spec hi
  have : (a.data.toList.drop i).take (e - i) = ((a.data.toList.drop i).take (lineEnd a i - i)).take (e - i) := by
    rw [List.take_take]; congr 1; omega
  rw [this]
  exact fun h' => h1 (List.mem_of_mem_take h')

theorem readRange_eq {β : Type} (f : Nat → Except ParseError Doc → β) (o : ReadOptions) {a : ByteArray} {e : Nat}
    (he : e ≤ a.size) (i k : Nat) (out : Array β) :
    (readRange f o a e i k out).toList =
      out.toList ++ (Line.results o k (splitLines ((a.data.toList.drop i).take (e - i)))).map (fun p => f p.1 p.2) := by
  have e0 : (.empty : ByteArray) = Line.kept o [] := by unfold Line.kept; split <;> rfl
  fun_induction readRange f o a e i k out with
  | case1 i k out h j _ out' ih =>
    rw [ih]
    have hi : i ≤ a.size := by omega
    have hr : Line.result? o k (Line.extend o .empty a i j) = Line.result? o k ⟨((a.data.toList.drop i).take (j - i)).toArray⟩ := by
      rw [e0, Line.extend_kept, Line.result?_kept, List.nil_append]
    have ho : out'.toList = out.toList ++ ((Line.result? o k ⟨((a.data.toList.drop i).take (j - i)).toArray⟩).toList.map
        fun p => f p.1 p.2) := by
      simp only [out', hr]
      split <;> simp_all
    rw [ho, List.append_assoc]
    congr 1
    by_cases hl : lineEnd a i < e
    · have hj : j = lineEnd a i := Nat.min_eq_left (Nat.le_of_lt hl)
      rw [hj] at ho ⊢
      rw [take_drop_split hi hl he, splitLines_append (lineEnd_spec hi).1, Line.results, List.map_append]
    · have hj : j = e := Nat.min_eq_right (by omega)
      rw [hj, splitLines_single (take_drop_none hi (by omega)), Line.results, Line.results, List.append_nil,
        show e - (e + 1) = 0 by omega, List.take_zero, show splitLines [] = [[]] from rfl, Line.results_nil, List.map_nil,
        List.append_nil]
  | case2 i k out h =>
    rw [show e - i = 0 by omega, List.take_zero, show splitLines [] = [[]] from rfl, Line.results_nil]
    simp

theorem newlines_eq {a : ByteArray} {e : Nat} (he : e ≤ a.size) (i n : Nat) :
    newlines a e i n = n + ((a.data.toList.drop i).take (e - i)).count 0x0A := by
  fun_induction newlines a e i n with
  | case1 i n h j hj _ ih =>
    have hjd : j = lineEnd a i := rfl
    rw [hjd] at hj ih
    rw [ih, take_drop_split (by omega) hj he, List.count_append, List.count_cons_self,
      List.count_eq_zero.2 (lineEnd_spec (show i ≤ a.size by omega)).1]
    omega
  | case2 i n h j hj =>
    have hjd : j = lineEnd a i := rfl
    rw [hjd] at hj
    rw [List.count_eq_zero.2 (take_drop_none (show i ≤ a.size by omega) (by omega))]; rfl
  | case3 i n h =>
    rw [show e - i = 0 by omega, List.take_zero]; rfl

theorem cuts_ne_nil (a : ByteArray) (step i : Nat) : cuts a step i ≠ [] := by
  rw [cuts]; split
  · split <;> exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _

theorem copyOptions_eq (o : ReadOptions) : copyOptions o = o := by
  rcases o with ⟨r, l, ⟨b, d, g, n⟩, s, z⟩
  cases b <;> cases d <;> cases g <;> cases n <;> cases z <;> rfl

theorem readTasks_last {β : Type} (f : Nat → Except ParseError Doc → β) (o : ReadOptions) (a : ByteArray) (i k : Nat)
    (out : Array β) :
    ((readTasks f o a [(i, a.size)] ([(i, a.size)].dropLast.map fun (p : Nat × Nat) => newlines a p.2 p.1 0) k).foldl
      (fun (out : Array β) (t : Task (Array β)) => out ++ t.get) out).toList =
      out.toList ++ (Line.results o k (splitLines (a.data.toList.drop i))).map (fun p => f p.1 p.2) := by
  simp only [List.dropLast_singleton, List.map_nil, readTasks, List.foldl_cons, List.foldl_nil, Array.toList_append]
  show out.toList ++ (readRange f (copyOptions o) a a.size i k #[]).toList = _
  rw [copyOptions_eq, readRange_eq f o (Nat.le_refl _), List.take_of_length_le (by simp)]
  simp

theorem readTasks_eq {β : Type} (f : Nat → Except ParseError Doc → β) (o : ReadOptions) (a : ByteArray) (step : Nat) (i k : Nat)
    (out : Array β) :
    ((readTasks f o a (cuts a step i) ((cuts a step i).dropLast.map fun (p : Nat × Nat) => newlines a p.2 p.1 0) k).foldl
      (fun (out : Array β) (t : Task (Array β)) => out ++ t.get) out).toList =
      out.toList ++ (Line.results o k (splitLines (a.data.toList.drop i))).map (fun p => f p.1 p.2) := by
  fun_induction cuts a step i generalizing k out with
  | case1 i h h' _ ih =>
    rw [List.dropLast_cons_of_ne_nil (cuts_ne_nil a step _), List.map_cons, readTasks, List.foldl_cons, ih]
    show (out ++ readRange f (copyOptions o) a _ i k #[]).toList ++ _ = _
    rw [copyOptions_eq]
    obtain ⟨-, h2, -⟩ := lineEnd_spec (show i + (step - 1) ≤ a.size by omega)
    have hL := le_lineEnd a (i + (step - 1))
    have hd0 : a.data.toList.drop i = (a.data.toList.drop i).take (step - 1) ++ a.data.toList.drop (i + (step - 1)) := by
      rw [← List.drop_drop, List.take_append_drop]
    have hX : ((a.data.toList.drop i).take (step - 1) ++
        (a.data.toList.drop (i + (step - 1))).take (lineEnd a (i + (step - 1)) - (i + (step - 1)))).length = lineEnd a (i + (step - 1)) - i := by
      simp; omega
    have hd : a.data.toList.drop i = ((a.data.toList.drop i).take (step - 1) ++
        (a.data.toList.drop (i + (step - 1))).take (lineEnd a (i + (step - 1)) - (i + (step - 1)))) ++
          0x0A :: a.data.toList.drop (lineEnd a (i + (step - 1)) + 1) := by
      rw [List.append_assoc, ← h2 (by omega)]; exact hd0
    generalize ((a.data.toList.drop i).take (step - 1) ++
        (a.data.toList.drop (i + (step - 1))).take (lineEnd a (i + (step - 1)) - (i + (step - 1)))) = X at hd hX
    have hs : (a.data.toList.drop i).take (lineEnd a (i + (step - 1)) + 1 - i) = X ++ [0x0A] := by
      rw [hd, List.take_append, List.take_of_length_le (by omega), hX,
        show lineEnd a (i + (step - 1)) + 1 - i - (lineEnd a (i + (step - 1)) - i) = 1 by omega]
      rfl
    dsimp only
    rw [Array.toList_append, readRange_eq f o (Nat.le_of_lt h'), newlines_eq (Nat.le_of_lt h'), hs, hd,
      Line.results_cut o k X (a.data.toList.drop (lineEnd a (i + (step - 1)) + 1)),
      List.map_append]
    simp
  | case2 i h h' => exact readTasks_last f o a i k out
  | case3 i h => exact readTasks_last f o a i k out

end Internal

/-- **Several tasks give what one gives**: `readParallel` gives for each line what `read` gives, in the same order, with `f` applied. -/
theorem LineReader.readParallel_eq {β : Type} (a : ByteArray) (f : Nat → Except ParseError Doc → β) (o : ReadOptions)
    (tasks : Nat) : readParallel a f o tasks = (read [a] o).map fun r => f r.1 r.2 := by
  apply Array.toList_inj.1
  rw [Array.toList_map, read_eq, join_data, List.flatMap_singleton]
  unfold readParallel
  simp only
  split
  · rw [readRange_eq f o (Nat.le_refl _), List.take_of_length_le (by simp)]
    simp
  · rw [List.map_map]
    exact readTasks_eq f o a _ 0 1 #[]

/-- Reading typed data is parsing, and then decoding. -/
theorem fromBytes?_decode {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} :
    fromBytes? α a o = match Doc.parseBytes a o with
      | .error e => .error (.parse e)
      | .ok d => match Doc.decode? d α with | .ok x => .ok x | .error e => .error (.decode e) := by
  unfold fromBytes? Doc.decode? Doc.Node.decode?
  cases Doc.parseBytes a o with
  | error e => rfl
  | ok d => simp only; cases FromJson.read (α := α) d.root <;> rfl

end JsonLib
