/-
# Writing

The text is strict JSON for every tree and all options: no name is repeated in an object, no surrogate stands
alone, and numbers are written exactly. A document has no writer; `Doc.Node.toJson` gives its tree.
-/
module

public import JsonLib.Internal.Write
public import JsonLib.Internal.Runs
public import JsonLib.Options
import all Init.System.ST
import JsonLib.Internal.CRoutine
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

/-- A new line, `n` spaces further to the right than the first. -/
def Internal.lineAt (n : Nat) : String := pushMany ' ' n "\n"

namespace Internal

set_option linter.missingDocs false

theorem pushMany_append (c : Char) : ∀ (n : Nat) (out : String), pushMany c n out = out ++ pushMany c n ""
  | 0, out => by simp [pushMany]
  | n + 1, out => by
    rw [pushMany, pushMany, pushMany_append c n (out.push c), pushMany_append c n ("".push c)]
    simp only [String.push_eq_append, String.append_assoc, String.empty_append]

theorem pushMany_add (c : Char) : ∀ (m n : Nat) (out : String), pushMany c (m + n) out = pushMany c n (pushMany c m out)
  | 0, n, out => by rw [Nat.zero_add]; rfl
  | m + 1, n, out => by rw [Nat.succ_add]; exact pushMany_add c m n (out.push c)

/-- Append `n` spaces, 32 at a time. -/
def pushSpaces (n : Nat) (out : String) : String :=
  if n < 32 then pushMany ' ' n out else pushSpaces (n - 32) (out ++ pushMany ' ' 32 "")

theorem pushSpaces_eq (n : Nat) (out : String) : pushSpaces n out = pushMany ' ' n out := by
  fun_induction pushSpaces n out with
  | case1 => rfl
  | case2 n out h ih => rw [ih, ← pushMany_append, ← pushMany_add]; congr 1; omega

/-- The new lines with less than 65 spaces. -/
def lines : Array String := Array.ofFn (n := 65) fun i => lineAt i

/-- `lineAt` in the compiled program: with a table. -/
def lineAtFast (n : Nat) : String :=
  if h : n < 65 then lines[n]'(by simpa [lines] using h) else pushSpaces n "\n"

@[csimp] theorem lineAt_fast : @lineAt = @lineAtFast := by
  funext n
  unfold lineAtFast
  split
  · simp [lines]
  · rw [pushSpaces_eq]; rfl

end Internal

/-- The whitespace of a layout. -/
def Internal.Layout.space : Layout → Internal.Space
  | .compact => ⟨fun _ => "", fun _ => "", fun _ => "", "", false, some 5000⟩
  | .indent w =>
    let line (depth : Nat) : String := Internal.lineAt (depth * w)
    ⟨line, line, line, " ", false, some 5000⟩

/-- The whitespace of the layout of the options, and their rule for numbers. -/
def Internal.WriteOptions.space (o : WriteOptions) : Internal.Space := { Internal.Layout.space o.layout with zeros := o.plainZeros }

theorem Internal.plain_options_space {o : WriteOptions} (h : (o.layout matches .compact) = true) :
    (Internal.WriteOptions.space o).IsPlain := by
  obtain ⟨l, _, _⟩ := o
  cases l with
  | compact => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
  | indent w => simp at h

theorem Internal.plain_space {l : Layout} (h : (l matches .compact) = true) : (Internal.Layout.space l).IsPlain := by
  cases l with
  | compact => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
  | indent w => simp at h

/-- Core has no instance. -/
theorem Internal.lawfulIO : LawfulMonad IO :=
  .mk' _ (id_map := fun x => funext fun s => by show EST.bind _ _ s = _; unfold EST.bind; cases x s <;> rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun x _ _ => funext fun s => by
      show EST.bind (EST.bind _ _) _ s = EST.bind _ _ s; simp only [EST.bind]; cases x s <;> rfl)

/-- The writer with runs of scalars writes what `writeValue` writes in the compact layout. -/
theorem Internal.writePlainValue_eq (ascii : Bool) (j : Json) (out : String) :
    Internal.writePlainValue ascii j out = Id.run (Internal.writeValue pure (Internal.Layout.space .compact) ascii j out) := by
  have hs : Internal.Layout.space .compact = Internal.plainSpace := rfl
  have hp : true = true → Internal.plainSpace.IsPlain := fun _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩
  rw [hs, ← Internal.writeValueFast_eq (flush := pure) hp]
  unfold Internal.writePlainValue Internal.writeValueFast
  cases j with
  | arr es => exact Internal.writePlain_eq _ (Nat.le_refl _)
  | obj ns vs => exact Internal.writePlain_eq _ (Nat.le_refl _)
  | _ => rfl

namespace Json

/-- The text of a tree. -/
def write (j : Json) (o : WriteOptions := {}) : String :=
  Id.run (Internal.writeValue pure (Internal.WriteOptions.space o) o.asciiOnly j "")

/-- Append the compact text of a tree. -/
def appendTo (j : Json) (out : String) : String :=
  Id.run (Internal.writeValue pure (Internal.Layout.space Layout.compact) false j out)

/-! What the compiled program runs: `writeFast`, `appendToFast`, `writeToFast`. -/

/-- What the compiled program runs for `Json.write`. -/
def _root_.JsonLib.Internal.Json.writeFast (j : @& Json) (o : WriteOptions := {}) : String :=
  Id.run (Internal.writeValueFast pure (Internal.WriteOptions.space o) (o.layout matches .compact) o.asciiOnly j "")
@[json_internal, csimp] theorem write_fast : @write = @Internal.Json.writeFast := by
  funext j o; exact (congrArg Id.run (Internal.writeValueFast_eq (fun h => Internal.plain_options_space h) j "")).symm

/-- What the compiled program runs for `Json.appendTo`. -/
def _root_.JsonLib.Internal.Json.appendToFast (j : @& Json) (out : String) : String :=
  Id.run (Internal.writeValueFast pure (Internal.Layout.space Layout.compact) true false j out)
@[json_internal, csimp] theorem appendTo_fast : @appendTo = @Internal.Json.appendToFast := by
  funext j out; exact (congrArg Id.run (Internal.writeValueFast_eq (fun _ => Internal.plain_space rfl) j out)).symm

/-- What the compiled program runs in the fast mode for `Json.write`: in the compact layout, runs of scalars are written
by one call (`Internal.writePlainValue`). -/
def _root_.JsonLib.Internal.Json.writeRuns (j : @& Json) (o : WriteOptions := {}) : String :=
  if o.layout matches .compact && o.plainZeros == some 5000 then Internal.writePlainValue o.asciiOnly j ""
  else Internal.Json.writeFast j o

/-- What the compiled program runs in the fast mode for `Json.appendTo`. -/
def _root_.JsonLib.Internal.Json.appendToRuns (j : @& Json) (out : String) : String := Internal.writePlainValue false j out

-- In the fast mode, these take the place of `write_fast` and `appendTo_fast`.
c_routine @[json_internal, csimp] theorem write_runs : @write = @Internal.Json.writeRuns := by
  funext j o
  obtain ⟨l, ascii, zeros⟩ := o
  unfold Internal.Json.writeRuns
  cases l with
  | indent w => simp only [Bool.false_and, Bool.false_eq_true, ite_false]; rw [write_fast]
  | compact =>
    by_cases hz : zeros = some 5000
    · subst hz
      simp only [beq_self_eq_true, Bool.and_self, ite_true]
      rw [Internal.writePlainValue_eq]; rfl
    · have : (zeros == some 5000) = false := by simpa using hz
      simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]; rw [write_fast]

c_routine @[json_internal, csimp] theorem appendTo_runs : @appendTo = @Internal.Json.appendToRuns := by
  funext j out; unfold Internal.Json.appendToRuns; rw [Internal.writePlainValue_eq]; rfl

/-- The text of a tree in UTF-8. -/
def writeBytes (j : Json) (o : WriteOptions := {}) : ByteArray := (j.write o).toUTF8

/-- Write a tree to a stream, in pieces of a little more than 64 KB; a longer string is one piece. -/
def writeTo (h : IO.FS.Stream) (j : Json) (o : WriteOptions := {}) : IO Unit := do
  let flush (out : String) : IO String :=
    if 65536 < out.utf8ByteSize then do h.putStr out; return "" else return out
  h.putStr (← Internal.writeValue flush (Internal.WriteOptions.space o) o.asciiOnly j "")

/-- What the compiled program runs for `Json.writeTo`. -/
def _root_.JsonLib.Internal.Json.writeToFast (h : IO.FS.Stream) (j : @& Json) (o : WriteOptions := {}) : IO Unit := do
  let flush (out : String) : IO String :=
    if 65536 < out.utf8ByteSize then do h.putStr out; return "" else return out
  h.putStr (← Internal.writeValueFast flush (Internal.WriteOptions.space o) (o.layout matches .compact) o.asciiOnly j "")

@[json_internal, csimp] theorem writeTo_fast : @writeTo = @Internal.Json.writeToFast := by
  have := Internal.lawfulIO
  funext h j o; exact (congrArg (· >>= h.putStr) (Internal.writeValueFast_eq (fun h => Internal.plain_options_space h) j "")).symm

instance : ToString Json := ⟨fun j => j.write⟩

end Json

end JsonLib
