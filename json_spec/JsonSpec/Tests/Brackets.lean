/-
# Texts of many brackets

Three files of the corpus consist of one short pattern, repeated five hundred, fifty thousand or a hundred thousand
times. What the suite asks about each of them is proved here by induction, for every number of repetitions, instead of
by evaluating the checker on the file:

* `isJsonBytes_nested`, `strictBytes_nested`: `[[…[]…]]` is a JSON text, at every depth, and has a value in
  the strict reading;
* `not_isJsonBytes_openArrays`: `[[[…` is none;
* `not_isJsonBytes_openArrayObjects`: `[{"":[{"":…`, followed by whitespace, is none.

`Corpus.lean` applies them to the files.
-/
module

public import JsonSpec.Proofs.Bytes

@[expose] public section

namespace JsonSpec.Tests

/-! ## Arrays in arrays -/

/-- The value `[[…[]…]]` of `n + 1` arrays, each in the next. -/
def nested : Nat → Value
  | 0 => .array []
  | n + 1 => .array [nested n]

/-- The text of `nested n`: first all the opening brackets, then all the closing ones. -/
def nestedText (n : Nat) : List Char := List.replicate (n + 1) '[' ++ List.replicate (n + 1) ']'

theorem nestedText_succ (n : Nat) : nestedText (n + 1) = ['['] ++ nestedText n ++ [']'] := by
  rw [nestedText, nestedText, List.replicate_succ, List.replicate_succ' (n := n + 1)]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem valueText_nested : ∀ n, ValueText .none (nestedText n) (nested n).content
  | 0 => .array (.empty (.of_char '[') (.of_char ']'))
  | n + 1 => nestedText_succ n ▸
    .array (.elements (.of_char '[') (.single (valueText_nested n)) (.of_char ']'))

theorem namesDistinct_nested : ∀ n, (nested n).NamesDistinct
  | 0 => .array (fun _ h => nomatch h)
  | n + 1 => .array (List.forall_mem_singleton.mpr (namesDistinct_nested n))

theorem strictText_nested (n : Nat) : StrictText (nestedText n) (nested n) :=
  strictText_iff.mpr
    ⟨jsonText_iff.mpr ⟨[], _, [], .nil, .nil, (List.append_nil _).symm, valueText_nested n⟩, namesDistinct_nested n⟩

theorem utf8String_nestedText (n : Nat) :
    utf8String (nestedText n) = List.replicate (n + 1) 0x5B ++ List.replicate (n + 1) 0x5D := by
  simp [nestedText, utf8String, List.flatMap_replicate, utf8]

/-- Nested arrays have a value in the strict reading, at every depth. -/
theorem strictBytes_nested (n : Nat) :
    StrictBytes (List.replicate (n + 1) 0x5B ++ List.replicate (n + 1) 0x5D) (nested n) :=
  utf8String_nestedText n ▸ hasValueBytes_utf8String.mpr (strictText_nested n)

/-- Nested arrays are a JSON text, at every depth. -/
theorem isJsonBytes_nested (n : Nat) :
    IsJsonBytes (List.replicate (n + 1) 0x5B ++ List.replicate (n + 1) 0x5D) :=
  (strictBytes_nested n).isJsonBytes

/-- The same for bytes that are written out, if they are those of nested arrays. -/
theorem isJsonBytes_of_eq_nested (n : Nat) {bs : List UInt8}
    (h : bs = List.replicate (n + 1) 0x5B ++ List.replicate (n + 1) 0x5D) : IsJsonBytes bs :=
  h ▸ isJsonBytes_nested n

theorem exists_strictBytes_of_eq_nested (n : Nat) {bs : List UInt8}
    (h : bs = List.replicate (n + 1) 0x5B ++ List.replicate (n + 1) 0x5D) : ∃ v, StrictBytes bs v :=
  ⟨nested n, h ▸ strictBytes_nested n⟩

/-! ## Brackets that are never closed -/

/-- What the checker refuses, with any fuel, is not a JSON text. -/
theorem not_isJsonText_of_checkValue {cs : List Char} (h : ∀ fuel, checkValue .none fuel cs = none) :
    ¬ IsJsonText cs := by
  rw [← isSome_check_iff, check, h]
  exact Bool.false_ne_true

/-- After `[`, the checker refuses what it refuses as a value, unless `]` follows. (`simp` finds the unnamed
hypothesis where it has to exclude `]`.) -/
theorem checkValue_openArray {cs : List Char} (_ : ∀ cs', skipWs cs ≠ ']' :: cs')
    (h : ∀ fuel, checkValue .none fuel cs = none) : ∀ fuel, checkValue .none fuel ('[' :: cs) = none
  | 0 => rfl
  | 1 => by simp [checkValue_succ_array, checkElements]
  | fuel + 2 => by simp [checkValue_succ_array, checkElements, checkValue_skipWs, h]

/-- After `{"":`, the checker refuses what it refuses as a value. -/
theorem checkValue_openMember {cs : List Char} (h : ∀ fuel, checkValue .none fuel cs = none) :
    ∀ fuel, checkValue .none fuel ('{' :: '"' :: '"' :: ':' :: cs) = none
  | 0 => rfl
  | 1 => rfl
  | fuel + 2 => by simp [checkValue_succ_object, checkMembers, checkString, skipWs, IsWs, h]

theorem checkValue_openArrays : ∀ n fuel, checkValue .none fuel (List.replicate n '[') = none
  | _, 0 => rfl
  | 0, _ + 1 => rfl
  | 1, fuel => checkValue_openArray (fun _ h => by cases h) (checkValue_openArrays 0) fuel
  | n + 2, fuel => checkValue_openArray (fun _ h => by cases h) (checkValue_openArrays (n + 1)) fuel

/-- Opening brackets alone are not a JSON text, however many there are. -/
theorem not_isJsonBytes_openArrays (n : Nat) : ¬ IsJsonBytes (List.replicate n 0x5B) := by
  have e : utf8String (List.replicate n '[') = List.replicate n 0x5B := by
    simp [utf8String, List.flatMap_replicate, utf8]
  rw [← e, isJsonBytes_utf8String]
  exact not_isJsonText_of_checkValue (checkValue_openArrays n)

/-- `[{"":` -/
def openArrayObject : List Char := ['[', '{', '"', '"', ':']

theorem checkValue_openArrayObjects {w : List Char} (hw : Ws w) :
    ∀ n fuel, checkValue .none fuel ((List.replicate n openArrayObject).flatten ++ w) = none
  | _, 0 => rfl
  | 0, _ + 1 => by
    rw [← checkValue_skipWs]
    change checkValue .none _ (skipWs w) = none
    rw [skipWs_of_ws hw]
    rfl
  | n + 1, fuel =>
    checkValue_openArray (fun _ h => by cases h) (checkValue_openMember (checkValue_openArrayObjects hw n)) fuel

/-- `[{"":[{"":…` is not a JSON text, however often the pattern is repeated and whatever whitespace follows. -/
theorem not_isJsonText_openArrayObjects (n : Nat) {w : List Char} (hw : Ws w) :
    ¬ IsJsonText ((List.replicate n openArrayObject).flatten ++ w) :=
  not_isJsonText_of_checkValue (checkValue_openArrayObjects hw n)

/-- The same in bytes, with a line end after the pattern. -/
theorem not_isJsonBytes_openArrayObjects (n : Nat) :
    ¬ IsJsonBytes ((List.replicate n [0x5B, 0x7B, 0x22, 0x22, 0x3A]).flatten ++ [0x0A]) := by
  have e : utf8String ((List.replicate n openArrayObject).flatten ++ ['\n']) =
      (List.replicate n [0x5B, 0x7B, 0x22, 0x22, 0x3A]).flatten ++ [0x0A] := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg ([0x5B, 0x7B, 0x22, 0x22, 0x3A] ++ ·) ih
  rw [← e, isJsonBytes_utf8String]
  exact not_isJsonText_openArrayObjects n (by decide)

end JsonSpec.Tests
