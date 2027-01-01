/-
# Where `write` puts whitespace

`Json.layoutText` is a model of the text that `write` gives, character by character, written to be read: where the line
breaks and spaces stand for each layout. It is a definition that a reader of the guarantees has to trust, so it uses only the
options and the texts of strings and numbers (`stringText`, `numberText`). `Json.text_layout`: it is the text `Json.text`
with the whitespace of the layout, so `write` gives it (`Json.write_layout`).
-/
module

public import JsonLibVerif.WriteValid

public section

namespace JsonLib

open JsonSpec Internal

/-- The whitespace before an element or member at depth `d` (after `[`, `{` or a comma), and before the closing bracket of an
array or object at depth `d`. In the compact layout none. With `indent w` a line break and then `w` spaces for each level of
depth. -/
@[expose] def Layout.gap : Layout → Nat → List Char
  | .compact, _ => []
  | .indent w, d => '\n' :: List.replicate (d * w) ' '

/-- What follows the colon of a member: nothing in the compact layout, and one space in the indented one. -/
@[expose] def Layout.afterColon : Layout → List Char
  | .compact => []
  | .indent _ => [' ']

mutual
/-- **The text of a tree at depth `d`** in the layout `l`; with `ascii` the characters from U+0080 on are written as `\u`
escapes, and numbers in plain digits with at most `zeros` zeros at their end (`numberText`, the option `plainZeros`). The tree that is written is at depth 0, and the elements and members of an array or object at depth `d` are at
depth `d + 1`. Strings and names are written by `stringText`, numbers by `numberText`. -/
@[expose] def Json.layoutText (l : Layout) (ascii : Bool) (zeros : Option Nat) (d : Nat) : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .number n c x h => numberText ⟨n, c, x, h⟩ false zeros
  | .str s => stringText ascii s
  | .arr ⟨vs⟩ => Json.arrayText l ascii zeros d vs
  | .obj ns ⟨vs⟩ => Json.objectText l ascii zeros d ns.keys.toList vs

/-- An array at depth `d`: `[]` if it is empty. Otherwise `[`, the gap of depth `d + 1` and the first element, then for each
further element a comma, the gap and the element, and at the end the gap of depth `d` and `]`. -/
@[expose] def Json.arrayText (l : Layout) (ascii : Bool) (zeros : Option Nat) (d : Nat) : List Json → List Char
  | [] => ['[', ']']
  | v :: vs =>
    '[' :: l.gap (d + 1) ++ Json.layoutText l ascii zeros (d + 1) v ++ Json.elementsRest l ascii zeros (d + 1) vs ++ l.gap d ++
      [']']

/-- The elements after the first, at depth `d`: each after a comma and the gap. -/
@[expose] def Json.elementsRest (l : Layout) (ascii : Bool) (zeros : Option Nat) (d : Nat) : List Json → List Char
  | [] => []
  | v :: vs => ',' :: l.gap d ++ Json.layoutText l ascii zeros d v ++ Json.elementsRest l ascii zeros d vs

/-- An object at depth `d`, with the names `ks` and the values `vs`, in pairs: as an array, with the members in place of the
elements. A member is its name, `:`, `afterColon` and its value. If there are more names than values or the other way
round, the surplus is not written. -/
@[expose] def Json.objectText (l : Layout) (ascii : Bool) (zeros : Option Nat) (d : Nat) : List String → List Json → List Char
  | k :: ks, v :: vs =>
    '{' :: l.gap (d + 1) ++ stringText ascii k ++ ':' :: l.afterColon ++ Json.layoutText l ascii zeros (d + 1) v ++
      Json.membersRest l ascii zeros (d + 1) ks vs ++ l.gap d ++ ['}']
  | _, _ => ['{', '}']

/-- The members after the first, at depth `d`: each after a comma and the gap. -/
@[expose] def Json.membersRest (l : Layout) (ascii : Bool) (zeros : Option Nat) (d : Nat) : List String → List Json → List Char
  | k :: ks, v :: vs =>
    ',' :: l.gap d ++ stringText ascii k ++ ':' :: l.afterColon ++ Json.layoutText l ascii zeros d v ++
      Json.membersRest l ascii zeros d ks vs
  | _, _ => []
end

/-! ## The model is the text of the writer -/

theorem Layout.gap_space (l : Layout) (d : Nat) :
    ((Layout.space l).first d).toList = l.gap d ∧ ((Layout.space l).next d).toList = l.gap d ∧
      ((Layout.space l).last d).toList = l.gap d := by
  cases l with
  | compact => exact ⟨rfl, rfl, rfl⟩
  | indent w =>
    have : (lineAt (d * w)).toList = (Layout.indent w).gap d := by rw [lineAt, pushMany_toList]; rfl
    exact ⟨this, this, this⟩

theorem Layout.colon_space (l : Layout) : (Layout.space l).colon.toList = l.afterColon := by
  cases l <;> rfl

theorem Layout.js_space (l : Layout) : (Layout.space l).js = false := by
  cases l <;> rfl

variable (l : Layout) (ascii : Bool) (zeros : Option Nat)

mutual
theorem Json.text_layout (d : Nat) :
    ∀ j : Json, j.text { Layout.space l with zeros } ascii d = j.layoutText l ascii zeros d
  | .null => rfl
  | .bool true => rfl
  | .bool false => rfl
  | .number n c x h => by rw [Json.text, Json.layoutText, show ({ Layout.space l with zeros } : Space).js = false from Layout.js_space l]
  | .str s => rfl
  | .arr ⟨vs⟩ => by rw [Json.text, Json.layoutText]; exact Json.elementsText_layout d vs
  | .obj ns ⟨vs⟩ => by rw [Json.text, Json.layoutText]; exact Json.membersText_layout d ns.keys.toList vs

theorem Json.elementsText_layout (d : Nat) :
    ∀ vs : List Json,
      '[' :: Json.elementsText { Layout.space l with zeros } ascii (d + 1) true vs = Json.arrayText l ascii zeros d vs
  | [] => rfl
  | v :: vs => by
    rw [Json.elementsText, Json.text_layout (d + 1) v, Json.elementsText_rest (d + 1) vs, Json.arrayText]
    simp [Space.before, (Layout.gap_space l _).1]

theorem Json.elementsText_rest (d : Nat) : ∀ vs : List Json,
    Json.elementsText { Layout.space l with zeros } ascii d false vs =
      Json.elementsRest l ascii zeros d vs ++ l.gap (d - 1) ++ [']']
  | [] => by simp [Json.elementsText, Json.elementsRest, Space.closing, (Layout.gap_space l _).2.2]
  | v :: vs => by
    rw [Json.elementsText, Json.text_layout d v, Json.elementsText_rest d vs, Json.elementsRest]
    simp [Space.before, (Layout.gap_space l _).2.1]

theorem Json.membersText_layout (d : Nat) : ∀ (ks : List String) (vs : List Json),
    '{' :: Json.membersText { Layout.space l with zeros } ascii (d + 1) true ks vs = Json.objectText l ascii zeros d ks vs
  | _, [] => by cases ‹List String› <;> rfl
  | [], _ :: _ => rfl
  | k :: ks, v :: vs => by
    rw [Json.membersText, Json.text_layout (d + 1) v, Json.membersText_rest (d + 1) ks vs, Json.objectText]
    simp [Space.before, (Layout.gap_space l _).1, Layout.colon_space]

theorem Json.membersText_rest (d : Nat) : ∀ (ks : List String) (vs : List Json),
    Json.membersText { Layout.space l with zeros } ascii d false ks vs =
      Json.membersRest l ascii zeros d ks vs ++ l.gap (d - 1) ++ ['}']
  | ks, [] => by
    cases ks <;> simp [Json.membersText, Json.membersRest, Space.closing, (Layout.gap_space l _).2.2]
  | [], _ :: _ => by simp [Json.membersText, Json.membersRest, Space.closing, (Layout.gap_space l _).2.2]
  | k :: ks, v :: vs => by
    rw [Json.membersText, Json.text_layout d v, Json.membersText_rest d ks vs, Json.membersRest]
    simp [Space.before, (Layout.gap_space l _).2.1, Layout.colon_space]
end

/-- **What `write` gives is the text of the model**, for every tree and all options. -/
theorem Json.write_layout (j : Json) (o : WriteOptions) :
    (j.write o).toList = j.layoutText o.layout o.asciiOnly o.plainZeros 0 := by
  rw [write_toList, ← Json.text_layout]; rfl

end JsonLib
