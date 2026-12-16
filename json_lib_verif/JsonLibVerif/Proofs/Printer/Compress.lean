/-
# The compressed printer `compress` computes the structural reference printer `toText`

The compressed printer of the implementation, `JsonLib.Json.compress`, is not written by
recursion on the datum: it is an iterative machine driving a work list. Its loop `compress.go`
holds an accumulator string and a `CompressWorkItemQueue`, three arrays used as stacks, the
kinds of the pending work items, the pending values and the pending object keys, and at each
step pops the topmost kind and does what it prescribes: emit a value, emit a bracket, emit a
comma or unfold an array or an object into further work items. The datum is printed once the
stacks are empty.

This file defines the obvious structural printer `JsonLib.Json.toText` and proves that `compress`
computes it (`compress_eq_toText`). The proof interprets a work-list state as a list of
abstract work items (`WorkItem`, read from the top of the stacks), gives it the denotation
`renderItems`, the text the machine will still emit from that state, and shows that each step
of the machine preserves the denotation of the accumulator followed by that of the state
(`compress_go_queueOf`). The loop `compress.go` is declared with `partial_fixpoint` and its
result type `String` is given the flat order whose bottom is an arbitrary string, so that
fixpoint induction proves nothing; the theorem is instead proved by strong induction on a
weighted measure of the state, `measure`, unfolding the loop one step at a time with its
unfolding equation `compress.go.eq_1`. The measure counts one per pending item, plus three
times the size of each pending value, plus two more for each item which the machine still has
to turn into a pending value and a possible comma (`arrayElem`, `objectField`). The two
branches of the loop that handle an `arrayElem` or `objectField` item on an otherwise empty
stack cannot arise from a datum, but they need no separate invariant: the machine's behaviour
there agrees with the denotation as well.
-/
module

public import JsonLibVerif.Proofs.Definitions
public import JsonLib.TreeMapWf
public import JsonLib.Parser
public import JsonLib.Printer
-- for the `#guard` checks at the end, which run code at elaboration time
meta import JsonLib.Parser
meta import JsonLib.Printer
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

universe u

namespace JsonLib.Json

/-- The reference printer: the text of a datum written without any white space, numbers
rendered by `JsonLib.JsonNumber.toString` and strings by `JsonLib.Json.renderString`, array
elements and object members separated by single commas, and the members of an object in the
order of `toList` of its tree map, that is, in increasing order of the keys. -/
def toText : JsonLib.Json → String
  | .null => "null"
  | .bool b => toString b
  | .num n => JsonLib.JsonNumber.toString n
  | .str s => JsonLib.Json.renderString s
  | .arr elems => "[" ++ String.intercalate "," (elems.map toText).toList ++ "]"
  | .obj kvs =>
    "{" ++ String.intercalate ","
      (kvs.toList.map fun p => JsonLib.Json.renderString p.1 ++ ":" ++ toText p.2) ++ "}"
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›; omega)

@[simp] theorem toText_null : toText .null = "null" := by simp [toText]
@[simp] theorem toText_bool (b : Bool) : toText (.bool b) = toString b := by simp [toText]
@[simp] theorem toText_num (n : JsonNumber) :
    toText (.num n) = JsonLib.JsonNumber.toString n := by simp [toText]
@[simp] theorem toText_str (s : String) : toText (.str s) = JsonLib.Json.renderString s := by
  simp [toText]
theorem toText_arr (elems : Array JsonLib.Json) :
    toText (.arr elems) = "[" ++ String.intercalate "," (elems.map toText).toList ++ "]" := by
  rw [toText]
theorem toText_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    toText (.obj kvs) =
      "{" ++ String.intercalate ","
        (kvs.toList.map fun p => JsonLib.Json.renderString p.1 ++ ":" ++ toText p.2) ++ "}" := by
  rw [toText]

end JsonLib.Json

namespace Verif

open JsonLib.Json

/-! ## Abstract work items

A state of the machine is described by the list of its pending items, topmost first. Each
item corresponds to one entry of the `kinds` stack together with the entries of the `values`
and `objectFieldKeys` stacks that the machine pops along with it. -/

/-- One pending item of the work list of `compress.go`. -/
inductive WorkItem where
  /-- Print the datum. -/
  | json (j : JsonLib.Json)
  /-- Print the datum as an array element: followed by a comma unless it is the last one. -/
  | arrayElem (j : JsonLib.Json)
  /-- Close an array. -/
  | arrayEnd
  /-- Print the member `k : j` of an object: followed by a comma unless it is the last one. -/
  | objectField (k : String) (j : JsonLib.Json)
  /-- Close an object. -/
  | objectEnd
  /-- Print a comma. -/
  | comma

namespace WorkItem

/-- The entry of the `kinds` stack of an item. -/
def kind : WorkItem → CompressWorkItemKind
  | json _ => .json
  | arrayElem _ => .arrayElem
  | arrayEnd => .arrayEnd
  | objectField _ _ => .objectField
  | objectEnd => .objectEnd
  | comma => .comma

/-- Push an item onto a state, exactly as `compress.go` does. -/
def pushOnto : WorkItem → CompressWorkItemQueue → CompressWorkItemQueue
  | json j, q => q.pushKind .json |>.pushValue j
  | arrayElem j, q => q.pushKind .arrayElem |>.pushValue j
  | arrayEnd, q => q.pushKind .arrayEnd
  | objectField k j, q => q.pushKind .objectField |>.pushObjectFieldKey k |>.pushValue j
  | objectEnd, q => q.pushKind .objectEnd
  | comma, q => q.pushKind .comma

/-- The weight of an item in the measure of a state. -/
noncomputable def weight : WorkItem → Nat
  | json j => 1 + 3 * sizeOf j
  | arrayElem j => 3 + 3 * sizeOf j
  | objectField _ j => 3 + 3 * sizeOf j
  | arrayEnd => 1
  | objectEnd => 1
  | comma => 1

end WorkItem

/-- The state whose stacks hold the given items, the head of the list on top. -/
def queueOf : List WorkItem → CompressWorkItemQueue
  | [] => ⟨#[], #[], #[]⟩
  | it :: items => it.pushOnto (queueOf items)

/-- Whether the next pending item closes an array; the test the machine makes to decide
whether an array element is the last one. -/
def headIsArrayEnd : List WorkItem → Bool
  | .arrayEnd :: _ => true
  | _ => false

/-- Whether the next pending item closes an object. -/
def headIsObjectEnd : List WorkItem → Bool
  | .objectEnd :: _ => true
  | _ => false

/-- The text the machine still emits from a state with the given pending items. -/
def renderItems : List WorkItem → String
  | [] => ""
  | .json j :: items => j.toText ++ renderItems items
  | .arrayElem j :: items =>
    j.toText ++ (if headIsArrayEnd items then "" else ",") ++ renderItems items
  | .arrayEnd :: items => "]" ++ renderItems items
  | .objectField k j :: items =>
    renderString k ++ ":" ++ j.toText ++ (if headIsObjectEnd items then "" else ",")
      ++ renderItems items
  | .objectEnd :: items => "}" ++ renderItems items
  | .comma :: items => "," ++ renderItems items

/-- The measure of a state on which the main induction proceeds. -/
noncomputable def measure (items : List WorkItem) : Nat := (items.map WorkItem.weight).sum

/-! ## The stacks of a state -/

theorem kinds_queueOf_cons (it : WorkItem) (items : List WorkItem) :
    (queueOf (it :: items)).kinds = (queueOf items).kinds.push it.kind := by
  cases it <;> rfl

theorem size_kinds_queueOf_cons (it : WorkItem) (items : List WorkItem) :
    (queueOf (it :: items)).kinds.size = (queueOf items).kinds.size + 1 := by
  rw [kinds_queueOf_cons, Array.size_push]

theorem queueOf_map_arrayElem (L : List JsonLib.Json) (items : List WorkItem) :
    L.foldr (fun e acc => acc.pushKind .arrayElem |>.pushValue e) (queueOf items) =
      queueOf (L.map .arrayElem ++ items) := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.foldr_cons, List.map_cons, List.cons_append, ih]; rfl

theorem queueOf_map_objectField (L : List (String × JsonLib.Json)) (items : List WorkItem) :
    L.foldr (fun p acc => acc.pushKind .objectField |>.pushObjectFieldKey p.1 |>.pushValue p.2)
        (queueOf items) =
      queueOf (L.map (fun p => .objectField p.1 p.2) ++ items) := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.foldr_cons, List.map_cons, List.cons_append, ih]; rfl

/-! ## One step of the machine

Each lemma unfolds `compress.go` once on a state with a given topmost item. -/

theorem go_nil (acc : String) : compress.go acc (queueOf []) = acc := by
  rw [compress.go.eq_1]; rfl

theorem getElem_push_push_eq {α : Type u} (xs : Array α) (a b : α) :
    ((xs.push a).push b)[xs.size + 1]'(by simp) = b := by
  rw [Array.getElem_push]; simp

/-- The simp set that evaluates one step of the machine on a state `queueOf (it :: items)`,
once `compress.go` and the outermost `queueOf` have been unfolded: the definitions of the push
and pop operations, the facts that popping a pushed entry gives it back and leaves the stack as
it was, and the shape of the `kinds` stack of the remaining state, which decides the test the
machine makes for the last element of an array or member of an object. -/
syntax "queue_step" : tactic
macro_rules
  | `(tactic| queue_step) =>
    `(tactic| simp only [WorkItem.pushOnto, CompressWorkItemQueue.pushKind,
        CompressWorkItemQueue.pushValue, CompressWorkItemQueue.pushObjectFieldKey,
        CompressWorkItemQueue.popKind, CompressWorkItemQueue.popValue!,
        CompressWorkItemQueue.popObjectFieldKey!, Array.size_push, Nat.add_one_ne_zero,
        Nat.add_sub_cancel, Array.getElem_push_eq, getElem_push_push_eq, Array.pop_push,
        getElem!_pos, Nat.lt_add_one, dite_false, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
        kinds_queueOf_cons, size_kinds_queueOf_cons, WorkItem.kind, headIsArrayEnd,
        headIsObjectEnd])

theorem go_json_null (acc : String) (items : List WorkItem) :
    compress.go acc (queueOf (.json .null :: items)) =
      compress.go (acc ++ "null") (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

theorem go_json_bool (acc : String) (b : Bool) (items : List WorkItem) :
    compress.go acc (queueOf (.json (.bool b) :: items)) =
      compress.go (acc ++ toString b) (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

theorem go_json_num (acc : String) (n : JsonLib.JsonNumber) (items : List WorkItem) :
    compress.go acc (queueOf (.json (.num n) :: items)) =
      compress.go (acc ++ JsonLib.JsonNumber.toString n) (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step; rfl

theorem go_json_str (acc : String) (s : String) (items : List WorkItem) :
    compress.go acc (queueOf (.json (.str s) :: items)) =
      compress.go (renderString s acc) (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

theorem go_json_arr (acc : String) (elems : Array JsonLib.Json) (items : List WorkItem) :
    compress.go acc (queueOf (.json (.arr elems) :: items)) =
      compress.go (acc ++ "[") (queueOf (elems.toList.map .arrayElem ++ .arrayEnd :: items)) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step
  rw [← Array.foldr_toList, ← queueOf_map_arrayElem]; rfl

theorem go_json_obj (acc : String) (kvs : Std.TreeMap.Raw String JsonLib.Json)
    (items : List WorkItem) :
    compress.go acc (queueOf (.json (.obj kvs) :: items)) =
      compress.go (acc ++ "{")
        (queueOf (kvs.toList.map (fun p => .objectField p.1 p.2) ++ .objectEnd :: items)) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step
  rw [Std.TreeMap.Raw.foldr_eq_foldr_toList, ← queueOf_map_objectField]; rfl

theorem go_arrayElem (acc : String) (j : JsonLib.Json) (items : List WorkItem) :
    compress.go acc (queueOf (.arrayElem j :: items)) =
      compress.go acc
        (queueOf (.json j :: (if headIsArrayEnd items then items else .comma :: items))) := by
  rw [compress.go.eq_1, queueOf.eq_2]
  cases items with
  | nil => queue_step; rfl
  | cons it items => cases it <;> queue_step <;> rfl

theorem go_arrayEnd (acc : String) (items : List WorkItem) :
    compress.go acc (queueOf (.arrayEnd :: items)) = compress.go (acc ++ "]") (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

theorem go_objectField (acc : String) (k : String) (j : JsonLib.Json) (items : List WorkItem) :
    compress.go acc (queueOf (.objectField k j :: items)) =
      compress.go (renderString k acc ++ ":")
        (queueOf (.json j :: (if headIsObjectEnd items then items else .comma :: items))) := by
  rw [compress.go.eq_1, queueOf.eq_2]
  cases items with
  | nil => queue_step; rfl
  | cons it items => cases it <;> queue_step <;> rfl

theorem go_objectEnd (acc : String) (items : List WorkItem) :
    compress.go acc (queueOf (.objectEnd :: items)) = compress.go (acc ++ "}") (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

theorem go_comma (acc : String) (items : List WorkItem) :
    compress.go acc (queueOf (.comma :: items)) = compress.go (acc ++ ",") (queueOf items) := by
  rw [compress.go.eq_1, queueOf.eq_2]; queue_step

/-! ## The denotation of unfolded arrays and objects -/

theorem renderItems_arrayElems_cons (L : List JsonLib.Json) (items : List WorkItem) (e : JsonLib.Json) :
    renderItems (.arrayElem e :: (L.map .arrayElem ++ .arrayEnd :: items)) =
      String.intercalate "," (e.toText :: L.map JsonLib.Json.toText) ++ "]" ++ renderItems items := by
  induction L generalizing e with
  | nil =>
    simp [renderItems, headIsArrayEnd, String.intercalate_singleton, String.append_assoc]
  | cons e' L ih =>
    rw [List.map_cons, List.cons_append, renderItems.eq_3, ih, List.map_cons,
      String.intercalate_cons_cons]
    simp [headIsArrayEnd, String.append_assoc]

theorem renderItems_arrayElems (L : List JsonLib.Json) (items : List WorkItem) :
    renderItems (L.map .arrayElem ++ .arrayEnd :: items) =
      String.intercalate "," (L.map JsonLib.Json.toText) ++ "]" ++ renderItems items := by
  cases L with
  | nil => simp [renderItems]
  | cons e L => rw [List.map_cons, List.cons_append, renderItems_arrayElems_cons, List.map_cons]

theorem renderItems_objectFields_cons (L : List (String × JsonLib.Json)) (items : List WorkItem)
    (p : String × JsonLib.Json) :
    renderItems
        (.objectField p.1 p.2 :: (L.map (fun p => .objectField p.1 p.2) ++ .objectEnd :: items)) =
      String.intercalate ","
          ((renderString p.1 ++ ":" ++ p.2.toText) ::
            L.map fun p => renderString p.1 ++ ":" ++ p.2.toText)
        ++ "}" ++ renderItems items := by
  induction L generalizing p with
  | nil =>
    simp [renderItems, headIsObjectEnd, String.intercalate_singleton, String.append_assoc]
  | cons p' L ih =>
    rw [List.map_cons, List.cons_append, renderItems.eq_5, ih, List.map_cons,
      String.intercalate_cons_cons]
    simp [headIsObjectEnd, String.append_assoc]

theorem renderItems_objectFields (L : List (String × JsonLib.Json)) (items : List WorkItem) :
    renderItems (L.map (fun p => .objectField p.1 p.2) ++ .objectEnd :: items) =
      String.intercalate "," (L.map fun p => renderString p.1 ++ ":" ++ p.2.toText) ++ "}"
        ++ renderItems items := by
  cases L with
  | nil => simp [renderItems]
  | cons p L =>
    rw [List.map_cons, List.cons_append, renderItems_objectFields_cons, List.map_cons]

/-! ## The measure decreases at every step -/

theorem measure_nil : measure [] = 0 := rfl

theorem measure_cons (it : WorkItem) (items : List WorkItem) :
    measure (it :: items) = it.weight + measure items := by
  simp [measure]

theorem measure_append (l l' : List WorkItem) : measure (l ++ l') = measure l + measure l' := by
  simp [measure, List.sum_append]

theorem measure_map_arrayElem_lt (L : List JsonLib.Json) :
    measure (L.map .arrayElem) < 3 * sizeOf L := by
  induction L with
  | nil => simp [measure_nil]
  | cons e L ih =>
    simp only [List.map_cons, measure_cons, WorkItem.weight, List.cons.sizeOf_spec]
    omega

theorem measure_map_objectField (L : List (String × JsonLib.Json)) :
    measure (L.map fun p => .objectField p.1 p.2) =
      3 * ((L.map fun p => sizeOf p.2).sum + L.length) := by
  induction L with
  | nil => simp [measure_nil]
  | cons p L ih =>
    simp only [List.map_cons, measure_cons, WorkItem.weight, List.sum_cons, List.length_cons, ih]
    omega

theorem sizeOf_arr (elems : Array JsonLib.Json) :
    sizeOf (JsonLib.Json.arr elems) = 2 + sizeOf elems.toList := by
  cases elems with
  | mk L => simp only [JsonLib.Json.arr.sizeOf_spec, Array.mk.sizeOf_spec]; omega

theorem sizeOf_obj (kvs : Std.TreeMap.Raw String JsonLib.Json) :
    sizeOf (JsonLib.Json.obj kvs) = 1 + sizeOf kvs := JsonLib.Json.obj.sizeOf_spec kvs

/-! ## The accumulator of `renderString`

The machine renders a string directly into its accumulator, `renderString s acc`, whereas
`toText` renders it on its own; the two agree because `escapeAux`, hence `escape` and
`renderString`, only ever append to the accumulator. -/

theorem push_append (acc x : String) (c : Char) : (acc ++ x).push c = acc ++ x.push c := by
  rw [String.push_eq_append, String.push_eq_append, String.append_assoc]

theorem escapeAux_append (acc x : String) (c : Char) :
    escapeAux (acc ++ x) c = acc ++ escapeAux x c := by
  unfold escapeAux
  by_cases h1 : c = '"' <;> by_cases h2 : c = '\\' <;> by_cases h3 : c = '\n' <;>
    by_cases h4 : c = '\x0d' <;> by_cases h5 : 0x0020 ≤ c.val ∧ c.val ≤ 0x10ffff <;>
    simp [h1, h2, h3, h4, h5, String.append_assoc, push_append]

theorem foldl_escapeAux_append (l : List Char) (acc x : String) :
    l.foldl escapeAux (acc ++ x) = acc ++ l.foldl escapeAux x := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => simp only [List.foldl_cons, escapeAux_append, ih]

theorem escape_append (s acc x : String) : escape s (acc ++ x) = acc ++ escape s x := by
  unfold escape
  split <;> simp only [String.foldl_eq_foldl_toList, foldl_escapeAux_append, String.append_assoc]

theorem renderString_append (s acc : String) : renderString s acc = acc ++ renderString s := by
  simp only [renderString, String.empty_append, escape_append, String.append_assoc]

/-! ## The main theorems -/

/-- From a state with pending items `items`, the machine appends `renderItems items` to the
accumulator. Strong induction on `measure items`, one step of the machine per unfolding. -/
theorem compress_go_queueOf (n : Nat) : ∀ (items : List WorkItem), measure items = n →
    ∀ (acc : String), compress.go acc (queueOf items) = acc ++ renderItems items := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro items hn acc
  subst hn
  match items with
  | [] => rw [go_nil]; simp [renderItems]
  | .json j :: items =>
    cases j with
    | null =>
      rw [go_json_null, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
      simp [renderItems, String.append_assoc]
    | bool b =>
      rw [go_json_bool, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
      simp [renderItems, String.append_assoc]
    | num n =>
      rw [go_json_num, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
      simp [renderItems, String.append_assoc]
    | str s =>
      rw [go_json_str, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl,
        renderString_append]
      simp [renderItems, String.append_assoc]
    | arr elems =>
      rw [go_json_arr, ih _ ?_ _ rfl, renderItems_arrayElems]
      · simp only [renderItems, JsonLib.Json.toText_arr, Array.toList_map, String.append_assoc]
      · rw [measure_append, measure_cons, measure_cons]
        simp only [WorkItem.weight, sizeOf_arr]
        have := measure_map_arrayElem_lt elems.toList
        omega
    | obj kvs =>
      rw [go_json_obj, ih _ ?_ _ rfl, renderItems_objectFields]
      · simp only [renderItems, JsonLib.Json.toText_obj, String.append_assoc]
      · rw [measure_append, measure_cons, measure_cons, measure_map_objectField]
        simp only [WorkItem.weight, sizeOf_obj]
        have := Std.TreeMap.Raw.sum_sizeOf_toList_add_length_lt (t := kvs)
        omega
  | .arrayElem j :: items =>
    rw [go_arrayElem, ih _ ?_ _ rfl]
    · cases h : headIsArrayEnd items <;> simp [renderItems, h, String.append_assoc]
    · split <;> (simp only [measure_cons, WorkItem.weight]; omega)
  | .arrayEnd :: items =>
    rw [go_arrayEnd, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
    simp [renderItems, String.append_assoc]
  | .objectField k j :: items =>
    rw [go_objectField, ih _ ?_ _ rfl, renderString_append]
    · cases h : headIsObjectEnd items <;> simp [renderItems, h, String.append_assoc]
    · split <;> (simp only [measure_cons, WorkItem.weight]; omega)
  | .objectEnd :: items =>
    rw [go_objectEnd, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
    simp [renderItems, String.append_assoc]
  | .comma :: items =>
    rw [go_comma, ih _ (by simp only [measure_cons, WorkItem.weight]; omega) _ rfl]
    simp [renderItems, String.append_assoc]

/-- The compressed printer computes the reference printer. -/
theorem compress_eq_toText (j : JsonLib.Json) : JsonLib.Json.compress j = j.toText := by
  have h : JsonLib.Json.compress j = compress.go "" (queueOf [.json j]) := rfl
  rw [h, compress_go_queueOf _ _ rfl]
  simp [renderItems]

/-! ## Spot checks

The two printers are evaluated on a few texts parsed by `JsonLib`'s parser; the checks are
evaluated whenever this file is elaborated. -/

/-- Whether `compress` and `toText` agree on the datum denoted by the text. -/
def compressAgreesWithToText (text : String) : Bool :=
  match JsonLib.Json.parse text with
  | .ok j => JsonLib.Json.compress j == j.toText
  | .error _ => false

#guard compressAgreesWithToText "null"
#guard compressAgreesWithToText "[]"
#guard compressAgreesWithToText "{}"
#guard compressAgreesWithToText "[[],{},[[[]]],{\"a\":{}}]"
#guard compressAgreesWithToText "[1.500, {\"b\":1,\"a\":{\"x\":\"\\b\"}}]"
#guard compressAgreesWithToText "{\"z\":[1,2,3],\"a\":\"q\\\"\\\\\\n\\r\\t\"}"
#guard compressAgreesWithToText "{\"m\":[true,false,null,-0.0,1e5,12345678901234567890]}"
#guard compressAgreesWithToText "[\"\\u0001\\u001f\", \"\\ud83d\\ude00\", \"é\"]"
#guard ((JsonLib.Json.parse "[1.500, {\"b\":1,\"a\":{\"x\":\"\\b\"}}]").map
    JsonLib.Json.compress).toOption ==
  some "[1.5,{\"a\":{\"x\":\"\\u0008\"},\"b\":1}]"

end Verif

