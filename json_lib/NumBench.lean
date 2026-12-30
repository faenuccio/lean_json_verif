import JsonLib
import Std.Data.HashSet

/-!
# Trial: a binary64 tree with exact machine integers (O7 screen)

Not part of the library. A copy of `JsonLib.Internal.direct` and of the compact writer, generic over the tree, so that the same
code reads and writes three trees:

* `Json` with exact numbers (`numberJson`), as the library does;
* `Json` with every number replaced by the shared 0 (the ablation: the scan of a number is kept, its value is not built);
* `FJson`: integers that fit in `Int64` as machine words, other numbers as the nearest binary64 (`floatAt`, the C routine of the
  typed reader), and the exact decimal where the integer is out of range or the float would be infinite.
-/

open JsonLib JsonLib.Internal

namespace NumBench

class Tree (α : Type) where
  null : α
  bool : Bool → α
  str : String → α
  arr : Array α → α
  obj : Names → Array α → α
  num : ByteArray → USize → USize → α

inductive OpenG (α : Type) where
  | nil
  | arr (values : Array α) (rest : OpenG α)
  | obj (names : Array String) (values : Array α) (guess : Names) (agree : Bool) (slot : Nat) (rest : OpenG α)

instance {α} : Inhabited (OpenG α) := ⟨.nil⟩

@[inline] def roomyG {α : Type} (n : Nat) : Array α := if n = 0 then #[] else Array.emptyWithCapacity n

@[inline] def mkObjG {α : Type} [Tree α] (ks : Array String) (vs : Array α) : Option α :=
  if h : ks.size ≤ 16 ∧ Internal.Names.distinctPairs ks ks.size (Nat.le_refl _) then
    some (Tree.obj ⟨ks, Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)⟩ vs)
  else (Names.ofKeys? ks).map fun n => Tree.obj n vs

@[inline] def mkObjLikeG {α : Type} [Tree α] (g : Names) (ks : Array String) (vs : Array α) : Option α :=
  if g.keys == ks then some (Tree.obj g vs) else mkObjG ks vs

@[inline] def enterG {α : Type} (kind : UInt8) (ks : Array String) (vs : Array α) (g : Names) (agree : Bool) (slot : Nat)
    (fr : OpenG α) : OpenG α :=
  if kind = 1 then .arr vs fr else if kind = 2 then .obj ks vs g agree slot fr else .nil

@[inline] def strValue {α : Type} [Tree α] (a : @& ByteArray) (j : USize) (v : Nat) (hv : stringEnd a (j + 1) false = v) :
    Option α :=
  if v = 2 * (j.toNat + 2) then some (Tree.str "")
  else match scanned? a false (j + 1) v hv with
    | some s => some (Tree.str s)
    | none => none

/-- `JsonLib.Internal.direct`, generic over the tree; repeated names are refused (rule 2), lone surrogates refused. -/
@[specialize] partial def directG {α : Type} [Tree α] [Inhabited α] (a : @& ByteArray) (m : Mode) (i : USize) (kind : UInt8)
    (ks : Array String) (vs : Array α) (g : Names) (agree : Bool) (slot : Nat) (fr : OpenG α) (room cap : Nat)
    (strings : Array String) (shared : Array Names) : Option α :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    match m with
    | .value =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          match strValue a j v rfl with
          | some x => directG a .after e kind ks (vs.push x) g agree slot fr room cap strings shared
          | none => none
        else none
      else if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x5D then
            directG a .after (k + 1) kind ks (vs.push (Tree.arr #[])) g agree slot fr room cap strings shared
          else
            directG a .value k 1 #[] (roomyG (min room cap)) default false 0 (enterG kind ks vs g agree slot fr) room
              (cap / 2) strings shared
        else none
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x7D then
            directG a .after (k + 1) kind ks (vs.push (Tree.obj default #[])) g agree slot fr room cap strings shared
          else
            directG a .name k 2 #[] #[] default false 0 (enterG kind ks vs g agree slot fr) room (cap / 2)
              (stringsFor a shared strings) (sharedFor a shared)
        else none
      else if b = 0x2D ∨ isDigit b then
        let e := integerEnd a (if b = 0x2D then j + 1 else j)
        if i < e then directG a .after e kind ks (vs.push (Tree.num a j e)) g agree slot fr room cap strings shared
        else none
      else if b = 0x6E then
        let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
        if i < e then directG a .after e kind ks (vs.push Tree.null) g agree slot fr room cap strings shared else none
      else if b = 0x74 then
        let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
        if i < e then directG a .after e kind ks (vs.push (Tree.bool true)) g agree slot fr room cap strings shared else none
      else if b = 0x66 then
        let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
        if i < e then directG a .after e kind ks (vs.push (Tree.bool false)) g agree slot fr room cap strings shared else none
      else none
    | .name =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          let c := skipWs a e
          if h' : c < a.usize then
            if a.uget c (lt_size h') = 0x3A then
              let n := vs.size
              let s := Cache.slot a (j + 1) (e - 1 - (j + 1))
              let (g, agree, slot, vs) :=
                if n = 0 then let g := shared.getD (s % 64) default; (g, g.keys.size != 0, s % 64, roomyG (min g.keys.size cap))
                else (g, agree, slot, vs)
              if agree ∧ n < g.keys.size ∧ stringIs a false (j + 1) v (g.keys.getD n "") then
                directG a .value (c + 1) kind ks vs g true slot fr room cap strings shared
              else
                let ks := namesOf agree g ks n
                let strings := stringsAt a strings
                let old := strings.getD (s &&& (strings.size - 1)) ""
                if stringIs a false (j + 1) v old then
                  directG a .value (c + 1) kind (ks.push old) vs g false slot fr room cap strings shared
                else match scanned? a false (j + 1) v rfl with
                  | some name =>
                    directG a .value (c + 1) kind (ks.push name) vs g false slot fr room cap
                      (strings.setIfInBounds (s &&& (strings.size - 1)) name) shared
                  | none => none
            else none
          else none
        else none
      else none
    | .after =>
      if kind = 1 then
        if b = 0x2C then directG a .value (j + 1) kind ks vs g agree slot fr room cap strings shared
        else if b = 0x5D then
          let x := Tree.arr vs
          match fr with
          | .nil => directG a .after (j + 1) 0 #[] #[x] default false 0 .nil vs.size 16 strings shared
          | .arr pvs r => directG a .after (j + 1) 1 #[] (pvs.push x) default false 0 r vs.size 16 strings shared
          | .obj pks pvs pg pa ps r => directG a .after (j + 1) 2 pks (pvs.push x) pg pa ps r vs.size 16 strings shared
        else none
      else if kind = 2 then
        if b = 0x2C then directG a .name (j + 1) kind ks vs g agree slot fr room cap strings shared
        else if b = 0x7D then
          let names? : Option Names := if agree ∧ vs.size = g.keys.size then some g
            else
              let g' := shared.getD (64 + vs.size % 16) default
              let ks' := namesOf agree g ks vs.size
              if g'.keys == ks' then some g'
              else if h : ks'.size ≤ 16 ∧ Internal.Names.distinctPairs ks' ks'.size (Nat.le_refl _) then
                some ⟨ks', Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)⟩
              else Names.ofKeys? ks'
          match names? with
          | some names =>
            let x := Tree.obj names vs
            let shared := (shared.setIfInBounds slot names).setIfInBounds (64 + names.keys.size % 16) names
            match fr with
            | .nil => directG a .after (j + 1) 0 #[] #[x] default false 0 .nil room 16 strings shared
            | .arr pvs r => directG a .after (j + 1) 1 #[] (pvs.push x) default false 0 r room 16 strings shared
            | .obj pks pvs pg pa ps r => directG a .after (j + 1) 2 pks (pvs.push x) pg pa ps r room 16 strings shared
          | none => none
        else none
      else none
  else
    match m with
    | .after => if kind = 0 then vs[0]? else none
    | _ => none

@[inline] def readG {α : Type} [Tree α] [Inhabited α] (a : ByteArray) : Option α :=
  directG a .value 0 0 #[] #[] default false 0 .nil 0 16 #[] #[]

/-! ## The trees -/

/-- Exact, as the library. -/
instance treeExact : Tree Json where
  null := .null
  bool b := if b then jsonTrue else jsonFalse
  str s := if s.isEmpty then jsonEmpty else .str s
  arr vs := .arr vs
  obj ns vs := .obj ns vs
  num a i e := numberJson a i e

/-- The ablation: the number is scanned but not built. -/
structure Zeroed where
  j : Json
  deriving Inhabited

instance treeZero : Tree Zeroed where
  null := ⟨.null⟩
  bool b := ⟨if b then jsonTrue else jsonFalse⟩
  str s := ⟨if s.isEmpty then jsonEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num _ _ _ := ⟨jsonZero⟩

/-- Exact, with a fast path for plain integers of at most 18 digits that do not end in 0: the same tree, no fixed precision. -/
structure ExactFast where
  j : Json
  deriving Inhabited

@[noinline] def exactIntSlow (a : @& ByteArray) (i e : USize) : Json :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 18 then plainDigits a j e 0 else noWord
  if h : w ≠ noWord ∧ w.toNat % 10 ≠ 0 then Json.number neg w.toNat 0 (.inl h.2)
  else numberJson a i e

@[inline] def exactInt (a : @& ByteArray) (i e : USize) : Json :=
  if e - i ≤ 3 then
    let x := (small a i e).toNat
    if h : x < smallNumbers.size then smallNumbers[x] else exactIntSlow a i e
  else exactIntSlow a i e

instance treeExactFast : Tree ExactFast where
  null := ⟨.null⟩
  bool b := ⟨if b then jsonTrue else jsonFalse⟩
  str s := ⟨if s.isEmpty then jsonEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨exactInt a i e⟩

/-- Fixed precision: machine integers, binary64, and exact where these do not fit. -/
inductive FJson where
  | null
  | bool (b : Bool)
  | int (i : Int64)
  | float (x : Float)
  | big (neg : Bool) (c : Nat) (x : Int)
  | str (s : String)
  | arr (es : Array FJson)
  | obj (ns : Names) (vs : Array FJson)
  deriving Inhabited

def fTrue : FJson := .bool true
def fFalse : FJson := .bool false
def fEmpty : FJson := .str ""
def smallF : Array FJson := Array.ofFn (n := 512) fun i => .int i.val.toInt64

/-- Only digits from `i` to `e`. -/
partial def allDigits (a : @& ByteArray) (i e : USize) : Bool :=
  if i < e then isDigit (byteAt a i) && allDigits a (i + 1) e else true

@[noinline] def fnumSlow (a : @& ByteArray) (i e : USize) : FJson :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 18 then plainDigits a j e 0 else noWord
  if w ≠ noWord then .int (if neg then -w else w).toInt64
  else if allDigits a j e then
    match number a i e with
    | ⟨n, c, x, _⟩ => let w := wordOf n c x; if w ≠ noWord then .int w.toInt64 else .big n c x
  else
    let f := floatAt a i e
    if f.isFinite then .float f else match number a i e with | ⟨n, c, x, _⟩ => .big n c x

@[inline] def fnum (a : @& ByteArray) (i e : USize) : FJson :=
  if e - i ≤ 3 then
    let x := (small a i e).toNat
    if h : x < smallF.size then smallF[x] else fnumSlow a i e
  else fnumSlow a i e

instance treeF : Tree FJson where
  null := .null
  bool b := if b then fTrue else fFalse
  str s := if s.isEmpty then fEmpty else .str s
  arr vs := .arr vs
  obj ns vs := .obj ns vs
  num a i e := fnum a i e

/-! ## Writing, compact -/

class WTree (α : Type) where
  kind : α → UInt8          -- 0 scalar, 1 array, 2 object
  elems : α → Array α
  keys : α → Array String
  scalar : String → α → String

inductive AroundG (α : Type) where
  | nil
  | cons (isObject : Bool) (names : Array String) (values : Array α) (i : Nat) (rest : AroundG α)

@[specialize] partial def writeG {α : Type} [WTree α] [Inhabited α] (isObject : Bool) (names : Array String) (values : Array α)
    (i : Nat) (rest : AroundG α) (out : String) : String :=
  if h : i < values.size then
    let out := if i = 0 then out else out.push ','
    let out := if isObject then (pushString false out (names.getD i "")).push ':' else out
    let v := values[i]
    let k := WTree.kind v
    if k = 1 then writeG false #[] (WTree.elems v) 0 (.cons isObject names values (i + 1) rest) (out.push '[')
    else if k = 2 then writeG true (WTree.keys v) (WTree.elems v) 0 (.cons isObject names values (i + 1) rest) (out.push '{')
    else writeG isObject names values (i + 1) rest (WTree.scalar out v)
  else
    let out := out.push (if isObject then '}' else ']')
    match rest with
    | .nil => out
    | .cons o ns vs i rest => writeG o ns vs i rest out

@[inline] def writeTop {α : Type} [WTree α] [Inhabited α] (j : α) : String :=
  let k := WTree.kind j
  if k = 1 then writeG false #[] (WTree.elems j) 0 .nil "["
  else if k = 2 then writeG true (WTree.keys j) (WTree.elems j) 0 .nil "{"
  else WTree.scalar "" j

instance wExact : WTree Json where
  kind | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems | .arr es => es | .obj _ vs => vs | _ => #[]
  keys | .obj ns _ => ns.keys | _ => #[]
  scalar out j := pushScalar false false out j

structure WZero where
  j : Json
  deriving Inhabited

instance wZero : WTree WZero where
  kind w := match w.j with | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems w := match w.j with | .arr es => unsafe unsafeCast es | .obj _ vs => unsafe unsafeCast vs | _ => #[]
  keys w := match w.j with | .obj ns _ => ns.keys | _ => #[]
  scalar out w := match w.j with
    | .number .. => out.push '0'
    | j => pushScalar false false out j

@[inline] def pushFloat (out : String) (x : Float) : String :=
  let q := shortestWord x.toBits
  -- a float that is an integer gets ".0", so that it is read back as a float
  if q ≠ 0 then
    let out := pushDecimal out (x.toBits >>> 63 ≠ 0) (q >>> 5) (q &&& 31)
    if q &&& 31 = 0 then out ++ ".0" else out
  else match JsonNumber.ofFloat? x with
    | some n => let out := pushNumber out n; if 0 ≤ n.exp ∧ n.exp ≤ 20 then out ++ ".0" else out
    | none => out ++ "null"

instance wF : WTree FJson where
  kind | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems | .arr es => es | .obj _ vs => vs | _ => #[]
  keys | .obj ns _ => ns.keys | _ => #[]
  scalar out
    | .null => out ++ "null"
    | .bool true => out ++ "true"
    | .bool false => out ++ "false"
    | .int i => pushInt64 out i
    | .float x => pushFloat out x
    | .big n c x =>
      -- an integer out of range is written with all its digits, so that it is read back as an integer
      if 0 ≤ x ∧ x ≤ 1000 then (if n then out.push '-' else out) ++ toString (c * 10 ^ x.toNat) else pushParts out n c x false
    | .str s => pushString false out s
    | _ => out

/-! ## Exact, with a compact node for integers in the `Int64` range

`EJson.int n` for every number whose value is an integer `n` with `|n| ≤ 2^63 - 1` (canonical: such a number is never `number`);
`EJson.number` with the exact parts for every other number. `-0` is the integer 0, as in the exact tree (which keeps no sign
for 0). `-2^63` is left to `number`, since `wordOf` uses its bits for "no word". -/

inductive EJson where
  | null
  | bool (b : Bool)
  | int (n : Int64)
  | number (neg : Bool) (coeff : Nat) (exp : Int) (reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0)
  | str (s : String)
  | arr (es : Array EJson)
  | obj (ns : Names) (vs : Array EJson)
  deriving Inhabited

def eTrue : EJson := .bool true
def eFalse : EJson := .bool false
def eEmpty : EJson := .str ""
def smallE : Array EJson := Array.ofFn (n := 512) fun i => .int i.val.toInt64

@[inline] def eOfParts (n : Bool) (c : Nat) (x : Int) (h : c % 10 ≠ 0 ∨ n = false ∧ c = 0 ∧ x = 0) : EJson :=
  let w := wordOf n c x
  if w ≠ noWord then .int w.toInt64 else .number n c x h

@[noinline] def enumSlow (a : @& ByteArray) (i e : USize) : EJson :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 18 then plainDigits a j e 0 else noWord
  if w ≠ noWord then .int (if neg then -w else w).toInt64
  else numberWith eOfParts a i e

@[inline] def enum (a : @& ByteArray) (i e : USize) : EJson :=
  if e - i ≤ 3 then
    let x := (small a i e).toNat
    if h : x < smallE.size then smallE[x] else enumSlow a i e
  else enumSlow a i e

instance treeE : Tree EJson where
  null := .null
  bool b := if b then eTrue else eFalse
  str s := if s.isEmpty then eEmpty else .str s
  arr vs := .arr vs
  obj ns vs := .obj ns vs
  num a i e := enum a i e

/-- The same tree, without the digit pre-scan: every number goes through `number`, then `wordOf`. -/
structure EJson2 where
  j : EJson
  deriving Inhabited

@[noinline] def enumSlow2 (a : @& ByteArray) (i e : USize) : EJson := numberWith eOfParts a i e

instance treeE2 : Tree EJson2 where
  null := ⟨.null⟩
  bool b := ⟨if b then eTrue else eFalse⟩
  str s := ⟨if s.isEmpty then eEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallE.size then smallE[x] else enumSlow2 a i e
    else enumSlow2 a i e⟩

instance wE : WTree EJson where
  kind | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems | .arr es => es | .obj _ vs => vs | _ => #[]
  keys | .obj ns _ => ns.keys | _ => #[]
  scalar out
    | .null => out ++ "null"
    | .bool true => out ++ "true"
    | .bool false => out ++ "false"
    | .int n => pushInt64 out n
    | .number n c x _ => pushParts out n c x false
    | .str s => pushString false out s
    | _ => out

partial def eToJson : EJson → Json
  | .null => .null
  | .bool b => .bool b
  | .int n => .num (Internal.JsonNumber.ofInt64 n)
  | .number n c x h => .number n c x h
  | .str s => .str s
  | .arr es => .arr (es.map eToJson)
  | .obj ns vs => .obj ns (vs.map eToJson)

/-- Values, numbers, in-range integers, other numbers, non-canonical numbers (a `number` that should be `int`). -/
structure ECount where
  values : Nat := 0
  numbers : Nat := 0
  ints : Nat := 0
  others : Nat := 0
  bad : Nat := 0
  deriving Repr

partial def eCount (t : ECount) : EJson → ECount
  | .int _ => { t with values := t.values + 1, numbers := t.numbers + 1, ints := t.ints + 1 }
  | .number n c x _ =>
    { t with values := t.values + 1, numbers := t.numbers + 1, others := t.others + 1,
             bad := t.bad + (if wordOf n c x ≠ noWord then 1 else 0) }
  | .arr es => es.foldl eCount { t with values := t.values + 1 }
  | .obj _ vs => vs.foldl eCount { t with values := t.values + 1 }
  | _ => { t with values := t.values + 1 }

partial def sumE (acc : Float) : EJson → Float
  | .int i => acc + i.toFloat
  | .number n c x _ => acc + Internal.JsonNumber.floatOf n c x
  | .arr es => es.foldl sumE acc
  | .obj _ vs => vs.foldl sumE acc
  | _ => acc

@[noinline] def pushRest (out : String) (n : Bool) (c : @& Nat) (x : @& Int) : String :=
  if x < 0 ∧ -1000 < x ∧ c ≤ 0x7FFFFFFFFFFFFFFF then pushDecimal out n c.toUInt64 (-x).toNat.toUInt64
  else pushParts out n c x false

/-- The exact tree, written with a fast path for a number with exponent 0 (the cheap writer alternative). -/
structure WFast where
  j : Json
  deriving Inhabited

instance wFast : WTree WFast where
  kind w := match w.j with | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems w := match w.j with | .arr es => unsafe unsafeCast es | .obj _ vs => unsafe unsafeCast vs | _ => #[]
  keys w := match w.j with | .obj ns _ => ns.keys | _ => #[]
  scalar out w := match w.j with
    | .number n c x _ =>
      if x == 0 && c ≤ 0x7FFFFFFFFFFFFFFF then pushInteger (if n then out.push '-' else out) c.toUInt64
      else pushRest out n c x
    | j => pushScalar false false out j

/-! ## Exact, with a packed decimal in one word

`PJson.packed b`: bit 63 the sign, bits 57–62 the exponent plus 32 (−32 … 31), bits 0–56 the coefficient (< 2^57). Used iff the
value fits, in one of two normal forms: (i) reduced, as the exact tree; (ii) an integer below 2^57 in amount with exponent 0 and
all its digits, every other number reduced. `noWord` (sign set, coefficient 0, exponent −32) is never a packed number. -/

inductive PJson where
  | null
  | bool (b : Bool)
  | packed (b : UInt64)
  | number (neg : Bool) (coeff : Nat) (exp : Int) (reduced : coeff % 10 ≠ 0 ∨ neg = false ∧ coeff = 0 ∧ exp = 0)
  | str (s : String)
  | arr (es : Array PJson)
  | obj (ns : Names) (vs : Array PJson)
  deriving Inhabited

abbrev coeffMask : UInt64 := 0x01FFFFFFFFFFFFFF   -- 2^57 - 1

@[inline] def pack (neg : Bool) (c : UInt64) (x : Int) : UInt64 :=
  (if neg then (0x8000000000000000 : UInt64) else 0) ||| ((x + 32).toNat.toUInt64 <<< 57) ||| c

/-- The packed form of the reduced number `±c · 10^x`, or `noWord`. -/
@[inline] def packOf (two : Bool) (n : Bool) (c : Nat) (x : Int) : UInt64 :=
  let general := if c ≤ 0x01FFFFFFFFFFFFFF ∧ -32 ≤ x ∧ x ≤ 31 then pack n c.toUInt64 x else noWord
  if two ∧ 0 < x ∧ x ≤ 17 then
    let k := c * pow10 x.toNat
    if k ≤ 0x01FFFFFFFFFFFFFF then pack n k.toUInt64 0 else general
  else general

def unpack (b : UInt64) : Bool × Nat × Int :=
  (b >>> 63 != 0, (b &&& coeffMask).toNat, (((b >>> 57) &&& 63).toNat : Int) - 32)

def pTrue : PJson := .bool true
def pFalse : PJson := .bool false
def pEmpty : PJson := .str ""
def smallP : Array PJson := Array.ofFn (n := 512) fun i => .packed (pack false i.val.toUInt64 0)
/-- For normal form (i): reduced. -/
def smallP1 : Array PJson := Array.ofFn (n := 512) fun i =>
  let r := JsonNumber.ofInt i.val; .packed (packOf false r.neg r.coeff r.exp)

@[inline] def pOfParts (two : Bool) (n : Bool) (c : Nat) (x : Int) (h : c % 10 ≠ 0 ∨ n = false ∧ c = 0 ∧ x = 0) : PJson :=
  let b := packOf two n c x
  if b ≠ noWord then .packed b else .number n c x h

/-- Strip zeros at the end of a word, then pack it (`x` counts the zeros stripped). -/
partial def stripPack (neg : Bool) (w : UInt64) (x : UInt64) : UInt64 :=
  if w ≠ 0 ∧ w % 10 = 0 then stripPack neg (w / 10) (x + 1)
  else (if neg then (0x8000000000000000 : UInt64) else 0) ||| ((x + 32) <<< 57) ||| w

@[specialize] def pnumSlow (two : Bool) (a : @& ByteArray) (i e : USize) : PJson :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 17 then plainDigits a j e 0 else noWord
  if w ≠ noWord then
    if two then .packed (pack (neg && w ≠ 0) w 0)
    else .packed (stripPack (neg && w ≠ 0) w 0)
  else numberWith (pOfParts two) a i e

@[noinline] def pnumSlow1 (a : @& ByteArray) (i e : USize) : PJson := pnumSlow false a i e
@[noinline] def pnumSlow2 (a : @& ByteArray) (i e : USize) : PJson := pnumSlow true a i e

instance treeP : Tree PJson where
  null := .null
  bool b := if b then pTrue else pFalse
  str s := if s.isEmpty then pEmpty else .str s
  arr vs := .arr vs
  obj ns vs := .obj ns vs
  num a i e := if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallP1.size then smallP1[x] else pnumSlow1 a i e
    else pnumSlow1 a i e

/-- Normal form (ii). -/
structure PJson2 where
  j : PJson
  deriving Inhabited

instance treeP2 : Tree PJson2 where
  null := ⟨.null⟩
  bool b := ⟨if b then pTrue else pFalse⟩
  str s := ⟨if s.isEmpty then pEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallP.size then smallP[x] else pnumSlow2 a i e
    else pnumSlow2 a i e⟩

@[inline] def pushPacked (out : String) (b : UInt64) : String :=
  let neg := b >>> 63 != 0
  let c := b &&& coeffMask
  let xb := (b >>> 57) &&& 63
  if 32 ≤ xb then
    if xb ≤ 52 then pushMany '0' (xb - 32).toNat (pushInteger (if neg then out.push '-' else out) c)
    else pushParts out neg c.toNat ((xb - 32).toNat : Int) false
  else pushDecimal out neg c (32 - xb)

instance wP : WTree PJson where
  kind | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems | .arr es => es | .obj _ vs => vs | _ => #[]
  keys | .obj ns _ => ns.keys | _ => #[]
  scalar out
    | .null => out ++ "null"
    | .bool true => out ++ "true"
    | .bool false => out ++ "false"
    | .packed b => pushPacked out b
    | .number n c x _ => pushParts out n c x false
    | .str s => pushString false out s
    | _ => out

instance wP2 : WTree PJson2 where
  kind w := WTree.kind w.j
  elems w := unsafe unsafeCast (WTree.elems w.j)
  keys w := WTree.keys w.j
  scalar out w := WTree.scalar out w.j

partial def pToJson : PJson → Json
  | .null => .null
  | .bool b => .bool b
  | .packed b => let (n, c, x) := unpack b; .num (JsonNumber.make n c x)
  | .number n c x h => .number n c x h
  | .str s => .str s
  | .arr es => .arr (es.map pToJson)
  | .obj ns vs => .obj ns (vs.map pToJson)

/-- Packed, fallback, and non-canonical nodes (normal form `two`). -/
partial def pCount (two : Bool) (t : Nat × Nat × Nat) : PJson → Nat × Nat × Nat
  | .packed b =>
    let (n, c, x) := unpack b
    let r := JsonNumber.make n c x
    (t.1 + 1, t.2.1, t.2.2 + (if packOf two r.neg r.coeff r.exp == b then 0 else 1))
  | .number n c x _ => (t.1, t.2.1 + 1, t.2.2 + (if packOf two n c x ≠ noWord then 1 else 0))
  | .arr es => es.foldl (pCount two) t
  | .obj _ vs => vs.foldl (pCount two) t
  | _ => t

/-- Numbers of the exact tree that fit a split with `eb` exponent bits and `cb` coefficient bits (reduced form). -/
partial def fits (eb cb : Nat) (t : Nat) : Json → Nat
  | .number _ c x _ =>
    let lo : Int := -((2 ^ (eb - 1) : Nat) : Int)
    t + (if c < 2 ^ cb ∧ lo ≤ x ∧ x < -lo then 1 else 0)
  | .arr es => es.foldl (fits eb cb) t
  | .obj _ vs => vs.foldl (fits eb cb) t
  | _ => t

/-! ## Exact, with one encoded `Nat` (variant C)

`CJson.number code`: bit 0 the sign; bits 1 … K the zig-zag exponent if it is below `2^K - 1`; otherwise these bits are all ones
and are followed by `L` ones, a zero and the `L` bits of the zig-zag exponent, `L` its bit length; then the coefficient. Normal
form (i) reduced; (ii) an integer whose coefficient with exponent 0 keeps the code below 2^63 is stored with exponent 0. -/

abbrev K : Nat := 5

inductive CJson where
  | null
  | bool (b : Bool)
  | number (code : Nat)
  | str (s : String)
  | arr (es : Array CJson)
  | obj (ns : Names) (vs : Array CJson)
  deriving Inhabited

@[inline] def zig (x : Int) : Nat := if 0 ≤ x then 2 * x.toNat else 2 * (-x).toNat - 1
@[inline] def unzig (z : Nat) : Int := if z % 2 = 0 then (z / 2 : Nat) else -((z + 1) / 2 : Nat)

def encodeC (neg : Bool) (c : Nat) (x : Int) : Nat :=
  let s := if neg then 1 else 0
  let z := zig x
  if z < 2 ^ K - 1 then s ||| (z <<< 1) ||| (c <<< (K + 1))
  else
    let l := Nat.log2 z + 1
    let esc := (2 ^ K - 1) <<< 1
    let ones := (2 ^ l - 1) <<< (K + 1)
    let p := K + 1 + l + 1
    s ||| esc ||| ones ||| (z <<< p) ||| (c <<< (p + l))

partial def countOnes (n : Nat) (acc : Nat) : Nat := if n % 2 = 1 then countOnes (n / 2) (acc + 1) else acc

def decodeC (code : Nat) : Bool × Nat × Int :=
  let neg := code % 2 = 1
  let z := (code >>> 1) % 2 ^ K
  if z < 2 ^ K - 1 then (neg, code >>> (K + 1), unzig z)
  else
    let l := countOnes (code >>> (K + 1)) 0
    let p := K + 1 + l + 1
    (neg, code >>> (p + l), unzig ((code >>> p) % 2 ^ l))

/-- The code of the reduced number `±c · 10^x`, in normal form `two`. -/
@[inline] def codeOf (two : Bool) (n : Bool) (c : Nat) (x : Int) : Nat :=
  if two ∧ 0 < x ∧ x ≤ 18 then
    let k := c * pow10 x.toNat
    if k < 2 ^ (62 - K) then encodeC n k 0 else encodeC n c x
  else encodeC n c x

/-- Strip zeros at the end of a word, then give the code of variant C. -/
partial def stripCode (neg : Bool) (w : UInt64) (x : UInt64) : Nat :=
  if w ≠ 0 ∧ w % 10 = 0 then stripCode neg (w / 10) (x + 1)
  else if w < 0x0200000000000000 ∧ x < 16 then
    ((if neg then (1 : UInt64) else 0) ||| ((2 * x) <<< 1) ||| (w <<< 6)).toNat
  else encodeC neg w.toNat (x.toNat : Int)

def cTrue : CJson := .bool true
def cFalse : CJson := .bool false
def cEmpty : CJson := .str ""
def smallC : Array CJson := Array.ofFn (n := 512) fun i => .number (encodeC false i.val 0)
/-- For normal form (i): reduced. -/
def smallC1 : Array CJson := Array.ofFn (n := 512) fun i =>
  let r := JsonNumber.ofInt i.val; .number (encodeC r.neg r.coeff r.exp)

@[inline] def cOfParts (two : Bool) (n : Bool) (c : Nat) (x : Int) (_ : c % 10 ≠ 0 ∨ n = false ∧ c = 0 ∧ x = 0) : CJson :=
  if (two = false ∨ x ≤ 0) ∧ c < 0x0200000000000000 ∧ -15 ≤ x ∧ x ≤ 15 then
    let z : UInt64 := if 0 ≤ x then 2 * x.toNat.toUInt64 else 2 * (-x).toNat.toUInt64 - 1
    .number ((if n then (1 : UInt64) else 0) ||| (z <<< 1) ||| (c.toUInt64 <<< 6)).toNat
  else if (two = false ∨ x ≤ 0) ∧ c ≤ 0x7FFFFFFFFFFFFFFF ∧ -100000 ≤ x ∧ x ≤ 100000 then
    -- the escape, in one word if it fits
    let z : UInt64 := if 0 ≤ x then 2 * x.toNat.toUInt64 else 2 * (-x).toNat.toUInt64 - 1
    let l := z.log2 + 1
    let p := 7 + l
    let cw := c.toUInt64
    if p + l < 63 ∧ cw >>> (63 - p - l) = 0 then
      .number ((if n then (1 : UInt64) else 0) ||| ((31 : UInt64) <<< 1) ||| ((((1 : UInt64) <<< l) - 1) <<< 6) ||| (z <<< p) ||| (cw <<< (p + l))).toNat
    else .number (codeOf two n c x)
  else .number (codeOf two n c x)

@[specialize] def cnumSlow (two : Bool) (a : @& ByteArray) (i e : USize) : CJson :=
  let neg := byteAt a i == 0x2D
  let j := if neg then i + 1 else i
  let w := if e - j ≤ 18 then plainDigits a j e 0 else noWord
  if w ≠ noWord then
    let neg := neg && w ≠ 0
    if two ∧ w.toNat < 2 ^ (62 - K) then .number ((if neg then 1 else 0) ||| (w.toNat <<< (K + 1)))
    else .number (stripCode neg w 0)
  else numberWith (cOfParts two) a i e

@[noinline] def cnumSlow1 (a : @& ByteArray) (i e : USize) : CJson := cnumSlow false a i e
@[noinline] def cnumSlow2 (a : @& ByteArray) (i e : USize) : CJson := cnumSlow true a i e

instance treeC : Tree CJson where
  null := .null
  bool b := if b then cTrue else cFalse
  str s := if s.isEmpty then cEmpty else .str s
  arr vs := .arr vs
  obj ns vs := .obj ns vs
  num a i e := if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallC1.size then smallC1[x] else cnumSlow1 a i e
    else cnumSlow1 a i e

structure CJson2 where
  j : CJson
  deriving Inhabited

instance treeC2 : Tree CJson2 where
  null := ⟨.null⟩
  bool b := ⟨if b then cTrue else cFalse⟩
  str s := ⟨if s.isEmpty then cEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallC.size then smallC[x] else cnumSlow2 a i e
    else cnumSlow2 a i e⟩

partial def trailingOnes (t : UInt64) (acc : UInt64) : UInt64 := if t &&& 1 = 1 then trailingOnes (t >>> 1) (acc + 1) else acc

@[noinline] def pushCodeSlow (out : String) (code : Nat) : String :=
  let (n, c, x) := decodeC code
  pushParts out n c x false

@[inline] def pushCode (out : String) (code : Nat) : String :=
  if code ≤ 0x7FFFFFFFFFFFFFFF then
    let w := code.toUInt64
    let z := (w >>> 1) &&& 31
    if z < 31 then
      let neg := w &&& 1 != 0
      let c := w >>> 6
      if z % 2 = 0 then pushMany '0' (z / 2).toNat (pushInteger (if neg then out.push '-' else out) c)
      else pushDecimal out neg c ((z + 1) / 2)
    else
      -- the escape, still in one word
      let neg := w &&& 1 != 0
      let l := trailingOnes (w >>> 6) 0
      let p := 7 + l
      let zz := (w >>> p) &&& ((1 <<< l) - 1)
      let c := w >>> (p + l)
      if zz % 2 = 0 then
        if zz / 2 ≤ 20 then pushMany '0' (zz / 2).toNat (pushInteger (if neg then out.push '-' else out) c)
        else pushParts out neg c.toNat ((zz / 2).toNat : Int) false
      else pushDecimal out neg c ((zz + 1) / 2)
  else pushCodeSlow out code

instance wC : WTree CJson where
  kind | .arr _ => 1 | .obj _ _ => 2 | _ => 0
  elems | .arr es => es | .obj _ vs => vs | _ => #[]
  keys | .obj ns _ => ns.keys | _ => #[]
  scalar out
    | .null => out ++ "null"
    | .bool true => out ++ "true"
    | .bool false => out ++ "false"
    | .number code => pushCode out code
    | .str s => pushString false out s
    | _ => out

instance wC2 : WTree CJson2 where
  kind w := WTree.kind w.j
  elems w := unsafe unsafeCast (WTree.elems w.j)
  keys w := WTree.keys w.j
  scalar out w := WTree.scalar out w.j

partial def cToJson : CJson → Json
  | .null => .null
  | .bool b => .bool b
  | .number code => let (n, c, x) := decodeC code; .num (JsonNumber.make n c x)
  | .str s => .str s
  | .arr es => .arr (es.map cToJson)
  | .obj ns vs => .obj ns (vs.map cToJson)

/-- Codes below 2^63, codes above, non-canonical codes (normal form `two`). -/
partial def cCount (two : Bool) (t : Nat × Nat × Nat) : CJson → Nat × Nat × Nat
  | .number code =>
    let (n, c, x) := decodeC code
    let r := JsonNumber.make n c x
    let ok := codeOf two r.neg r.coeff r.exp == code
    (t.1 + (if code < 2 ^ 63 then 1 else 0), t.2.1 + (if code < 2 ^ 63 then 0 else 1), t.2.2 + (if ok then 0 else 1))
  | .arr es => es.foldl (cCount two) t
  | .obj _ vs => vs.foldl (cCount two) t
  | _ => t

/-- Numbers of the exact tree whose code with `k` exponent bits is below 2^63 (form (i)). -/
partial def cFits (k : Nat) (t : Nat) : Json → Nat
  | .number n c x _ =>
    let z := zig x
    let small := z < 2 ^ k - 1 ∧ (c <<< (k + 1)) < 2 ^ 63 ∧ (n = false ∨ true)
    let big := ¬ (z < 2 ^ k - 1) ∧ (c <<< (k + 1 + 2 * (Nat.log2 z + 1) + 1)) < 2 ^ 63
    t + (if small ∨ big then 1 else 0)
  | .arr es => es.foldl (cFits k) t
  | .obj _ vs => vs.foldl (cFits k) t
  | _ => t

/-! ## B(ii) with a one-pass scanner

The bytes of the number (already delimited by `integerEnd`) are read once: the significant digits into a word (at most 18 of
them), the number of digits after the point, and the exponent. The packed word is made from these; any number with more
significant digits, or an exponent of more than four digits, goes to the exact `number`. -/

@[noinline] def onepassSlow (a : @& ByteArray) (i e : USize) : PJson := numberWith (pOfParts true) a i e

/-- Strip zeros at the end of `w ≠ 0`, then the node of `±w · 10^x` in form (ii); the exact `number` if it does not fit. -/
partial def finishPack (neg : Bool) (w : UInt64) (x : Int64) : PJson :=
  if w % 10 = 0 then finishPack neg (w / 10) (x + 1)
  else if 0 ≤ x ∧ x ≤ 17 ∧ w ≤ coeffMask / (pow10 x.toNatClampNeg).toUInt64 then
    .packed (pack neg (w * (pow10 x.toNatClampNeg).toUInt64) 0)
  else if w ≤ coeffMask ∧ -32 ≤ x ∧ x ≤ 31 then .packed (pack neg w x.toInt)
  else if h : w.toNat % 10 ≠ 0 then .number neg w.toNat x.toInt (.inl h)
  else .null   -- not reached: the zeros are stripped

@[inline] def finishP (_a : @& ByteArray) (_i _e : USize) (neg : Bool) (w : UInt64) (x : Int64) : PJson :=
  if w = 0 then smallP[0]! else finishPack neg w x

/-- The exponent digits from `k`. -/
partial def expDigits (a : @& ByteArray) (i e : USize) (neg : Bool) (w : UInt64) (f : Int64) (xneg : Bool) (k : USize)
    (x : Int64) : PJson :=
  if k < e then
    if x ≥ 1000 then onepassSlow a i e
    else expDigits a i e neg w f xneg (k + 1) (x * 10 + (byteAt a k - 0x30).toUInt64.toInt64)
  else finishP a i e neg w ((if xneg then -x else x) - f)

/-- The digits from `k`; `f` counts those after the point, `sig` the significant ones. -/
partial def scanDigits (a : @& ByteArray) (i e : USize) (neg : Bool) (k : USize) (w : UInt64) (sig : UInt64) (f : Int64)
    (frac : Bool) : PJson :=
  if k < e then
    let b := byteAt a k
    if isDigit b then
      if w ≥ 100000000000000000 then onepassSlow a i e
      else
        let w := w * 10 + (b - 0x30).toUInt64
        scanDigits a i e neg (k + 1) w sig (if frac then f + 1 else f) frac
    else if b = 0x2E then scanDigits a i e neg (k + 1) w sig f true
    else
      -- `e` or `E`, then perhaps a sign
      let s := byteAt a (k + 1)
      if s = 0x2D then expDigits a i e neg w f true (k + 2) 0
      else if s = 0x2B then expDigits a i e neg w f false (k + 2) 0
      else expDigits a i e neg w f false (k + 1) 0
  else if frac then finishP a i e neg w (-f)
  else if w ≤ coeffMask then .packed (pack (neg && w ≠ 0) w 0)   -- an integer: form (ii) keeps all its digits
  else onepassSlow a i e

/-- The integer digits from `k`: a tighter loop, which goes on with `scanDigits` at a point or an exponent. -/
partial def intDigits (a : @& ByteArray) (i e : USize) (neg : Bool) (k : USize) (w : UInt64) : PJson :=
  if k < e then
    let b := byteAt a k
    if isDigit b then
      if w ≥ 100000000000000000 then onepassSlow a i e
      else intDigits a i e neg (k + 1) (w * 10 + (b - 0x30).toUInt64)
    else scanDigits a i e neg k w 0 0 false
  else if w ≤ coeffMask then .packed (pack (neg && w ≠ 0) w 0)
  else onepassSlow a i e

structure PJson3 where
  j : PJson
  deriving Inhabited

@[noinline] def onepass (a : @& ByteArray) (i e : USize) : PJson :=
  let neg := byteAt a i == 0x2D
  intDigits a i e neg (if neg then i + 1 else i) 0

instance treeP3 : Tree PJson3 where
  null := ⟨.null⟩
  bool b := ⟨if b then pTrue else pFalse⟩
  str s := ⟨if s.isEmpty then pEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨if e - i ≤ 3 then
      let x := (small a i e).toNat
      if h : x < smallP.size then smallP[x] else onepass a i e
    else onepass a i e⟩

instance wP3 : WTree PJson3 where
  kind w := WTree.kind w.j
  elems w := unsafe unsafeCast (WTree.elems w.j)
  keys w := WTree.keys w.j
  scalar out w := WTree.scalar out w.j

/-! ## Control: the same one-pass scanner, building today's exact `Json.number` -/

@[noinline] def onepassSlowJ (a : @& ByteArray) (i e : USize) : Json := numberJson a i e

partial def finishJ (neg : Bool) (w : UInt64) (x : Int64) : Json :=
  if w = 0 then jsonZero
  else if w % 10 = 0 then finishJ neg (w / 10) (x + 1)
  else if h : w.toNat % 10 ≠ 0 then .number neg w.toNat x.toInt (.inl h)
  else .null

partial def expDigitsJ (a : @& ByteArray) (i e : USize) (neg : Bool) (w : UInt64) (f : Int64) (xneg : Bool) (k : USize)
    (x : Int64) : Json :=
  if k < e then
    if x ≥ 1000 then onepassSlowJ a i e
    else expDigitsJ a i e neg w f xneg (k + 1) (x * 10 + (byteAt a k - 0x30).toUInt64.toInt64)
  else finishJ neg w ((if xneg then -x else x) - f)

partial def scanDigitsJ (a : @& ByteArray) (i e : USize) (neg : Bool) (k : USize) (w : UInt64) (f : Int64) (frac : Bool) : Json :=
  if k < e then
    let b := byteAt a k
    if isDigit b then
      if w ≥ 100000000000000000 then onepassSlowJ a i e
      else scanDigitsJ a i e neg (k + 1) (w * 10 + (b - 0x30).toUInt64) (if frac then f + 1 else f) frac
    else if b = 0x2E then scanDigitsJ a i e neg (k + 1) w f true
    else
      let s := byteAt a (k + 1)
      if s = 0x2D then expDigitsJ a i e neg w f true (k + 2) 0
      else if s = 0x2B then expDigitsJ a i e neg w f false (k + 2) 0
      else expDigitsJ a i e neg w f false (k + 1) 0
  else finishJ neg w (-f)

partial def intDigitsJ (a : @& ByteArray) (i e : USize) (neg : Bool) (k : USize) (w : UInt64) : Json :=
  if k < e then
    let b := byteAt a k
    if isDigit b then
      if w ≥ 100000000000000000 then onepassSlowJ a i e
      else intDigitsJ a i e neg (k + 1) (w * 10 + (b - 0x30).toUInt64)
    else scanDigitsJ a i e neg k w 0 false
  else finishJ neg w 0

@[noinline] def onepassJ (a : @& ByteArray) (i e : USize) : Json :=
  let neg := byteAt a i == 0x2D
  intDigitsJ a i e neg (if neg then i + 1 else i) 0

structure ExactOne where
  j : Json
  deriving Inhabited

instance treeExactOne : Tree ExactOne where
  null := ⟨.null⟩
  bool b := ⟨if b then jsonTrue else jsonFalse⟩
  str s := ⟨if s.isEmpty then jsonEmpty else .str s⟩
  arr vs := ⟨.arr (unsafe unsafeCast vs)⟩
  obj ns vs := ⟨.obj ns (unsafe unsafeCast vs)⟩
  num a i e := ⟨if e - i ≤ 3 then shortNumber a i e else onepassJ a i e⟩

/-! ## Use: the sum of all numbers as floats -/

partial def sumJ (acc : Float) : Json → Float
  | .number n c x _ => acc + Internal.JsonNumber.floatOf n c x
  | .arr es => es.foldl sumJ acc
  | .obj _ vs => vs.foldl sumJ acc
  | _ => acc

partial def sumF (acc : Float) : FJson → Float
  | .int i => acc + i.toFloat
  | .float x => acc + x
  | .big n c x => acc + Internal.JsonNumber.floatOf n c x
  | .arr es => es.foldl sumF acc
  | .obj _ vs => vs.foldl sumF acc
  | _ => acc

/-! ## Checks -/

structure Tally where
  ints : Nat := 0
  floats : Nat := 0
  bigs : Nat := 0
  bad : Nat := 0
  negZero : Nat := 0
  deriving Repr

/-- The binary64 tree against the exact one, under the policy. -/
partial def agree (t : Tally) : Json → FJson → Tally
  | .number n c x _, .int i =>
    let ok := (if n then -(c * 10 ^ x.toNat : Int) else (c * 10 ^ x.toNat : Int)) == i.toInt && 0 ≤ x
    { t with ints := t.ints + 1, bad := t.bad + (if ok then 0 else 1) }
  | .number n c x _, .float f =>
    let g := Internal.JsonNumber.floatOf n c x
    let nz := f == 0 && f.toBits != g.toBits
    let ok := g.toBits == f.toBits || nz
    { t with floats := t.floats + 1, bad := t.bad + (if ok then 0 else 1), negZero := t.negZero + (if nz then 1 else 0) }
  | .number n c x _, .big n' c' x' =>
    { t with bigs := t.bigs + 1, bad := t.bad + (if n == n' && c == c' && x == x' then 0 else 1) }
  | .arr es, .arr fs =>
    if es.size == fs.size then (es.zip fs).foldl (fun t (e, f) => agree t e f) t else { t with bad := t.bad + 1 }
  | .obj ns es, .obj ms fs =>
    if ns.keys == ms.keys && es.size == fs.size then (es.zip fs).foldl (fun t (e, f) => agree t e f) t
    else { t with bad := t.bad + 1 }
  | .null, .null => t
  | .bool a, .bool b => if a == b then t else { t with bad := t.bad + 1 }
  | .str a, .str b => if a == b then t else { t with bad := t.bad + 1 }
  | _, _ => { t with bad := t.bad + 1 }

/-- Bitwise equal binary64 trees (round trip). -/
partial def sameF : FJson → FJson → Bool
  | .int a, .int b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | .big a b c, .big a' b' c' => a == a' && b == b' && c == c'
  | .arr es, .arr fs => es.size == fs.size && (es.zip fs).all fun (e, f) => sameF e f
  | .obj ns es, .obj ms fs => ns.keys == ms.keys && es.size == fs.size && (es.zip fs).all fun (e, f) => sameF e f
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | _, _ => false

/-! ## Timing -/

@[noinline] def delay {α : Type} (f : α → Nat) (x : α) : Unit → Nat := fun _ => f x

def timeOnce (f : Unit → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let t1 ← IO.monoNanosNow
  return (t1 - t0, r)

def sizeOfTop {α : Type} [WTree α] (j : Option α) : Nat := match j with
  | some j => (WTree.elems j).size + 1
  | none => 0

def median (xs : Array Nat) : Nat := let s := xs.qsort (· < ·); s[s.size / 2]!

def fmt (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (us % 1000 + 1000) |>.drop 1} ms"

def report (name : String) (xs : Array Nat) : IO Unit := do
  let s := xs.qsort (· < ·)
  IO.println s!"  {name}: median {fmt (median xs)}  range {fmt s[0]!} – {fmt s[s.size - 1]!}  (n={xs.size})"

def runPairs (rounds : Nat) (cases : Array (String × (Unit → Nat))) : IO (Array (Array Nat)) := do
  let mut res : Array (Array Nat) := cases.map fun _ => #[]
  -- warm up
  for (_, f) in cases do let _ ← timeOnce f
  for r in [0:rounds] do
    let order := if r % 2 = 0 then (List.range cases.size) else (List.range cases.size).reverse
    for k in order do
      let (t, _) ← timeOnce cases[k]!.2
      res := res.modify k (·.push t)
  for k in [0:cases.size] do report cases[k]!.1 res[k]!
  return res

end NumBench

open NumBench

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", file] =>
    let a ← IO.FS.readBinFile file
    let lib := Json.parseBytes a
    let ex : Option Json := readG a
    let fx : Option FJson := readG a
    match lib, ex, fx with
    | .ok lj, some ej, some fj =>
      IO.println s!"generic copy equals library tree: {lj == ej}"
      let xf : Option ExactFast := readG a
      IO.println s!"exact int path equals library tree: {xf.map (·.j == lj) |>.getD false}"
      let zf : Option Zeroed := readG a
      IO.println s!"zeroed tree has the same shape: {zf.map (fun z => z.j.write.length) |>.getD 0}"
      IO.println s!"library write equals generic write: {lj.write == writeTop ej}"
      let t := agree {} ej fj
      IO.println s!"agreement: {repr t}"
      let w := writeTop fj
      let back : Option FJson := readG w.toUTF8
      IO.println s!"binary64 round trip bitwise: {back.map (sameF fj) |>.getD false}"
      match Json.parseBytes w.toUTF8 with
      | .ok ej2 => IO.println s!"exact read of binary64 text agrees: {repr (agree {} ej2 fj)}"
      | .error _ => IO.println "exact read of binary64 text failed"
      if w.length < 1000 then IO.println w
      IO.println s!"sizes: exact text {(writeTop ej).length}, binary64 text {w.length}"
      IO.println s!"sum exact {sumJ 0 ej} binary64 {sumF 0 fj}"
      return 0
    | _, _, _ => IO.println "read failed"; return 1
  | ["time", file, rounds] =>
    let a ← IO.FS.readBinFile file
    let n := rounds.toNat!
    let some ej := (readG a : Option Json) | return 1
    let some fj := (readG a : Option FJson) | return 1
    IO.println s!"{file}: read"
    let _ ← runPairs n #[
      ("library parseBytes", delay (fun a => match Json.parseBytes a with | .ok (.arr es) => es.size | .ok _ => 1 | _ => 0) a),
      ("generic exact     ", delay (fun a => sizeOfTop (readG a : Option Json)) a),
      ("generic zeroed    ", delay (fun a => match (readG a : Option Zeroed) with | some _ => 1 | none => 0) a),
      ("exact, int path   ", delay (fun a => match (readG a : Option ExactFast) with | some _ => 1 | none => 0) a),
      ("generic binary64  ", delay (fun a => sizeOfTop (readG a : Option FJson)) a),
      ("Doc index only    ", delay (fun a => if (Doc.parseBytes a).isOk then 1 else 0) a)]
    IO.println s!"{file}: write"
    let _ ← runPairs n #[
      ("library write     ", delay (fun j => (Json.write j).utf8ByteSize) ej),
      ("generic exact     ", delay (fun j => (writeTop j).utf8ByteSize) ej),
      ("generic zeroed    ", delay (fun (j : Json) => (writeTop (WZero.mk j)).utf8ByteSize) ej),
      ("generic binary64  ", delay (fun j => (writeTop j).utf8ByteSize) fj)]
    IO.println s!"{file}: read and sum all numbers as floats"
    let _ ← runPairs n #[
      ("exact + floatOf   ", delay (fun a => match (readG a : Option Json) with | some j => (sumJ 0 j).toUInt64.toNat | none => 0) a),
      ("binary64          ", delay (fun a => match (readG a : Option FJson) with | some j => (sumF 0 j).toUInt64.toNat | none => 0) a)]
    return 0
  | ["ctest"] =>
    let cases : List (Bool × Nat × Int) := Id.run do
      let mut l := []
      for c in [0, 1, 7, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 56 - 1, 2 ^ 56, 2 ^ 57 - 1, 2 ^ 57, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 + 3, 10 ^ 40 + 1] do
        for x in [0, 1, -1, 15, -15, 16, -16, 17, -17, 31, -32, 1000, -1000, 10 ^ 30, -(10 ^ 30)] do
          for n in [false, true] do
            l := (n, c, x) :: l
      return l
    let mut bad := 0
    let mut codes : Std.HashSet Nat := {}
    for (n, c, x) in cases do
      let code := encodeC n c x
      if decodeC code != (n, c, x) then bad := bad + 1; IO.println s!"bad {n} {c} {x}"
      codes := codes.insert code
    -- the neighbours of 2^63: which stay small
    for (n, c, x) in [(false, 2 ^ (62 - K) - 1, (0 : Int)), (true, 2 ^ (62 - K) - 1, 0), (false, 2 ^ (62 - K), 0), (false, 2 ^ (57 - K) - 1, 20)] do
      IO.println s!"code of {n} {c} {x}: {encodeC n c x} < 2^63: {decide (encodeC n c x < 2 ^ 63)}"
    for code in [2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 0, 1, 2 ^ 64 - 1] do
      let (n, c, x) := decodeC code
      IO.println s!"decode {code}: {n} {c} {x}; re-encode equal {encodeC n c x == code}"
    IO.println s!"round trip failures {bad} of {cases.length}, distinct codes {codes.size}"
    return (if bad = 0 ∧ codes.size = cases.length then 0 else 1)
  | ["echeck", file] =>
    let a ← IO.FS.readBinFile file
    let some lj := (Json.parseBytes a).toOption | IO.println "read failed"; return 1
    let some xj := (readG a : Option EJson) | IO.println "exact-int read failed"; return 1
    let some x2 := (readG a : Option EJson2) | IO.println "exact-int (2) read failed"; return 1
    let c := eCount {} xj
    let w := writeTop xj
    let lw := lj.write
    let back : Option EJson := readG w.toUTF8
    IO.println s!"{file}: equal to library tree {eToJson xj == lj} (variant 2 {eToJson x2.j == lj}); write byte-identical {w == lw}; re-read equal {back.map (fun b => eToJson b == lj) |>.getD false}"
    IO.println s!"  counts {repr c}; int share of numbers {if c.numbers = 0 then 0 else c.ints * 1000 / c.numbers}/1000, of values {c.ints * 1000 / c.values}/1000"
    IO.println s!"  exp-0 writer byte-identical {writeTop (WFast.mk lj) == lw}"
    let some pj := (readG a : Option PJson) | IO.println "packed read failed"; return 1
    let some pj2 := (readG a : Option PJson2) | IO.println "packed (ii) read failed"; return 1
    let pc := pCount false (0, 0, 0) pj
    let pc2 := pCount true (0, 0, 0) pj2.j
    IO.println s!"  packed (i): equal {pToJson pj == lj}, write identical {writeTop pj == lw}, packed/fallback/noncanonical {pc}"
    IO.println s!"  packed (ii): equal {pToJson pj2.j == lj}, write identical {writeTop pj2 == lw}, packed/fallback/noncanonical {pc2}"
    let some cj := (readG a : Option CJson) | IO.println "C read failed"; return 1
    let some cj2 := (readG a : Option CJson2) | IO.println "C (ii) read failed"; return 1
    let some pj3 := (readG a : Option PJson3) | IO.println "one-pass read failed"; return 1
    let pc3 := pCount true (0, 0, 0) pj3.j
    IO.println s!"  exact one-pass control: equal {((readG a : Option ExactOne).map (·.j == lj)).getD false}"
    IO.println s!"  B(ii) one-pass: equal {pToJson pj3.j == lj}, write identical {writeTop pj3 == lw}, packed/fallback/noncanonical {pc3}"
    let cc := cCount false (0, 0, 0) cj
    let cc2 := cCount true (0, 0, 0) cj2.j
    IO.println s!"  C (i): equal {cToJson cj == lj}, write identical {writeTop cj == lw}, small/big/noncanonical {cc}"
    IO.println s!"  C (ii): equal {cToJson cj2.j == lj}, write identical {writeTop cj2 == lw}, small/big/noncanonical {cc2}"
    IO.println s!"  C fit share by K: {[4,5,6,7].map fun k => (k, cFits k 0 lj)} of {c.numbers}"
    IO.println s!"  B fit share (exp bits, coeff bits): {[(5,58),(6,57),(7,56),(8,55)].map fun (e, b) => ((e, b), fits e b 0 lj)} of {c.numbers}"
    return (if pToJson pj3.j == lj && writeTop pj3 == lw && pc3.2.2 = 0 && cToJson cj == lj && cToJson cj2.j == lj && writeTop cj == lw && writeTop cj2 == lw && cc.2.2 = 0 && cc2.2.2 = 0 && pToJson pj == lj && pToJson pj2.j == lj && writeTop pj == lw && writeTop pj2 == lw && pc.2.2 = 0 && pc2.2.2 = 0 && eToJson xj == lj && eToJson x2.j == lj && w == lw && c.bad = 0 then 0 else 1)
  | ["etime", file, rounds] =>
    let a ← IO.FS.readBinFile file
    let n := rounds.toNat!
    let some ej := (readG a : Option Json) | return 1
    let some xj := (readG a : Option EJson) | return 1
    let some pj := (readG a : Option PJson) | return 1
    let some pj2 := (readG a : Option PJson2) | return 1
    let some cj := (readG a : Option CJson) | return 1
    let some cj2 := (readG a : Option CJson2) | return 1
    IO.println s!"{file}: read"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun a => sizeOfTop (readG a : Option Json)) a),
      ("exact-int         ", delay (fun a => sizeOfTop (readG a : Option EJson)) a),
      ("packed (i)        ", delay (fun a => sizeOfTop (readG a : Option PJson)) a),
      ("packed (ii)       ", delay (fun a => match (readG a : Option PJson2) with | some _ => 1 | none => 0) a),
      ("C code (i)        ", delay (fun a => sizeOfTop (readG a : Option CJson)) a),
      ("C code (ii)       ", delay (fun a => match (readG a : Option CJson2) with | some _ => 1 | none => 0) a)]
    IO.println s!"{file}: write"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun j => (writeTop j).utf8ByteSize) ej),
      ("exact-int         ", delay (fun j => (writeTop j).utf8ByteSize) xj),
      ("exact, exp-0 path ", delay (fun (j : Json) => (writeTop (WFast.mk j)).utf8ByteSize) ej),
      ("packed (i)        ", delay (fun j => (writeTop j).utf8ByteSize) pj),
      ("packed (ii)       ", delay (fun j => (writeTop j).utf8ByteSize) pj2),
      ("C code (i)        ", delay (fun j => (writeTop j).utf8ByteSize) cj),
      ("C code (ii)       ", delay (fun j => (writeTop j).utf8ByteSize) cj2)]
    IO.println s!"{file}: read then write"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun a => match (readG a : Option Json) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("exact-int         ", delay (fun a => match (readG a : Option EJson) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("packed (i)        ", delay (fun a => match (readG a : Option PJson) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("packed (ii)       ", delay (fun a => match (readG a : Option PJson2) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("C code (i)        ", delay (fun a => match (readG a : Option CJson) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("C code (ii)       ", delay (fun a => match (readG a : Option CJson2) with | some j => (writeTop j).utf8ByteSize | none => 0) a)]
    return 0
  | ["otime", file, rounds] =>
    let a ← IO.FS.readBinFile file
    let n := rounds.toNat!
    let some ej := (readG a : Option Json) | return 1
    let some pj := (readG a : Option PJson3) | return 1
    IO.println s!"{file}: read"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun a => sizeOfTop (readG a : Option Json)) a),
      ("B(ii) one-pass    ", delay (fun a => match (readG a : Option PJson3) with | some _ => 1 | none => 0) a),
      ("exact, one-pass   ", delay (fun a => match (readG a : Option ExactOne) with | some _ => 1 | none => 0) a)]
    IO.println s!"{file}: write"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun j => (writeTop j).utf8ByteSize) ej),
      ("B(ii) one-pass    ", delay (fun j => (writeTop j).utf8ByteSize) pj),
      ("exact, writer fast", delay (fun (j : Json) => (writeTop (WFast.mk j)).utf8ByteSize) ej)]
    IO.println s!"{file}: read then write"
    let _ ← runPairs n #[
      ("exact Json        ", delay (fun a => match (readG a : Option Json) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("B(ii) one-pass    ", delay (fun a => match (readG a : Option PJson3) with | some j => (writeTop j).utf8ByteSize | none => 0) a),
      ("exact, both fast  ", delay (fun a => match (readG a : Option ExactOne) with | some j => (writeTop (WFast.mk j.j)).utf8ByteSize | none => 0) a)]
    return 0
  | ["mem", mode, file] =>
    let a ← IO.FS.readBinFile file
    match mode with
    | "exact" => let j : Option Json := readG a; IO.println s!"{sizeOfTop j} {(j.map writeTop).getD "" |>.length}"
    | "binary64" => let j : Option FJson := readG a; IO.println s!"{sizeOfTop j} {(j.map writeTop).getD "" |>.length}"
    | "exactread" => let j : Option Json := readG a; IO.println s!"{sizeOfTop j}"
    | "exactfastread" => let j : Option ExactFast := readG a; IO.println s!"{j.isSome}"
    | "file" => IO.println s!"{a.size}"
    | "packread" => let j : Option PJson := readG a; IO.println s!"{sizeOfTop j}"
    | "pack2read" => let j : Option PJson2 := readG a; IO.println s!"{j.isSome}"
    | "onepassread" => let j : Option PJson3 := readG a; IO.println s!"{j.isSome}"
    | "cread" => let j : Option CJson := readG a; IO.println s!"{sizeOfTop j}"
    | "c2read" => let j : Option CJson2 := readG a; IO.println s!"{j.isSome}"
    | "exintread" => let j : Option EJson := readG a; IO.println s!"{sizeOfTop j}"
    | "binary64read" => let j : Option FJson := readG a; IO.println s!"{sizeOfTop j}"
    | _ => IO.println "mode?"
    return 0
  | _ => IO.println "numbench check FILE | time FILE ROUNDS | mem MODE FILE"; return 1
