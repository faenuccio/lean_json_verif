import JsonLib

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
  | ["mem", mode, file] =>
    let a ← IO.FS.readBinFile file
    match mode with
    | "exact" => let j : Option Json := readG a; IO.println s!"{sizeOfTop j} {(j.map writeTop).getD "" |>.length}"
    | "binary64" => let j : Option FJson := readG a; IO.println s!"{sizeOfTop j} {(j.map writeTop).getD "" |>.length}"
    | "exactread" => let j : Option Json := readG a; IO.println s!"{sizeOfTop j}"
    | "exactfastread" => let j : Option ExactFast := readG a; IO.println s!"{j.isSome}"
    | "binary64read" => let j : Option FJson := readG a; IO.println s!"{sizeOfTop j}"
    | _ => IO.println "mode?"
    return 0
  | _ => IO.println "numbench check FILE | time FILE ROUNDS | mem MODE FILE"; return 1
