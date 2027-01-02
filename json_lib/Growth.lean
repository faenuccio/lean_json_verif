import JsonLib
import JsonLib.Interop
import Routines
import Parity

/-!
# Do the time and the memory grow linearly?

The theorems say nothing about time. This program measures every function whose time depends on the size of its input, for
inputs of size `n` and `4 * n`, and fails if the second takes more than 10 times as long: about 4 is linear, 16 is quadratic.
The usual cause of the latter is an array that is copied at every `push` because there is a second reference to it. A failure
is measured again with the same sizes, so that a busy moment of the machine does not count, and if it fails again, for other
sizes: an input that no longer fits into the cache of the processor makes one step slower, most of all while other programs use
the memory, but a quadratic time makes every step slower. So the case is measured for four and sixteen times the size, and fails
if that also takes more than 10 times as long: whatever sum of powers of the size `m` fails for the size fails there too, as its
ratio for `m` and `4 * m` only grows with `m`.

That is not done where sixteen times the size would pass the largest size of the case (`Case.largest`): for the objects whose
names have the same hash, of which there are 65536, for `at?` on every text (on many objects it becomes slower from 838861 on, see
the case), and for the walks from entry to entry through the index of many objects (`at?`, `for`, `foldElems`), not of the other
texts. For those walks on many objects, the index of 640000 objects (25.6 MB) fits into the last level of the cache of some
machines of the CI only at some moments, as they share it with others, and that of 2560000 objects (102 MB) does not. There the
same walk over 640000 objects took 3774 µs in one measurement and 12420 µs in another of the same job, and over 2560000 objects 13
times as long as over 640000 (19 to 22 ns for each object, against 4.7 to 6.9 ns for 160000). So four and sixteen times the size
measure the memory of the machine more than the walk, and failed. Such a case is measured instead for a quarter of the size and
the size (40000 and 160000 objects, 1.6 and 6.4 MB of index), with each timed run repeated `k` times so that the size takes at
least 4 ms, and fails if the size takes more than 6.4 times as long (`tooSlowSmaller`). That guarantee is weaker, and only for
times `a * m + b * m ^ 2`: each of them that is more than 10 times as long for four times the size is more than 6.4 times as long
for the size as for a quarter of it, and a linear time is about 4 times as long (4.0 to 4.5 on a Mac). A higher power that fails
for the size can pass there: a time `a * m + d * m ^ 3` that is 10 to 28 times as long for four times the size is less than 6.4
times as long for the size as for a quarter of it, and the bound that would catch it, about 4.4, is within what linear times
measure. If the sizes of the case are fixed, or neither pair can be measured, it fails after the second measurement. Above half a
second the cache cannot explain it, and a failure counts at once. Every pair measured after a failure is printed (`again:`), also
when the case passes.

Before that it checks that no function gives 0 for all its texts, as it does if the input is not what was meant, and
one text in which the entries of the index do not fit into 63 bits (`JsonLib.Internal.Packed`), since the other tests
have no text that is so long; and strings of up to 70 bytes with one character or byte at every place that is not ASCII, as
the C compiler takes many bytes at a time there (32 on x86-64, and 4 for what is left). The same for writing: strings with one
character at every place that may need an escape. And whether a long string needs an escape, and where plain bytes, whitespace and
digits end, must be seen much faster than characters are counted, and `lowestBit` must be one instruction: this is so only as long
as the C compiler takes many bytes at a time and recognises the forms of `JsonLib.Internal.Marks`. So `lake test` fails with a
compiler that does not, such as that of Lean 4.34 and before, gcc, or a build without optimisation. The ends found 16 bytes at a
time are compared with the model that goes byte by byte. The trees that `Json.parseBytes` reads straight from the text are
compared with those of the index, and so is the peak of memory while they are read (`memoryFailures`).

`lake test` runs it, after the routines in C are compared with their definitions (`Routines.lean`); `lake exe growth -v`
shows all times.
-/

open JsonLib

namespace Growth

/-- A measurement: `prepare n` makes an input of size `n`, which is not timed, and returns what is. (It is in `IO`, since
otherwise the compiler makes one function of both, and the input is made while the time is taken.) -/
structure Case where
  name : String
  prepare : Nat → IO (Unit → Nat)
  /-- The size to begin with. -/
  size : Nat := 10000
  /-- Whether a larger size may be taken if the time is short. -/
  grows : Bool := true
  /-- The largest size to measure again for, or 0 for none: beyond it the input is not what is meant, or leaves the cache. A case
  that cannot be measured again for four and sixteen times the size is measured again for a quarter of the size and the size,
  which catches quadratic times but not all higher powers (see the top of this file). -/
  largest : Nat := 0

@[noinline] def delay {α : Type} (f : α → Nat) (x : α) : Unit → Nat := fun _ => f x

/-- `run` for what `input n` gives. -/
def case {α : Type} (name : String) (input : Nat → α) (run : α → Nat) : Case where
  name := name
  prepare n := return delay run (input n)

/-! ## Texts -/

def list (n : Nat) (f : Nat → String) : String := ",".intercalate ((List.range n).map f)

/-- JSON texts whose length is proportional to `n`. -/
def texts : List (String × (Nat → String)) := [
  ("numbers", fun n => "[" ++ list n toString ++ "]"),
  ("decimals", fun n => "[" ++ list n (fun i => s!"{i}.25e-3") ++ "]"),
  ("strings", fun n => "[" ++ list n (fun i => s!"\"a{i}\\n\\u00e9\"") ++ "]"),
  ("nested arrays", fun n => "".pushn '[' n ++ "".pushn ']' n),
  ("nested objects", fun n => String.join (List.replicate n "{\"a\":") ++ "0" ++ "".pushn '}' n),
  ("many objects", fun n => "[" ++ list n (fun i => s!"\{\"a\":{i},\"b\":[]}") ++ "]"),
  ("one object", fun n => "{" ++ list n (fun i => s!"\"{i}\":{i}") ++ "}"),
  ("repeated name", fun n => "{" ++ list n (fun i => s!"\"{i}\":{i}") ++ ",\"0\":1}"),
  ("same name", fun n => "{" ++ list n (fun i => s!"\"a\":{i}") ++ "}"),
  ("lone surrogates", fun n => "{" ++ list n (fun i => s!"\"\\ud800{i}\":\"\\udfff\"") ++ "}"),
  ("long string", fun n => "\"".pushn 'a' (10 * n) ++ "\""),
  ("long string with escapes", fun n => "\"" ++ String.join (List.replicate n "ab\\n\\ud83d\\ude00") ++ "\""),
  ("lines", fun n => "[1" ++ String.join (List.replicate n "\n ,\r\n 1") ++ "]")]

/-- `String.hash` goes on with the same value after either part of a pair. -/
def sameHashPairs : List (String × String) := [
  (":@k40([]'^Et_;.)", "A@z<rhUiz ;pInj9"), ("4xvD^E*j,jX.w(@3", ")|F~'9(7$-]S5eCn"),
  ("t#BMGl/GHW#D.XF&", "8Ge_TTMizDl35y+["), ("[Og2De;q ]^<5Jv2", "WDyb&^.p,syiV@Bu"),
  (",wYW&s~0etJr$tQ,", "dpuT#t6flw|Ne>-W"), ("i]Bt:81Xnf5=9jYw", "aLz/G7zV,Dhz3.Xp"),
  ("ma'.G9^@/C0(hWf+", "RWbSAS%$$WTYiQp~"), ("Lv[My&w:Z+TCN56J", "-8sEhH-~yJAw#M[R"),
  ("of4xWcL|yT@Mne^i", "kd/3aUB'@Hb(n M8"), ("h8>mcT-8;z;D8)G=", "g>9)l6wVxbk:x;KY"),
  ("JGBu!lbjGQ!H#E|Q", "V+1Xa^/_;$t(=Ff,"), ("w&rLHR2i<suL0bi#", "h9iN:Fnw&2CmN!?D"),
  ("d[rgg@Y7Z)pd>9X8", "TGwd|]ZI|VK!:LzN"), ("9zpiGs?:/XE)J(Pt", "3C84s4qvB,Y~,EXm"),
  ("ZkmJ2]X!5^2#Ir 7", "se^<*(.MHeK:(RBV"), ("fOPGmQle+]zxY:YP", "8kQJU!1MG8hk)yd.")]

/-- Different names for different `i < 65536`, all with the same hash value. -/
def sameHash (i : Nat) : String :=
  String.join (sameHashPairs.zipIdx.map fun ((a, b), k) => if i.testBit k then b else a)

#guard sameHash 0 != sameHash 40961 && hash (sameHash 0) == hash (sameHash 40961) && hash (sameHash 0) == hash (sameHash 65535)

/-- Objects with repeated names, and with names chosen to have the same hash value: the size to begin with, smaller for long
names, and the largest size (`sameHash` has 65536 names). -/
def objects : List (String × Nat × Nat × (Nat → String)) :=
  let object (names : List String) : String := "{" ++ ",".intercalate (names.map fun s => s!"\"{s}\":1") ++ "}"
  [("names twice", 10000, 0, fun n => object ((List.range n ++ List.range n).map toString)),
   ("each name twice in a row", 10000, 0, fun n => object ((List.range (2 * n)).map fun i => toString (i / 2))),
   ("same hash", 1000, 65536, fun n => object ((List.range n).map sameHash)),
   ("same hash, first again", 1000, 65535, fun n => object ((List.range n ++ [0]).map sameHash)),
   ("same hash, names twice", 1000, 65536, fun n => object ((List.range n ++ List.range n).map sameHash)),
   ("names twice, then two with the same hash", 10000, 0, fun n =>
     object ((List.range n ++ List.range n).map toString ++ [sameHash 0, sameHash 1]))]

/-- How a text is spoiled, always at its end: all of it has been read when the error is found. -/
def faults : List (String × (String → ByteArray)) := [
  ("without its last byte", fun s => s.toUTF8.extract 0 (s.utf8ByteSize - 1)),
  ("followed by x", fun s => (s ++ "x").toUTF8),
  ("followed by a byte that is not UTF-8", fun s => (s.toUTF8.extract 0 (s.utf8ByteSize - 1)).push 0xFF)]

def optionSets : List (String × ReadOptions) := [
  ("default", {}),
  ("first", { repeatedNames := .keepFirst, loneSurrogates := .replace }),
  ("last", { repeatedNames := .keepLast, loneSurrogates := .replace }),
  ("reject", { repeatedNames := .reject, loneSurrogates := .reject }),
  ("all", { repeatedNames := .keepAll, loneSurrogates := .onAccess }),
  ("limits", { limits := ⟨some (10 ^ 9), some (10 ^ 9), some (10 ^ 9), some (10 ^ 9)⟩ }),
  ("depth 1", { limits := { maxDepth := some 1 } })]

/-! ## What is done with them -/

def parseErrorSize (e : ParseError) : Nat := e.pos.offset + e.pos.line

def docSize (o : ReadOptions) (a : ByteArray) : Nat := match Doc.parseBytes a o with
  | .ok d => d.packed.size | .error e => parseErrorSize e
def treeSize (o : ReadOptions) (a : ByteArray) : Nat := match Json.parseBytes a o with
  | .ok j => j.members.size | .error e => parseErrorSize e

def treeOf (s : String) : Json :=
  match Json.parse s { repeatedNames := .keepLast, loneSurrogates := .replace } with
  | .ok j => j | .error _ => .null

def docOf (s : String) : Option Doc := (Doc.parse s).toOption

def errorSize (e : DecodeError) : Nat := e.path.size
def resultSize {α : Type} (f : α → Nat) : Except ReadError α → Nat
  | .ok x => f x | .error (.parse e) => parseErrorSize e | .error (.decode e) => errorSize e

/-- For each text: parsing with all options, and with each fault. -/
def parsing : List Case := texts.flatMap fun (t, text) =>
  optionSets.flatMap (fun (o, options) => [
    case s!"Doc.parseBytes, {o}: {t}" (fun n => (text n).toUTF8) (docSize options),
    case s!"Json.parse, {o}: {t}" (fun n => (text n).toUTF8) (treeSize options)]) ++
  faults.map fun (f, spoil) => case s!"Doc.parseBytes: {t}, {f}" (fun n => spoil (text n)) (docSize {})

/-- Texts against the guesses of `Json.parse`, which reads a tree straight from the text where it can
(`JsonLib.Internal.direct`): the names of an object are compared with those of the last object with the same first name, its
values get as much room as that object has names, and those of an array as much as the last array had elements, both at most 16,
and less inside each other. -/
def guesses : List (String × (Nat → String)) := [
  ("objects whose second name alternates", fun n => "[" ++ list n (fun i => s!"\{\"a\":1,\"b{i % 2}\":2,\"c\":3}") ++ "]"),
  ("objects that differ in the last of 20 names", fun n =>
    "[" ++ list (n / 4) (fun i => "{" ++ list 20 (fun k => s!"\"k{k}\":{k}") ++ s!",\"z{i % 3}\":0}") ++ "]"),
  ("a large object, then small ones with its first name", fun n =>
    "[{" ++ list n (fun i => s!"\"a{i}\":1") ++ "}," ++ list n (fun _ => "{\"a0\":1}") ++ "]"),
  ("large and small objects with the same first name, in turn", fun n =>
    "[" ++ list (n / 100 + 1) (fun _ => "{" ++ list 100 (fun i => s!"\"a{i}\":1") ++ "},{\"a0\":1}") ++ "]"),
  ("objects with a new first name each", fun n => "[" ++ list n (fun i => s!"\{\"k{i}\":1,\"b\":2}") ++ "]"),
  ("a long array, then short ones", fun n => "[[" ++ list n toString ++ "]," ++ list n (fun _ => "[1]") ++ "]"),
  ("nested objects with the same two names", fun n =>
    String.join (List.replicate n "{\"a\":1,\"b\":") ++ "0" ++ "".pushn '}' n),
  ("an object of n names, then objects with its first name inside each other", fun n =>
    "[{" ++ list n (fun i => s!"\"a{i}\":1") ++ "}," ++ String.join (List.replicate n "{\"a0\":") ++ "0" ++ "".pushn '}' n ++ "]"),
  ("an array of n elements, then arrays inside each other", fun n =>
    "[[" ++ list n toString ++ "]," ++ "".pushn '[' n ++ "".pushn ']' n ++ "]")]

/-- For each of them: `Json.parse` with two sets of options, and with each fault, after which the tree is read again by way of
the index. -/
def direct : List Case := guesses.flatMap fun (t, text) =>
  [case s!"Json.parse: {t}" (fun n => (text n).toUTF8) (treeSize {}),
   case s!"Json.parse, first: {t}" (fun n => (text n).toUTF8) (treeSize { repeatedNames := .keepFirst, loneSurrogates := .replace })] ++
  faults.map fun (f, spoil) => case s!"Json.parse: {t}, {f}" (fun n => spoil (text n)) (treeSize {})

/-- Trees of objects with repeated names. (Names that occur once, and one that occurs again at the end, are among the texts.) -/
def repeated : List Case := objects.flatMap fun (t, size, largest, text) =>
  optionSets.map fun (o, options) =>
    { case s!"Json.parse, {o}: {t}" (fun n => (text n).toUTF8) (treeSize options) with size, largest }

def runIO (act : IO Nat) : Nat := match unsafe unsafeEIO act with
  | .ok n => n | .error _ => 0

def stream (j : Json) (o : WriteOptions) : Nat := runIO do
  let buffer ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  j.writeTo (IO.FS.Stream.ofBuffer buffer) o
  return (← buffer.get).data.size

/-- `f` for a stream with these bytes. -/
def reading (f : IO.FS.Stream → IO Nat) (a : ByteArray) : Nat := runIO do
  f (IO.FS.Stream.ofBuffer (← IO.mkRef { data := a }))

def canonicalSize (j : Json) : Nat := match j.writeCanonical with
  | .ok s => s.utf8ByteSize | .error e => errorSize e

/-- For each text: what can be done with its tree. -/
def trees : List Case := texts.flatMap fun (t, text) =>
  let tree (name : String) (f : Json → Nat) : Case := case s!"{name}: {t}" (fun n => treeOf (text n)) f
  [tree "write" fun j => j.write.utf8ByteSize,
   tree "write, indented" fun j => (j.write { layout := .indent 0, asciiOnly := true }).utf8ByteSize,
   tree "writeBytes" fun j => j.writeBytes.size,
   tree "writeTo" fun j => stream j {},
   tree "appendTo" fun j => (j.appendTo "x").utf8ByteSize,
   tree "get? and at?" fun j => (j.get? "0").isSome.toNat + (j.at? (j.write.utf8ByteSize / 8)).isSome.toNat,
   tree "writeCanonical" canonicalSize,
   tree "hash" fun j => (hash j).toNat,
   tree "toLean" fun j => match j.toLean with | .arr es => es.size | .obj m => m.size | _ => 0,
   tree "ofLean after toLean" fun j => (Json.ofLean j.toLean).members.size,
   case s!"==: {t}" (fun n => (treeOf (text n), treeOf (text n))) fun (j, j') => (j == j').toNat]

/-- The value or name that stands last in the text. -/
def lastNode (d : Doc) : Option d.Node := d.node? (2 * (d.packed.size - 1))

/-- For each text: what can be done with the nodes of its document. -/
def documents : List Case := texts.flatMap fun (t, text) =>
  let node (name : String) (f : (d : Doc) → Nat) : Case :=
    case s!"{name}: {t}" (fun n => docOf (text n)) (·.elim 0 f)
  -- `for` and `foldElems` walk from entry to entry through the index: four and sixteen times the size of many objects (640000
  -- and 2560000) measure the memory of the machines of the CI more than the walk (see the top of this file). Only there.
  let walk : Nat := if t = "many objects" then 640000 else 0
  let size {d : Doc} {α : Type} (f : α → Nat) : Except d.Error α → Nat | .ok x => f x | .error e => errorSize e.locate
  [node "toJson" fun d => size (·.members.size) d.root.toJson,
   node "elems?" fun d => size (·.foldl (fun k m => k + m.start) 0) d.root.elems?,
   { node "for" fun d => size id (show Except d.Error Nat from do
       let mut k := 0
       for m in d.root do k := k + m.start
       return k) with largest := walk },
   { node "foldElems" fun d => size id (d.root.foldElems (fun k m => .ok (k + m.start)) 0) with largest := walk },
   node "foldMembers" fun d => size id (d.root.foldMembers (fun k m v => .ok (k + m.start + v.start)) 0),
   node "num?, int?, nat? and float? of the elements" fun d => size id (show Except d.Error Nat from do
     let mut k := 0
     for m in d.root do
       k := k + (m.num?.toOption.elim 0 (·.coeff)) + (m.int?.toOption.elim 0 (·.toNat)) + (m.nat?.toOption.getD 0) +
         (m.float?.toOption.elim 0 (·.toBits.toNat))
     return k % 1000),
   node "position of the last entry" fun d => (lastNode d).elim 0 (·.position.offset),
   node "decode? Json" fun d => (d.decode? Json).toOption.elim 0 (·.members.size),
   node "members?" fun d => size (·.size) d.root.members?,
   node "allMembers?" fun d => size (·.size) d.root.allMembers?,
   node "get?" fun d => size (fun m => m.elim 0 (·.start)) (d.root.get? "0"),
   -- Much slower from 640000 to 2560000 objects: from 838861 objects on the array has 2^22 entries or more, so its own entry
   -- does not fit into 63 bits (`JsonLib.Internal.Packed`), and `at?.find` computes `stopSlot` from it, a division of a large
   -- number, at every step: 29 ns for each element in place of 2. Still linear, so the check stops before that size (and the
   -- walk leaves the cache there, as for `for`).
   { node "at?" fun d => size (fun m => m.elim 0 (·.start)) (d.root.at? (d.packed.size / 2)) with largest := 640000 },
   node "str?" fun d => size String.utf8ByteSize d.root.str?,
   node "units?" fun d => size Array.size d.root.units?,
   node "source" fun d => d.root.source.size,
   node "locate the last entry" fun d =>
     (lastNode d).elim 0 fun m => errorSize (Doc.Error.locate (d := d) ⟨m, .loneSurrogate⟩)]

/-! ## Derived readers and writers -/

structure Item where
  id : Nat
  name : String
  tags : Array String := #[]
  size? : Option Nat
  price : Option Float
  deriving FromJson, ToJson

structure Wide where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  a9 : Nat
  b0 : Option Nat
  b1 : Option Nat
  b2 : Option Nat
  b3 : Option Nat
  b4 : Option Nat
  b5 : Option Nat
  b6 : Option Nat
  b7 : Option Nat
  b8 : Option Nat
  b9 : Option Nat
  c0 : Nat := 0
  c1 : Nat := 1
  c2 : Nat := 2
  c3 : Nat := 3
  c4 : Nat := 4
  c5 : Nat := 5
  c6 : Nat := 6
  c7 : Nat := 7
  c8 : Nat := 8
  c9 : Nat := 9
  deriving FromJson, ToJson

/-! The time for deriving itself, for a type with 100 fields. Lean counts what it allocates ("heartbeats"), which does not depend
on the speed of the machine. `FromJson` and `ToJson` need at most 5000 each. With the whole reader in one function it was more than
160000, and with names that the kernel compares as strings more than 20000. The kernel counts only if it does not run beside the
rest, so `Elab.async` is off. -/

open Lean Elab Command in
/-- `fields% T n`: a structure `T` with `n` fields. -/
elab "fields% " T:ident n:num : command => do
  let fields ← (Array.range n.getNat).mapM fun i => do
    let t := #[← `(Nat), ← `(String), ← `(Bool), ← `(Option Nat)][i % 4]!
    `(Parser.Command.structExplicitBinder| ($(mkIdent (.mkSimple s!"field{i}")) : $t))
  elabCommand (← `(structure $T where $[$fields:structExplicitBinder]*))

fields% Wide100 100

set_option Elab.async false in
set_option maxHeartbeats 20000 in
deriving instance FromJson for Wide100

set_option Elab.async false in
set_option maxHeartbeats 20000 in
deriving instance ToJson for Wide100

/-! The depth of the terms for a writer grows with the number of fields, inherited ones included, and deriving raises `maxRecDepth` by
it. With half the usual limit this takes half the fields. -/

fields% Wide130 130

structure Inherits130 extends Wide130 where
  last : Nat

set_option maxRecDepth 256 in
deriving instance ToJson for Wide130

set_option maxRecDepth 256 in
deriving instance ToJson for Inherits130

inductive Shape where
  | empty
  | circle (radius : Nat) (label : Option String)
  | square : Nat → Shape
  | box : Nat → Shape → Shape
  | group (parts : Array Shape)
  deriving FromJson, ToJson

/-- Read by hand, with a search for each field. -/
structure Pair where
  a : Nat
  b : Option Nat
instance : FromJson Pair where
  read n := return { a := ← n.field Nat "a", b := ← n.field (Option Nat) "b" }

/-- Two types that differ only in the number of fields, and the same extended, which refuse an unknown member as well. -/
structure Fields32 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 : Option Nat)
  deriving FromJson
structure Fields128 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33
   f34 f35 f36 f37 f38 f39 f40 f41 f42 f43 f44 f45 f46 f47 f48 f49 f50 f51 f52 f53 f54 f55 f56 f57 f58 f59 f60 f61 f62 f63 f64 f65
   f66 f67 f68 f69 f70 f71 f72 f73 f74 f75 f76 f77 f78 f79 f80 f81 f82 f83 f84 f85 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97
   f98 f99 f100 f101 f102 f103 f104 f105 f106 f107 f108 f109 f110 f111 f112 f113 f114 f115 f116 f117 f118 f119 f120 f121 f122 f123
   f124 f125 f126 f127 : Option Nat)
  deriving FromJson
structure Strict32 extends Fields32 deriving FromJson
structure Strict128 extends Fields128 deriving FromJson

/-- The number of elements in which there is an error. -/
def errorsIn (α : Type) [FromJson α] (d : Option Doc) : Nat :=
  match d with
  | some d => match d.root.elems? with
    | .ok ms => ms.foldl (fun k m => match FromJson.read (α := α) m with | .ok _ => k | .error _ => k + 1) 0
    | .error _ => 0
  | none => 0

/-- Many objects with an error in each, read as a type with 32 and as one with 128 fields. The sizes are always these two, however fast
the machine is. -/
def perField (name object : String) (small large : Option Doc → Nat) (o : ReadOptions := {}) : Case where
  name := name
  size := 32
  grows := false
  prepare n :=
    let d := (Doc.parse s!"[{",".intercalate (List.replicate 40000 object)}]" o).toOption
    return if n ≤ 32 then delay small d else delay large d

/-- The constructor found for the text. An error counts as 1. -/
def constructorIn (text : String) : Case :=
  case s!"variant: {text}, n names" (fun n => (docOf text, (Array.range n).map toString)) fun (d, names) => match d with
    | some d => match d.root.variant #[] names with | .ok v => v.1 | .error _ => 1
    | none => 0

def item (i : Nat) : Item := { id := i, name := s!"n{i}", tags := #["a", "b"], size? := some i, price := none }
def wide (i : Nat) : Wide :=
  ⟨i, 1, 2, 3, 4, 5, 6, 7, 8, 9, i, none, none, none, none, none, none, none, none, none, 0, 1, 2, 3, 4, 5, 6, 7, 8, i⟩
def shape (i : Nat) : Shape := if i % 2 = 0 then .box i (.circle i "c") else .empty
/-- `n` shapes, each inside the one before. -/
def deep (n : Nat) : Shape := n.fold (fun i _ s => .box i s) .empty

def Shape.count : Shape → Nat | .group ps => ps.size | .box i _ => i | _ => 0

/-- The bytes in pieces of `n` bytes. -/
def cut (n : Nat) (a : ByteArray) : List ByteArray :=
  (List.range ((a.size + n - 1) / n)).map fun i => a.extract (n * i) (n * i + n)

/-- Texts with one token, or one gap between tokens, that goes through all pieces. -/
def longTokens : List (String × (Nat → String)) := [
  ("long number", fun n => "[".pushn '7' (10 * n) ++ "." |>.pushn '3' (10 * n) |>.append "]"),
  ("long string of two bytes each", fun n => "\"".pushn 'é' (5 * n) ++ "\""),
  ("space after [", fun n => "[".pushn ' ' (10 * n) ++ "1]"),
  ("space after {", fun n => "{".pushn ' ' (10 * n) ++ "\"a\":1}"),
  ("space after a name", fun n => "{\"a\"".pushn ' ' (10 * n) ++ ":1}"),
  ("space at both ends", fun n => "".pushn ' ' (10 * n) ++ "1" |>.pushn ' ' (10 * n))]

/-- For each text: reading it in small pieces, also with an error at the end of the last one. -/
def pieces : List Case := (texts ++ longTokens).flatMap fun (t, text) =>
  let read (name : String) (n : Nat) (o : ReadOptions) (spoil : String → ByteArray := String.toUTF8) : Case :=
    case s!"Reader, {name}: {t}" (fun k => cut n (spoil (text k))) fun ps =>
      match Reader.read ps o with | .ok d => d.packed.size | .error e => parseErrorSize e
  [read "one byte at a time" 1 {},
   read "100 bytes at a time, skipBom and maxBytes" 100 { skipBom := true, limits := { maxBytes := some (10 ^ 9) } }] ++
  faults.map fun (f, spoil) => read s!"20 bytes at a time, {f}" 20 {} spoil

/-- For each text: reading it from a stream. -/
def streams : List Case := texts.map fun (t, text) =>
  case s!"parseStream: {t}" (fun n => (text n).toUTF8) <| reading fun h => do
    match ← Doc.parseStream h with | .ok d => return d.packed.size | .error e => return parseErrorSize e

/-- Typed lines and `fromSlice?` on runs of blank lines and of white space, whose tests for a blank line and for white space
after a value must not look beyond the line (#271). -/
def typedLineCases : List Case :=
  let count (acc : Nat) (k : Nat) (r : Except ReadError (Array Nat)) : Nat :=
    acc + k + match r with | .ok xs => xs.size | .error _ => 1
  let texts : List (String × (Nat → String)) := [
    ("blank lines", fun n => "".pushn '\n' n),
    ("lines of one space", fun n => String.join (List.replicate n " \n")),
    ("lines of CR LF", fun n => String.join (List.replicate n "\r\n")),
    ("values with white space after them", fun n => String.join (List.replicate n "[1]   \n\n\n")),
    ("a value and then blank lines", fun n => "[1]" ++ "".pushn '\n' n ++ "[2]")]
  (texts.flatMap fun (name, text) =>
    [case s!"readLinesParallel, one task: {name}" (fun n => (text n).toUTF8) fun a =>
       (readLinesParallel (Array Nat) a Prod.mk {} 1).foldl (fun acc (k, r) => count acc k r) 0] ++
    [false, true].map fun blocks =>
      case s!"typed foldLines{if blocks then " in blocks" else ""}: {name}" (fun n => (text n).toUTF8) <| reading fun h =>
        foldLines (Array Nat) h (fun acc k r => return count acc k r) 0 (blocks := blocks)) ++
  [case "fromSlice?: a value followed by a long run of white space outside the part, read many times"
     (fun n => ("[1]" ++ "".pushn ' ' n).toUTF8) fun a =>
     (List.range (a.size / 4)).foldl (fun acc _ => acc + match fromSlice? (Array Nat) a 0 3 with
       | .ok xs => xs.size | .error _ => 0) 0,
   case "fromSlice?: a value and then white space up to the end of the part"
     (fun n => ("[1]" ++ "".pushn ' ' n ++ "\n" ++ "".pushn ' ' n).toUTF8) fun a =>
     (List.range 100).foldl (fun acc _ => acc + match fromSlice? (Array Nat) a 0 (a.size / 2) with
       | .ok xs => xs.size | .error _ => 0) 0]

/-- JSON Lines, in pieces of `size` bytes, and from a stream, line by line and in blocks. -/
def lineCases : List Case :=
  let lines (name : String) (size : Nat) (o : ReadOptions) (text : Nat → String) : Case :=
    case s!"LineReader: {name}" (fun n => cut size (text n).toUTF8) fun ps => (LineReader.read ps o).foldl (init := 0)
      fun k (n, r) => k + n + match r with | .ok d => d.packed.size | .error e => parseErrorSize e
  let folds (name : String) (o : ReadOptions) (text : Nat → String) : List Case := [false, true].map fun blocks =>
    case s!"foldLines{if blocks then " in blocks" else ""}: {name}" (fun n => (text n).toUTF8) <| reading fun h =>
      Doc.foldLines h (init := 0) (o := o) (blocks := blocks)
        fun k n r => return k + n + match r with | .ok d => d.packed.size | .error e => parseErrorSize e
  let long (n : Nat) (stop : String) : String := "[1]\n[" ++ list n toString ++ stop
  let many (n : Nat) : String := String.join ((List.range n).map fun i => s!"[{i}]\n")
  let bound (n : Nat) : ReadOptions := { skipBom := true, limits := { maxBytes := some n } }
  [lines "many lines, 10 bytes at a time" 10 {} many,
   lines "many lines, in one piece" (10 ^ 9) {} many,
   lines "many lines, all over the limit" 100 (bound 2) many,
   lines "many lines, all wrong" 100 {} fun n => "".pushn '\n' n ++ String.join (List.replicate n "[1,\n"),
   lines "a long line, one byte at a time" 1 {} (long · "]"),
   lines "a long line, 100 bytes at a time, with a limit" 100 (bound (10 ^ 9)) (long · "]"),
   lines "a long line, one byte at a time, over the limit" 1 (bound 1000) (long · "]"),
   lines "a long line with an error at its end" 10 {} (long · "x"),
   lines "a long line of white space" 10 {} fun n => "".pushn ' ' (10 * n)] ++
  folds "many lines" {} many ++ folds "many lines, all over the limit" (bound 2) many ++
  folds "a long line" {} (long · "]") ++ folds "a long line, over the limit" (bound 1000) (long · "]") ++
  folds "a long line with an error at its end" {} (long · "x") ++ typedLineCases

/-- Functions with inputs of their own. -/
def others : List Case :=
  let typed (name : String) (α : Type) [FromJson α] (f : α → Nat) (text : Nat → String) (o : ReadOptions := {}) : Case :=
    case s!"fromString?: {name}" text fun s => resultSize f (fromString? α s o)
  let array (n : Nat) (f : Nat → String) : String := "[" ++ list n f ++ "]"
  let writes (name : String) {α : Type} [ToJson α] (x : Nat → α) : Case :=
    case s!"toJsonString: {name}" x fun x => (toJsonString x).utf8ByteSize
  let itemText (i : Nat) : String := s!"\{\"id\":{i},\"name\":\"n{i}\",\"tags\":[\"a\"],\"price\":null}"
  let rest : String := "\"name\":\"n\",\"price\":1}"
  let shallow (c : Case) : Case := { c with size := 100 }
  let object (n : Nat) : Json := treeOf ("{" ++ list n (fun i => s!"\"{i}\":{i}") ++ "}")
  let toFloat (name : String) (text : Nat → String) : Case :=
    case s!"toFloat: {name}" (fun n => treeOf (text n)) fun j => j.num?.elim 0 (·.toFloat.toBits.toNat)
  let canonical (name : String) (text : Nat → String) : Case :=
    case s!"writeCanonical: {name}" (fun n => treeOf (text n)) canonicalSize
  let number (name : String) (f : JsonNumber → Nat) (text : Nat → String) : Case :=
    case s!"{name}" (fun n => treeOf (text n)) fun j => j.num?.elim 0 f
  let digits (n : Nat) : String := "".pushn '7' n
  let onRoot (name : String) (text : Nat → String) (f : (d : Doc) → Nat) : Case := case name (fun n => docOf (text n)) (·.elim 0 f)
  [onRoot "num?, many digits" digits fun d => d.root.num?.toOption.elim 0 (·.coeff % 10),
   onRoot "int?, many digits" digits fun d => d.root.int?.toOption.elim 0 fun i => (i % 10).toNat,
   onRoot "nat?, many digits" digits fun d => d.root.nat?.toOption.elim 0 (· % 10),
   onRoot "float?, many digits" digits fun d => d.root.float?.toOption.elim 0 (·.toBits.toNat % 10),
   -- without a limit, as with one the number is refused; with `integers := .whole`, as in plain digits `7e{n}` is no integer
   case "int? and nat?, many zeros to write out"
     (fun n => (Doc.parse s!"7e{n}" { maxZeros := none, integers := .whole }).toOption)
     (·.elim 0 fun d => (d.root.int?.toOption.elim 0 fun i => (i % 11).toNat) + d.root.nat?.toOption.elim 0 (· % 11)),
   onRoot "find?, long path" (fun n => "".pushn '[' n ++ "0" ++ "".pushn ']' n) fun d =>
     ((d.root.find? (Array.replicate (d.bytes.size / 2) (.index 0))).toOption.bind id).elim 0 (·.start),
   number "toInt? and toNat?, many digits" (fun x => x.toInt?.toOption.elim 0 (·.toNat % 10) + x.toNat?.toOption.elim 0 (· % 10)) digits,
   number "toRat, many digits after the point" (fun x => x.toRat.den % 11) fun n => "0." ++ digits n,
   number "toUInt64? and toInt8?, many digits" (fun x => x.toUInt64?.isNone.toNat + x.toInt8?.isNone.toNat) digits,
   number "toUInt64?, many zeros" (fun x => x.toUInt64?.isNone.toNat) fun n => "7" ++ "".pushn '0' n,
   number "toLean, many digits" (fun x => x.toLean.mantissa.toNat % 10) digits,
   case "make and ofInt, many zeros" (fun n => 7 * 10 ^ n) fun k => (JsonNumber.make false k 0).coeff + (JsonNumber.ofInt k).coeff,
   case "Names.ofKeys?" (fun n => (Array.range n).map toString) fun ks => (Names.ofKeys? ks).elim 0 (·.keys.size),
   typed "Array UInt8" (Array UInt8) Array.size fun n => array n fun i => toString (i % 256),
   typed "Array Int64" (Array Int64) Array.size fun n => array n fun i => s!"-{i}",
   case "fromStringWithin?: Array Int, each with zeros" (fun n => array n fun i => s!"{i}e3") fun s =>
     resultSize Array.size (fromStringWithin? (Array Int) s 1000000000 { integers := .whole }),
   typed "Array UInt64, in strings" (Array UInt64) Array.size (fun n => array n fun i => s!"\"{i}\"") { digitStrings := true },
   typed "UInt64, a long string of digits" UInt64 UInt64.toNat (fun n => "\"".pushn '7' (100 * n) ++ "\"") { digitStrings := true },
   typed "Array Nat" (Array Nat) Array.size fun n => array n toString,
   typed "Array Nat, last one wrong" (Array Nat) Array.size fun n => array n fun i => if i + 1 = n then "-1" else "1",
   typed "List Float" (List Float) List.length fun n => array n fun i => s!"{i}.5",
   typed "Array String" (Array String) Array.size fun n => array n fun i => s!"\"\\n{i}\"",
   typed "Array (Option Int × Bool)" (Array (Option Int × Bool)) Array.size fun n => array n fun _ => "[null,true]",
   typed "TreeMap" (Std.TreeMap String Nat) Std.TreeMap.size fun n => "{" ++ list n (fun i => s!"\"{i}\":{i}") ++ "}",
   -- with `keepLast`, as by default the second name is refused
   typed "TreeMap, same name" (Std.TreeMap String Nat) Std.TreeMap.size (fun n => "{" ++ list n (fun i => s!"\"a\":{i}") ++ "}")
     { repeatedNames := .keepLast },
   case "fromJson?" (fun n => toJson (Array.range n)) fun j => ((fromJson? (Array Nat) j).toOption.elim 0 Array.size),
   writes "TreeMap" fun n => (List.range n).foldl (fun (m : Std.TreeMap String Nat) i => m.insert (toString i) i) {},
   writes "TreeMap of TreeMaps" fun n => (List.range n).foldl
     (fun (m : Std.TreeMap String (Std.TreeMap String Nat)) i => m.insert (toString i) (.ofList [("b", i), ("a", 1)])) {},
   writes "Array Nat" fun n => Array.range n,
   writes "List Float" fun n => (List.range n).map fun i => i.toFloat / 8,
   writes "Array (String × Option Bool)" fun n => (Array.range n).map fun i => (toString i, some true),
   typed "structures" (Array Item) Array.size fun n => array n itemText,
   typed "structures, last one wrong" (Array Item) Array.size fun n => array n fun i => if i + 1 = n then "{}" else itemText i,
   typed "structures with 30 fields" (Array Wide) Array.size fun n => toJsonString ((Array.range (n / 10)).map wide),
   typed "structure, unknown members" Item (·.id) fun n => "{\"id\":1," ++ list n (fun i => s!"\"{i}\":{i}") ++ "," ++ rest,
   typed "structure, same name" Item (·.id) fun n => "{" ++ list n (fun i => s!"\"id\":{i}") ++ "," ++ rest,
   typed "field, unknown members" Pair (·.a) fun n => "{\"a\":1," ++ list n (fun i => s!"\"{i}\":{i}") ++ "}",
   typed "field, same name" Pair (·.a) fun n => "{" ++ list n (fun _ => "\"a\":1") ++ "}",
   typed "arrays of different lengths" (Array (Array Nat)) Array.size fun n =>
     array n fun i => if i % 100 = 0 then array 200 toString else s!"[{i}]",
   shallow (typed "arrays in arrays" Shape Shape.count fun n =>
     String.join (List.replicate n "{\"group\":[\"empty\",") ++ "\"empty\"" ++ String.join (List.replicate n "]}")),
   typed "constructors" (Array Shape) Array.size fun n => toJsonString ((Array.range n).map shape),
   case "variant, the last of n names" (fun n => (docOf s!"\{\"{n - 1}\":1}", (Array.range n).map toString)) fun (d, names) =>
     match d with
     | some d => (d.root.variant #[] names).toOption.elim 0 (·.1)
     | none => 0,
   { case "variant, the last of n names, n times" (fun n =>
       ((Doc.parse ("{" ++ list n (fun _ => s!"\"{n - 1}\":1") ++ "}") { repeatedNames := .keepLast }).toOption,
        (Array.range n).map toString)) fun (d, names) =>
       match d with
       | some d => (d.root.variant #[] names).toOption.elim 0 (·.1)
       | none => 0 with size := 1000 },
   constructorIn "{\"a\":1}",
   constructorIn "{\"a\":1,\"b\":1}",
   constructorIn "{\"1\":1,\"2\":1}",
   constructorIn "{}",
   perField "unknown name, n fields" "{\"a\":1}" (errorsIn Strict32) (errorsIn Strict128),
   perField "name twice, n fields" "{\"f0\":1,\"f0\":2}" (errorsIn Fields32) (errorsIn Fields128) { repeatedNames := .keepAll },
   typed "recursive type, wide" Shape Shape.count fun n => toJsonString (Shape.group ((Array.range n).map shape)),
   shallow (typed "recursive type, deep" Shape Shape.count fun n => toJsonString (deep n)),
   writes "structures" fun n => (Array.range n).map item,
   writes "structures with 30 fields" fun n => (Array.range (n / 10)).map wide,
   writes "constructors" fun n => (List.range n).map shape,
   writes "recursive type, wide" fun n => Shape.group ((Array.range n).map shape),
   shallow (writes "recursive type, deep" deep),
   case "toJson: structures" (fun n => (Array.range n).map item) fun x => match toJson x with | .arr es => es.size | _ => 0,
   case "mkObj" (fun n => (List.range n).map fun i => (toString i, (.null : Json))) fun l => (Json.mkObj l).members.size,
   case "mkObj, names repeated" (fun n => (List.range n).map fun i => (toString (i / 2), (.null : Json)))
     fun l => (Json.mkObj l).members.size,
   case "set" object fun j => (j.set "a" .null).elim 0 (·.members.size),
   case "erase" object fun j => (j.erase "5").members.size,
   case "modify, all elements one by one" (fun n => .obj ⟨#["a"], by simp⟩ #[.arr (Array.replicate n (.bool true))])
     fun j => ((List.range ((j.find? #[.name "a"]).elim 0 fun | .arr es => es.size | _ => 0)).foldl
       (fun (j : Json) i => (j.modify #[.name "a", .index i] fun _ => .null).getD .null) j).members.size,
   case "modify and find?, long path"
     (fun n => (treeOf ("".pushn '[' n ++ "0" ++ "".pushn ']' n), Array.replicate n (PathSegment.index 0)))
     fun (j, path) => (j.modify path fun _ => .null).elim 0 fun j => (j.find? path).isSome.toNat,
   case "maxStringLength, not exceeded by a long string"
     (fun n => ("\"" ++ String.join (List.replicate n "\\u00e9\\n") ++ "\"", 2 * n))
     fun (s, n) => docSize { limits := { maxStringLength := some n } } s.toUTF8,
   case "writeCanonical: long names"
     (fun n => treeOf ("{\"" ++ "".pushn 'a' (10 * n) ++ "b\":1,\"" ++ "".pushn 'a' (10 * n) ++ "a\":1}")) canonicalSize,
   canonical "names in reverse order" fun n => "{" ++ list n (fun i => s!"\"{2000000 - i}\":{i}") ++ "}",
   canonical "names in no order" fun n => "{" ++ list n (fun i => s!"\"{i * 7919 % n}\":{i}") ++ "}",
   canonical "small objects, names in no order" fun n => array n fun i => s!"\{\"b\":{i},\"c\":[],\"a\":\{}}",
   canonical "nested objects, names in no order" fun n => String.join (List.replicate n "{\"b\":") ++ "0" ++
     String.join (List.replicate n ",\"a\":1}"),
   case "repeated long names with a lone surrogate"
     (fun n => "{\"" ++ "".pushn 'a' (10 * n) ++ "\\ud800\":1,\"" ++ "".pushn 'a' (10 * n) ++ "\\ud800\":1}")
     fun s => docSize { repeatedNames := .reject, loneSurrogates := .onAccess } s.toUTF8,
   case "compare, long numbers" (fun n => (treeOf ("".pushn '7' n), treeOf ("".pushn '7' n ++ "1e-1")))
     fun | (x, y) => match x.num?, y.num? with | some x, some y => if x < y then 1 else 2 | _, _ => 0,
   toFloat "an integer of many digits" fun n => "".pushn '7' n,
   toFloat "many digits, number near 1" fun n => "".pushn '7' n ++ s!"e-{n}",
   toFloat "many digits, number near 0" fun n => "".pushn '7' n ++ s!"e-{n + 320}",
   toFloat "many digits after the point" fun n => "0." ++ "".pushn '0' n ++ "".pushn '7' n,
   toFloat "a large negative exponent" fun n => s!"7e-{n}",
   typed "Array Float, 50 digits each" (Array Float) Array.size fun n => array n fun i => "".pushn '7' 45 ++ s!"{i}",
   canonical "an integer of many digits" fun n => "".pushn '7' n,
   canonical "many digits, number near 1" fun n => "".pushn '7' n ++ s!"e-{n}",
   canonical "numbers of 50 digits" fun n => array n fun _ => "9007199254740992" ++ "".pushn '0' 34,
   case "long number" (fun n => "0." ++ "".pushn '7' n ++ "e5") fun s => (treeOf s).write.utf8ByteSize]

def cases : List Case := parsing ++ direct ++ repeated ++ trees ++ documents ++ pieces ++ streams ++ lineCases ++ others

/-! ## Measuring -/

@[noinline] def run (f : Unit → Nat) : IO Nat := pure (f ())

/-- The shortest of three runs, each of which calls `f` `times` times, in microseconds. -/
def time (f : Unit → Nat) (sum : IO.Ref Nat) (times : Nat := 1) : IO Nat := do
  let mut best := 0
  for i in [0:3] do
    let start ← IO.monoNanosNow
    let mut r := 0
    for _ in [0:times] do r := r + (← run f)
    let t := ((← IO.monoNanosNow) - start) / 1000
    sum.modify (· + r)
    best := if i = 0 then t else min best t
    if 1000000 < t then break
  return best

/-- The times for `n` and `4 * n`, each run calling the function `times` times. -/
def pair (c : Case) (n : Nat) (sum : IO.Ref Nat) (times : Nat := 1) : IO (Nat × Nat × Nat) := do
  return (n, ← time (← c.prepare n) sum times, ← time (← c.prepare (4 * n)) sum times)

/-- `pair c n sum k`, with `k` multiplied until the time of `4 * n` is at least 4 ms (or `k` is 1000), so that a slow moment of
the measurement that chose `k` does not leave it under the 2 ms that say nothing. Returns `k` and the two times. -/
partial def pairRepeated (c : Case) (n : Nat) (sum : IO.Ref Nat) (k : Nat) : IO (Nat × Nat × Nat) := do
  let (_, v, v') ← pair c n sum k
  if v' < 4000 && k < 1000 then pairRepeated c n sum (min 1000 (k * (4000 / (v' + 1) + 1)))
  else return (k, v, v')

/-- The times for `n` and `4 * n`, where `n` is large enough to measure. -/
partial def measure (c : Case) (n : Nat) (sum : IO.Ref Nat) : IO (Nat × Nat × Nat) := do
  let t ← time (← c.prepare n) sum
  if c.grows ∧ t < 200 ∧ n < 16 * c.size then measure c (4 * n) sum
  else return (n, t, ← time (← c.prepare (4 * n)) sum)

/-- Less than 2 ms for the larger input says nothing. -/
def tooSlow (t t' : Nat) : Bool := 2000 < t' && 10 * t < t'

/-- The same for a quarter of the size and the size, measured after `tooSlow` for the size and four times the size: more than 6.4
times as long. A time `a * m + b * m ^ 2` is more than 10 times as long for `4 * n` as for `n` if and only if `b * n > a`, and
the ratio for `n` and `n / 4`, `16 * (a + b * n) / (4 * a + b * n)`, is more than 6.4 if and only if `b * n > a` too. So
whatever quadratic time fails for the size fails here too, while a linear time is 4 times as long. A cubic time
`a * m + d * m ^ 3` fails for the size if `d * n ^ 2 > a / 9`, but here only if `d * n ^ 2 > 2 * a / 3`: the ratio is
`64 * (a + d * n ^ 2) / (16 * a + d * n ^ 2)`. -/
def tooSlowSmaller (t t' : Nat) : Bool := 2000 < t' && 32 * t < 5 * t'

/-! ## Entries that go very far -/

/-- A string and a name of more than 2^21 bytes, an array of 2^22 numbers, and a number of more than 2^22 bytes, each an entry that does
not fit into 63 bits, with small entries between and after them. -/
def far (_ : Unit) : String :=
  let long := "".pushn 'a' 2097152
  "[1,\"" ++ long ++ "\\n\",[0" ++ String.join (List.replicate 4194303 ",0") ++ "],{\"" ++ long ++ "\":0." ++ "".pushn '0' 4194304 ++ "},7]"

/-- What the accessors give for `far`, and that its entries are as large as they should be. -/
def farHolds (_ : Unit) : Bool :=
  let a := (far ()).toUTF8
  match Doc.parseBytes a with
  | .error _ => false
  | .ok d =>
    let ok := do
      let top ← d.root.elems?
      let some s := top[1]? | return false
      let some l := top[2]? | return false
      let some o := top[3]? | return false
      let some z := top[4]? | return false
      let #[(name, x)] ← o.members? | return false
      let some last ← l.at? 4194303 | return false
      return top.size = 5 && (← s.str?).utf8ByteSize = 2097153 && (← l.elems?).size = 4194304 && (← last.nat?) = 0 &&
        name.utf8ByteSize = 2097152 && x.source.size = 4194306 && (← z.nat?) = 7 && z.start + 2 = a.size && o.stop + 2 = z.start + 1
    let large := (d.packed.filter (2 ^ 63 ≤ ·)).size
    -- the string, the two arrays, the name and the number
    (match ok with | .ok b => b | .error _ => false) && d.packed.size = 4194304 + 8 && large = 5

/-! ## Bytes that are not ASCII -/

/-- `ofBytes` gives what Lean's own check of UTF-8 allows, and otherwise nothing: for up to 70 bytes, all `a` but at one place. There
stand the last ASCII character or one of two, three or four bytes, or bytes that are not valid there. -/
def placesHold (_ : Unit) : Bool :=
  let a (n : Nat) : ByteArray := ("".pushn 'a' n).toUTF8
  let valid := ["\x7f", "\u0080", "é", "漢", "😀"].map (·.toUTF8)
  let invalid : List ByteArray := [⟨#[0x80]⟩, ⟨#[0xFF]⟩, ⟨#[0xC3]⟩, ⟨#[0xC1, 0x81]⟩, ⟨#[0xED, 0xA0, 0x80]⟩, ⟨#[0xF0, 0x9F, 0x98]⟩]
  let check (x : ByteArray) (ok : Bool) (n k : Nat) : Bool :=
    let b := a k ++ x ++ a (n - k)
    let s := JsonLib.Internal.ofBytes b
    if ok then s.toUTF8 == b else s.isEmpty && (String.fromUTF8? b).isNone
  (List.range 67).all fun n => JsonLib.Internal.ofBytes (a n) == "".pushn 'a' n &&
    (List.range (n + 1)).all fun k => valid.all (check · true n k) && invalid.all (check · false n k)

/-! ## Strings that are written -/

/-- `pushString` gives what it gives when every character is written for itself. The strings are all `a` but at one place, for up to 70
characters; and then at two or three, where the second is up to 170 characters after the first. With 200 more characters at the end
most of these strings have few enough of them that the text between is copied as a whole. So these pieces end at every place in a block
of 64 bytes, and next to longer characters. -/
def writtenHold (_ : Unit) : Bool :=
  let special := ["\x00", "\n", "\x1f", " ", "!", "\"", "#", "[", "\\", "]", "\x7f", "\u0080", "é", "\uffff", "😀"]
  let a := "".pushn 'a'
  let check (ascii : Bool) (s : String) : Bool :=
    JsonLib.Internal.pushString ascii "" s == (s.foldl (JsonLib.Internal.pushEscaped ascii) "\"").push '"'
  [false, true].all fun ascii =>
    ((List.range 70).all fun n => check ascii (a n) &&
      (List.range (n + 1)).all fun k => special.all fun c => check ascii (a k ++ c ++ a (n - k))) &&
    (List.range 170).all fun n => special.all fun c => ["\"", "é", "😀"].all fun d =>
      [0, 1, 31, 32, 33, 62, 63, 64, 65, 127, 128].all fun k => ["", a 200].all fun t =>
        check ascii (d ++ a n ++ c ++ a k ++ t) && check ascii (a n ++ d ++ c ++ a k ++ d ++ t)

/-- `plainEnd`, `skipWs` and `digitsEnd` give what their model `find` gives, which goes byte by byte: for up to 70 bytes, all of the class but
at one place, at two places, or from one place on, from each of the first 18 positions. So the other bytes are at every place of three blocks of
16 bytes and of the rest, which is read one by one. They are bytes next to the bounds of the class, and every byte is tried at a few places. -/
def endsHold (_ : Unit) : Bool :=
  open JsonLib.Internal in
  let holds (loop : ByteArray → USize → USize) (p : UInt8 → Bool) (inside : UInt8) (others : List UInt8) : Bool :=
    let check (a : ByteArray) : Bool := (List.range 18).all fun i => (loop a i.toUSize).toNat == find p a i
    let all (n : Nat) : ByteArray := ⟨Array.replicate n inside⟩
    let out := others.headD 0
    ((List.range 70).all fun n => check (all n) && (List.range n).all fun k =>
      check ⟨(all k).data ++ Array.replicate (n - k) out⟩ && check (((all n).set! k out).set! (k + 5) out) &&
      others.all fun b => check ((all n).set! k b)) &&
      (List.range 256).all fun b => [20, 33, 34, 35].all fun k => check ((all 40).set! k b.toUInt8)
  holds plainEnd isPlain 0x61 [0x1f, 0x22, 0x5c, 0x80] && holds skipWs isWs 0x20 [0x08, 0x0b, 0x21] && holds digitsEnd isDigit 0x30 [0x2f, 0x3a]

/-- The number of open arrays and objects. -/
def depth : JsonLib.Internal.Stack → Nat
  | .nil => 0
  | .array _ r => depth r + 1
  | .object _ r => depth r + 1

/-- The bounds of `index_size`, in the build that runs (in the fast mode the routine in C): the index of a text of `n` bytes has at
most `n` entries, and where the indexer stops, at most as many open arrays and objects as entries; on texts nested deeply, with
many small values, and cut or broken at the end, in the middle and at the start. For some the numbers are known exactly. -/
def sizesHold (_ : Unit) : Bool :=
  open JsonLib.Internal in
  let sizes (a : ByteArray) : Nat × Nat := match indexText a with
    | .complete t => (t.size, 0)
    | .stopped _ _ t st => (t.size, depth st)
  let within (a : ByteArray) : Bool := let (e, d) := sizes a; e ≤ a.size && d ≤ e
  let n := 200000
  let deep := ("".pushn '[' n ++ "".pushn ']' n).toUTF8
  let objects := (String.join (List.replicate n "{\"a\":") ++ "0" ++ "".pushn '}' n).toUTF8
  let small := ("[" ++ list n (fun _ => "1") ++ "]").toUTF8
  let empties := ("[" ++ list n (fun _ => "[]") ++ "]").toUTF8
  let x := "x".toUTF8
  let cut (a : ByteArray) (i : Nat) : ByteArray := a.extract 0 i
  let broken (a : ByteArray) : List ByteArray :=
    let k := a.size
    [a, cut a (k - 1), cut a (k / 2), x ++ a, cut a (k / 2) ++ x ++ a.extract (k / 2) k, a ++ x]
  -- `within` only catches a count far above the right one (more than twice as many entries for these texts); the exact counts
  -- below are what pin the results down
  ([deep, objects, small, empties].all fun a => (broken a).all within) &&
    -- never closed: every `[` but the last has its entry, and stays open
    sizes ("".pushn '[' n).toUTF8 == (n - 1, n - 1) &&
    sizes deep == (n, 0) && sizes small == (n + 1, 0) && sizes (cut small (small.size - 1)) == (n + 1, 1) &&
    sizes (cut deep (deep.size - 1)) == (n, 1)

/-- `n` steps that each need the result of the one before, with `lowestBit` or without. -/
def chain (marks : Bool) : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => chain marks n ((if marks then x + JsonLib.Internal.lowestBit x else x) * 0x5851F42D4C957F2D + 0x14057B7EF767814F)

/-- What is fast only if the C compiler treats many bytes at once, or finds the instruction that is meant: its name; how many times as fast
as the characters of a string of 32 KB are counted; the least that is accepted; and what to look at if it is slower. The inputs fit into the
cache of the processor, so that other programs that use the memory matter little. Each function runs 200 times for one sample, and the
shortest of 30 samples is taken; nothing is allocated. -/
def speeds : IO (List (String × Float × Float × String)) := do
  let n := 32768
  let s := "".pushn 'a' n
  let bytes (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩
  let shortest {α : Type} (f : α → Nat) (s : α) (holds : Nat → Bool) : IO Float := do
    let mut best := 0
    for i in [0:30] do
      let g := delay f s
      let t ← IO.monoNanosNow
      let mut r := 0
      for _ in [0:200] do
        let x ← run g
        unless holds x do throw (.userError "not the result")
        r := r + x
      let t' ← IO.monoNanosNow
      if r = 0 then throw (.userError "not the result")
      best := if i = 0 then t' - t else min best (t' - t)
    return best.toFloat
  let all := (· == n)
  let count ← shortest (fun s => s.foldl (fun n c => if c = 'b' then n else n + 1) 0) s all
  let copied ← shortest (fun s => if JsonLib.Internal.allCopied false s 0 then 1 else 0) s (· == 1)
  let run ← shortest (JsonLib.Internal.runEnd false · 0) s all
  let plain ← shortest (fun a => (JsonLib.Internal.plainEnd a 0).toNat) (bytes 0x61) all
  let ws ← shortest (fun a => (JsonLib.Internal.skipWs a 0).toNat) (bytes 0x20) all
  let digits ← shortest (fun a => (JsonLib.Internal.digitsEnd a 0).toNat) (bytes 0x30) all
  let without ← shortest (fun x => (chain false 3000 x).toNat) 1 (· != 0)
  let lowest ← shortest (fun x => (chain true 3000 x).toNat) 1 (· != 0)
  let marks := "does the C compiler still recognise `marks`?"
  return [("escapes", count / copied, 4, "does `joinFlags` go byte by byte?"),
    ("runs", count / run, 4, ""),
    ("plain bytes", count / plain, 10, marks), ("whitespace", count / ws, 10, marks), ("digits", count / digits, 10, marks),
    ("lowestBit", without / lowest, 0.3, "does the C compiler still make one instruction of `lowestBit`?")]

/-- The ratios that are too small, measured twice, so that a busy machine does not cause a failure. -/
def slowSpeeds : IO (List (String × Float × Float × String) × List (String × Float × Float × String)) := do
  let first ← speeds
  let slow := first.filter fun (_, r, least, _) => r < least
  if slow.isEmpty then return (first, [])
  let again ← speeds
  return (again, again.filter fun (name, r, least, _) => r < least && slow.any (·.1 == name))

/-! ## Trees -/

/-- The tree by way of the index, as `Json.parseBytes` is defined. The program of `Json.parseBytes` reads the tree straight from the
text where it can (`JsonLib.Json.parseBytes_fast`). -/
def treeOfIndex (a : ByteArray) (o : ReadOptions) : Except ParseError Json :=
  match Doc.parseBytes a o with
  | .error e => .error e
  | .ok d =>
    match d.root.toJson with
    | .ok j => .ok j
    | .error _ =>
      match JsonLib.Internal.refused? d.bytes (Internal.Json.treeOptions o) d.packed 0 none with
      | some (i, k) => .error ⟨JsonLib.Internal.position d.bytes d.offset i, k⟩
      | none => .error ⟨⟨0, 1, 1⟩, .unexpected .value none⟩

/-- Both ways give the same trees, and the same errors, for all texts of the measurements at a small size and with each fault, with
all options of the measurements and a few more. This is proved; it is tested since the program of `Json.parseBytes` is another. -/
def treesHold (_ : Unit) : Bool :=
  let options := optionSets.map (·.2) ++ [{ repeatedNames := .keepFirst }, { loneSurrogates := .replace },
    { loneSurrogates := .reject }, { repeatedNames := .keepFirst, loneSurrogates := .replace }, { skipBom := true }]
  let same : Except ParseError Json → Except ParseError Json → Bool
    | .ok j, .ok j' => j == j' && j.write == j'.write
    | .error e, .error e' => toString e == toString e'
    | _, _ => false
  let all := texts ++ guesses ++ objects.map fun (t, _, _, text) => (t, text)
  all.all fun (_, text) => [5, 30].all fun n =>
    ((text n).toUTF8 :: ("\uFEFF" ++ text n).toUTF8 :: faults.map (·.2 (text n))).all fun a =>
      options.all fun o => same (Json.parseBytes a o) (treeOfIndex a o)

/-! ## Typed lines and parts of a text -/

/-- A record for the typed lines. -/
structure Rec where
  a : Nat
  b : String
  c : Option Int := none
  d : Array Bool
  deriving FromJson, DecidableEq

/-- Lines that are read in place, and lines that are not: blank, with a repeated or an unknown name, wrong, or cut short. -/
def recLines : List String := [
  "{\"a\":1,\"b\":\"x\",\"c\":-3,\"d\":[true]}", "  {\"b\":\"y\",\"a\":2,\"d\":[]}  \r", "", "   ",
  "{\"a\":1,\"b\":\"x\",\"a\":2,\"d\":[]}", "{\"a\":1}", "{\"a\":1,\"b\":\"x\",\"d\":[]} x", "[1,2]",
  "{\"a\":1,\"b\":\"\\u00e9\\n\\ud800\",\"d\":[false,true],\"c\":null}", "{\"a\":1e2,\"b\":\"x\",\"d\":[]}",
  "{\"a\":1,\"b\":\"x\",\"d\":[],\"e\":{\"f\":[1,{}]}}", "{\"a\":1,\"b\":\"x\"", "{\"a\":18446744073709551616,\"b\":\"\",\"d\":[]}"]

/-- Equal results. -/
def sameResult : Except ReadError Rec → Except ReadError Rec → Bool
  | .ok x, .ok y => x == y
  | .error e, .error e' => e == e'
  | _, _ => false

/-- Equal lists of results. -/
def sameResults (xs ys : Array (Nat × Except ReadError Rec)) : Bool :=
  xs.size == ys.size && (xs.zip ys).all fun (x, y) => x.1 == y.1 && sameResult x.2 y.2

/-- What the loops over documents give, decoded: what the typed loops have to give. -/
def decoded (r : Nat × Except ParseError Doc) : Nat × Except ReadError Rec :=
  (r.1, match r.2 with
    | .error e => .error (.parse e)
    | .ok d => match d.decode? Rec with | .ok x => .ok x | .error e => .error (.decode e))

/-- The typed loops give what the loops over documents give, decoded, and `fromSlice?` what `fromBytes?` gives for a copy: for
texts of these lines in several orders, with and without a byte order mark and a last 0x0A, under several options, and for a
text large enough for several tasks. -/
def typedHold (_ : Unit) : Bool :=
  let optionsList : List ReadOptions := [{}, { repeatedNames := .reject }, { repeatedNames := .keepFirst }, { skipBom := true },
    { limits := { maxBytes := some 30 } }, { loneSurrogates := .reject }, { skipBom := true, limits := { maxDepth := some 2 } }]
  let n := recLines.length
  let texts : List String := (List.range n).flatMap fun k =>
    let ls := recLines.drop k ++ recLines.take k
    let t := "\n".intercalate ls
    [t, t ++ "\n", "\uFEFF" ++ t]
  let big := String.join (List.replicate 12000 ("\n".intercalate recLines ++ "\n"))
  let same (o : ReadOptions) (a : ByteArray) (tasks : Nat) : Bool :=
    let want := (LineReader.read [a] o).map decoded
    let runs (blocks : Bool) := unsafe unsafeEIO do
      let h := IO.FS.Stream.ofBuffer (← IO.mkRef { data := a })
      foldLines Rec h (fun acc k r => pure (acc.push (k, r))) #[] o blocks
    sameResults (readLinesParallel Rec a Prod.mk o tasks) want &&
      [false, true].all fun blocks => match runs blocks with | .ok got => sameResults got want | .error _ => false
  let slices (o : ReadOptions) (a : ByteArray) : Bool :=
    (List.range (min a.size 60)).all fun i => [i, i + 1, i + 7, i + 20, i + 40, a.size].all fun j =>
      sameResult (fromSlice? Rec a i j o) (fromBytes? Rec (a.extract i j) o)
  optionsList.all fun o => texts.all (fun t => same o t.toUTF8 1 && slices o t.toUTF8) && same o big.toUTF8 4

/-! ## Measurements that measure nothing -/

/-- `lastNode` is the node that is meant: here the number 99, and the innermost array. -/
def lastHolds (_ : Unit) : Bool :=
  let place (s : String) : Option (Nat × Nat) := do
    let d ← docOf s
    let m ← lastNode d
    return (m.position.offset, (Doc.Error.locate (d := d) ⟨m, .loneSurrogate⟩).path.size)
  let numbers := "[" ++ list 100 toString ++ "]"
  place numbers = some (numbers.utf8ByteSize - 3, 1) && place ("".pushn '[' 100 ++ "".pushn ']' 100) = some (99, 99)

/-- The kind and path of an error of decoding, or `none`. -/
def decodeKind {α : Type} : Except ReadError α → Option (DecodeError.Kind × Array PathSegment)
  | .error (.decode e) => some (e.kind, e.path)
  | _ => none

/-- The budget for the zeros of all integers, as compiled, with `integers := .whole`, under which `1e5000` is an integer: 100000
times `1e5000` (700 KB) is refused at the third number with a budget of 10000 zeros, before an integer is computed; exactly at the
budget, and with ordinary numbers, the result is that of `fromBytes?`. -/
def budgetHolds (_ : Unit) : Bool :=
  let large (k : Nat) : String := "[" ++ ",".intercalate (List.replicate k "1e5000") ++ "]"
  let w : ReadOptions := { integers := .whole }
  let ordinary := "[" ++ list 1000 (fun i => s!"\{\"id\":{i},\"price\":{i}.5,\"count\":{i * 10}}") ++ "]"
  decodeKind (fromStringWithin? (Array Int) (large 100000) 10000 w) == some (.expansionBudget 10000, #[.index 2]) &&
  decodeKind (fromStringWithin? (Array Int) (large 2) 9999 w) == some (.expansionBudget 9999, #[.index 1]) &&
  (fromStringWithin? (Array Int) (large 2) 10000 w).toOption == (fromString? (Array Int) (large 2) w).toOption &&
  (fromStringWithin? (Array Int) (large 2) 10000 w).toOption.isSome &&
  (fromStringWithin? (Array Json) ordinary 10000).toOption == (fromString? (Array Json) ordinary).toOption &&
  (fromStringWithin? (Array Json) ordinary 10000).toOption.isSome

/-- The functions that give 0 for each of their texts. Every result is made to be different from 0 for one text at least, so the
input of such a function is not what was meant. -/
def empty : IO (List String) := do
  let mut seen : Std.TreeMap String Bool := {}
  for c in cases do
    let r ← run (← c.prepare 100)
    let name := (c.name.splitOn ": ").headD ""
    seen := seen.insert name (seen.getD name false || r != 0)
  return (seen.toList.filter (!·.2)).map (·.1)

/-! ## Memory

`Json.parse` reserves room for the values of an object, and the elements of an array, after what it has seen before
(`JsonLib.Internal.direct`). Every such guess must have a bound, or a text can make it reserve much more than it needs. So the peak of
memory is measured too, for texts made against the guesses and some others, each in a process of its own: for `n` and `4 * n`, as the
time, and for the text through the index, which reserves nothing from a guess. The peak must grow linearly, and must not be much above
that of the tree through the index. For a text with an error that is the tree of the text without it, since `Json.parse` reads the
tree up to the error before the index finds it. The peak (`VmHWM`) grows in steps of about 2 MB, and most texts need only 0 to 8 MB
at these sizes; so these tests find only gross failures, such as memory that grows with the square of the text. -/

/-- Texts whose length is proportional to `n`, and the `n` to begin with. -/
def memoryTexts : List (String × Nat × (Nat → String)) :=
  let large (n : Nat) (first : List String) : String :=
    "{" ++ ",".intercalate ((first ++ (List.range n).map (s!"b{·}")).map (s!"\"{·}\":1")) ++ "}"
  let sixteen := "[" ++ list 16 toString ++ "]"
  [("an object of n names, then n objects inside each other with its first name", 1000, fun n =>
     "[" ++ large n ["a"] ++ "," ++ String.join (List.replicate n "{\"a\":") ++ "0" ++ "".pushn '}' n ++ "]"),
   ("an object of n names, then n objects of two names inside each other with its first two", 1000, fun n =>
     "[" ++ large n ["a", "b"] ++ "," ++ String.join (List.replicate n "{\"a\":1,\"b\":") ++ "0" ++ "".pushn '}' n ++ "]"),
   ("objects of 1000 names and of one name in turn, with the same first name", 100, fun n =>
     "[" ++ list n (fun _ => large 1000 ["a"] ++ ",{\"a\":1}") ++ "]"),
   ("objects of 1000 names and five objects of one name inside each other in turn, with the same first name", 100, fun n =>
     "[" ++ list n (fun _ => large 1000 ["a"] ++ ",{\"a\":{\"a\":{\"a\":{\"a\":{\"a\":1}}}}}") ++ "]"),
   ("an array of 16 elements, then arrays inside each other", 10000, fun n =>
     "[" ++ sixteen ++ "," ++ "".pushn '[' (10 * n) ++ "".pushn ']' (10 * n) ++ "]"),
   ("an array of 16 elements, then arrays of two elements inside each other", 10000, fun n =>
     "[" ++ sixteen ++ "," ++ String.join (List.replicate (5 * n) "[1,") ++ "1" ++ "".pushn ']' (5 * n) ++ "]"),
   ("many small objects and arrays", 10000, fun n => "[" ++ list n (fun i => s!"\{\"a\":{i},\"b\":[]}") ++ "]"),
   ("objects inside each other", 10000, fun n => String.join (List.replicate (10 * n) "{\"a\":") ++ "0" ++ "".pushn '}' (10 * n)),
   ("arrays inside each other", 10000, fun n => "".pushn '[' (10 * n) ++ "".pushn ']' (10 * n)),
   ("numbers", 10000, fun n => "[" ++ list (10 * n) toString ++ "]")]

def hwm : IO Nat := do
  let line := ((← IO.FS.readFile "/proc/self/status").splitOn "\n").find? (·.startsWith "VmHWM") |>.getD ""
  return (line.toList.filter Char.isDigit |> String.ofList).toNat!

/-- The size of the tree of the index, as `treeSize`. -/
def indexTreeSize (o : ReadOptions) (a : ByteArray) : Nat := match treeOfIndex a o with
  | .ok j => j.members.size | .error e => parseErrorSize e

/-- In a process of its own: the peak of memory in kB while the tree of the text in the file `path` is read and kept, beyond that
of reading the file; through the index if `index`. -/
def memoryOne (path : System.FilePath) (index : Bool) : IO Nat := do
  let a ← IO.FS.readBinFile path
  -- the peak so far is set back to what is in use now (Linux)
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← hwm
  let r ← run (delay (if index then indexTreeSize {} else treeSize {}) a)
  let after ← hwm
  if r = 0 then IO.print ""
  return after - before

/-- The peak for text `k` and `n`, without its last byte if `fault`, both straight from the text and through the index, each
measured in a new process. -/
def memoryOf (k n : Nat) (fault : Bool) : IO (Nat × Nat) := do
  let some (_, _, text) := memoryTexts[k]? | return (0, 0)
  let s := (text n).toUTF8
  let (h, path) ← IO.FS.createTempFile
  h.write (if fault then s.extract 0 (s.size - 1) else s)
  h.flush
  let app := (← IO.appPath).toString
  -- not `IO.Process.output`, which needs a thread for the errors: under the limit of memory there may be no room for its stack
  let one (index : Bool) : IO Nat := do
    let args := #["memory", path.toString, toString index]
    let child ← IO.Process.spawn { cmd := app, args, env := #[("GROWTH_LIMITED", some "1")], stdout := .piped, stderr := .null }
    let out ← child.stdout.readToEnd
    let _ ← child.wait
    return (out.toList.filter Char.isDigit |> String.ofList).toNat?.getD (2 ^ 40)
  let m ← one false
  let m' ← one true
  IO.FS.removeFile path
  return (m, m')

/-- 100000 times `1e5000`, 700 KB, as bytes. -/
def manyLarge (_ : Unit) : ByteArray := ("[" ++ ",".intercalate (List.replicate 100000 "1e5000") ++ "]").toUTF8

/-- In a process of its own: the peak of memory in kB while `fromBytesWithin?` refuses `manyLarge` with a budget of 10000, beyond
that of the text. Reading it with `fromBytes?` takes about 320 MB; refused before an integer is computed, only the index. -/
def budgetMemoryOne : IO Nat := do
  let a := manyLarge ()
  if a.size = 0 then IO.print ""
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← hwm
  let r ← run (delay (fun a => match fromBytesWithin? (Array Int) a 10000 with | .ok x => x.size | .error _ => 1) a)
  let after ← hwm
  if r = 0 then IO.print ""
  return after - before

/-- The peak of `budgetMemoryOne`, in a new process; `none` where there is no `/proc/self/status` to measure it (Linux only). -/
def budgetMemory : IO (Option Nat) := do
  unless (← System.FilePath.pathExists "/proc/self/status") do return none
  let app := (← IO.appPath).toString
  let env := #[("GROWTH_LIMITED", some "1")]
  let child ← IO.Process.spawn { cmd := app, args := #["budget-memory"], env, stdout := .piped, stderr := .null }
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  return some ((out.toList.filter Char.isDigit |> String.ofList).toNat?.getD (2 ^ 40))

/-- More than 8 MB for the larger input, and more than 8 times as much as for the smaller. -/
def tooLarge (m m' : Nat) : Bool := 8192 < m' && 8 * m < m'

/-- More than 2 MB, and more than twice as much as through the index. -/
def aboveIndex (m i : Nat) : Bool := 2048 < m && 2 * i < m

end Growth

open Growth in
/-- The texts whose peak of memory does not grow linearly, or is much above that through the index, with the measurements in kB. -/
def memoryFailures (verbose : Bool) : IO (List String) := do
  let mut failed := []
  for (name, n, _) in memoryTexts, k in [0:memoryTexts.length] do
    let mut tree := 0
    for fault in [false, true] do
      let (m, i) ← memoryOf k n fault
      let (m', i') ← memoryOf k (4 * n) fault
      -- a text with an error is compared with the tree of the text without it: its tree is read up to the error
      unless fault do tree := i'
      let what := s!"{name}{if fault then ", without its last byte" else ""}"
      if verbose then IO.println s!"memory: {what}: {n}: {m} kB (index {i} kB), {4 * n}: {m'} kB (index {i'} kB)"
      if tooLarge m m' then failed := failed ++ [s!"not linear: {what}: {m} kB for {n}, {m'} kB for {4 * n}"]
      if aboveIndex m' tree then
        failed := failed ++ [s!"above the index: {what}: {m'} kB, the tree through the index {tree} kB, for {4 * n}"]
  return failed

open Growth in
def measureAll (args : List String) : IO UInt32 := do
  unless farHolds () do
    IO.eprintln "wrong: a text with entries that do not fit into 63 bits"
    return 3
  unless sizesHold () do
    IO.eprintln "wrong: an index with more entries than the text has bytes, or more open arrays and objects than entries"
    return 3
  unless placesHold () do
    IO.eprintln "wrong: a string with a byte that is not ASCII"
    return 3
  unless writtenHold () do
    IO.eprintln "wrong: the text of a string"
    return 3
  unless endsHold () do
    IO.eprintln "wrong: the end of the plain bytes, of whitespace or of digits"
    return 3
  unless treesHold () do
    IO.eprintln "wrong: a tree read straight from the text is not that of the index"
    return 3
  let (ratios, slow) ← slowSpeeds
  IO.println s!"times as fast as counting characters: {", ".intercalate (ratios.dropLast.map fun (name, r, _, _) => s!"{name} {r.round.toUInt64}")}; \
    the chain without `lowestBit` takes {(ratios.getLast!.2.1 * 100).round.toUInt64}% of the time with it"
  unless slow.isEmpty do
    for (name, ratio, least, question) in slow do
      IO.eprintln s!"slow: {name}: {ratio} times as fast as the comparison, at least {least} is expected; {question}"
    return 3
  unless budgetHolds () do
    IO.eprintln "wrong: the budget for the zeros of all integers"
    return 3
  unless lastHolds () do
    IO.eprintln "wrong: the last entry of a document is not the one that is meant"
    return 3
  let nothing ← empty
  unless nothing.isEmpty do
    IO.eprintln s!"these measure nothing: {nothing}"
    return 3
  let sum ← IO.mkRef 0
  let mut failed := 0
  for c in cases do
    let (n, t, t') ← measure c c.size sum
    if args.contains "-v" then IO.println s!"{c.name}: {n}: {t} µs, {4 * n}: {t'} µs"
    if tooSlow t t' then
      -- each try: the size, the two times, the runs of each, and whether it is the pair below the size
      let mut tries := [(n, t, t', 1, false)]
      if t' ≤ 500000 then
        let again ← pair c n sum
        tries := tries ++ [(again.1, again.2.1, again.2.2, 1, false)]
        if tooSlow again.2.1 again.2.2 && c.grows then
          if c.largest = 0 || 16 * n ≤ c.largest then
            let (m, v, v') ← pair c (4 * n) sum
            tries := tries ++ [(m, v, v', 1, false)]
          else if c.size ≤ n / 4 then
            -- A quarter of the size and the size, each run repeated `k` times, `k` chosen so that the size takes at least 4 ms
            -- (`pairRepeated`), beginning with the time of the size in the measurement before.
            let (k, v, v') ← pairRepeated c (n / 4) sum (min 1000 (4000 / (again.2.1 + 1) + 1))
            tries := tries ++ [(n / 4, v, v', k, true)]
      let (_, u, u', _, smaller) := tries.getLast!
      let times := "; ".intercalate (tries.map fun (m, u, u', k, _) =>
        s!"{u} µs for {m}, {u'} µs for {4 * m}{if k = 1 then "" else s!" ({k} runs each)"}")
      if if smaller then tooSlowSmaller u u' else tooSlow u u' then
        failed := failed + 1
        IO.eprintln s!"not linear: {c.name}: {times}"
      else
        IO.println s!"again: {c.name}: {times}"
  IO.println s!"{cases.length} measurements, {failed} not linear ({(← sum.get) % 10})"
  -- `fromBytesWithin?` checks the budget before it computes an integer: the peak stays near that of the index (about 6 MB),
  -- where computing the integers first would take 320 MB.
  if let some m ← budgetMemory then
    if args.contains "-v" then IO.println s!"memory: fromBytesWithin? on 100000 times 1e5000, budget 10000: {m} kB"
    if 32768 < m then
      IO.eprintln s!"memory: fromBytesWithin? on 100000 times 1e5000 with a budget of 10000 took {m} kB, more than 32 MB"
      return 3
  let large ← memoryFailures (args.contains "-v")
  for f in large do IO.eprintln s!"memory {f}"
  IO.println s!"{2 * memoryTexts.length} measurements of memory, {large.length} too large"
  return if failed = 0 && large.isEmpty then 0 else 3

/-- The measurements run in a process of their own that may use 5 GiB of memory, so that a mistake does not take all of the machine's:
3 GiB are reserved for stacks at the start, and 0.5 GB are needed, 0.95 GB if every case is measured again. -/
def main (args : List String) : IO UInt32 := do
  if args == ["budget-memory"] then
    IO.println (← Growth.budgetMemoryOne)
    return 0
  if let ["memory", path, index] := args then
    IO.println (← Growth.memoryOne path (index == "true"))
    return 0
  if (← IO.getEnv "GROWTH_LIMITED").isSome then return ← measureAll args
  if let ["fuzz", seconds, seed] := args then
    return if (← Routines.fuzz seconds.toNat! seed.toNat!).failures = 0 then 0 else 1
  let t ← Parity.run (← Routines.run)
  IO.println s!"routines in C: {if Routines.inC then "on" else "off (all in Lean, the default; -K cRoutines=true for them)"}; against their definitions (Routines.lean): \
    {t.count} comparisons, {t.failures} failures"
  if t.failures ≠ 0 then return 1
  -- `lake exe growth routines`: the checks of the routines alone, as the sanitizers and the coverage run them, and their counts
  if args == ["routines"] then
    IO.println s!"by check:\n{"\n".intercalate t.breakdown}"
    return 0
  -- Here, not in the process under the limit of memory: `readLinesParallel` with several tasks starts threads, which the limit
  -- leaves no room for. The measurements there read typed lines with one task, which starts none.
  unless Growth.typedHold () do
    IO.eprintln "wrong: typed lines or a part of a text read in place"
    return 1
  let code ← (← IO.Process.spawn {
    cmd := "sh", args := #["-c", "ulimit -d 5242880 && exec \"$0\" \"$@\"", (← IO.appPath).toString] ++ args
    env := #[("GROWTH_LIMITED", some "1")] }).wait
  if code ≠ 0 && code ≠ 3 then IO.eprintln s!"the measurements ended with exit code {code}; they may use at most 5 GiB of memory"
  return min code 1
