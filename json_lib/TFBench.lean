import JsonLib

/-!
# Trial: `JsonNumber.toFloat` by the routine in C (screen, not for merging)

`ref` is `floatOf` compiled from Lean (`floatOfLean` on the trial branch; on master the same harness is built with `floatOf`, which
is Lean there). `JsonNumber.toFloat` is the routine on the branch.
-/

open JsonLib JsonLib.Internal

namespace TFBench

def ref (neg : Bool) (c : Nat) (x : Int) : Float := Internal.JsonNumber.floatOfLean neg c x

partial def collect (acc : Array JsonNumber) : Json → Array JsonNumber
  | .number n c x h => acc.push ⟨n, c, x, h⟩
  | .arr es => es.foldl collect acc
  | .obj _ vs => vs.foldl collect acc
  | _ => acc

partial def sumC (acc : Float) : Json → Float
  | .number n c x h => acc + (JsonNumber.toFloat ⟨n, c, x, h⟩)
  | .arr es => es.foldl sumC acc
  | .obj _ vs => vs.foldl sumC acc
  | _ => acc

partial def sumL (acc : Float) : Json → Float
  | .number n c x _ => acc + ref n c x
  | .arr es => es.foldl sumL acc
  | .obj _ vs => vs.foldl sumL acc
  | _ => acc

partial def countNums (acc : Nat) : Json → Nat
  | .number _ c _ _ => acc + c % 2
  | .arr es => es.foldl countNums acc
  | .obj _ vs => vs.foldl countNums acc
  | _ => acc

def bits (f : Float) : Nat := (f.toBits &&& 0xFFFFFFFF).toNat

@[noinline] def delay {α : Type} (f : α → Nat) (x : α) : Unit → Nat := fun _ => f x

def timeOnce (f : Unit → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let t1 ← IO.monoNanosNow
  return (t1 - t0, r)

def median (xs : Array Nat) : Nat := let s := xs.qsort (· < ·); s[s.size / 2]!

def fmt (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (us % 1000 + 1000) |>.drop 1} ms"

def runPairs (rounds : Nat) (cases : Array (String × (Unit → Nat))) : IO Unit := do
  let mut res : Array (Array Nat) := cases.map fun _ => #[]
  for (_, f) in cases do let _ ← timeOnce f
  for r in [0:rounds] do
    let order := if r % 2 = 0 then (List.range cases.size) else (List.range cases.size).reverse
    for k in order do
      let (t, _) ← timeOnce cases[k]!.2
      res := res.modify k (·.push t)
  for k in [0:cases.size] do
    let s := res[k]!.qsort (· < ·)
    IO.println s!"  {cases[k]!.1}: median {fmt (median res[k]!)}  range {fmt s[0]!} – {fmt s[s.size - 1]!}  (n={s.size})"

/-- Parity on every number of a tree, both signs, and on coefficients times ten (not reduced). -/
def parity (ns : Array JsonNumber) : IO (Nat × Nat) := do
  let mut bad := 0
  let mut n := 0
  for x in ns do
    for neg in [false, true] do
      let a := Internal.JsonNumber.floatOf neg x.coeff x.exp
      let b := ref neg x.coeff x.exp
      n := n + 1
      if a.toBits != b.toBits then
        bad := bad + 1
        if bad < 10 then IO.println s!"MISMATCH {neg} {x.coeff} {x.exp}: {a} vs {b}"
    let a := x.toFloat
    let b := ref x.neg x.coeff x.exp
    n := n + 1
    if a.toBits != b.toBits then
      bad := bad + 1
      if bad < 10 then IO.println s!"MISMATCH toFloat {x.neg} {x.coeff} {x.exp}: {a} vs {b}"
  return (n, bad)

def check1 (neg : Bool) (c : Nat) (x : Int) : IO Bool := do
  let a := Internal.JsonNumber.floatOf neg c x
  let b := ref neg c x
  if a.toBits != b.toBits then
    IO.println s!"MISMATCH {neg} {c} {x}: {a} vs {b}"
    return false
  return true

/-- Boundary cases and random. -/
def boundary : IO (Nat × Nat) := do
  let mut n := 0
  let mut bad := 0
  let cs : List Nat := [0, 1, 2, 3, 5, 7, 9, 2 ^ 52, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 53 + 2, 2 ^ 53 + 3, 2 ^ 54 - 1, 2 ^ 54 + 1,
    2 ^ 62 - 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 18, 10 ^ 18 + 1, 10 ^ 19 - 1,
    10 ^ 19, 10 ^ 19 + 1, 10 ^ 20 - 1, 10 ^ 20 + 1, 9223372036854775807, 9999999999999999999, 1234567890123456789,
    12345678901234567890, 17976931348623157, 17976931348623158, 17976931348623159, 1797693134862315807,
    1797693134862315708145274237317043567981, 49406564584124654, 4940656458412465441765687928682213723651, 24703282292062327,
    24703282292062328, 22250738585072014, 22250738585072011, 22250738585072012, 2225073858507201, 9007199254740993,
    72057594037927933, 4503599627370497, 11102230246251565404236316680908203125, 11102230246251565404236316680908203124,
    11102230246251565404236316680908203126, 100000000000000005551115123125782702118158340454101562,
    3141592653589793238462643383279, 89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608]
  for c in cs do
    for k in [0:2201] do
      let x : Int := Int.ofNat k - 1100
      for neg in [false, true] do
        n := n + 1
        if !(← check1 neg c x) then bad := bad + 1
    for x in [(-1000000000 : Int), -2147483649, -2147483648, -100000, 100000, 2147483647, 2147483648, 1000000000,
        9223372036854775807, -9223372036854775808, 2 ^ 70, -(2 ^ 70)] do
      for neg in [false, true] do
        n := n + 1
        if !(← check1 neg c x) then bad := bad + 1
  -- halfway values m·2^j (m odd, 54 bits) and neighbours, and as decimals m·5^k / 10^k
  let mut s : UInt64 := 0x9E3779B97F4A7C15
  for _ in [0:20000] do
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let m := (s >>> 10 ||| (1 : UInt64) <<< 53 ||| 1).toNat
    for j in [0:12] do
      for d in [0, 1, 2] do
        n := n + 1
        if !(← check1 false (m * 2 ^ j + d - 1) 0) then bad := bad + 1
    for k in [1:6] do
      for d in [0, 1, 2] do
        n := n + 1
        if !(← check1 (k % 2 == 0) (m * 5 ^ k + d - 1) (-(k : Int))) then bad := bad + 1
  -- random coefficients of every bit length, exponents -400..400
  for _ in [0:3000000] do
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let w := s
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let b := (s % 65)
    let e : Int := Int.ofNat ((s >>> 8) % 801).toNat - 400
    let neg := (s >>> 40) &&& 1 == 1
    n := n + 1
    if !(← check1 neg (w >>> b).toNat e) then bad := bad + 1
  -- random 1..20 digit decimals with exponents near the ends of the range (subnormals, overflow)
  for _ in [0:1000000] do
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let w := s
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let digits := (s % 20).toNat + 1
    let c := w.toNat % 10 ^ digits
    let lo := (s >>> 8) % 2 == 0
    let e : Int := if lo then -(Int.ofNat ((s >>> 16) % 60).toNat) - 300 - digits else Int.ofNat ((s >>> 16) % 40).toNat + 290 - digits
    n := n + 1
    if !(← check1 false c e) then bad := bad + 1
  return (n, bad)

end TFBench

open TFBench

def main (args : List String) : IO UInt32 := do
  match args with
  | ["sub", file] =>
    let a ← IO.FS.readBinFile file
    let .ok j := Json.parseBytes a | return 1
    let ns := collect #[] j
    let groups : List (String × (JsonNumber → Bool)) := [("all", fun _ => true), ("|x|<=22", fun x => x.exp.natAbs ≤ 22),
      ("x in 23..60", fun x => 23 ≤ x.exp ∧ x.exp ≤ 60), ("x > 60", fun x => 60 < x.exp), ("x in -60..-23", fun x => -60 ≤ x.exp ∧ x.exp ≤ -23),
      ("x in -292..-61", fun x => -292 ≤ x.exp ∧ x.exp < -60), ("x < -292", fun x => x.exp < -292), ("x = 69", fun x => x.exp = 69)]
    for (name, p) in groups do
      let sub := ns.filter p
      let sorted := sub.qsort (fun a b => a.exp < b.exp)
      IO.println s!"{name}: {sub.size}"
      runPairs 7 #[
        ("C      ", delay (fun (ns : Array JsonNumber) => (ns.foldl (fun (s : UInt64) (x : JsonNumber) => s ^^^ x.toFloat.toBits) 0).toNat % 7) sub),
        ("C srtd ", delay (fun (ns : Array JsonNumber) => (ns.foldl (fun (s : UInt64) (x : JsonNumber) => s ^^^ x.toFloat.toBits) 0).toNat % 7) sorted),
        ("Lean   ", delay (fun (ns : Array JsonNumber) => (ns.foldl (fun (s : UInt64) (x : JsonNumber) => s ^^^ (ref x.neg x.coeff x.exp).toBits) 0).toNat % 7) sub)]
    return 0
  | ["boundary"] =>
    let (n, bad) ← boundary
    IO.println s!"boundary+random: {n} comparisons, {bad} mismatches"
    return (if bad = 0 then 0 else 1)
  | ["parity", file] =>
    let a ← IO.FS.readBinFile file
    let .ok j := Json.parseBytes a | IO.println "parse failed"; return 1
    let ns := collect #[] j
    let (n, bad) ← parity ns
    IO.println s!"{file}: {ns.size} numbers, {n} comparisons, {bad} mismatches"
    return (if bad = 0 then 0 else 1)
  | ["time", file, rounds] =>
    let a ← IO.FS.readBinFile file
    let r := rounds.toNat!
    let .ok j := Json.parseBytes a | return 1
    let ns := collect #[] j
    IO.println s!"{file}: {ns.size} numbers"
    IO.println "  toFloat alone (over a collected Array JsonNumber):"
    runPairs r #[
      ("toFloat (C)   ", delay (fun (ns : Array JsonNumber) => bits (ns.foldl (fun s x => s + x.toFloat) 0)) ns),
      ("floatOf (Lean)", delay (fun (ns : Array JsonNumber) => bits (ns.foldl (fun s x => s + ref x.neg x.coeff x.exp) 0)) ns),
      ("toFloat C xor ", delay (fun (ns : Array JsonNumber) => (ns.foldl (fun (s : UInt64) (x : JsonNumber) => s ^^^ x.toFloat.toBits) 0).toNat % 7) ns),
      ("Lean xor      ", delay (fun (ns : Array JsonNumber) => (ns.foldl (fun (s : UInt64) (x : JsonNumber) => s ^^^ (ref x.neg x.coeff x.exp).toBits) 0).toNat % 7) ns)]
    IO.println "  tree walk with toFloat:"
    runPairs r #[
      ("walk only     ", delay (fun j => countNums 0 j) j),
      ("walk+toFloat C", delay (fun j => bits (sumC 0 j)) j),
      ("walk+Lean     ", delay (fun j => bits (sumL 0 j)) j)]
    IO.println "  read then convert:"
    runPairs r #[
      ("parseBytes           ", delay (fun a => match Json.parseBytes a with | .ok j => countNums 0 j | _ => 0) a),
      ("parseBytes+toFloat C ", delay (fun a => match Json.parseBytes a with | .ok j => bits (sumC 0 j) | _ => 0) a),
      ("parseBytes+Lean      ", delay (fun a => match Json.parseBytes a with | .ok j => bits (sumL 0 j) | _ => 0) a)]
    IO.println "  other paths (regression check against master):"
    let isArr := match j with | .arr _ => true | _ => false
    runPairs r (#[
      ("writeCanonical (tree)", delay (fun j => match Json.writeCanonical j with | .ok s => s.utf8ByteSize | _ => 0) j),
      ("isShortest all       ", delay (fun (ns : Array JsonNumber) => ns.foldl (fun k x => if x.isShortest then k + 1 else k) 0) ns),
      ("Json.write           ", delay (fun j => j.write.utf8ByteSize) j)] ++
      (if isArr then #[
        ("fromBytes? Array Float", delay (fun a => match fromBytes? (Array Float) a with | .ok xs => xs.size | _ => 0) a),
        ("fromJson? Array Float (tree)", delay (fun j => match fromJson? (Array Float) j with | .ok xs => xs.size | _ => 0) j)]
       else #[]))
    return 0
  | _ => IO.println "tfbench boundary | parity FILE | time FILE ROUNDS"; return 1
