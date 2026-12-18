namespace Q
open JsonLib.Internal

/-- A result and the position after it; position 0 means failure. One object. -/
structure R (α : Type) where
  val : α
  stop : USize

@[inline] def fail {α : Type} [Inhabited α] : R α := ⟨default, 0⟩

instance {α : Type} [Inhabited α] : Inhabited (R α) := ⟨fail⟩

@[inline] def tok (a : @& ByteArray) (i : USize) (c : UInt8) : USize :=
  let j := skipWs a i
  if byteAt a j = c then j + 1 else 0

@[inline] def str (a : @& ByteArray) (i : USize) : R String :=
  let j := skipWs a i
  if byteAt a j = 0x22 then
    let v := stringEnd a (j + 1) false
    if v = 0 then fail else
    match string? a false (j + 1) v with
    | some s => ⟨s, (v / 2).toUSize⟩
    | none => fail
  else fail

@[noinline] def natSlow (a : @& ByteArray) (j e : USize) : R Nat :=
  match (number a j e).toNatUpTo? none with | .ok n => ⟨n, e⟩ | .error _ => fail

@[inline] def nat (a : @& ByteArray) (i : USize) : R Nat :=
  let j := skipWs a i
  let b := byteAt a j
  if 0x30 ≤ b ∧ b ≤ 0x39 then
    let e := integerEnd a j
    if e = 0 then fail else
    if e - j ≤ 18 then
      let w := wordAt a j e
      if w < 0x8000000000000000 then ⟨w.toNat, e⟩ else natSlow a j e
    else natSlow a j e
  else fail

@[inline] def int (a : @& ByteArray) (i : USize) : R Int :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then
    let e := integerEnd a (if b = 0x2D then j + 1 else j)
    if e = 0 then fail else
    let w := if e - j ≤ 18 then wordAt a j e else noWord
    if w = noWord then
      match (number a j e).toIntUpTo? none with | .ok n => ⟨n, e⟩ | .error _ => fail
    else ⟨w.toInt64.toInt, e⟩
  else fail

@[inline] def float (a : @& ByteArray) (i : USize) : R Float :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then
    let e := integerEnd a (if b = 0x2D then j + 1 else j)
    if e = 0 then fail else ⟨floatAt a j e, e⟩
  else fail

@[inline] def bool (a : @& ByteArray) (i : USize) : R Bool :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x74 then ⟨true, literalEnd a (j + 1) [0x72, 0x75, 0x65]⟩
  else if b = 0x66 then ⟨false, literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]⟩
  else fail

@[inline] def opt {α : Type} (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) : R (Option α) :=
  let j := skipWs a i
  if byteAt a j = 0x6E then ⟨none, literalEnd a (j + 1) [0x75, 0x6C, 0x6C]⟩
  else let r := f a j; if r.stop = 0 then fail else ⟨some r.val, r.stop⟩

@[specialize] partial def elems {α : Type} [Inhabited α] (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) (acc : Array α) : R (Array α) :=
  let r := f a i
  if r.stop = 0 then fail else
  let acc := acc.push r.val
  let j := skipWs a r.stop
  let b := byteAt a j
  if b = 0x2C then elems f a (j + 1) acc else if b = 0x5D then ⟨acc, j + 1⟩ else fail

@[inline] def arr {α : Type} [Inhabited α] (f : ByteArray → USize → R α) (a : ByteArray) (i : USize) : R (Array α) :=
  let j := tok a i 0x5B
  if j = 0 then fail else
  let k := tok a j 0x5D
  if k ≠ 0 then ⟨#[], k⟩ else elems f a j (Array.emptyWithCapacity 8)

@[inline] def pair {α β : Type} [Inhabited α] [Inhabited β] (f : ByteArray → USize → R α) (g : ByteArray → USize → R β) (a : ByteArray) (i : USize) : R (α × β) :=
  let j := tok a i 0x5B
  if j = 0 then fail else
  let x := f a j
  if x.stop = 0 then fail else
  let k := tok a x.stop 0x2C
  if k = 0 then fail else
  let y := g a k
  if y.stop = 0 then fail else
  let e := tok a y.stop 0x5D
  if e = 0 then fail else ⟨(x.val, y.val), e⟩

/-- Skip any value, checking it; 0 if it is wrong. -/
partial def skip (a : ByteArray) (i : USize) : USize :=
  let j := skipWs a i
  let b := byteAt a j
  if b = 0x22 then let v := stringEnd a (j + 1) false; if v = 0 then 0 else (v / 2).toUSize
  else if b = 0x5B then
    let k := tok a (j + 1) 0x5D
    if k ≠ 0 then k else
      let rec go (i : USize) : USize :=
        let e := skip a i
        if e = 0 then 0 else
        let k := skipWs a e; let c := byteAt a k
        if c = 0x2C then go (k + 1) else if c = 0x5D then k + 1 else 0
      go (j + 1)
  else if b = 0x7B then
    let k := tok a (j + 1) 0x7D
    if k ≠ 0 then k else
      let rec go2 (i : USize) : USize :=
        let s := skipWs a i
        if byteAt a s ≠ 0x22 then 0 else
        let v := stringEnd a (s + 1) false
        if v = 0 then 0 else
        let k := tok a (v / 2).toUSize 0x3A
        if k = 0 then 0 else
        let e := skip a k
        if e = 0 then 0 else
        let k := skipWs a e; let c := byteAt a k
        if c = 0x2C then go2 (k + 1) else if c = 0x7D then k + 1 else 0
      go2 (j + 1)
  else if b = 0x6E then literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
  else if b = 0x74 then literalEnd a (j + 1) [0x72, 0x75, 0x65]
  else if b = 0x66 then literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
  else if b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) then integerEnd a (if b = 0x2D then j + 1 else j)
  else 0

/-- The place of the name at `j + 1` (ending at `v`) among `names`, the one at `hint` first. -/
@[inline] def placeOf (a : @& ByteArray) (j : USize) (v : Nat) (names : @& Array String) (hint : Nat) : Nat :=
  let l := v / 2 - 1 - (j + 1).toNat
  if v % 2 = 1 then
    match string? a false (j + 1) v with
    | some s => names.idxOf s
    | none => names.size
  else
    if h : hint < names.size then
      if l == names[hint].utf8ByteSize && equalFrom a (j + 1) names[hint] 0 then hint
      else Id.run do
        for h : k in [0:names.size] do
          if l == names[k].utf8ByteSize && equalFrom a (j + 1) names[k] 0 then return k
        return names.size
    else Id.run do
      for h : k in [0:names.size] do
        if l == names[k].utf8ByteSize && equalFrom a (j + 1) names[k] 0 then return k
      return names.size

@[inline] def top {α : Type} (f : ByteArray → USize → R α) (b : ByteArray) : Option α :=
  let r := f b 0
  if r.stop ≠ 0 ∧ skipWs b r.stop = b.usize then some r.val else none

