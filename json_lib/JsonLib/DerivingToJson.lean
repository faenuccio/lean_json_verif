/-
# Deriving writers

`deriving ToJson` for structures and inductive types, in the form that the derived readers take (`Deriving.lean`): the names of
`@[json_names]`, objects for structures, and the three forms of constructors. It generates the tree, the text without a tree,
and the proof that they agree.

* A field of a type `Option α`, and a named argument of a constructor of such a type, is left out for `none`, and `some x` is
  written as `x`, as the derived reader reads it. A default other than `none` is refused (`checkOptionDefaults`). Arguments
  without names are written as they are, with `null` for `none`.
* With `@[json_null_as_none]` on the type, the form is that of Lean core: a field with a question mark at the end of its name
  and a type `Option` is left out for `none`, unless it has a default other than `none`, which the reader would take instead.
  All other fields are written, with `null` for `none`, and so are all arguments of constructors.
* A recursive type may occur in its parts directly and inside `Array`, `List`, `Option`, pairs, and types with derived
  writers that are not recursive themselves.

For each type there is a theorem that says what its tree is: `instToJsonT.eq`, or `instToJsonT.eq_c` for a constructor `c`.

All definitions and proofs go through a type in the same way (`Walk`), and differ in what they do with the parts (`Goal`).
-/
module

public import JsonLib.Deriving
public import JsonLib.Internal.Object
public meta import JsonLib.Deriving
public meta import JsonLib.Internal.Object

public meta section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Deriving

open Lean Meta Elab Term Command Elab.Deriving Internal

/-- What is generated for a value `v`. -/
inductive Goal where
  /-- its tree -/
  | tree
  /-- the function `String → String` that appends its text -/
  | append
  /-- the proof that `append` appends the text of `tree` -/
  | appendEq
  /-- the proof that `tree` is `toJson v` -/
  | treeEq
  deriving BEq, Inhabited

/-- The type that the writer is derived for, where it is recursive. -/
structure Walk where
  self : Name
  /-- The recursive functions, `fun y (h : sizeOf y < n) => …`, for `tree`, `append` and `appendEq`. `none`: take `toJson` for all
  parts. -/
  fns? : Option (Goal → Expr)

/-- The list of these names, and the proof that they are distinct: one theorem for each list, which the kernel checks once. -/
def distinctList (names : Array String) : MetaM (Expr × Expr) := do
  let list ← mkListLit (mkConst ``String) (names.map mkStrLit).toList
  let chars ← names.mapM fun s => mkListLit (mkConst ``Char) (s.toList.map toExpr)
  let chars ← mkListLit (mkApp (mkConst ``List [0]) (mkConst ``Char)) chars.toList
  return (list, ← mkAuxTheorem (← mkAppM ``List.Nodup #[list]) (mkApp2 (mkConst ``nodup_names) chars (← mkEqRefl (toExpr true))))

namespace Walk

/-- A name as `appendMember` takes it. -/
def constant (name : String) : Expr := .lam `_x (mkConst ``Unit) (mkStrLit name) .default

def isRec (w : Walk) (type : Expr) : Bool := w.fns?.isSome && (type.find? (·.isConstOf w.self)).isSome

/-- A proof of `goal` by a tactic. -/
def prove (goal : Expr) (tac : TSyntax `tactic) : MetaM Expr := do
  let m ← mkFreshExprMVar goal
  let gs ← (Elab.Tactic.run m.mvarId! (Elab.Tactic.evalTactic tac)).run'
  unless gs.isEmpty do throwError "no proof of{indentExpr goal}"
  instantiateMVars m

/-- The proof of `sizeOf x.f < sizeOf x` for a field `f` of a structure; `x.f` can be a field of a field. -/
partial def fieldSmaller (x : Expr) (f : Name) : MetaM Expr := do go (← mkProjection x f)
where go (e : Expr) : MetaM Expr := do
  let y := e.appArg!
  let type ← whnfR (← inferType y)
  let goal ← withLocalDeclD `y type fun z => do
    mkForallFVars #[z] (← mkLt (← mkAppM ``sizeOf #[mkApp e.appFn! z]) (← mkAppM ``sizeOf #[z]))
  let spec := mkCIdent ((getStructureCtor (← getEnv) type.getAppFn.constName!).name ++ `sizeOf_spec)
  let p := mkApp (← prove goal (← `(tactic| (intro z; cases z; simp only [$spec:ident]; omega)))) y
  if y == x then return p else mkAppM ``Nat.lt_trans #[p, ← go y]

/-- The proof that an argument of a constructor is smaller than the whole: `sizeOf xs[i] < sizeOf (ctor xs)`. -/
def argSmaller (whole x : Expr) : MetaM Expr := do
  let spec := mkCIdent (whole.getAppFn.constName! ++ `sizeOf_spec)
  prove (← mkLt (← mkAppM ``sizeOf #[x]) (← mkAppM ``sizeOf #[whole]))
    (← `(tactic| (simp only [$spec:ident]; omega)))

/-- The end of the name of the theorem about a constructor. -/
def eqName (T c : Name) : Name := .mkSimple s!"eq_{c.eraseMacroScopes.replacePrefix T .anonymous |>.getString!}"

/-- The names and, with the place of the member, the values of an object; for those that can be left out, the type inside. -/
structure Member where
  json : String
  val : Expr
  smaller : MetaM Expr
  inner? : Option Expr
  deriving Inhabited

/-- The name of the instance of `ToJson` for a type that contains the recursive one. -/
def instance? (w : Walk) (type : Expr) : MetaM (Option Name) := do
  let some self := type.find? (·.getAppFn.isConstOf w.self) | return none
  withLocalDecl `inst .instImplicit (← mkAppM ``ToJson #[self]) fun _ => do
    return (← synthInstance? (← mkAppM ``ToJson #[type])).bind (·.getAppFn.constName?)

def str : Expr := mkConst ``String
def json : Expr := mkConst ``Json
def optJson : Expr := mkApp (mkConst ``Option [0]) json

/-- `fun out => …` -/
def withOut (k : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `out str fun out => do mkLambdaFVars #[out] (← k out)

def applyTo (f out : Expr) : Expr := (mkApp f out).headBeta

mutual

/-- What `g` asks for the value `v`. `h` gives the proof that `v` is smaller than the whole, for the parts of a recursive type. -/
partial def value (w : Walk) (g : Goal) (type v : Expr) (h : MetaM Expr) : MetaM Expr := do
  let type ← whnfR type
  unless w.isRec type do
    return ← match g with
    | .tree => mkAppOptM ``ToJson.toJson #[type, none, v]
    | .append => withOut fun out => mkAppOptM ``ToJson.append #[type, none, v, out]
    | .appendEq => withOut fun out => mkAppOptM ``ToJson.append_eq #[type, none, v, out]
    | .treeEq => do mkEqRefl (← mkAppOptM ``ToJson.toJson #[type, none, v])
  let some fns := w.fns? | unreachable!
  if type.getAppFn.isConstOf w.self then
    return ← match g with
    | .treeEq => do mkEqRefl (← mkAppOptM ``ToJson.toJson #[type, none, v])
    | .append => do
      let f ← mkAppM ``smaller #[v, ← h, fns g]
      withOut fun out => return .app f out
    | _ => do mkAppM ``smaller #[v, ← h, fns g]
  match_expr type with
  | Array α => elements w g α v (← mkAppOptM ``Membership.mem #[α, type, none, v]) (fun hy => do
      mkAppM ``Nat.lt_trans #[← mkAppM ``Array.sizeOf_lt_of_mem #[hy], ← h])
  | List α =>
    let xs ← mkAppM ``List.toArray #[v]
    elements w g α xs (← mkAppOptM ``Membership.mem #[α, ← mkAppM ``Array #[α], none, xs]) fun hy => do
      mkAppM ``Nat.lt_trans #[← mkAppM ``sizeOf_list #[hy], ← h]
  | Option α =>
    let (tree, app) ← pure (optional w .tree α v h, optional w .append α v h)
    match g with
    | .tree => mkAppM ``optionTree #[v, ← tree]
    | .append => do
      let f ← app
      withOut fun out => mkAppM ``appendOption #[v, f, out]
    | .appendEq => mkAppOptM ``appendOption_eq #[α, v, ← app, ← tree, ← optional w g α v h]
    | .treeEq => mkAppM ``optionTree_eq #[← optional w g α v h]
  | Prod α β =>
    let part (n : Name) (lem : Name) (t : Expr) : MetaM (Expr × Expr × MetaM Expr) := do
      return (t, ← mkAppM n #[v], do mkAppM ``Nat.lt_trans #[← mkAppM lem #[v], ← h])
    items w g #[← part ``Prod.fst ``sizeOf_fst α, ← part ``Prod.snd ``sizeOf_snd β]
  | _ => derived w g type v h

/-- A value of another derived type around the recursive one. -/
partial def derived (w : Walk) (g : Goal) (type v : Expr) (h : MetaM Expr) : MetaM Expr := do
  let refuse (why : MessageData) : MetaM Expr :=
    throwError "cannot derive: `{w.self}` occurs inside{indentExpr type}\n{why}"
  let .const F us := type.getAppFn | refuse "which is not an inductive type"
  unless (← getEnv).find? F matches some (.inductInfo _) do return ← refuse "which is not an inductive type"
  if ← isRecursive F then return ← refuse "which is recursive itself"
  let some inst ← w.instance? type | return ← refuse "which cannot be written"
  unless (← getEnv).contains (inst ++ `append_eq) do return ← refuse "whose writer is not derived"
  let args := type.getAppArgs
  -- `toJson v = …`, backwards
  let back (thm : Name) (xs : Array Expr) (p : Expr) : MetaM Expr := do
    let some info := (← getEnv).find? thm | throwError "the theorem `{thm}` is missing"
    let (ms, _, _) ← forallMetaTelescope (info.type.instantiateLevelParams info.levelParams (us.take info.levelParams.length))
    for (m, a) in ms.zip args do discard <| isDefEq m a
    for (m, x) in (ms.extract (ms.size - xs.size) ms.size).zip xs do discard <| isDefEq m x
    for m in ms do
      unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← m.mvarId!.getType))
    mkEqTrans p (← mkEqSymm (← instantiateMVars (mkAppN (mkConst thm (us.take info.levelParams.length)) ms)))
  if isStructure (← getEnv) F then
    let r ← structure_ w g type v fun f => do mkAppM ``Nat.lt_trans #[← fieldSmaller v f, ← h]
    if g == .treeEq then back (inst ++ `eq) #[v] r else return r
  else
    let cs ← constructors type
    let n ← inferType (← h)
    -- `sizeOf v < n → …`, for each constructor
    let hType (x : Expr) : MetaM Expr := do mkLt (← mkAppM ``sizeOf #[x]) n.appArg!
    let motive ← withLocalDeclD `x type fun x => do
      withLocalDeclD `h (← hType x) fun hx => do
        let r ← match g with
          | .tree => pure json
          | .append => mkArrow str str
          | .appendEq => do
            let (t, a) := (← derived w .tree type x (pure hx), ← derived w .append type x (pure hx))
            withLocalDeclD `out str fun out => do
              mkForallFVars #[out] (← mkEq (applyTo a out) (← mkAppM ``Json.appendTo #[t, out]))
          | .treeEq => do mkEq (← derived w .tree type x (pure hx)) (← mkAppOptM ``ToJson.toJson #[type, none, x])
        mkLambdaFVars #[x] (← mkForallFVars #[hx] r)
    let alts ← cs.mapM fun c => do
      let ctor := mkAppN (mkConst c.name us) args
      forallTelescope (← inferType ctor) fun xs _ => do
        let whole := mkAppN ctor xs
        withLocalDeclD `h (← hType whole) fun hx => do
          let r ← constructor_ w g F c xs fun x => do mkAppM ``Nat.lt_trans #[← argSmaller whole x, hx]
          let r ← if g == .treeEq then back (inst ++ Walk.eqName F c.name) xs r else pure r
          mkLambdaFVars xs (← mkLambdaFVars #[hx] r)
    let l ← getLevel (← whnf (motive.beta #[v]))
    -- `id`: otherwise the termination check replaces `v` by the constructor in the goal, but not in the given proofs
    return mkApp (mkAppN (mkConst (F ++ `casesOn) (l :: us)) (args ++ #[motive, ← mkAppM ``id #[v]] ++ alts)) (← h)

/-- The elements `y` of an array `xs`, with `mem : _ → Prop` the proposition `y ∈ xs`. -/
partial def elements (w : Walk) (g : Goal) (α xs mem : Expr) (h : Expr → MetaM Expr) : MetaM Expr := do
  let each (g : Goal) : MetaM Expr := withLocalDeclD `y α fun y => withLocalDeclD `hy (mkApp mem y).headBeta fun hy => do
    mkLambdaFVars #[y, hy] (← value w g α y (h hy))
  match g with
  | .tree => mkAppM ``arrayTree #[xs, ← each .tree]
  | .append => do
    let f ← each .append
    withOut fun out => do
      mkAppM ``appendArray #[xs, f, mkNatLit 0, ← mkAppM ``String.push #[out, toExpr '[']]
  | .appendEq => mkAppOptM ``appendArray_eq #[α, xs, ← each .append, ← each .tree, ← each g]
  | .treeEq => mkAppM ``arrayTree_eq #[← each g]

/-- `fun y (hy : v = some y) => …` -/
partial def optional (w : Walk) (g : Goal) (α v : Expr) (h : MetaM Expr) : MetaM Expr :=
  withLocalDeclD `y α fun y => do
    withLocalDeclD `hy (← mkEq v (← mkAppM ``some #[y])) fun hy => do
      mkLambdaFVars #[y, hy] (← value w g α y do mkAppM ``Nat.lt_trans #[← mkAppM ``sizeOf_some #[hy], ← h])

/-- An array of the parts. -/
partial def items (w : Walk) (g : Goal) (parts : Array (Expr × Expr × MetaM Expr)) : MetaM Expr := do
  let get (g : Goal) := parts.mapM fun (t, v, h) => value w g t v h
  let list (xs : Array Expr) : MetaM Expr := mkListLit json xs.toList
  match g with
  | .tree => return mkApp (mkConst ``Json.arr) (← mkAppM ``List.toArray #[← list (← get .tree)])
  | .treeEq =>
    let mut p ← mkEqRefl (← list #[])
    for q in (← get g).reverse do p ← mkAppM ``cons_congr #[q, p]
    mkAppM ``items_congr #[p]
  | .append => do
    let as ← get .append
    withOut fun out => do
      rest as 0 (← mkAppM ``String.push #[out, toExpr '['])
  | .appendEq => do
    let (ts, as, ps) := (← get .tree, ← get .append, ← get g)
    let mut p := mkApp (mkConst ``items_end) (toExpr (as.size == 0))
    for i in (List.range as.size).reverse do
      p := mkAppN (mkConst ``item_step) #[toExpr (i == 0), ts[i]!, ← list (ts.extract (i + 1) ts.size), as[i]!,
        ← withOut (rest as (i + 1) ·), ps[i]!, p]
    withOut fun out => do
      mkEqTrans (applyTo p (← mkAppM ``String.push #[out, toExpr '['])) (← mkEqSymm (← mkAppOptM ``items_appendTo #[← list ts, out]))
where
  rest (as : Array Expr) (i : Nat) (out : Expr) : MetaM Expr := do
    if h : i < as.size then
      rest as (i + 1) (mkApp3 (mkConst ``appendItem) (toExpr (i == 0)) as[i] out)
    else mkAppM ``String.push #[out, toExpr ']']

/-- An object. -/
partial def object_ (w : Walk) (g : Goal) (ms : Array Member) : MetaM Expr := do
  let get (g : Goal) : MetaM (Array Expr) := ms.mapM fun m => match m.inner? with
    | some α => do
      let f ← optional w g α m.val m.smaller
      if g == .tree then mkAppM ``optionMap #[m.val, f]
      else if g == .treeEq then mkAppM ``optionMap_eq #[f] else pure f
    | none => do
      let x ← value w g (← inferType m.val) m.val m.smaller
      if g == .tree then mkAppM ``some #[x]
      else if g == .treeEq then mkAppM ``congrArg #[mkApp (mkConst ``some [0]) json, x] else pure x
  let (names, nodup) ← distinctList (ms.map (·.json))
  let list (xs : Array Expr) : MetaM Expr := mkListLit optJson xs.toList
  -- whether nothing stands before the member `i`
  let mut firsts := #[toExpr true]
  for m in ms do
    firsts := firsts.push (← if m.inner?.isNone then pure (toExpr false)
      else if firsts.back!.isConstOf ``false then pure firsts.back!
      else mkAppM ``and #[firsts.back!, ← mkAppM ``Option.isNone #[m.val]])
  match g with
  | .tree => return mkApp3 (mkConst ``object) names nodup (← list (← get .tree))
  | .treeEq =>
    let mut p ← mkEqRefl (← list #[])
    for q in (← get g).reverse do p ← mkAppM ``cons_congr #[q, p]
    mkAppOptM ``object_congr #[names, nodup, none, none, p]
  | .append => do
    let as ← get .append
    withOut fun out => do rest as firsts 0 (← mkAppM ``String.push #[out, toExpr '{'])
  | .appendEq => do
    let (ts, as, ps) := (← get .tree, ← get .append, ← get g)
    let mut p := mkApp (mkConst ``members_end) firsts.back!
    for h : i in (List.range ms.size).reverse do
      let m := ms[i]!
      let ks ← mkListLit str ((ms.extract (i + 1) ms.size).map (mkStrLit ·.json)).toList
      let vs ← list (ts.extract (i + 1) ts.size)
      let next ← withOut (rest as firsts (i + 1) ·)
      p ← match m.inner? with
        | none => pure (mkAppN (mkConst ``member_step) #[firsts[i]!, mkStrLit m.json, ks, ts[i]!.appArg!, vs, as[i]!, next, ps[i]!, p])
        | some α => pure (mkAppN (mkConst ``member?_step)
            #[α, firsts[i]!, mkStrLit m.json, ks, m.val, ts[i]!.appArg!, vs, as[i]!, next, ps[i]!, p])
    withOut fun out => do
      mkEqTrans (applyTo p (← mkAppM ``String.push #[out, toExpr '{']))
        (← mkEqSymm (mkAppN (mkConst ``object_appendTo) #[names, nodup, ← list ts, out]))
where
  rest (as firsts : Array Expr) (i : Nat) (out : Expr) : MetaM Expr := do
    if h : i < as.size then
      let m := ms[i]!
      let out := match m.inner? with
        | none => mkApp4 (mkConst ``appendMember) firsts[i]! (constant m.json) as[i] out
        | some α => mkAppN (mkConst ``appendMember?) #[α, firsts[i]!, constant m.json, m.val, as[i], out]
      rest as firsts (i + 1) out
    else mkAppM ``String.push #[out, toExpr '}']

/-- A value `v` of a structure. -/
partial def structure_ (w : Walk) (g : Goal) (type v : Expr) (h : Name → MetaM Expr) : MetaM Expr := do
  let names := getStructureFieldsFlattened (← getEnv) type.getAppFn.constName! (includeSubobjectFields := false)
  -- in the order of the declaration
  let fields := (← structureFields type).qsort fun a b => names.idxOf a.1.name < names.idxOf b.1.name
  object_ w g (← fields.mapM fun (f, t) => do
    return { json := f.json, val := ← mkProjection v f.name, smaller := h f.name, inner? := ← leftOut? type f t })

/-- The type inside the `Option` of a field that is left out for `none`: every field of a type `Option α` (`optionInner?`). With
`json_null_as_none`, as in Lean core, only a field with a question mark at the end of its name, and only if it has no default
other than `none`, which the reader would take instead. -/
partial def leftOut? (type : Expr) (f : Field) (t : Expr) : MetaM (Option Expr) := do
  unless ← nullAsNone type.getAppFn.constName! do return ← optionInner? type.getAppFn.constName! t
  unless f.name.eraseMacroScopes.getString!.endsWith "?" do return none
  let_expr Option α := ← whnfR t | return none
  -- a default that depends on other fields is taken to be another one than `none`
  match getEffectiveDefaultFnForField? (← getEnv) type.getAppFn.constName! f.name with
  | none => return some α
  | some _ =>
    let some d ← observing? (default? type f.name fun _ => none) | return none
    let some d := d | return some α
    return if (← whnf d).isAppOf ``Option.none then some α else none

/-- A constructor with the arguments `xs`. -/
partial def constructor_ (w : Walk) (g : Goal) (T : Name) (c : Ctor) (xs : Array Expr) (h : Expr → MetaM Expr) : MetaM Expr := do
  if xs.isEmpty then
    let s := mkStrLit c.json
    let j := mkApp (mkConst ``Json.str) s
    return ← match g with
    | .tree => pure j
    | .append => withOut fun out => return mkApp2 (mkConst ``appendConstant) s out
    | .appendEq => withOut fun out => return mkApp2 (mkConst ``appendConstant_eq) s out
    | .treeEq => mkEqRefl j
  let inner (g : Goal) : MetaM Expr := match c.fields? with
    | some fs => do
      object_ w g (← ((fs.zip xs).zip c.types).mapM fun ((f, x), t) => do
        return { json := f.json, val := x, smaller := h x, inner? := ← optionInner? T t })
    | none => do
      if xs.size = 1 then value w g c.types[0]! xs[0]! (h xs[0]!)
      else items w g ((c.types.zip xs).map fun (t, x) => (t, x, h x))
  -- an object with one member, whose value is `inner`
  let (names, nodup) ← distinctList #[c.json]
  let list (t : Expr) : MetaM Expr := do mkListLit optJson [← mkAppM ``some #[t]]
  let nil := mkApp (mkConst ``List.nil [0])
  match g with
  | .tree => return mkApp3 (mkConst ``object) names nodup (← list (← inner .tree))
  | .treeEq =>
    let p ← mkAppM ``congrArg #[mkApp (mkConst ``some [0]) json, ← inner g]
    mkAppOptM ``object_congr #[names, nodup, none, none, ← mkAppM ``cons_congr #[p, ← mkEqRefl (nil optJson)]]
  | .append => do
    let a ← inner .append
    withOut (text a)
  | .appendEq => do
    let (t, a, p) := (← inner .tree, ← inner .append, ← inner g)
    let p := mkAppN (mkConst ``member_step) #[toExpr true, mkStrLit c.json, nil str, t, nil optJson, a,
      ← withOut fun out => mkAppM ``String.push #[out, toExpr '}'], p, mkApp (mkConst ``members_end) (toExpr false)]
    withOut fun out => do
      mkEqTrans (applyTo p (← mkAppM ``String.push #[out, toExpr '{']))
        (← mkEqSymm (mkAppN (mkConst ``object_appendTo) #[names, nodup, ← list t, out]))
where
  text (a out : Expr) : MetaM Expr := do
    mkAppM ``String.push #[mkApp4 (mkConst ``appendMember) (toExpr true) (constant c.json) a
      (← mkAppM ``String.push #[out, toExpr '{']), toExpr '}']

end

end Walk

/-! ## Terms -/

/-- `jsonWriter% goal T i [xs] fs`: for the structure `xs`, or the arguments `xs` of the constructor `i` of `T`. The recursive
functions `fs` are those for `tree`, `append`, `appendEq`, as far as they are needed. -/
syntax (name := jsonWriter) "jsonWriter% " ident ppSpace term:max ppSpace num " [" term,* "]" (ppSpace term:max)* : term

@[term_elab jsonWriter] def elabJsonWriter : TermElab := fun stx _ => do
  let `(jsonWriter% $goal $T $i [$xs,*] $fs*) := stx | throwUnsupportedSyntax
  let type ← whnfR (← elabType T)
  let name := type.getAppFn.constName!
  let isStruct := isStructure (← getEnv) name
  let mut args := #[]
  let mut ctor? := none
  if isStruct then args := #[← elabTermEnsuringType xs.getElems[0]! type]
  else
    let c := (← constructors type)[i.getNat]!
    args ← (xs.getElems.zip c.types).mapM fun (x, t) => elabTermEnsuringType x t
    ctor? := some c
  args ← args.mapM instantiateMVars
  let parts := args
  let whole := match ctor? with
    | none => parts[0]!
    | some c => mkAppN (mkAppN (mkConst c.name type.getAppFn.constLevels!) type.getAppArgs) parts
  let goal ← match goal.getId.eraseMacroScopes with
    | `tree => pure Goal.tree | `append => pure .append | `appendEq => pure .appendEq | `treeEq => pure .treeEq
    | g => throwError "unknown goal `{g}`"
  -- the types of the recursive functions
  let mut fns : Array Expr := #[]
  for f in fs, k in [0:3] do
    let t ← withLocalDeclD `y type fun y => do
      withLocalDeclD `h (← mkLt (← mkAppM ``sizeOf #[y]) (← mkAppM ``sizeOf #[whole])) fun h => do
        let r ← if k = 0 then pure Walk.json else if k = 1 then mkArrow Walk.str Walk.str else
          withLocalDeclD `out Walk.str fun out => do
            mkForallFVars #[out] (← mkEq (mkApp3 fns[1]! y h out).headBeta
              (← mkAppM ``Json.appendTo #[(mkApp2 fns[0]! y h).headBeta, out]))
        mkForallFVars #[y, h] r
    let f ← elabTermEnsuringType f t
    synthesizeSyntheticMVarsNoPostponing
    fns := fns.push (← instantiateMVars f)
  let given := fns
  let fn : Goal → Expr := fun | .tree | .treeEq => given[0]! | .append => given[1]! | .appendEq => given[2]!
  let w : Walk := { self := name, fns? := if given.isEmpty then none else some fn }
  match ctor? with
  | none => w.structure_ goal type whole fun f => Walk.fieldSmaller whole f
  | some c => w.constructor_ goal name c parts fun x => Walk.argSmaller whole x

/-! ## The handler -/

def mkToJson (T inst : Name) : TermElabM (Array Command) := do
  let info ← checkInductive T
  forallTelescope info.type fun ps _ =>
    checkOptionDefaults (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)
  let header ← mkHeader ``ToJson 0 info
  let env ← getEnv
  let tree := mkIdent (inst ++ `toJson)
  let app := mkIdent (inst ++ `append)
  let appEq := mkIdent (inst ++ `append_eq)
  let type := header.targetType
  let bs := header.binders
  let recursive ← isRecursive T
  let ctors ← forallTelescope info.type fun ps _ => do
    if isStructure env T then
      -- the errors for the parts are reported here
      discard <| structureFields (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)
      return #[]
    else constructors (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)
  -- the functions for the parts of a recursive type; the type of the second depends on the first, that of the third on both
  let fT ← `((fun y _ => $tree y))
  let fA ← `((fun y _ => $app y))
  let gT ← `((fun y h => $tree y))
  let gA ← `((fun y h => $app y))
  let gE ← `((fun y h out => $appEq y out))
  let pick (rec_ : Array Term) : Array Term := if recursive then rec_ else #[]
  /- `match x with | ctor xs => k (jsonWriter% goal T i [xs] fs)` -/
  let body (goal : Name) (fs : Array Term) (k : Term → TermElabM Term) : TermElabM Term := do
    if isStructure env T then return ← k (← `(jsonWriter% $(mkIdent goal) $type 0 [x] $(pick fs)*))
    let alts ← ctors.mapIdxM fun i c => do
      let xs := (Array.range c.types.size).map fun j => mkIdent (.mkSimple s!"x{j + 1}")
      let holes := Array.replicate info.numParams (← `(_))
      `(Parser.Term.matchAltExpr| | @$(mkCIdent c.name) $holes* $xs* =>
        $(← k (← `(jsonWriter% $(mkIdent goal) $type $(quote i) [$xs,*] $(pick fs)*))))
    `(match x with $alts:matchAlt*)
  if recursive then
    -- what cannot be derived is reported here, once
    let dry ← body `tree #[← `(fun _ _ => Json.null)] pure
    Term.withoutErrToSorry <| elabBinders bs fun _ => do
      discard <| elabTerm (← `(fun (x : $type) => $dry)) none
      synthesizeSyntheticMVarsNoPostponing
  let def1 ← if recursive then
      `(def $tree:ident $bs:bracketedBinder* (x : $type) : Json := $(← body `tree #[gT] pure)
        termination_by sizeOf x
        decreasing_by all_goals exact h)
    else `(def $tree:ident $bs:bracketedBinder* (x : $type) : Json := $(← body `tree #[] pure))
  let def2 ← if recursive then
      `(def $app:ident $bs:bracketedBinder* (x : $type) (out : String) : String :=
          $(← body `append #[fT, gA] fun t => `($t out))
        termination_by sizeOf x
        decreasing_by all_goals exact h)
    else `(def $app:ident $bs:bracketedBinder* (x : $type) (out : String) : String := $(← body `append #[] fun t => `($t out)))
  let prf (t : Term) : TermElabM Term := `(by rewrite [$app:ident, $tree:ident]; exact $t out)
  let thm ← if recursive then
      `(theorem $appEq:ident $bs:bracketedBinder* (x : $type) (out : String) : $app x out = ($tree x).appendTo out :=
          $(← body `appendEq #[fT, fA, gE] prf)
        termination_by sizeOf x
        decreasing_by all_goals exact h)
    else `(theorem $appEq:ident $bs:bracketedBinder* (x : $type) (out : String) : $app x out = ($tree x).appendTo out :=
          $(← body `appendEq #[] prf))
  let instCmd ← `(instance $(mkIdent inst):ident $bs:bracketedBinder* : ToJson $type := ⟨$tree, $app, $appEq⟩)
  return #[def1, def2, thm, instCmd]

/-- What the tree is, with `toJson` for the parts. Private if parts of the type are. -/
def mkToJsonEq (T inst : Name) : TermElabM (Array Command) := do
  let info ← checkInductive T
  let header ← mkHeader ``ToJson 0 info
  let env ← getEnv
  let tree := mkIdent (inst ++ `toJson)
  let type := header.targetType
  let bs := header.binders
  let f ← `((fun y _ => $tree y))
  let fs : Array Term := if ← isRecursive T then #[f] else #[]
  let hidden := hasPrivatePart env info
  let thm (name : Name) (bs : TSyntaxArray ``Parser.Term.bracketedBinder) (lhs : Term) (i : Nat) (xs : Array Ident) :
      TermElabM Command := do
    let eq ← `(toJson $lhs = jsonWriter% tree $type $(quote i) [$xs,*])
    let stmt ← if xs.isEmpty then pure eq else `(∀ $xs*, $eq)
    let intro_ ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $xs*)
    let prf ← `(by
      $intro_:tactic
      show $tree $lhs = _
      rewrite [$tree:ident]
      exact jsonWriter% treeEq $type $(quote i) [$xs,*] $fs*)
    if hidden then `(private theorem $(mkIdent name):ident $bs:bracketedBinder* : $stmt := $prf)
    else `(theorem $(mkIdent name):ident $bs:bracketedBinder* : $stmt := $prf)
  if isStructure env T then
    let x := mkIdent `x
    return #[← thm (inst ++ `eq) bs (← `(($x : $type))) 0 #[x]]
  let cs ← forallTelescope info.type fun ps _ =>
    constructors (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)
  cs.mapIdxM fun i c => do
    let xs := (Array.range c.types.size).map fun j => mkIdent (.mkSimple s!"x{j + 1}")
    thm (inst ++ Walk.eqName T c.name) bs (← `((@$(mkCIdent c.name) $(Array.replicate info.numParams (← `(_)))* $xs* : $type))) i xs

def toJsonHandler (names : Array Name) : CommandElabM Bool := do
  unless ← names.allM isInductive do return false
  withoutExposeFromCtorsAll names do
    for T in names do reporting do
      let inst := (← liftTermElabM (mkContext ``ToJson "toJson" T)).instName
      let errors ← errorCount
      -- The terms are as deep as the type has parts, inherited fields included. The usual limit, 512, is reached with about 250.
      let env ← getEnv
      let parts ← if isStructure env T then pure (getStructureFieldsFlattened env T (includeSubobjectFields := false)).size
        else liftTermElabM do
          (← getConstInfoInduct T).ctors.foldlM (init := 0) fun n c => return n + (← getConstInfoCtor c).numFields
      let raise (o : Options) := if maxRecDepth.get o = 0 then o else maxRecDepth.set o (maxRecDepth.get o + 6 * parts)
      withScope (fun s => { s with opts := raise s.opts }) do
        for cmds in [mkToJson, mkToJsonEq] do
          for cmd in ← liftTermElabM (withoutExporting (cmds T inst)) do
            -- what follows an error would only repeat it
            if (← errorCount) = errors then elabCommand cmd
  return true

initialize registerDerivingHandler ``ToJson toJsonHandler

end JsonLib.Deriving
