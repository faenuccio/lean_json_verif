/-
# Deriving that data come back

`deriving LawfulJson` for a type `T` with `deriving ToJson, FromJson` defines `T.Ok z x`, "`Ok` holds for all parts of `x`", makes it
the instance of `JsonOk`, and proves `LawfulJson T`: a datum with this property that is written is read back as the same one. It
also proves `NeverNull T`, so that `Option T` has these instances.

The `simp` lemmas `T.ok_c`, for each constructor `c`, spell out what `Ok` says; for a structure it is `T.ok`, or `T.ok_mk` if the
type is recursive. With them `simp` proves `Ok none x` for types whose data all come back, for example if there is no `Float`
inside, and `Ok z x` for every limit `z` if there is no `Int` or `Nat` inside either; for a recursive type this needs an
induction. An inductive type of this kind also has the lemma `T.ok_all`, `Ok z x` for all `z` or else `Ok none x`.

Refused, with a message: a part whose type has no such instance. These are `Option α` where a datum of `α` is written as
`null`, as in `Option (Option Nat)`, except as a field or named argument of a type without `json_null_as_none`, which is read as
`Internal.OptionField α` and left out for `none`; maps, which come back with the same members but maybe as another tree; and
`Json`.
-/
module

public import JsonLibVerif.Deriving
public import JsonLibVerif.LawfulFields
public meta import JsonLibVerif.Deriving
public meta import JsonLib.DerivingToJson

public meta section

namespace JsonLib.Deriving

open Lean Meta Elab Term Command Elab.Deriving
open scoped Lean.Order

/-! ## The condition -/

/-- The parts of a structure in the order of the writer, with their names. -/
def writtenFields (type : Expr) : MetaM (Array (Field × Expr)) := do
  let names := getStructureFieldsFlattened (← getEnv) type.getAppFn.constName! (includeSubobjectFields := false)
  return (← structureFields type).qsort fun a b => names.idxOf a.1.name < names.idxOf b.1.name

/-- `jsonOk% z x`: `Ok z` for each field of the structure `x`, or for each argument of the constructor that `x` is. -/
syntax (name := jsonOk) "jsonOk% " term:max ppSpace term:max : term

@[term_elab jsonOk] def elabJsonOk : TermElab := fun stx _ => do
  let z ← elabTermEnsuringType stx[1] (mkApp (mkConst ``Option [0]) (mkConst ``Nat))
  let x ← instantiateMVars (← elabTerm stx[2] none)
  let type ← whnfR (← inferType x)
  let parts ← if isStructure (← getEnv) type.getAppFn.constName! then
      (← writtenFields type).mapM fun (f, _) => return field (← getEnv) (← mkProjection x f.name)
    else pure (x.getAppArgs.extract type.getAppNumArgs x.getAppNumArgs)
  return mkConj (← parts.mapM fun p => mkAppM ``Ok #[z, p])
where
  /-- A field of `⟨a, b⟩` is `a`. -/
  field (env : Environment) (e : Expr) : Expr :=
    match e with
    | .app f s => Id.run do
      let some info := f.getAppFn.constName?.bind env.getProjectionFnInfo? | return e
      unless f.getAppNumArgs == info.numParams do return e
      let s := field env s
      if s.getAppFn.isConstOf info.ctorName then return s.getAppArgs[info.numParams + info.i]!
      return .app f s
    | _ => e

/-- What is known about the writer, besides `Info`. -/
structure Written where
  inst : Name
  /-- `T.Ok`, and to declare it from any namespace -/
  ok : Ident
  okDecl : Ident
  /-- For each type parameter whether `NeverNull` is needed. -/
  never : Array Bool
  /-- for each constructor with names, or the structure: the names in JSON, and whether the part is left out for `none` -/
  fields : Array (Array (String × Bool))

/-- The name of a theorem that may be private. -/
def visible (n : Name) : TermElabM Ident := do
  let env ← getEnv
  if env.contains n then return mkCIdent n
  let p := mkPrivateName env n
  unless env.contains p do throwError "the theorem `{n}` about the writer is missing or private to another module"
  return mkCIdent p

def Written.eq (w : Written) (info : Info) (c : Name) : TermElabM Ident :=
  visible (w.inst ++ if info.isStructure then `eq else Walk.eqName info.indVal.name c)

/-- The end of the name of the lemma about `Ok`. -/
def okName (info : Info) (w : Written) (c : Name) (decl := false) : Ident :=
  let T := (if decl then w.okDecl else w.ok).getId.getPrefix
  let c := c.eraseMacroScopes.replacePrefix info.indVal.name .anonymous
  mkIdent (T ++ if !info.isStructure then .mkSimple s!"ok_{c.getString!}" else if info.recursive then `ok_mk else `ok)

/-- `{α : Type} [cls α]` for all parameters. -/
def implicitAnd (cls : Name) (info : Info) : TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  return (← mkImplicitBinders info.header.argNames).map (⟨·.raw⟩) ++ (← instBinders cls none info)

/-- The binders `[cls α]` for those parameters where `which` is true. -/
def someBinders (cls : Name) (info : Info) (which : Array Bool) : TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let bs ← instBinders cls none info
  return (bs.zip which).filterMap fun (b, w) => if w then some b else none

/-- All binders for the instance of `LawfulJsonBelow b T`. -/
def lawfulBinders (info : Info) (b : Ident) (never : Array Bool) : TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) :=
  return info.header.binders ++ (← instBinders ``ToJson none info) ++ (← instBinders ``JsonOk none info) ++
    (← instBinders ``LawfulJsonBelow b info) ++ (← someBinders ``NeverNull info never)

/-- Why there is no instance for `type`. -/
partial def whyNot (type : Expr) : TermElabM MessageData := do
  let has (cls : Name) (t : Expr) : MetaM Bool := do
    return (← observing? do synthInstance (← mkAppM cls #[t])).isSome
  let some bad ← findM? type fun t => match t.getAppFnArgs with
      | (``Option, #[α]) => return !(← has ``NeverNull α)
      | (``Std.TreeMap, _) | (``Json, _) => return true
      | _ => return false
    | return "There is no instance of `LawfulJson` for it."
  match bad.getAppFnArgs with
  | (``Option, #[α]) => return m!"`none` and a datum of the type inside may both be written as `null`, since there is no instance of \
      `NeverNull` for{indentExpr α}"
  | (``Json, _) => return "A tree comes back with the same value, but maybe with another order of the members."
  | _ => return "A map comes back with the same members, but maybe as another tree."
where
  findM? (e : Expr) (p : Expr → MetaM Bool) : MetaM (Option Expr) := do
    if ← p e then return some e
    for a in e.getAppArgs do if let some x ← findM? a p then return some x
    return none

/-- Find out which parameters need `NeverNull`, and report the parts whose data may not come back. -/
def getWritten (info : Info) : TermElabM Written := do
  let T := info.header.targetType
  let params ← typeParams info
  let b : Ident := ⟨← `(b)⟩
  let inst? ← elabBinders (← implicitAnd ``ToJson info) fun _ => do
    synthInstance? (← mkAppM ``ToJson #[← elabType T])
  let inst := (inst?.bind (·.getAppFn.constName?)).getD .anonymous
  unless (← getEnv).contains (inst ++ `append_eq) do
    throwError "the writer of `{info.indVal.name}` is not derived: `deriving LawfulJson` is for types with `deriving ToJson, FromJson`"
  -- the first part without an instance
  let missing (never : Array Bool) (report : Bool) : TermElabM Bool := do
    let bs := #[← `(bracketedBinder| {$b : Nat})] ++ (← lawfulBinders info b never)
    let own := #[← `(bracketedBinder| [JsonOk $T]), ← `(bracketedBinder| [LawfulJsonBelow $b $T]), ← `(bracketedBinder| [NeverNull $T])]
    elabBinders (bs ++ own) fun _ => do
      let bound ← elabTerm b none
      let type ← whnfR (← elabType T)
      let parts ← if info.isStructure then
          (← readTypes info.indVal.name (← structureFields type)).mapM fun (f, t) => return (m!"the field `{f.name}`", t)
        else (← constructors type).flatMapM fun c => do
          let ts ← if c.fields?.isSome then c.types.mapM (fun t => readType info.indVal.name t) else pure c.types
          return ts.map fun t => (m!"an argument of `{c.name}`", t)
      for (what, t) in parts do
        if (← observing? do synthInstance (← mkAppOptM ``LawfulJsonBelow #[bound, t, none, none, none])).isNone then
          let lctx := (← getLCtx).foldl (fun l x => l.setUserName x.fvarId x.userName.eraseMacroScopes) (← getLCtx)
          if report then withLCtx lctx (← getLocalInstances) <| throwError "cannot derive: the data of {what} may not come back if they are written and read; its type \
            is{indentExpr t}\n{← whyNot t}"
          return true
      return false
  let mut never := params.map fun _ => true
  discard <| missing never true
  for i in [0:params.size] do
    let fewer := never.set! i false
    unless ← missing fewer false do never := fewer
  let fields ← forallTelescope info.indVal.type fun ps _ => do
    let type := mkAppN (Lean.mkConst info.indVal.name (info.indVal.levelParams.map mkLevelParam)) ps
    if info.isStructure then
      return #[← (← writtenFields type).mapM fun (f, t) => return (f.json, (← Walk.leftOut? type f t).isSome)]
    (← constructors type).mapM fun c => ((c.fields?.getD #[]).zip c.types).mapM fun (f, t) =>
      return (f.json, (← optionInner? info.indVal.name t).isSome)
  let ok := privateToUserName info.indVal.name ++ `Ok
  return { inst, never, fields, ok := mkIdent ok, okDecl := mkIdent (`_root_ ++ ok) }

def mkOk (info : Info) (w : Written) : TermElabM (Array Command) := do
  let T := info.header.targetType
  let bs ← implicitAnd ``JsonOk info
  -- each constructor with names for its arguments
  let env ← getEnv
  let ctors ← info.ctors.mapM fun (name, _, _) => do
    let c := if info.isStructure then (getStructureCtor env name).name else name
    let xs ← forallTelescope (← getConstInfoCtor c).type fun xs _ =>
      return (Array.range (xs.size - info.indVal.numParams)).map fun j => mkIdent (.mkSimple s!"x{j + 1}")
    let holes := Array.replicate info.indVal.numParams (← `(_))
    return (name, xs, ← `(@$(mkCIdent c) $holes* $xs*))
  let body ← if info.isStructure then `(jsonOk% z x) else
    let alts ← ctors.mapM fun (_, _, e) => `(Parser.Term.matchAltExpr| | $e => jsonOk% z ($e : $T))
    `(match x with $alts:matchAlt*)
  let def_ ← if info.recursive then
    `(/-- `x` comes back if it is written, and read with the limit `z` on zeros. -/
      def $w.okDecl:ident $bs:bracketedBinder* (z : Option Nat) (x : $T) : Prop :=
        letI : JsonOk $T := ⟨fun z x => $w.ok:ident z x⟩
        $body
      inductive_fixpoint)
  else
    `(/-- `x` comes back if it is written, and read with the limit `z` on zeros. -/
      def $w.okDecl:ident $bs:bracketedBinder* (z : Option Nat) (x : $T) : Prop := $body)
  let inst ← `(instance $(info.inst "JsonOk"):ident $bs:bracketedBinder* : JsonOk $T := ⟨$w.ok⟩)
  let lemma_ (c : Name) (xs : Array Ident) (e : Term) : TermElabM Command := do
    let stmt ← `(Ok z ($e : $T) ↔ jsonOk% z ($e : $T))
    let stmt ← if xs.isEmpty then pure stmt else `(∀ $xs*, $stmt)
    let intro_ ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $xs*)
    let prf ← `(by
        $intro_:tactic
        show $(w.ok) z $e ↔ _
        rewrite [$(w.ok):ident]
        exact Iff.rfl)
    let name := okName info w c (decl := true)
    if hasPrivatePart env info.indVal then
      `(@[simp] private theorem $name:ident $bs:bracketedBinder* {z : Option Nat} : $stmt := $prf)
    else `(@[simp] theorem $name:ident $bs:bracketedBinder* {z : Option Nat} : $stmt := $prf)
  let lemmas ← if info.isStructure && !info.recursive then
      let x := mkIdent `x
      pure #[← lemma_ info.indVal.name #[x] x]
    else ctors.mapM fun (c, xs, e) => lemma_ c xs e
  return #[def_, inst] ++ lemmas ++ (← mkGrows info w)
where
  /-- As for `T.Right`: the type can occur in a recursive one around the type itself. -/
  mkGrows (info : Info) (w : Written) : TermElabM (Array Command) := do
    let params ← typeParams info
    if info.recursive || params.isEmpty then return #[]
    let is ← params.mapM fun _ => return mkIdent (← mkFreshUserName `i)
    let hs ← params.mapM fun _ => return mkIdent (← mkFreshUserName `h)
    let mut bs : Array (TSyntax ``Parser.Term.bracketedBinder) := (← mkImplicitBinders info.header.argNames).map (⟨·.raw⟩)
    for a in params, i in is do bs := bs.push (← `(bracketedBinder| ($i : γ → JsonOk $a)))
    for i in is, h in hs do
      bs := bs.push (← `(bracketedBinder| ($h : ∀ z x,
        @Lean.Order.monotone _ _ Prop Lean.Order.ImplicationOrder.instOrder (fun f => @Ok _ ($i f) z x))))
    let stmt ← is.foldrM (init := ← `($(w.ok) z x)) fun i t => `(letI := $i f; $t)
    let steps := (← hs.mapM fun h => `(tacticSeq| exact $h _ _)) ++ #[← `(tacticSeq| monotonicity), ← `(tacticSeq| intro _)]
    let unfold_ ← `(tactic| simp only [$(w.ok):ident])
    let start ← if info.isStructure then `(tactic| $unfold_:tactic) else `(tactic| cases x <;> $unfold_:tactic)
    return #[← `(@[partial_fixpoint_monotone]
      theorem $(mkIdent ((info.inst "JsonOk").getId ++ `grows)):ident {γ : Type _} [Lean.Order.PartialOrder γ] $bs:bracketedBinder*
          (z : Option Nat) (x : $(info.header.targetType)) :
          @Lean.Order.monotone _ _ Prop Lean.Order.ImplicationOrder.instOrder (fun f => $stmt) := by
        $start:tactic
        all_goals repeat' (first $[| $steps:tacticSeq]*))]

/-- For an inductive type without parameters and recursion of which all data come back, the `simp` lemma `T.ok_all` that says so: with the
lemmas for the constructors alone `simp` would have to distinguish cases. It is stated for every limit if it is true, or else without
a limit, or not at all. -/
def mkAll (info : Info) (w : Written) : TermElabM (Array Command) := do
  if info.isStructure || info.recursive || !(← typeParams info).isEmpty then return #[]
  let T := info.header.targetType
  let prf ← `(by intros; rename_i x; cases x <;> simp)
  let holds (stmt : Term) : TermElabM Bool := do
    let r ← observing? <| withoutErrToSorry do
      let e ← elabTermEnsuringType prf (← elabType stmt)
      synthesizeSyntheticMVarsNoPostponing
      if (← instantiateMVars e).hasSorry then throwError "not proved"
    return r.isSome
  let name := mkIdent (w.okDecl.getId.getPrefix ++ `ok_all)
  let theorem_ (stmt : Term) : TermElabM (Array Command) := do
    if hasPrivatePart (← getEnv) info.indVal then return #[← `(@[simp] private theorem $name:ident : $stmt := $prf)]
    else return #[← `(@[simp] theorem $name:ident : $stmt := $prf)]
  let always ← `(∀ (z : Option Nat) (x : $T), Ok z x)
  if ← holds always then return ← theorem_ always
  let free ← `(∀ x : $T, Ok none x)
  if ← holds free then theorem_ free else return #[]

/-! ## The proofs -/

def mkNever (info : Info) (w : Written) : TermElabM Command := do
  let bs ← implicitAnd ``ToJson info
  let one (c : Name) (shape : Shape) : TermElabM Tac := do
    let eq ← w.eq info c
    let close ← if shape matches .plain then `(tactic| exact nofun) else `(tactic| exact object_ne_null)
    `(tactic| (rewrite [$eq:ident]; $close:tactic))
  let ts ← if info.isStructure then pure #[← one info.indVal.name info.ctors[0]!.2.2] else do
    let alts ← info.ctors.mapM fun (c, _, shape) => do `(tactic| · $(← one c shape):tactic)
    pure (#[← `(tactic| cases x)] ++ alts)
  `(instance $(info.inst "NeverNull"):ident $bs:bracketedBinder* : NeverNull $(info.header.targetType) := ⟨fun x => by
      $(← seq ts):tacticSeq⟩)

/-- What the tree says about the part `i`, and `Ok` for it. -/
def gives (i : Nat) : Ident := mkIdent (.mkSimple s!"g{i}")
def isOk (i : Nat) : Ident := mkIdent (.mkSimple s!"k{i}")

/-- `⟨x₀, x₁, …⟩`, for at least two. -/
def anonPat (xs : Array Ident) : TermElabM (TSyntax ``Parser.Tactic.rcasesPatMed) := do
  let ps ← xs.mapM fun x => `(Parser.Tactic.rcasesPatLo| $x:ident)
  `(Parser.Tactic.rcasesPatMed| ⟨$ps,*⟩)

/-- Prove that the reader of the parts of `m` returns them. In the context: `hs : m.Says c'`, `hg` about the tree of the parts, and
`ha`, their `Ok`. `written`: the names in the order of the writer, and whether the field is left out for `none`. `null`: whether
the type has `json_null_as_none`, so that a field that is left out is read as an `Option`, not as an `Internal.OptionField`. -/
def eqParts (written : Array (String × Bool)) (null : Bool) : Shape → TermElabM (Array Tac)
  | .plain => return #[← `(tactic| exact rfl)]
  | .single => return #[← `(tactic| exact Doc.Decode.andThen_eq (Doc.Node.Says.read_eq hs hm hpi hg ha) rfl)]
  | .fields names strict => do
    let k := names.size
    let place (s : String) : Nat := written.findIdx (·.1 == s)
    let pat ← anonPat ((Array.range k).map gives ++ #[mkIdent `g])
    let mut ts := #[← `(tactic| obtain ⟨hobj, hp, hu⟩ := ReadOptions.Gives.fields hg), ← `(tactic| obtain $pat := hp)]
    if k = 1 then ts := ts.push (← `(tactic| have $(isOk 0):ident := ha))
    else if 0 < k then ts := ts.push (← `(tactic| obtain $(← anonPat ((Array.range k).map isOk)) := ha))
    let gets ← names.foldrM (init := ← `(trivial)) fun (s, _) t => `(⟨Doc.Node.Says.get?_of_gives hs $(gives (place s)), $t⟩)
    let only ← if !strict then `(fun h => nomatch h) else if names.map (·.1) == written.map (·.1) then `(fun _ => hu)
      else `(fun _ => ReadOptions.Only.mono hu (by decide))
    let unknown ← if strict then `(some .unknownField) else `(none)
    ts := ts ++ #[← `(tactic| obtain ⟨_, he⟩ := Doc.Node.Says.entries_of_gets (l := $(quote (names.map (·.1)).toList)) (unknown := $unknown) hs
        $(← distinct names) hobj $gets $only),
      ← `(tactic| refine Doc.Decode.andThen_eq he ?_),
      ← `(tactic| obtain ⟨_, _, hg, _⟩ := Doc.Node.Says.entries_ok hs $(← distinct names) he)]
    for (s, _) in names, i in [0:k] do
      let j := place s
      let one ← if written[j]!.2 && null then
          `(Doc.Node.Says.fieldAt_optionNull (name := $(quote s)) hs (hg $(quote i) (by decide)) hpi $(gives j) $(isOk j) rfl)
        else if written[j]!.2 then
          `(Doc.Node.Says.fieldAt_option (name := $(quote s)) hs (hg $(quote i) (by decide)) hpi $(gives j) $(isOk j) rfl)
        else `(Doc.Node.Says.fieldAt_eq (name := $(quote s)) hs (hg $(quote i) (by decide)) hpi $(gives j) $(isOk j))
      ts := ts.push (← `(tactic| refine Doc.Decode.andThen_eq $one ?_))
    return ts.push (← `(tactic| exact rfl))
  | .items k => do
    let mut ts := #[← `(tactic| obtain ⟨_, he⟩ := Doc.Node.Says.items_of_gives (k := $(quote k)) hs hg rfl),
      ← `(tactic| refine Doc.Decode.andThen_eq he ?_),
      ← `(tactic| have hi := Doc.Node.Says.items_ok hs he),
      ← `(tactic| obtain $(← anonPat ((Array.range k).map gives ++ #[mkIdent `g])) := (ReadOptions.Gives.items hg).2),
      ← `(tactic| obtain $(← anonPat ((Array.range k).map isOk)) := ha)]
    for i in [0:k] do
      ts := ts.push (← `(tactic| refine Doc.Decode.andThen_eq (Doc.Node.Items.read_eq hi (k := $(quote k)) (i := $(quote i)) (by decide) hpi $(gives i)
        $(isOk i)) ?_))
    return ts.push (← `(tactic| exact rfl))

def mkLawful (info : Info) (w : Written) : TermElabM Command := do
  let T := info.header.targetType
  let b : Ident := ⟨← `(b)⟩
  let bs ← lawfulBinders info b w.never
  let (order, plain, tagged) := info.order
  let plain' : Array Term := plain.map quote
  let tagged' : Array Term := tagged.map quote
  let mut ts := #[← `(tactic| refine LawfulJsonBelow.intro ?_), ← `(tactic| intro x d n c h hb ih hpi hg ha),
    ← `(tactic| have : ∀ {β : Type} [ToJson β] [FromJson β] [JsonOk β] [LawfulJsonBelow b β], LawfulJsonBelow (JsonLib.Internal.Doc.Node.rest n) β :=
        fun {_ _ _ _ i} => i.mono (Nat.le_of_lt hb))]
  if info.recursive then
    ts := ts.push (← `(tactic| have := LawfulJsonBelow.inside (go := fun {_} m _ => $(info.read) m) ih (fun _ _ => rfl)))
  ts := ts ++ #[← `(tactic| show $(info.read) n = .ok x), ← `(tactic| rw [$(info.read):ident])]
  let start (c : Name) : TermElabM (Array Tac) := do
    return #[← `(tactic| rewrite [$(← w.eq info c):ident] at hg), ← `(tactic| rewrite [$(okName info w c):ident] at ha)]
  if info.isStructure then
    let c := info.indVal.name
    -- for a recursive structure `⟨x.a, x.b⟩` is not `x` by definition
    if info.recursive then ts := ts.push (← `(tactic| cases x))
    ts := ts ++ (← start c) ++ #[← `(tactic| have hs := h)] ++
      (← eqParts w.fields[0]! (← nullAsNone info.indVal.name) info.ctors[0]!.2.2)
  else
    let alts ← order.mapIdxM fun j ((c, _, shape), i) => do
      let skip ← (Array.range j).mapM fun _ => `(tactic| refine Doc.Decode.skip_eq (by rw [hv']; decide) ?_)
      let take ← if j + 1 < order.size then pure #[← `(tactic| refine Doc.Decode.take_eq hv' ?_)] else pure #[]
      let find ← if j < plain.size then
          pure #[← `(tactic| obtain ⟨v, hv, hv'⟩ := Doc.Node.Says.variant_exists_plain (tagged := #[$tagged',*])
              h (plain := #[$plain',*]) (by decide) (i := $(quote j)) (by decide) (ReadOptions.Gives.str hg))]
        else
          pure #[← `(tactic| obtain ⟨c', ht, hg⟩ := ReadOptions.Gives.tagged hg),
            ← `(tactic| obtain ⟨v, hv, hv', hs, hm⟩ := Doc.Node.Says.variant_exists_tagged (plain := #[$plain',*]) h
              (tagged := #[$tagged',*]) (by decide) (i := $(quote (j - plain.size))) (by decide) ht),
            ← `(tactic| have : ∀ {β : Type} [ToJson β] {_ : FromJson β} [JsonOk β] [LawfulJsonBelow (JsonLib.Internal.Doc.Node.rest n) β],
                LawfulJsonBelow (JsonLib.Internal.Doc.Node.rest (Prod.snd v)) β := fun {_ _ _ _ i} => i.mono (Nat.le_of_lt hm))]
      let body ← seq ((← start c) ++ find ++ #[← `(tactic| refine Doc.Decode.andThen_eq hv ?_)] ++ skip ++ take ++
        (← eqParts w.fields[i]! (← nullAsNone info.indVal.name) shape))
      return (i, ← `(tactic| · $body:tacticSeq))
    ts := ts.push (← `(tactic| cases x)) ++ (alts.qsort (·.1 < ·.1)).map (·.2)
  `(instance $(info.inst "LawfulJson"):ident {$b:ident : Nat} $bs:bracketedBinder* : LawfulJsonBelow $b $T := by
      $(← seq ts):tacticSeq)

/-! ## The handler -/

def lawfulHandler (names : Array Name) : CommandElabM Bool := do
  unless ← names.allM isInductive do return false
  withoutExposeFromCtorsAll names do
    for T in names do
      let info ← liftTermElabM (withoutExporting (getInfo T))
      let w ← liftTermElabM (withoutExporting (getWritten info))
      for c in [mkOk info w, mkAll info w, return #[← mkNever info w], return #[← mkLawful info w]] do
        for cmd in ← liftTermElabM (withoutExporting c) do
          -- what follows an error would only repeat it
          unless (← get).messages.unreported.any (·.severity matches .error) do elabCommand cmd
  return true

initialize registerDerivingHandler ``LawfulJson lawfulHandler

end JsonLib.Deriving
