/-
# Deriving what a derived reader does

`deriving FromJsonSpec` for a type `T` with `deriving FromJson` defines `T.Right o c x`, "`x` is right for the content `c`", makes it
the instance of `JsonMeans`, and proves that the reader returns only what is right, and something wherever something is.
`deriving FromJsonErrors` proves that the errors of the reader are true. `T.Right` can be unfolded in other modules if it is
derived in a section with `@[expose]`.

`T.Right` is the conjunction of `MeansField` over the fields of a structure, or one case for each constructor. It is generated
from the same description of the type as the reader (`JsonLib.Deriving`); the proofs go through the fields in the same order,
with the theorems of `Fields.lean` and `Variants.lean`.

What has a derived reader but no derived proofs: a recursive type inside another recursive type with parameters, as `T` in
`inductive T | a (x : Rose T)`.
-/
module

public import JsonLibVerif.Monotone
public import JsonLib.DerivingToJson
public meta import JsonLib.Deriving
public meta import JsonLib.DerivingToJson

public meta section

namespace JsonLib.Deriving

open Lean Meta Elab Term Command Elab.Deriving
open scoped Lean.Order

/-! ## What is right -/

/-- The default, or else what is right for an absent field of this type. -/
def orAbsent (type : Expr) (d : Option Expr) : MetaM Expr :=
  match d with
  | some d => mkAppM ``some #[d]
  | none => do mkAppOptM ``JsonMeans.absent #[some type, none]

def mkConj (ps : Array Expr) : Expr :=
  if ps.isEmpty then Lean.mkConst ``True else ps.pop.foldr mkAnd ps.back!

/-- What is right for the fields of the object `c`. -/
def meansFields (o c : Expr) (strict : Bool) (fields : Array (Field × Expr)) (vals : Array Expr)
    (dflt : Field → MetaM (Option Expr)) : MetaM (Array Expr) := do
  let mut ps := #[]
  if fields.isEmpty then ps := ps.push (← mkAppM ``IsObject #[c])
  if strict then ps := ps.push (← mkAppM ``ReadOptions.Only #[o, c, ← strings (fields.map (·.1.json))])
  for ((f, t), x) in fields.zip vals do
    ps := ps.push (← mkAppOptM ``MeansField #[t, none, o, c, mkStrLit f.json, ← orAbsent t (← dflt f), x])
  return ps

/-- What is right for a structure. -/
def meansStructure (type o c x : Expr) : MetaM Expr := do
  let fields ← readTypes type.getAppFn.constName! (← structureFields type)
  let vals ← fields.mapM fun (f, _) => mkProjection x f.name
  let look (n : Name) := (fields.findIdx? (·.1.name == n)).bind (vals[·]?)
  return mkConj (← meansFields o c (← isStrict type.getAppFn.constName!) fields vals
    fun f => default? type f.name look)

/-- What is right for the constructor `i` of `type` with the arguments `xs`. -/
def meansCtor (type : Expr) (i : Nat) (o c : Expr) (xs : Array Expr) : MetaM Expr := do
  let ct := (← constructors type)[i]!
  if xs.isEmpty then return ← mkAppM ``Means #[o, c, mkStrLit ct.json]
  withLocalDeclD `c' (Lean.mkConst ``JsonSpec.Content) fun c' => do
    let ps ← match ct.fields? with
      | some fs =>
        let strict ← isStrict type.getAppFn.constName!
        meansFields o c' strict (← readTypes type.getAppFn.constName! (fs.zip ct.types)) xs fun f =>
          return f.default?.map (·.beta (xs.take (fs.findIdx (·.name == f.name))))
      | none =>
        if xs.size = 1 then pure #[← mkAppM ``Means #[o, c', xs[0]!]]
        else xs.mapIdxM fun j x => mkAppM ``MeansItem #[o, c', mkNatLit xs.size, mkNatLit j, x]
    mkAppM ``Exists #[← mkLambdaFVars #[c'] (mkConj (#[← mkAppM ``ReadOptions.Tagged #[o, c, mkStrLit ct.json, c']] ++ ps))]

syntax (name := jsonMeans) "jsonMeans% " ident ident ident : term
syntax (name := jsonMeansCtor) "jsonMeansCtor% " term:max num ident ident ident* : term

@[term_elab jsonMeans] def elabJsonMeans : TermElab := fun stx _ => do
  let #[o, c, x] ← (stx.getArgs.extract 1 4).mapM (elabTerm · none) | throwUnsupportedSyntax
  meansStructure (← whnfR (← inferType x)) o c x

@[term_elab jsonMeansCtor] def elabJsonMeansCtor : TermElab := fun stx _ => do
  let type ← whnfR (← elabType stx[1])
  let #[o, c] ← (stx.getArgs.extract 3 5).mapM (elabTerm · none) | throwUnsupportedSyntax
  meansCtor type stx[2].isNatLit?.get! o c (← stx[5].getArgs.mapM (elabTerm · none))

/-! ## The description of a type, for the proofs -/

/-- How the arguments of a constructor, or the fields of a structure, are read. -/
inductive Shape where
  | plain
  /-- names in JSON, and whether there is a default -/
  | fields (names : Array (String × Bool)) (strict : Bool)
  | single
  | items (n : Nat)
  deriving Inhabited

structure Info where
  indVal : InductiveVal
  header : Header
  /-- the function that `deriving FromJson` defines -/
  read : Ident
  /-- the end of the name of its instance of `FromJson`, for the names of the other instances -/
  suffix : String
  right : Ident
  /-- the same name, to declare it from any namespace -/
  rightDecl : Ident
  recursive : Bool
  isStructure : Bool
  /-- one for a structure -/
  ctors : Array (Name × String × Shape)

def Info.inst (info : Info) (cls : String) : Ident := mkIdent (.mkSimple s!"inst{cls}{info.suffix}")

def getInfo (T : Name) : TermElabM Info := do
  let indVal ← checkInductive T
  let header ← mkHeader ``FromJson 0 indVal
  let inst? ← elabBinders header.binders fun _ => do
    synthInstance? (← mkAppM ``FromJson #[← elabType header.targetType])
  let inst := (inst?.bind (·.getAppFn.constName?)).getD .anonymous
  let read := inst ++ `read
  unless (← getEnv).contains read do
    throwError "the reader of `{T}` is not derived: `deriving FromJsonSpec` and `deriving FromJsonErrors` are for types with \
      `deriving FromJson`"
  let (isStruct, ctors) ← forallTelescope indVal.type fun ps _ => do
    let type := mkAppN (Lean.mkConst T (indVal.levelParams.map mkLevelParam)) ps
    let strict ← isStrict T
    let env ← getEnv
    if isStructure env T then
      let fs ← structureFields type
      let names := fs.map fun (f, _) => (f.json, (getEffectiveDefaultFnForField? env T f.name).isSome)
      return (true, #[(T, "", Shape.fields names strict)])
    else
      return (false, (← constructors type).map fun c => (c.name, c.json,
        if c.types.isEmpty then .plain else match c.fields? with
          | some fs => .fields (fs.map fun f => (f.json, f.default?.isSome)) strict
          | none => if c.types.size = 1 then .single else .items c.types.size))
  return { indVal, ctors, isStructure := isStruct, header, read := mkCIdent read,
           suffix := (inst.getString!.dropPrefix "instFromJson").copy,
           right := mkIdent (privateToUserName T ++ `Right),
           rightDecl := mkIdent (`_root_ ++ privateToUserName T ++ `Right), recursive := ← isRecursive T }

/-! ## Definition -/

/-- The parameters that are types. -/
def typeParams (info : Info) : TermElabM (Array Ident) :=
  forallBoundedTelescope info.indVal.type info.indVal.numParams fun xs _ => do
    let mut as := #[]
    for x in xs, a in info.header.argNames do
      if (← whnf (← inferType x)).isSort then as := as.push (mkIdent a)
    return as

/-- `[cls α]` for every parameter `α` that is a type; with a bound, `[cls b α]`. -/
def instBinders (cls : Name) (bound? : Option Ident) (info : Info) : TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  (← typeParams info).mapM fun a => match bound? with
    | none => `(bracketedBinder| [$(mkCIdent cls) $a])
    | some b => `(bracketedBinder| [$(mkCIdent cls) $b $a])

def mkRight (info : Info) : TermElabM (Array Command) := do
  let T := info.header.targetType
  let bs := (← mkImplicitBinders info.header.argNames).map (⟨·.raw⟩) ++ (← instBinders ``JsonMeans none info)
  let body ← if info.isStructure then `(jsonMeans% o c x) else
    let alts ← (info.ctors.zipIdx).mapM fun ((name, _, _), i) => do
      let names ← forallTelescope (← getConstInfoCtor name).type fun xs _ =>
        (xs.extract info.indVal.numParams xs.size).mapIdxM fun j x => do
          let n ← x.fvarId!.getUserName
          return mkIdent (← mkFreshUserName (if n.hasMacroScopes then .mkSimple s!"a{j + 1}" else n))
      let holes := Array.replicate info.indVal.numParams (← `(_))
      `(Parser.Term.matchAltExpr| | @$(mkCIdent name) $holes* $names* => jsonMeansCtor% $T $(quote i) o c $names*)
    `(match x with $alts:matchAlt*)
  let def_ ← if info.recursive then
    `(/-- `x` is right for the content `c`, with the options `o`. -/
      def $info.rightDecl:ident $bs:bracketedBinder* (o : ReadOptions) (c : JsonSpec.Content) (x : $T) : Prop :=
        letI : JsonMeans $T := ⟨fun o c x => $info.right:ident o c x, none⟩
        $body
      inductive_fixpoint)
  else
    `(/-- `x` is right for the content `c`, with the options `o`. -/
      def $info.rightDecl:ident $bs:bracketedBinder* (o : ReadOptions) (c : JsonSpec.Content) (x : $T) : Prop := $body)
  let inst ← `(instance $(info.inst "JsonMeans"):ident $bs:bracketedBinder* : JsonMeans $T := ⟨$info.right, none⟩)
  return #[def_, inst] ++ (← mkGrows info)
where
  /-- For a type with parameters: what is right for it grows with what is right for the parameters, so that it can occur in a
  recursive type around the type itself. Not for types that are themselves recursive. -/
  mkGrows (info : Info) : TermElabM (Array Command) := do
    let params ← typeParams info
    if info.recursive || params.isEmpty then return #[]
    let T := info.header.targetType
    let is ← params.mapM fun _ => return mkIdent (← mkFreshUserName `i)
    let hs ← params.mapM fun _ => return mkIdent (← mkFreshUserName `h)
    let mut bs : Array (TSyntax ``Parser.Term.bracketedBinder) := (← mkImplicitBinders info.header.argNames).map (⟨·.raw⟩)
    let mut same := bs
    for a in params, i in is do
      same := same.push (← `(bracketedBinder| ($i : γ → JsonMeans $a)))
      bs := bs ++ #[← `(bracketedBinder| ($i : γ → JsonMeans $a)), ← `(bracketedBinder| [SameAbsent $i])]
    for i in is, h in hs do
      bs := bs.push (← `(bracketedBinder| ($h : ∀ o c x,
        @Lean.Order.monotone _ _ Prop Lean.Order.ImplicationOrder.instOrder (fun f => @Means _ ($i f) o c x))))
    let lets (t : Term) : TermElabM Term := is.foldrM (init := t) fun i t => `(letI := $i f; $t)
    let steps := (← hs.mapM fun h => `(tacticSeq| exact $h _ _ _ _)) ++
      #[← `(tacticSeq| monotonicity), ← `(tacticSeq| intro _)]
    let unfold_ ← `(tactic| simp only [$(info.right):ident])
    let start ← if info.isStructure then `(tactic| $unfold_:tactic) else `(tactic| cases x <;> $unfold_:tactic)
    let cmd ← `(@[partial_fixpoint_monotone]
      theorem $(mkIdent ((info.inst "JsonMeans").getId ++ `grows)):ident {γ : Type _} [Lean.Order.PartialOrder γ] $bs:bracketedBinder*
          (o : ReadOptions) (c : JsonSpec.Content) (x : $T) :
          @Lean.Order.monotone _ _ Prop Lean.Order.ImplicationOrder.instOrder (fun f => $(← lets (← `($(info.right) o c x)))) := by
        $start:tactic
        all_goals repeat' (first $[| $steps:tacticSeq]*))
    let lhs ← lets (← `($(info.inst "JsonMeans")))
    let cmd' ← `(instance $(mkIdent ((info.inst "JsonMeans").getId ++ `same)):ident {γ : Type _} [Lean.Order.PartialOrder γ]
        $same:bracketedBinder* :
        SameAbsent (fun f : γ => ($lhs : JsonMeans $T)) := ⟨fun _ _ => rfl⟩)
    return #[cmd', cmd]

/-! ## Proofs -/

/-- The proof that these names are distinct, checked as for the writer. `decide` would compare strings, see `nodup_names`. -/
syntax (name := jsonDistinct) "jsonDistinct% " str* : term

@[term_elab jsonDistinct] def elabJsonDistinct : TermElab := fun stx _ => do
  return (← distinctList (stx[1].getArgs.map fun s => s.isStrLit?.get!)).2

def distinct (names : Array (String × Bool)) : TermElabM Term := `(jsonDistinct% $(names.map fun s => Syntax.mkStrLit s.1)*)

abbrev Tac := TSyntax `tactic

def fact (i : Nat) : Ident := mkIdent (.mkSimple s!"h{i}")

/-- The names of what `T.Right` says about the parts, in its order. -/
def facts : Shape → TermElabM (Array Ident)
  | .plain => return #[]
  | .single => return #[fact 0]
  | .fields names strict => do
    let hobj : Ident := ⟨← `(hobj)⟩
    let hu : Ident := ⟨← `(hu)⟩
    return (if names.isEmpty then #[hobj] else #[]) ++ (if strict then #[hu] else #[]) ++ (Array.range names.size).map fact
  | .items n => return (Array.range n).map fact

/-- In the context of the proofs: `hs : m.Says c'`, and for what is read from the parts of `m` the instances below `m.rest`; for
`single` the instances below `n.rest` and `hm : m.rest < n.rest`. From `hx : r = .ok x`, with `r` the reader of the parts, get
the `facts`, and the value of `x`. -/
def okParts : Shape → TermElabM (Array Tac)
  | .plain => return #[← `(tactic| cases Doc.Decode.done_ok hx)]
  | .single => return #[← `(tactic| obtain ⟨_, he, hx⟩ := Doc.Decode.andThen_ok.1 hx),
      ← `(tactic| have $(fact 0) := Doc.Node.Says.read_ok hs hm he),
      ← `(tactic| cases Doc.Decode.done_ok hx)]
  | .fields names strict => do
    let mut ts := #[← `(tactic| obtain ⟨_, he, hx⟩ := Doc.Decode.andThen_ok.1 hx),
      ← `(tactic| obtain ⟨hobj, _, hg, hu⟩ := Doc.Node.Says.entries_ok hs $(← distinct names) he)]
    if strict then ts := ts.push (← `(tactic| replace hu := hu rfl))
    for (s, dflt) in names, i in [0:names.size] do
      let lemma_ := mkCIdent (if dflt then ``Doc.Node.Says.fieldAt_ok else ``Doc.Node.Says.fieldAt_ok_absent)
      ts := ts ++ #[← `(tactic| obtain ⟨_, he, hx⟩ := Doc.Decode.andThen_ok.1 hx),
        ← `(tactic| have $(fact i) := $lemma_ (name := $(quote s)) hs (hg $(quote i) (by decide)) he)]
    return ts.push (← `(tactic| cases Doc.Decode.done_ok hx))
  | .items n => do
    let mut ts := #[← `(tactic| obtain ⟨_, he, hx⟩ := Doc.Decode.andThen_ok.1 hx),
      ← `(tactic| have hi := Doc.Node.Says.items_ok hs he)]
    for i in [0:n] do
      ts := ts ++ #[← `(tactic| obtain ⟨_, he, hx⟩ := Doc.Decode.andThen_ok.1 hx),
        ← `(tactic| have $(fact i) := Doc.Node.Items.ok hi (i := $(quote i)) (by decide) he)]
    return ts.push (← `(tactic| cases Doc.Decode.done_ok hx))

/-- Prove `∃ y, r = .ok y`, with `r` the reader of the parts, from the `facts`. -/
def existsParts : Shape → TermElabM (Array Tac)
  | .plain => return #[← `(tactic| exact ⟨_, rfl⟩)]
  | .single =>
    return #[← `(tactic| exact Doc.Decode.andThen_exists (Doc.Node.Says.read_exists hs hm hpi $(fact 0)) fun _ _ => ⟨_, rfl⟩)]
  | .fields names strict => do
    let obj ← if names.isEmpty then `(hobj) else `(MeansField.isObject $(fact 0))
    let gets ← (Array.range names.size).foldrM (init := ← `(trivial)) fun i t =>
      `(⟨Doc.Node.Says.get?_of_means hs $(fact i), $t⟩)
    let only ← if strict then `(fun _ => hu) else `(fun h => nomatch h)
    let mut ts := #[← `(tactic| refine Doc.Decode.andThen_exists (Doc.Node.Says.entries_of_gets hs $(← distinct names) $obj $gets $only)
        fun _ he => ?_),
      ← `(tactic| obtain ⟨_, _, hg, _⟩ := Doc.Node.Says.entries_ok hs $(← distinct names) he)]
    for (s, dflt) in names, i in [0:names.size] do
      let one ← if dflt then
          `(Doc.Node.Says.fieldAt_exists (name := $(quote s)) hs (hg $(quote i) (by decide)) hpi $(fact i) rfl)
        else `(Doc.Node.Says.fieldAt_exists_absent (name := $(quote s)) hs (hg $(quote i) (by decide)) hpi $(fact i))
      ts := ts.push (← `(tactic| refine Doc.Decode.andThen_exists $one fun _ _ => ?_))
    return ts.push (← `(tactic| exact ⟨_, rfl⟩))
  | .items n => do
    let mut ts := #[← `(tactic| refine Doc.Decode.andThen_exists (Doc.Node.Says.items_of_means hs $(fact 0)) fun _ he => ?_),
      ← `(tactic| have hi := Doc.Node.Says.items_ok hs he)]
    for i in [0:n] do
      ts := ts.push (← `(tactic| refine Doc.Decode.andThen_exists (Doc.Node.Items.exists_ hi (by decide) hpi $(fact i)) fun _ _ => ?_))
    return ts.push (← `(tactic| exact ⟨_, rfl⟩))

/-- From `he : r = .error e`, with `r` the reader of the parts, and `hn : d.IsValue m`: the error is true. -/
def errorParts : Shape → TermElabM (Array Tac)
  | .plain => return #[← `(tactic| exact (Doc.Decode.done_error he).elim)]
  | .single => return #[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨_, _, he⟩),
      ← `(tactic| · exact Doc.Node.Says.read_holds hs hm hn he),
      ← `(tactic| exact (Doc.Decode.done_error he).elim)]
  | .fields names strict => do
    let side ← if strict then `(.inr rfl) else `(.inl rfl)
    let mut ts := #[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨_, h, he⟩),
      ← `(tactic| · exact Doc.Node.Says.entries_holds hs $(← distinct names) hn $side he),
      ← `(tactic| obtain ⟨_, _, hg, _⟩ := Doc.Node.Says.entries_ok hs $(← distinct names) h)]
    for (s, _) in names, i in [0:names.size] do
      ts := ts ++ #[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨_, _, he⟩),
        ← `(tactic| · exact Doc.Node.Says.fieldAt_holds (name := $(quote s)) hs hn (hg $(quote i) (by decide)) he)]
    return ts.push (← `(tactic| exact (Doc.Decode.done_error he).elim))
  | .items n => do
    let mut ts := #[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨_, h, he⟩),
      ← `(tactic| · exact Doc.Node.Says.items_holds hs hn he),
      ← `(tactic| have hi := Doc.Node.Says.items_ok hs h)]
    for i in [0:n] do
      ts := ts ++ #[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨_, _, he⟩),
        ← `(tactic| · exact Doc.Node.Items.holds hi (i := $(quote i)) (by decide) hn he)]
    return ts.push (← `(tactic| exact (Doc.Decode.done_error he).elim))

/-- The constructors in the order of `variant`, each with its place in the declaration, and the names in JSON of those without
and of those with arguments. -/
def Info.order (info : Info) : Array ((Name × String × Shape) × Nat) × Array String × Array String :=
  let (p, t) := info.ctors.zipIdx.partition fun ((_, _, s), _) => s matches .plain
  (p ++ t, p.map (·.1.2.1), t.map (·.1.2.1))

def seq (ts : Array Tac) : TermElabM (TSyntax ``Parser.Tactic.tacticSeq) := `(tacticSeq| $[$ts]*)

/-- Go through `if v.1 = 0 then … else if v.1 = 1 then …` in `h`, with `hv : v.1 = j` in each case. `last`: the last case, where `v.1`
is none of the others. -/
def cases (info : Info) (h : Ident) (branch : Nat → TermElabM (Array Tac)) : TermElabM (Array Tac) := do
  let (order, _, _) := info.order
  let mut ts := #[← `(tactic| have hle := Nat.zero_le (Prod.fst v))]
  for j in [0:order.size - 1] do
    ts := ts ++ #[← `(tactic| rcases Doc.Decode.ite_eq $h with ⟨hv, $h:ident⟩ | ⟨hne, $h:ident⟩),
      ← `(tactic| · $(← seq (← branch j)):tacticSeq)]
    ts := ts.push (← `(tactic| replace hle := Doc.Node.next_le hle hne))
  ts := ts.push (← `(tactic| have hv := Doc.Node.eq_of_le hle hlt rfl))
  return ts ++ (← branch (order.size - 1))

/-- The instances for the parts: `for n` those below `n.rest`. -/
def localInstances (info : Info) (cls : Name) : TermElabM (Array Tac) := do
  let mono ← if cls == ``FromJsonSpecBelow then
      `(tactic| have : ∀ {β : Type} [FromJson β] [JsonMeans β] [FromJsonSpecBelow b β], FromJsonSpecBelow (JsonLib.Internal.Doc.Node.rest n) β :=
        fun {_ _ _ i} => i.mono (Nat.le_of_lt hb))
    else `(tactic| have : ∀ {β : Type} [FromJson β] [FromJsonErrorsBelow b β], FromJsonErrorsBelow (JsonLib.Internal.Doc.Node.rest n) β :=
        fun {_ _ i} => i.mono (Nat.le_of_lt hb))
  let mut ts := #[mono]
  if info.recursive then
    ts := ts.push (← if cls == ``FromJsonSpecBelow then
        `(tactic| have := FromJsonSpecBelow.inside (go := fun {_} m _ => $(info.read) m) ih rfl (fun _ _ => rfl))
      else `(tactic| have := FromJsonErrorsBelow.inside (go := fun {_} m _ => $(info.read) m) ih (fun _ _ => rfl)))
  return ts

/-- The instances for the parts of `m`, a node inside `n`. -/
def deeper (cls : Name) : TermElabM Tac :=
  if cls == ``FromJsonSpecBelow then
    `(tactic| have : ∀ {β : Type} {_ : FromJson β} [JsonMeans β] [FromJsonSpecBelow (JsonLib.Internal.Doc.Node.rest n) β], FromJsonSpecBelow (JsonLib.Internal.Doc.Node.rest (Prod.snd v)) β :=
      fun {_ _ _ i} => i.mono (Nat.le_of_lt hm))
  else
    `(tactic| have : ∀ {β : Type} {_ : FromJson β} [FromJsonErrorsBelow (JsonLib.Internal.Doc.Node.rest n) β], FromJsonErrorsBelow (JsonLib.Internal.Doc.Node.rest (Prod.snd v)) β :=
      fun {_ _ i} => i.mono (Nat.le_of_lt hm))

def mkSpec (info : Info) : TermElabM Command := do
  let T := info.header.targetType
  let b : Ident := ⟨← `(b)⟩
  let bs := info.header.binders ++ (← instBinders ``JsonMeans none info) ++ (← instBinders ``FromJsonSpecBelow b info)
  let (order, plain, tagged) := info.order
  let plain' : Array Term := plain.map quote
  let tagged' : Array Term := tagged.map quote
  let anon (xs : Array Ident) : TermElabM Term := if xs.size = 1 then `($(xs[0]!)) else `(⟨$xs,*⟩)
  let mut ok := #[← `(tactic| intro x hx),
    ← `(tactic| replace hx : $(info.read) n = .ok x := hx),
    ← `(tactic| rw [$(info.read):ident] at hx),
    ← `(tactic| show $(info.right) d.options c x)]
  let mut ex := #[← `(tactic| intro hpi x hx),
    ← `(tactic| show ∃ x, $(info.read) n = .ok x),
    ← `(tactic| rw [$(info.read):ident]),
    ← `(tactic| replace hx : $(info.right) d.options c x := hx)]
  if info.isStructure then
    let shape := info.ctors[0]!.2.2
    ok := ok ++ (← okParts shape) ++ #[← `(tactic| rw [$(info.right):ident]), ← `(tactic| exact $(← anon (← facts shape)))]
    ex := ex ++ #[← `(tactic| rw [$(info.right):ident] at hx), ← fromHx (← facts shape)] ++ (← existsParts shape)
  else
    ok := ok ++ #[← `(tactic| obtain ⟨v, hv, hx⟩ := Doc.Decode.andThen_ok.1 hx),
      ← `(tactic| have hok := Doc.Node.Says.variant_ok h (by decide) hv),
      ← `(tactic| have hlt := Doc.Node.variant_lt hok),
      ← `(tactic| clear hv)] ++
      (← cases info ⟨← `(hx)⟩ fun j => do
        let shape := order[j]!.1.2.2
        if j < plain.size then
          return #[← `(tactic| have h0 := Doc.Node.variant_plain_at hok (i := $(quote j)) hv (by decide))] ++ (← okParts shape) ++
            #[← `(tactic| rw [$(info.right):ident]), ← `(tactic| exact h0)]
        else
          return #[← `(tactic| obtain ⟨hm, _, c', ht, hs⟩ := Doc.Node.variant_tagged_at hok (i := $(quote (j - plain.size))) hv (by decide)),
              ← deeper ``FromJsonSpecBelow] ++ (← okParts shape) ++
            #[← `(tactic| rw [$(info.right):ident]), ← `(tactic| exact ⟨c', ht, $(← facts shape),*⟩)])
    let alts ← order.mapIdxM fun j ((_, _, shape), i) => do
      let skip ← (Array.range j).mapM fun _ => `(tactic| refine Doc.Decode.ite_skip (by rw [hv]; decide) ?_)
      let take ← if j + 1 < order.size then pure #[← `(tactic| refine Doc.Decode.ite_take hv ?_)] else pure #[]
      let ts ← if j < plain.size then
          pure (#[← `(tactic| obtain ⟨v, hv, hv'⟩ := Doc.Node.Says.variant_exists_plain (tagged := #[$tagged',*])
              h (plain := #[$plain',*]) (by decide) (i := $(quote j)) (by decide) hx),
            ← `(tactic| refine Doc.Decode.andThen_exists ⟨v, hv⟩ fun _ hw => ?_),
            ← `(tactic| cases hv.symm.trans hw),
            ← `(tactic| clear hw hv), ← `(tactic| have hv := hv')])
        else
          pure (#[← `(tactic| obtain ⟨c', ht, $(← los (← facts shape)),*⟩ := hx),
            ← `(tactic| obtain ⟨v, hv, hv', hs, hm⟩ := Doc.Node.Says.variant_exists_tagged (plain := #[$plain',*]) h
              (tagged := #[$tagged',*]) (by decide) (i := $(quote (j - plain.size))) (by decide) ht),
            ← `(tactic| refine Doc.Decode.andThen_exists ⟨v, hv⟩ fun _ hw => ?_),
            ← `(tactic| cases hv.symm.trans hw),
            ← `(tactic| clear hw hv), ← `(tactic| have hv := hv'),
            ← deeper ``FromJsonSpecBelow])
      let body ← seq (#[← `(tactic| rw [$(info.right):ident] at hx)] ++ ts ++ skip ++ take ++ (← existsParts shape))
      return (i, ← `(tactic| · $body:tacticSeq))
    ex := ex.push (← `(tactic| cases x)) ++ (alts.qsort (·.1 < ·.1)).map (·.2)
  let inst := info.inst "FromJsonSpec"
  let h : Ident := ⟨← `(h)⟩
  let hs ← if info.isStructure then `(tactic| have hs := h) else `(tactic| skip)
  let start := #[← `(tactic| refine FromJsonSpecBelow.intro rfl ?_), ← `(tactic| intro d n c $h hb ih), hs] ++
    (← localInstances info ``FromJsonSpecBelow)
  `(instance $inst:ident {$b:ident : Nat} $bs:bracketedBinder* : FromJsonSpecBelow $b $T := by
      $(← seq (start ++ #[← `(tactic| refine ⟨?_, ?_⟩), ← `(tactic| · $(← seq ok):tacticSeq),
        ← `(tactic| · $(← seq ex):tacticSeq)])):tacticSeq)
where
  fromHx (xs : Array Ident) : TermElabM Tac := do
    if xs.size = 1 then `(tactic| have $(xs[0]!):ident := hx) else `(tactic| obtain ⟨$(← los xs),*⟩ := hx)
  los (xs : Array Ident) : TermElabM (Array (TSyntax ``Parser.Tactic.rcasesPatLo)) :=
    xs.mapM fun x => `(Parser.Tactic.rcasesPatLo| $x:ident)

def mkErrors (info : Info) : TermElabM Command := do
  let T := info.header.targetType
  let b : Ident := ⟨← `(b)⟩
  let bs := info.header.binders ++ (← instBinders ``FromJsonErrorsBelow b info)
  let (order, plain, _) := info.order
  let start := #[← `(tactic| refine FromJsonErrorsBelow.intro ?_), ← `(tactic| intro d n c h hb hn ih)] ++
    (← localInstances info ``FromJsonErrorsBelow) ++ #[← `(tactic| intro e he),
      ← `(tactic| replace he : $(info.read) n = .error e := he), ← `(tactic| rw [$(info.read):ident] at he)]
  let rest ← if info.isStructure then
      pure (#[← `(tactic| have hs := h)] ++ (← errorParts info.ctors[0]!.2.2))
    else
      pure (#[← `(tactic| rcases Doc.Decode.andThen_error he with he | ⟨v, hv, he⟩),
        ← `(tactic| · exact Doc.Node.Says.variant_holds h (by decide) hn he),
        ← `(tactic| have hok := Doc.Node.Says.variant_ok h (by decide) hv),
        ← `(tactic| have hlt := Doc.Node.variant_lt hok),
        ← `(tactic| clear hv)] ++ (← cases info ⟨← `(he)⟩ fun j => do
          let shape := order[j]!.1.2.2
          if j < plain.size then errorParts shape
          else return #[← `(tactic| obtain ⟨hm, hn', c', ht, hs⟩ := Doc.Node.variant_tagged_at hok (i := $(quote (j - plain.size))) hv
              (by decide)), ← `(tactic| replace hn := hn' hn), ← deeper ``FromJsonErrorsBelow] ++ (← errorParts shape)))
  let inst := info.inst "FromJsonErrors"
  `(instance $inst:ident {$b:ident : Nat} $bs:bracketedBinder* : FromJsonErrorsBelow $b $T := by
      $(← seq (start ++ rest)):tacticSeq)

/-! ## The handlers -/

def handler (names : Array Name) (cmds : Array (Info → TermElabM (Array Command))) : CommandElabM Bool := do
  unless ← names.allM isInductive do return false
  withoutExposeFromCtorsAll names do
    for T in names do
      let info ← liftTermElabM (withoutExporting (getInfo T))
      for c in cmds do
        for cmd in ← liftTermElabM (withoutExporting (c info)) do
          -- what follows an error would only repeat it
          unless (← get).messages.unreported.any (·.severity matches .error) do elabCommand cmd
  return true

initialize
  registerDerivingHandler ``FromJsonSpec fun names => handler names #[mkRight, fun i => return #[← mkSpec i]]
  registerDerivingHandler ``FromJsonErrors fun names => handler names #[fun i => return #[← mkErrors i]]

end JsonLib.Deriving
