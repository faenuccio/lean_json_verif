/-
# Deriving readers

`deriving FromJson` for structures and inductive types:

* a structure is an object, a field is the member with its name. A question mark at the end of the name of a field is
  left out, as in Lean core: the field `shape?` is the member `"shape"`, and a member `"shape?"` is an unknown one. Two fields `a` and
  `a?` are refused, unless `json_names` gives one of them another name. An absent field takes the default of the structure, or else
  `FromJson.onMissing`.
  A member with the value `null` is not absent: for `port : Nat := 80` it is an error, as `null` is no number;
* a constructor `c` without arguments is the string `"c"`, one with arguments the object `{"c": …}`: with an object of the
  arguments if all have names, with the argument itself if it is the only one, with an array otherwise. The name of an argument keeps
  a question mark, as in Lean core: for `c (x? : Option Nat)` the member is `"x?"`. An absent argument is treated like an absent field.

`@[json_names kind => "type" size => "n"]` on the type gives the fields `kind` and `size` other names in JSON, and
likewise constructors (`c => "…"`) and their named arguments (`c.x => "…"`); Lean allows no attributes on fields. Fields
keep the name when they are inherited. `@[json_strict]` on the type makes a member with an unknown name an error,
also in structures that inherit from it. Both attributes have to stand before the type is derived for, and `json_names` only
once for each type, with all names; a structure that inherits can have its own, for its new fields and for inherited ones. It must
give the name of a field to which its parents give different names.

Not derived, with an error that says so: types defined by mutual recursion, families of types, types with proofs or with a part
whose type depends on another part, types outside `Type`, and types with a default that a tactic finds, `a : Nat := by …`.

The generated definition contains the term `jsonReader% n`, which is elaborated here; its parts are in `Fields.lean`.
-/
module

public import JsonLib.Fields
public import JsonLib.ToJson
public meta import JsonLib.Fields
public meta import JsonLib.ToJson
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
public meta import Lean.Elab.Term
public meta import Lean.Meta.Structure
public import Lean.Attributes
import Lean.Elab.Command

public meta section

namespace JsonLib.Deriving

open Lean Meta Elab Term Command Elab.Deriving

/-- The type, with the structures that it inherits from. -/
def withParents (T : Name) : MetaM (Array Name) := do
  return #[T] ++ (← if isStructure (← getEnv) T then getAllParentStructures T else pure #[])

/-- The attribute `attr` is refused for the type `T` if there is an instance of `FromJson` or `ToJson` already, for `T` or for a
structure that inherits from it: that instance would not know of the attribute, and one that is derived later would, so that what
is written would not be read back. -/
def checkFirst (attr : Name) (T : Name) : MetaM Unit := do
  for cls in [``FromJson, ``ToJson] do
    for inst in ← SynthInstance.getInstances (← mkAppM cls #[← mkFreshExprMVar (mkSort 1)]) do
      let of? ← forallTelescope (← inferType inst.val) fun _ t => return t.getAppArgs.back?.bind (·.getAppFn.constName?)
      let some S := of? | continue
      if (← withParents S).contains T then
        throwError "`{attr}` on `{T}` comes too late: there is an instance of `{cls}` for `{S}` already, which does not know \
          of it. The attribute has to stand before `deriving`"

/-- The names of fields, constructors and their arguments in JSON. -/
syntax (name := json_names) "json_names" (ppSpace ident " => " str)+ : attr
initialize jsonNamesExt : PersistentEnvExtension (Name × Array (Name × String)) (Name × Array (Name × String))
    (List Name × NameMap (Array (Name × String))) ← registerParametricAttributeExt `JsonLib.Deriving.jsonNamesAttr

/-- A second `json_names` for a type would replace the first, so it is refused. -/
initialize jsonNamesAttr : ParametricAttribute (Array (Name × String)) ← registerParametricAttributeForExt (ext := jsonNamesExt) {
  name := `json_names
  descr := "names of fields, constructors and their arguments in JSON"
  getParam := fun T stx => match stx with
    | `(attr| json_names $[$xs => $ss]*) => do
      if (ParametricAttribute.getParamFromExt? jsonNamesExt false (← getEnv) T).isSome then
        throwError "`json_names` stands twice on `{T}`. One has to give all names: `json_names a => \"x\" b => \"y\"`"
      (checkFirst `json_names T).run'
      return (xs.map (·.getId)).zip (ss.map (·.getString))
    | _ => throwError "expected `name => \"name in JSON\"`" }

/-- Members with unknown names are errors. -/
initialize jsonStrictAttr : TagAttribute ←
  registerTagAttribute `json_strict "members with unknown names are errors when this type is read from JSON"
    (validate := fun T => (checkFirst `json_strict T).run')

/-- Whether the type has `json_strict`, or inherits it from a structure. -/
def isStrict (T : Name) : MetaM Bool := do
  return (← withParents T).any (jsonStrictAttr.hasTag (← getEnv))

/-! ## What is read -/

/-- A field of a structure or a named argument of a constructor. -/
structure Field where
  /-- of the field -/
  name : Name
  /-- in JSON -/
  json : String
  /-- It may depend on the values of other fields. -/
  default? : Option Expr
  deriving Inhabited

structure Ctor where
  name : Name
  json : String
  /-- The types of the arguments. -/
  types : Array Expr
  /-- `none`: not all of them have names. -/
  fields? : Option (Array Field)
  deriving Inhabited

/-- The name in JSON that `json_names` on the type `T` gives. -/
def given? (env : Environment) (T n : Name) : Option String :=
  ((jsonNamesAttr.getParam? env T).getD #[]).findSome? fun (m, s) => if m == n then some s else none

/-- The name in JSON of a field without `json_names`: without question marks at its end. -/
def plainName (n : Name) : String := (n.eraseMacroScopes.getString!.dropEndWhile (· == '?')).copy

/-- The names in JSON that the structure `S` can take for its field `f`, each with the structure whose `json_names` gives it: its own,
or else those of its parents. -/
partial def givenNames (env : Environment) (S f : Name) : Array (Name × String) :=
  match given? env S f with
  | some s => #[(S, s)]
  | none => (getStructureParentInfo env S).flatMap (givenNames env ·.structName f)

/-- The name in JSON of the field `f` of the structure `S`. Parents that give it different names are refused: which of them counted
would depend on their order. A parent without a name for `f` leaves it to the others. -/
def fieldName (S f : Name) : MetaM String := do
  let given := givenNames (← getEnv) S f
  let some (T, s) := given[0]? | return plainName f
  if let some (T', s') := given.find? (·.2 != s) then
    throwError "cannot derive for `{S}`: its field `{f}` has the name {repr s} in JSON from `{T}` and {repr s'} from `{T'}`. \
      A `json_names` on `{S}` has to say which it is, `json_names {f} => {repr s}`"
  return s

/-- Every name in `json_names` is one of those that exist. -/
def checkGiven (T : Name) (existing : Array Name) : MetaM Unit := do
  let mut seen : Array Name := #[]
  for (n, _) in (jsonNamesAttr.getParam? (← getEnv) T).getD #[] do
    unless existing.contains n do throwError "`json_names` on `{T}` names `{n}`, which does not exist"
    if seen.contains n then throwError "`json_names` on `{T}` names `{n}` twice"
    seen := seen.push n

def checkNames (type : Name) (names : Array String) : MetaM Unit := do
  let mut seen : Std.HashSet String := {}
  for n in names do
    if seen.contains n then throwError "cannot derive for `{type}`: two of its parts have the name {repr n} in JSON"
    seen := seen.insert n

/-- The type `type` of a part, without the notes for `by` and for defaults. `tactic`: its default is given as `:= by …`, which is not
a term, but a tactic that Lean runs wherever the part is left out. -/
def checkType (what : MessageData) (others : Array Expr) (type : Expr) (tactic := type.isAutoParam) : MetaM Expr := do
  let type ← instantiateMVars type.cleanupAnnotations
  if ← isProp type then throwError "cannot derive: {what} is a proof"
  if tactic then throwError "cannot derive: the default of {what} is found by a tactic, `:= by …`; in parentheses, `:= (by …)`, it is a term"
  if type.hasAnyFVar fun f => others.any (·.fvarId! == f) then
    throwError "cannot derive: the type of {what} depends on another part{indentExpr type}"
  unless ← isDefEq (← inferType type) (mkSort 1) do
    throwError "cannot derive: the type of {what} is not in `Type`{indentExpr type}"
  return type

/-- The fields of a structure with those inherited, each with its type, in an order in which they can be read: a field
whose default depends on others comes after them. -/
partial def structureFields (type : Expr) : MetaM (Array (Field × Expr)) := do
  let .const S us := type.getAppFn | unreachable!
  let params := type.getAppArgs
  let env ← getEnv
  let names := getStructureFieldsFlattened env S (includeSubobjectFields := false)
  withLocalDeclD `x type fun x => do
    let mut open_ : Array (Field × Expr × Array Name) := #[]
    for T in ← withParents S do checkGiven T (getStructureFieldsFlattened env T (includeSubobjectFields := false))
    let flat ← getConstInfo (mkFlatCtorOfStructCtorName (getStructureCtor env S).name)
    let tactics ← forallTelescope flat.type fun xs _ => do
      (← xs.filterM fun x => return (← inferType x).isAutoParam).mapM (·.fvarId!.getUserName)
    for f in names do
      let json ← fieldName S f
      let t ← checkType m!"the field `{f}`" #[x] (← inferType (← mkProjection x f)) (tactics.contains f)
      let deps ← match getEffectiveDefaultFnForField? env S f with
        | some fn => dependencies (← instantiateValueLevelParams (← getConstInfo fn) us) params.size
        | none => pure #[]
      open_ := open_.push (⟨f, json, none⟩, t, deps)
    checkNames S (open_.map (·.1.json))
    order open_ #[]
where
  dependencies (fn : Expr) (n : Nat) : MetaM (Array Name) :=
    lambdaTelescope fn fun xs _ => (xs.extract n xs.size).mapM fun x => x.fvarId!.getUserName
  order (open_ : Array (Field × Expr × Array Name)) (done : Array (Field × Expr)) : MetaM (Array (Field × Expr)) := do
    if open_.isEmpty then return done
    let some i := open_.findIdx? fun (_, _, deps) => deps.all fun n => done.any (·.1.name == n)
      | throwError "cannot derive: the defaults of these fields depend on each other: \
          {open_.map (·.1.name)}"
    order (open_.eraseIdxIfInBounds i) (done.push (open_[i]!.1, open_[i]!.2.1))

/-- The default of a field of the structure `type`, where `vals` gives the values of the fields that it depends on. -/
def default? (type : Expr) (field : Name) (vals : Name → Option Expr) : MetaM (Option Expr) := do
  let .const S us := type.getAppFn | unreachable!
  let some fn := getEffectiveDefaultFnForField? (← getEnv) S field | return none
  let some (_, v) ← instantiateStructDefaultValueFn? fn (some us) type.getAppArgs (fun n => pure (vals n))
    | throwError "cannot derive: the default of the field `{field}` cannot be computed"
  return some v.headBeta

/-- The structure with these fields. -/
partial def mkStructure (type : Expr) (vals : Name → Option Expr) : MetaM Expr := do
  let .const S us := type.getAppFn | unreachable!
  let ctor := getStructureCtor (← getEnv) S
  let mut e := mkAppN (mkConst ctor.name us) type.getAppArgs
  let mut t ← instantiateForall (← instantiateTypeLevelParams ctor.toConstantVal us) type.getAppArgs
  for f in getStructureFields (← getEnv) S do
    let .forallE _ dom body _ := t | unreachable!
    let v ← if (isSubobjectField? (← getEnv) S f).isSome then mkStructure (← whnfR dom) vals
      else match vals f with
        | some v => pure v
        | none => throwError "cannot derive: no value for the field `{f}`"
    e := .app e v
    t := body.instantiate1 v
  return e

/-- The constructors of `type`; the arguments of each in the order of their declaration. -/
def constructors (type : Expr) : MetaM (Array Ctor) := do
  let .const T us := type.getAppFn | unreachable!
  let info ← getConstInfoInduct T
  if info.ctors.isEmpty then throwError "cannot derive: `{T}` has no constructors"
  let env ← getEnv
  let cs ← info.ctors.toArray.mapM fun c => do
    let short := c.eraseMacroScopes.replacePrefix T .anonymous
    let t ← instantiateForall (← instantiateTypeLevelParams (← getConstInfoCtor c).toConstantVal us) type.getAppArgs
    forallTelescope t fun xs _ => do
      let types ← xs.mapM fun x => do checkType m!"an argument of `{c}`" xs (← inferType x)
      let names ← xs.mapM fun x => x.fvarId!.getUserName
      let fields ← if names.any (·.hasMacroScopes) then pure none else
        some <$> (xs.zip names).mapIdxM fun i (x, n) => do
          let d := (← inferType x).getOptParamDefault?
          return ⟨n, (given? env T (short ++ n)).getD n.eraseMacroScopes.getString!, ← d.mapM fun d => mkLambdaFVars (xs.take i) d⟩
      if let some fs := fields then checkNames c (fs.map (·.json))
      return ⟨c, (given? env T short).getD c.eraseMacroScopes.getString!, types, fields⟩
  let short (c : Ctor) := c.name.replacePrefix T .anonymous
  checkGiven T (cs.flatMap fun c => #[short c] ++ ((c.fields?.getD #[]).map (short c ++ ·.name)))
  checkNames T (cs.map (·.json))
  return cs

/-- The places of the constructors: first those without arguments, then the others. -/
def split (cs : Array Ctor) : Array Ctor × Array Ctor := (cs.filter (·.types.isEmpty), cs.filter (!·.types.isEmpty))

def isRecursive (T : Name) : MetaM Bool := do
  let info ← getConstInfoInduct T
  info.ctors.anyM fun c => do
    forallTelescope (← getConstInfoCtor c).type fun xs _ => do
      (xs.extract info.numParams xs.size).anyM fun x => do
        return ((← inferType x).find? (·.isConstOf T)).isSome

def strings (xs : Array String) : MetaM Expr := mkArrayLit (mkConst ``String) (xs.map mkStrLit).toList

/-- `FromJson.onMissing`, or the default. -/
def orMissing (type : Expr) (d : Option Expr) : MetaM Expr :=
  match d with
  | some d => mkAppM ``some #[d]
  | none => do mkAppOptM ``FromJson.onMissing #[some type, none]

/-! ## The reader -/

/-- Read the fields of the object `n` and go on with their values. `dflt i xs`: the default of the field `i`. -/
partial def readFields (d n result : Expr) (strict : Bool) (fields : Array (Field × Expr))
    (dflt : Field → Array Expr → MetaM (Option Expr)) (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let names ← strings (fields.map (·.1.json))
  let unknown ← if strict then mkAppM ``some #[mkConst ``DecodeError.Kind.unknownField]
    else mkAppOptM ``none #[← mkArrow (mkConst ``String) (mkConst ``DecodeError.Kind)]
  let nat := Lean.mkConst ``Nat
  let rest ← withLocalDeclD `s (← mkAppM ``Array #[nat]) fun s => do
    let rec go (i : Nat) (xs : Array Expr) : MetaM Expr := do
      if h : i < fields.size then
        let (f, t) := fields[i]
        let p := mkApp4 (mkConst ``Array.getD [0]) nat s (mkNatLit i) (mkNatLit 0)
        let inst ← synthInstance (← mkAppM ``FromJson #[t])
        let r := mkAppN (mkConst ``Doc.Node.fieldAt) #[d, n, t, inst, mkStrLit f.json, p, ← orMissing t (← dflt f xs)]
        withLocalDeclD f.name.eraseMacroScopes t fun x => do
          return mkAppN (mkConst ``Doc.Decode.andThen) #[d, t, result, r, ← mkLambdaFVars #[x] (← go (i + 1) (xs.push x))]
      else return mkAppN (mkConst ``Doc.Decode.done) #[d, result, ← k xs]
    mkLambdaFVars #[s] (← go 0 #[])
  return mkAppN (mkConst ``Doc.Decode.andThen)
    #[d, ← mkAppM ``Array #[nat], result, mkAppN (mkConst ``Doc.Node.entries) #[d, n, names, unknown], rest]

/-- Read the arguments of a constructor from the node `m`. -/
partial def readCtor (d m result : Expr) (strict : Bool) (c : Ctor) : MetaM Expr := do
  let .const _ us := result.getAppFn | unreachable!
  let done (xs : Array Expr) : MetaM Expr := return mkAppN (mkAppN (mkConst c.name us) result.getAppArgs) xs
  let read (t n : Expr) : MetaM Expr := do
    return mkAppN (mkConst ``FromJson.read [0]) #[t, ← synthInstance (← mkAppM ``FromJson #[t]), d, n]
  if c.types.isEmpty then return mkAppN (mkConst ``Doc.Decode.done) #[d, result, ← done #[]]
  if let some fs := c.fields? then
    return ← readFields d m result strict (fs.zip c.types) (fun f xs => return f.default?.map (·.beta xs)) done
  let rec go (i : Nat) (nodes : Nat → Expr) (xs : Array Expr) : MetaM Expr := do
    if h : i < c.types.size then
      let t := c.types[i]
      withLocalDeclD (.mkSimple s!"a{i + 1}") t fun x => do
        return mkAppN (mkConst ``Doc.Decode.andThen)
          #[d, t, result, ← read t (nodes i), ← mkLambdaFVars #[x] (← go (i + 1) nodes (xs.push x))]
    else return mkAppN (mkConst ``Doc.Decode.done) #[d, result, ← done xs]
  if c.types.size = 1 then return ← go 0 (fun _ => m) #[]
  let node := mkApp (mkConst ``Doc.Node) d
  let nodes ← mkAppM ``Array #[node]
  let rest ← withLocalDeclD `ms nodes fun ms => do
    mkLambdaFVars #[ms] (← go 0 (fun i => mkApp4 (mkConst ``Array.getD [0]) node ms (mkNatLit i) m) #[])
  return mkAppN (mkConst ``Doc.Decode.andThen)
    #[d, nodes, result, mkAppN (mkConst ``Doc.Node.items) #[d, m, mkNatLit c.types.size], rest]

/-- The body of a reader, of the type `d.Decode T`, for the node `n`. -/
def mkReader (d n result : Expr) : MetaM Expr := do
  let .const T _ := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  let strict ← isStrict T
  if isStructure (← getEnv) T then
    let fields ← structureFields result
    let look (xs : Array Expr) (n : Name) := (fields.findIdx? (·.1.name == n)).bind (xs[·]?)
    readFields d n result strict fields (fun f xs => default? result f.name (look xs)) fun xs => mkStructure result (look xs)
  else
    let (plain, tagged) := split (← constructors result)
    let all := plain ++ tagged
    let node := mkApp (mkConst ``Doc.Node) d
    let rest ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `m node fun m => do
      let last ← readCtor d m result strict all.back!
      let body ← (Array.range (all.size - 1)).foldrM (init := last) fun j e => do
        mkAppM ``ite #[← mkEq i (mkNatLit j), ← readCtor d m result strict all[j]!, e]
      let body ← mkLambdaFVars #[i, m] body
      withLocalDeclD `v (← mkAppM ``Prod #[mkConst ``Nat, node]) fun v => do
        mkLambdaFVars #[v] (body.beta #[← mkAppM ``Prod.fst #[v], ← mkAppM ``Prod.snd #[v]])
    let names (cs : Array Ctor) := strings (cs.map (·.json))
    return mkAppN (mkConst ``Doc.Decode.andThen) #[d, ← mkAppM ``Prod #[mkConst ``Nat, node], result,
      mkAppN (mkConst ``Doc.Node.variant) #[d, n, ← names plain, ← names tagged], rest]

/-- The reader for the type that is expected, see `JsonLib.Deriving`. -/
syntax (name := jsonReader) "jsonReader% " term:max : term

@[term_elab jsonReader] def elabJsonReader : TermElab := fun stx expected? => do
  let some expected := expected? | throwError "the type must be known"
  let expected ← instantiateMVars expected
  let_expr Doc.Decode d α := expected | throwError "not the type of a reader{indentExpr expected}"
  let n ← elabTermEnsuringType stx[1] (mkApp (mkConst ``Doc.Node) d)
  mkReader d (← instantiateMVars n) (← whnfR α)

/-! ## The handler -/

def checkInductive (T : Name) : MetaM InductiveVal := do
  let info ← getConstInfoInduct T
  if info.all.length > 1 then throwError "cannot derive for `{T}`: it is defined by mutual recursion"
  if info.numIndices > 0 then throwError "cannot derive for `{T}`: it is a family of types"
  return info

def mkFromJson (T : Name) : TermElabM (Array Command) := do
  let info ← checkInductive T
  let ctx ← mkContext ``FromJson "read" T
  let header ← mkHeader ``FromJson 0 info
  let fn := mkIdent ctx.auxFunNames[0]!
  let def_ ← if ← isRecursive T then
    `(def $fn:ident $header.binders:bracketedBinder* {d : Doc} (n : Doc.Node d) : Doc.Decode d $header.targetType :=
        letI : FromJson $header.targetType := Doc.Decode.inside n fun m h => $fn:ident m
        jsonReader% n
      termination_by n.rest
      decreasing_by all_goals exact h)
  else
    `(def $fn:ident $header.binders:bracketedBinder* {d : Doc} (n : Doc.Node d) : Doc.Decode d $header.targetType :=
        jsonReader% n)
  let inst ← `(instance $(mkIdent ctx.instName):ident $header.binders:bracketedBinder* : FromJson $header.targetType where
    read := $fn:ident)
  return #[def_, inst]

def fromJsonHandler (names : Array Name) : CommandElabM Bool := do
  unless ← names.allM isInductive do return false
  withoutExposeFromCtorsAll names do
    for T in names do
      (← liftTermElabM (mkFromJson T)).forM elabCommand
  return true

initialize registerDerivingHandler ``FromJson fromJsonHandler

end JsonLib.Deriving
