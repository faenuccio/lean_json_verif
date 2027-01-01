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
keep the name when they are inherited. A member with an unknown name is an error, unless the type has
`@[json_allow_unknown]`, which skips such members, also in structures that inherit from it. Both attributes have to stand before the type is derived for, and `json_names` only
once for each type, with all names; a structure that inherits can have its own, for its new fields and for inherited ones. It must
give the name of a field to which its parents give different names.

Not derived, with an error that says so: types defined by mutual recursion, families of types, types with proofs or with a part
whose type depends on another part, types outside `Type`, and types with a default that a tactic finds, `a : Nat := by …`.

The generated definition contains the term `jsonReader% n in f`, which is elaborated here; its parts are in `Fields.lean`. A
structure that is not recursive also gets a reader from the text, `jsonText% f`, with the proof of its law, `jsonTextLaw% f`, whose
parts are in `Internal/FromFields.lean`, and the proof that it reads in a window as in the text, `jsonTextLocal% f`, whose parts
are in `Internal/DerivedWindow.lean`. The other types read from the text give up at once, and are read by way of the index.
-/
module

public import JsonLib.Fields
public import JsonLib.Internal.FromVariants
public import JsonLib.Internal.DerivedWindow
public import JsonLib.ToJson
public meta import JsonLib.Fields
public meta import JsonLib.Internal.FromVariants
public meta import JsonLib.Internal.DerivedWindow
public meta import JsonLib.ToJson
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
public meta import Lean.Elab.Term
public meta import Lean.Meta.Structure
public import Lean.Attributes
import Lean.Elab.Command

public meta section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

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

/-- The types that carry a tag: kept in an extension of their own, so that the tag can be given to a type of another module,
before its instances are derived. -/
def registerTypeTag (name extName : Name) (descr : String) : IO (SimplePersistentEnvExtension Name NameSet) := do
  let ext ← registerSimplePersistentEnvExtension {
    name := extName
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }
  registerBuiltinAttribute {
    name := name
    descr := descr
    add := fun T _ kind => do
      unless kind == .global do throwError "`{name}` has to be global"
      (checkFirst name T).run'
      modifyEnv (ext.addEntry · T) }
  return ext

/-- Members with unknown names are skipped; without it they are errors. It may stand on a type of another module, with
`attribute [json_allow_unknown] T`, before the instances of `T` are derived. -/
initialize jsonAllowUnknownExt : SimplePersistentEnvExtension Name NameSet ←
  registerTypeTag `json_allow_unknown `JsonLib.Deriving.jsonAllowUnknownExt "members with unknown names are skipped when this type is read from JSON"

/-- Whether a member with an unknown name is an error: unless the type has `json_allow_unknown`, or inherits it from a
structure. -/
def isStrict (T : Name) : MetaM Bool := do
  let tagged := jsonAllowUnknownExt.getState (← getEnv)
  return !(← withParents T).any tagged.contains

/-- `null` is `none` for a field of a type `Option α`, as an absent member is, and a derived writer writes `none` as `null`, as Lean
core does: except for a field with a question mark at the end of its name, which is left out. It may stand on a type of another
module, as `json_allow_unknown` may. -/
initialize jsonNullAsNoneExt : SimplePersistentEnvExtension Name NameSet ←
  registerTypeTag `json_null_as_none `JsonLib.Deriving.jsonNullAsNoneExt
    "`null` and an absent member are both `none` for a field of a type `Option α`, and `none` is written as in Lean core"

/-- Whether the type has `json_null_as_none`, or inherits it from a structure. -/
def nullAsNone (T : Name) : MetaM Bool := do
  let tagged := jsonNullAsNoneExt.getState (← getEnv)
  return (← withParents T).any tagged.contains

/-- The type inside, for a field or named argument of the type `T` of a type `Option α` that is read as `Internal.OptionField α`
and left out for `none`: unless `T` has `json_null_as_none`. -/
def optionInner? (T : Name) (t : Expr) : MetaM (Option Expr) := do
  if ← nullAsNone T then return none
  let_expr Option α := ← whnfR t | return none
  return some α

/-- The type with which a field or named argument of the type `t` of the type `T` is read: `Internal.OptionField α` for an
`Option α` (`optionInner?`), otherwise `t`. -/
def readType (T : Name) (t : Expr) : MetaM Expr := do
  match ← optionInner? T t with
  | some α => mkAppM ``Internal.OptionField #[α]
  | none => return t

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

/-- The fields with the types with which they are read (`readType`). -/
def readTypes (T : Name) (fields : Array (Field × Expr)) : MetaM (Array (Field × Expr)) :=
  fields.mapM fun (f, t) => return (f, ← readType T t)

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

/-- For a type without `json_null_as_none`, a field or named argument of a type `Option α` with a default other than `none` is
refused: `none` is written by leaving the member out, and an absent member is `none`, so such a default could never be read, nor
`none` written. A default that depends on other parts counts as another one than `none`. -/
def checkOptionDefaults (type : Expr) : MetaM Unit := do
  let .const T _ := type.getAppFn | return
  if ← nullAsNone T then return
  let refuse (what : MessageData) : MetaM Unit :=
    throwError "cannot derive for `{T}`: {what} has a type `Option _` and a default other than `none`. An absent member is \
      `none`, and `none` is written by leaving the member out, so that this default would never be read. Leave the default out, \
      make it `none`, or give the type `@[json_null_as_none]`, with which an absent member takes the default"
  let env ← getEnv
  if isStructure env T then
    for (f, t) in ← structureFields type do
      if (← optionInner? T t).isNone || (getEffectiveDefaultFnForField? env T f.name).isNone then continue
      match ← observing? (default? type f.name fun _ => none) with
      | some (some d) => unless (← whnf d).isAppOf ``Option.none do refuse m!"the field `{f.name}`"
      | some none => pure ()
      | none => refuse m!"the field `{f.name}`"
  else
    for c in ← constructors type do
      let some fs := c.fields? | continue
      for f in fs, t in c.types do
        let some d := f.default? | continue
        if (← optionInner? T t).isNone then continue
        unless ← lambdaTelescope d fun _ b => return (← whnf b).isAppOf ``Option.none do
          refuse m!"the argument `{f.name}` of `{c.name}`"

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

/-! A reader of many fields is cut into several functions. Each reads `partSize` fields and calls the next one, with the values so
far. In a single function the rest of the fields stands inside each field, and the compiler goes through that rest again for each
of them: the time grows by a factor of 5 to 7 for twice the fields. -/

def partSize : Nat := 8

/-- The function that reads the fields from `i` on of the constructor `c`; `fn` is the whole reader. The constructor is given by its
number, since its name may be empty. -/
def partName (fn c : Name) (i : Nat) : MetaM Name :=
  return fn ++ .mkSimple s!"ctor{(← getConstInfoCtor c).cidx}" ++ .mkSimple s!"from{i}"

/-- The field at which a part of a reader begins, with the entries `s` and the values `xs` of the fields before. -/
structure Start where
  i : Nat
  s : Expr
  xs : Array Expr

/-- The call of a part of a reader. Parameters and instances are found from the type `result`. -/
def callPart (part : Name) (d result : Expr) (args : Array Expr) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels part
  let (ms, kinds, type) ← forallMetaTelescope (← inferType f)
  let mut args := args.toList
  for m in ms, kind in kinds do
    if let (true, a :: rest) := (kind.isExplicit, args) then
      m.mvarId!.assign a
      args := rest
  unless args.isEmpty && (← isDefEq type (mkApp2 (mkConst ``Doc.Decode [0]) d result)) do throwError "`{part}` does not fit"
  for m in ms, kind in kinds do
    if kind.isInstImplicit then m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
  instantiateMVars (mkAppN f ms)

/-- The values `xs` of the fields, each of the type of its field: a value read as `Internal.OptionField α` is given as
`Internal.OptionField.get x`, of the type `Option α`. -/
def asFields (result : Expr) (fields : Array (Field × Expr)) (xs : Array Expr) : MetaM (Array Expr) :=
  (xs.zip fields).mapM fun (x, _, t) => do
    if (← optionInner? result.getAppFn.constName! t).isSome then mkAppM ``Internal.OptionField.get #[x] else return x

/-- Read the fields of the object `n` and go on with their values. `dflt i xs`: the default of the field `i`. `part? i`: the
function that reads from the field `i` on, if there is one. With `start?` this is itself the body of such a function. -/
partial def readFields (d n result : Expr) (strict : Bool) (fields : Array (Field × Expr))
    (dflt : Field → Array Expr → MetaM (Option Expr)) (k : Array Expr → MetaM Expr) (part? : Nat → MetaM (Option Name))
    (start? : Option Start) : MetaM Expr := do
  let names ← strings (fields.map (·.1.json))
  let unknown ← if strict then mkAppM ``some #[mkConst ``DecodeError.Kind.unknownField]
    else mkAppOptM ``none #[← mkArrow (mkConst ``String) (mkConst ``DecodeError.Kind)]
  let nat := Lean.mkConst ``Nat
  let rest (first : Nat) (s : Expr) (xs : Array Expr) : MetaM Expr := do
    let rec go (i : Nat) (xs : Array Expr) : MetaM Expr := do
      if h : i < fields.size then
        if i > first then if let some part ← part? i then return ← callPart part d result (#[n, s] ++ xs)
        let (f, t) := fields[i]
        let p := mkApp4 (mkConst ``Array.getD [0]) nat s (mkNatLit i) (mkNatLit 0)
        let rt ← readType result.getAppFn.constName! t
        let inst ← synthInstance (← mkAppM ``FromJson #[rt])
        let r := mkAppN (mkConst ``Doc.Node.fieldAt) #[d, n, rt, inst, mkStrLit f.json, p, ← orMissing rt (← dflt f xs)]
        withLocalDeclD f.name.eraseMacroScopes t fun x => do
          return mkAppN (mkConst ``Doc.Decode.andThen) #[d, rt, result, r, ← mkLambdaFVars #[x] (← go (i + 1) (xs.push x))]
      else return mkAppN (mkConst ``Doc.Decode.done) #[d, result, ← k (← asFields result fields xs)]
    go first xs
  if let some b := start? then return ← rest b.i b.s b.xs
  let rest ← withLocalDeclD `s (← mkAppM ``Array #[nat]) fun s => do mkLambdaFVars #[s] (← rest 0 s #[])
  return mkAppN (mkConst ``Doc.Decode.andThen)
    #[d, ← mkAppM ``Array #[nat], result, mkAppN (mkConst ``Doc.Node.entries) #[d, n, names, unknown], rest]

/-- Read the arguments of a constructor from the node `m`. -/
partial def readCtor (d m result : Expr) (strict : Bool) (c : Ctor) (part? : Name → Nat → MetaM (Option Name))
    (start? : Option Start := none) : MetaM Expr := do
  let .const _ us := result.getAppFn | unreachable!
  let done (xs : Array Expr) : MetaM Expr := return mkAppN (mkAppN (mkConst c.name us) result.getAppArgs) xs
  let read (t n : Expr) : MetaM Expr := do
    return mkAppN (mkConst ``FromJson.read [0]) #[t, ← synthInstance (← mkAppM ``FromJson #[t]), d, n]
  if c.types.isEmpty then return mkAppN (mkConst ``Doc.Decode.done) #[d, result, ← done #[]]
  if let some fs := c.fields? then
    return ← readFields d m result strict (fs.zip c.types) (fun f xs => return f.default?.map (·.beta xs)) done
      (part? c.name) start?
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

/-- The body of a reader, of the type `d.Decode T`, for the node `n`; with `start?` of the part that begins there, for the
constructor given. -/
def mkReader (d n result : Expr) (part? : Name → Nat → MetaM (Option Name)) (start? : Option (Name × Start)) : MetaM Expr := do
  let .const T _ := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  let strict ← isStrict T
  if isStructure (← getEnv) T then
    let fields ← structureFields result
    let look (xs : Array Expr) (n : Name) := (fields.findIdx? (·.1.name == n)).bind (xs[·]?)
    readFields d n result strict fields (fun f xs => default? result f.name (look xs)) (fun xs => mkStructure result (look xs))
      (part? (getStructureCtor (← getEnv) T).name) (start?.map (·.2))
  else if let some (c, start) := start? then
    let some c := (← constructors result).find? (·.name == c) | throwError "no constructor `{c}`"
    readCtor d n result strict c part? start
  else
    let (plain, tagged) := split (← constructors result)
    let all := plain ++ tagged
    let node := mkApp (mkConst ``Doc.Node) d
    let rest ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `m node fun m => do
      let last ← readCtor d m result strict all.back! part?
      let body ← (Array.range (all.size - 1)).foldrM (init := last) fun j e => do
        mkAppM ``ite #[← mkEq i (mkNatLit j), ← readCtor d m result strict all[j]! part?, e]
      let body ← mkLambdaFVars #[i, m] body
      withLocalDeclD `v (← mkAppM ``Prod #[mkConst ``Nat, node]) fun v => do
        mkLambdaFVars #[v] (body.beta #[← mkAppM ``Prod.fst #[v], ← mkAppM ``Prod.snd #[v]])
    let names (cs : Array Ctor) := strings (cs.map (·.json))
    return mkAppN (mkConst ``Doc.Decode.andThen) #[d, ← mkAppM ``Prod #[mkConst ``Nat, node], result,
      mkAppN (mkConst ``Doc.Node.variant) #[d, n, ← names plain, ← names tagged], rest]

/-- The types of the fields of each constructor whose arguments are read as fields. -/
def fieldTypes (type : Expr) : MetaM (Array (Name × Array Expr)) := do
  let env ← getEnv
  let T := type.getAppFn.constName!
  if isStructure env T then return #[((getStructureCtor env T).name, (← structureFields type).map (·.2))]
  return (← constructors type).filterMap fun c => c.fields?.map fun _ => (c.name, c.types)

/-- `jsonRest% (d.Decode T) c i`: the type of a function from the first `i` fields of the constructor `c` to `d.Decode T`. -/
syntax (name := jsonRest) "jsonRest% " term:max ident num : term

@[term_elab jsonRest] def elabJsonRest : TermElab := fun stx _ => do
  let type ← instantiateMVars (← elabType stx[1])
  let α ← match_expr type with
    | Doc.Decode _ α => pure α
    | Internal.Cont α => pure α
    | _ => throwError "not the type of a reader{indentExpr type}"
  let all ← withoutExporting (fieldTypes (← whnfR α))
  let some (_, types) := all.find? (·.1 == stx[2].getId) | throwError "no constructor `{stx[2]}`"
  (types.extract 0 stx[3].isNatLit?.get!).foldrM (init := type) fun t e => mkArrow t e

/-- The reader for the type that is expected, see `JsonLib.Deriving`. `in f`: it is the function `f` and calls its parts.
`from c i s`: the part that reads the fields of the constructor `c` from `i` on, of the type `jsonRest% _ c i`, with the entries `s`. -/
syntax (name := jsonReader) "jsonReader% " term:max (" in " ident (" from " ident num ident)?)? : term

@[term_elab jsonReader] def elabJsonReader : TermElab := fun stx expected? => do
  let some expected := expected? | throwError "the type must be known"
  -- `from c i s`, or nothing
  let start := stx[2][2]
  let first := start[2].isNatLit?.getD 0
  forallBoundedTelescope (← instantiateMVars expected) first fun xs expected => do
    let_expr Doc.Decode d α := expected | throwError "not the type of a reader{indentExpr expected}"
    let n ← elabTermEnsuringType stx[1] (mkApp (mkConst ``Doc.Node) d)
    let part? (c : Name) (i : Nat) : MetaM (Option Name) := do
      if stx[2].isNone || i = 0 || i % partSize != 0 then return none
      some <$> resolveGlobalConstNoOverload (mkIdent (← partName stx[2][1].getId c i))
    let start? ← if start.isNone then pure none else do pure (some (start[1].getId, ⟨first, ← elabTerm start[3] none, xs⟩))
    mkLambdaFVars xs (← mkReader d (← instantiateMVars n) (← whnfR α) part? start?)


/-! ## The reader from the text -/

/-- The constant `c` applied to `args` for its explicit arguments, with its parameters found from its type `type` and its instances
synthesized. -/
def callConst (c : Name) (args : Array Expr) (type : Expr) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels c
  let (ms, kinds, t) ← forallMetaTelescope (← inferType f)
  let mut args := args.toList
  for m in ms, kind in kinds do
    if let (true, a :: rest) := (kind.isExplicit, args) then
      m.mvarId!.assign a
      args := rest
  unless args.isEmpty && (← isDefEq t type) do throwError "`{c}` does not fit"
  for m in ms, kind in kinds do
    if kind.isInstImplicit && !(← m.mvarId!.isAssigned) then
      m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
  instantiateMVars (mkAppN f ms)

/-- The function that reads from the text the fields from `i` on of the constructor `c`; `fn` is the reader from the index. -/
def textPartName (fn c : Name) (i : Nat) : MetaM Name :=
  return fn ++ `text ++ .mkSimple s!"ctor{(← getConstInfoCtor c).cidx}" ++ .mkSimple s!"from{i}"

/-- The constant `n`, if it exists. -/
def resolved? (n : Name) : MetaM (Option Name) := do
  try some <$> resolveGlobalConstNoOverload (mkIdent n) catch _ => pure none

/-- What the reader of a structure reads, as the reader from the index has it. -/
structure Plan where
  fn : Name
  /-- Whether the readers are cut into parts. -/
  cut : Bool
  result : Expr
  ctor : Name
  strict : Bool
  fields : Array (Field × Expr)
  names : Expr
  unknown : Expr
  dflt : Field → Array Expr → MetaM (Option Expr)
  done : Array Expr → MetaM Expr

def mkPlan (fn : Name) (cut : Bool) (result : Expr) : MetaM Plan := do
  let .const T _ := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  unless isStructure (← getEnv) T do throwError "not a structure{indentExpr result}"
  let strict ← isStrict T
  let fields ← structureFields result
  let look (xs : Array Expr) (n : Name) := (fields.findIdx? (·.1.name == n)).bind (xs[·]?)
  let unknown ← if strict then mkAppM ``some #[mkConst ``DecodeError.Kind.unknownField]
    else mkAppOptM ``none #[← mkArrow (mkConst ``String) (mkConst ``DecodeError.Kind)]
  let names ← strings (fields.map (·.1.json))
  let ctor := (getStructureCtor (← getEnv) T).name
  return { fn, cut, result, ctor, strict, fields, names, unknown, dflt := fun f xs => default? result f.name (look xs),
           done := fun xs => mkStructure result (look xs) }

/-- The plan of the constructor `c` of `result`, whose arguments have names and are read as the fields of an object, as `readCtor`
reads them. -/
def mkCtorPlan (fn : Name) (cut : Bool) (result : Expr) (c : Ctor) (fs : Array Field) : MetaM Plan := do
  let .const T us := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  let strict ← isStrict T
  let unknown ← if strict then mkAppM ``some #[mkConst ``DecodeError.Kind.unknownField]
    else mkAppOptM ``none #[← mkArrow (mkConst ``String) (mkConst ``DecodeError.Kind)]
  return { fn, cut, result, ctor := c.name, strict, fields := fs.zip c.types, names := ← strings (fs.map (·.json)), unknown,
           dflt := fun f xs => return f.default?.map (·.beta xs),
           done := fun xs => return mkAppN (mkAppN (mkConst c.name us) result.getAppArgs) xs }

/-- The plan of the constructor `c` of `result`: of a structure, or of a constructor whose arguments have names. -/
def mkPlanOf (fn : Name) (cut : Bool) (result : Expr) (c : Name) : MetaM Plan := do
  let .const T _ := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  if isStructure (← getEnv) T then return ← mkPlan fn cut result
  let some ctor := (← constructors result).find? (·.name == c) | throwError "no constructor `{c}`"
  let some fs := ctor.fields? | throwError "the arguments of `{c}` have no names"
  mkCtorPlan fn cut result ctor fs

namespace Plan

/-- Whether unknown members are skipped: if the type has `json_allow_unknown`. -/
def skip (p : Plan) : Expr := toExpr !p.strict

/-- The part of the reader from the index that begins at the field `i`. -/
def readPart? (p : Plan) (i : Nat) : MetaM (Option Name) := do
  if !p.cut || i = 0 || i % partSize != 0 then return none
  resolved? (← partName p.fn p.ctor i)

/-- The part of the reader from the text that begins at the field `i`. -/
def textPart? (p : Plan) (i : Nat) : MetaM (Option Name) := do
  if !p.cut || i = 0 || i % partSize != 0 then return none
  resolved? (← textPartName p.fn p.ctor i)

/-- The type with which a field of the type `t` is read (`readType`). -/
def readType (p : Plan) (t : Expr) : MetaM Expr := JsonLib.Deriving.readType p.result.getAppFn.constName! t

/-- The reader from the text of the type of the field `t`, and the value of the field when it is absent. -/
def fieldParts (p : Plan) (f : Field) (t : Expr) (xs : Array Expr) : MetaM (Expr × Expr × Expr) := do
  let t ← p.readType t
  let inst ← synthInstance (← mkAppM ``FromJson #[t])
  let r ← mkAppOptM ``Internal.FromText.text #[some t, none, some (mkAppN (mkConst ``FromJson.fromText [Level.zero]) #[t, inst])]
  return (inst, r, ← orMissing t (← p.dflt f xs))

/-- The name of the field `i`, none if there is none. -/
def nextName (p : Plan) (i : Nat) : MetaM Expr := do
  let string := Lean.mkConst ``String
  match p.fields[i]? with
  | some (f, _) => mkAppOptM ``some #[string, mkStrLit f.json]
  | none => mkAppOptM ``none #[string]

/-- The proof of `Internal.NameOrEnd` for `nextName i`. -/
def nameProof (p : Plan) (i : Nat) : MetaM Expr := do
  if i < p.fields.size then mkEqRefl (← p.nextName i) else mkEqRefl (mkNatLit i)

/-- The rest of the reader from the text, from the field `i` on, in the part that begins at `start`. -/
partial def textFrom (p : Plan) (o a : Expr) (start i : Nat) (xs : Array Expr) : MetaM Expr := do
  if h : i < p.fields.size then
    if i > start then if let some part ← p.textPart? i then
      return ← callConst part (#[o, a] ++ xs) (← mkAppM ``Internal.Cont #[p.result])
    let (f, t) := p.fields[i]
    let (_, r, dv) ← p.fieldParts f t xs
    let k ← withLocalDeclD f.name.eraseMacroScopes t fun x => do
      mkLambdaFVars #[x] (← p.textFrom o a start (i + 1) (xs.push x))
    return mkAppN (mkConst ``Internal.fieldText)
      #[← p.readType t, p.result, o, a, p.names, p.skip, mkNatLit i, ← p.nextName (i + 1), r, dv, k]
  else return mkAppN (mkConst ``Internal.closeText) #[p.result, p.names, ← p.done (← asFields p.result p.fields xs)]

/-- The result with the fields from `i` on absent: their defaults, in the order of the fields; none if one has none. -/
partial def defaultsFrom (p : Plan) (i : Nat) (xs : Array Expr) : MetaM Expr := do
  if h : i < p.fields.size then
    let (f, t) := p.fields[i]
    let (_, _, dv) ← p.fieldParts f t xs
    let rest ← withLocalDeclD f.name.eraseMacroScopes t fun x => do
      mkLambdaFVars #[x] (← p.defaultsFrom (i + 1) (xs.push x))
    mkAppOptM ``Option.bind #[← p.readType t, p.result, dv, rest]
  else mkAppM ``some #[← p.done (← asFields p.result p.fields xs)]

/-- The rest of the reader from the index, from the field `i` on, for every document, node and entries. -/
def readFrom (p : Plan) (start i : Nat) (xs : Array Expr) : MetaM Expr := do
  let nats ← mkAppM ``Array #[mkConst ``Nat]
  withLocalDecl `d .implicit (mkConst ``Doc) fun d => withLocalDeclD `n (mkApp (mkConst ``Doc.Node) d) fun n =>
    withLocalDeclD `s nats fun s => do
      let body ← match (← if i > start then p.readPart? i else pure none) with
        | some part => callPart part d p.result (#[n, s] ++ xs)
        | none => readFields d n p.result p.strict p.fields p.dflt p.done p.readPart? (some ⟨i, s, xs⟩)
      mkLambdaFVars #[d, n, s] body

/-- The proof that the rest of the reader from the text obeys its law against the rest of the reader from the index, from the
field `i` on. A part is unfolded: its proof begins again at its first field. -/
partial def lawFrom (p : Plan) (o a : Expr) (start i : Nat) (xs : Array Expr) : MetaM Expr := do
  if h : i < p.fields.size then
    if i > start then if (← p.textPart? i).isSome then return ← p.lawFrom o a i i xs
    let (f, t) := p.fields[i]
    let (inst, _, dv) ← p.fieldParts f t xs
    let name := mkStrLit f.json
    let hn ← mkEqRefl (← mkAppM ``some #[name])
    let lam (g : Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclD f.name.eraseMacroScopes t fun x => do mkLambdaFVars #[x] (← g x)
    let k ← lam fun x => p.textFrom o a start (i + 1) (xs.push x)
    let kr ← lam fun x => p.readFrom start (i + 1) (xs.push x)
    let hk ← lam fun x => p.lawFrom o a start (i + 1) (xs.push x)
    let nx ← p.nextName (i + 1)
    let hnx ← p.nameProof (i + 1)
    return mkAppN (mkConst ``Internal.fieldLaw)
      #[a, p.names, p.skip, ← p.readType t, p.result, inst, o, mkNatLit i, name, hn, nx, hnx, dv, k, kr, hk]
  else
    let x ← p.done (← asFields p.result p.fields xs)
    return mkAppN (mkConst ``Internal.closeLaw) #[a, p.names, p.skip, p.result, o, mkNatLit i, x]

/-- The proof that the rest of the reader from the text, from the field `i` on, gives the defaults where every field is absent. -/
partial def absentFrom (p : Plan) (o a : Expr) (start i : Nat) (xs : Array Expr) : MetaM Expr := do
  if h : i < p.fields.size then
    if i > start then if (← p.textPart? i).isSome then return ← p.absentFrom o a i i xs
    let (f, t) := p.fields[i]
    let (_, r, dv) ← p.fieldParts f t xs
    let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, ← mkAppM ``Array.size #[p.names]])
    let lam (g : Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclD f.name.eraseMacroScopes t fun x => do mkLambdaFVars #[x] (← g x)
    let k ← lam fun x => p.textFrom o a start (i + 1) (xs.push x)
    let dk ← lam fun x => p.defaultsFrom (i + 1) (xs.push x)
    let hk ← lam fun x => p.absentFrom o a start (i + 1) (xs.push x)
    return mkAppN (mkConst ``Internal.fieldAbsent)
      #[a, p.names, p.skip, ← p.readType t, p.result, o, mkNatLit i, hi, ← p.nextName (i + 1), r, dv, k, dk, hk]
  else return mkAppN (mkConst ``Internal.closeAbsent) #[p.names, p.result, ← p.done (← asFields p.result p.fields xs)]

/-- A function of the options and the text. -/
def withText (k : Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `o (mkConst ``ReadOptions) fun o => withLocalDeclD `a (mkConst ``ByteArray) fun a => do
    mkLambdaFVars #[o, a] (← k o a)

/-- The proof that the rest of the reader from the text, from the field `i` on, reads in a window as in the text (`LocalC`). A
part is unfolded, as in `lawFrom`. -/
partial def localFrom (p : Plan) (start i : Nat) (xs : Array Expr) : MetaM Expr := do
  if h : i < p.fields.size then
    if i > start then if (← p.textPart? i).isSome then return ← p.localFrom i i xs
    let (f, t) := p.fields[i]
    let (inst, r, dv) ← p.fieldParts f t xs
    let lam (g : Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclD f.name.eraseMacroScopes t fun x => do mkLambdaFVars #[x] (← g x)
    let k ← Plan.withText fun o a => lam fun x => p.textFrom o a start (i + 1) (xs.push x)
    let hk ← lam fun x => p.localFrom start (i + 1) (xs.push x)
    let hr ← mkAppOptM ``Internal.FromText.loc #[some t, none, some (mkAppN (mkConst ``FromJson.fromText [Level.zero]) #[t,
        inst])]
    let hn ← mkDecideProof (← mkAppM ``LT.lt #[← mkAppM ``Array.size #[p.names], mkNatLit 4294967296])
    return mkAppN (mkConst ``Internal.fieldText_local)
      #[t, p.result, p.names, p.skip, mkNatLit i, ← p.nextName (i + 1), r, dv, k, hn, hr, hk]
  else return mkAppN (mkConst ``Internal.closeText_local) #[p.result, p.names, ← p.done xs]

end Plan

/-- The reader from the text of the type `T` whose plan is `p`, and the proof of its law: of an object with the fields of `p`. -/
def Plan.objectReader (p : Plan) : MetaM Expr := do
  let body ← Plan.withText fun o a => p.textFrom o a 0 0 #[]
  return mkAppN (mkConst ``Internal.objectText) #[p.result, p.names, p.skip, ← p.nextName 0, ← p.defaultsFrom 0 #[], body]

/-- The proof that the reader from the text of the plan `p` reads in a window as in the text. -/
def Plan.objectLocal (p : Plan) : MetaM Expr := do
  let body ← Plan.withText fun o a => p.textFrom o a 0 0 #[]
  return mkAppN (mkConst ``Internal.objectText_local)
    #[p.result, p.names, p.skip, ← p.nextName 0, ← p.defaultsFrom 0 #[], body, ← p.localFrom 0 0 #[]]

def Plan.objectLaw (p : Plan) : MetaM Expr := do
  let body ← Plan.withText fun o a => p.textFrom o a 0 0 #[]
  let hb ← Plan.withText fun o a => p.lawFrom o a 0 0 #[]
  let kind ← mkArrow (mkConst ``String) (mkConst ``DecodeError.Kind)
  let hu := if p.strict then mkAppN (mkConst ``Internal.skipsNone) #[kind, p.unknown]
    else mkApp (mkConst ``Internal.ignoresUnknown) kind
  let hd ← Plan.withText fun o a => p.absentFrom o a 0 0 #[]
  let inOrder := mkAppN (mkConst ``Internal.objectLaw)
    #[p.names, p.skip, p.result, p.unknown, body, ← p.readFrom 0 0 #[], hb, hu, ← p.nextName 0, ← p.nameProof 0,
      ← p.defaultsFrom 0 #[], hd]
  return inOrder

/-- The reader from the text of the inductive type `result` that is not a structure (`Internal.variantText`), and the proof of its law
(`Internal.variantLaw`) against the reader from the index, which `mkReader` makes. A constructor whose arguments have names is read as
a structure is; one with a single argument by the reader of its type; one with several arguments without names gives up. -/
def variantParts (fn : Name) (cut : Bool) (result : Expr) : MetaM (Expr × Expr × Expr) := do
  let .const T us := result.getAppFn | throwError "not an inductive type{indentExpr result}"
  let strict ← isStrict T
  let (plain, tagged) := split (← constructors result)
  let all := plain ++ tagged
  let ctorValue (c : Ctor) := mkAppN (Lean.mkConst c.name us) result.getAppArgs
  let nat := Lean.mkConst ``Nat
  let plainNames ← strings (plain.map (·.json))
  let taggedNames ← strings (tagged.map (·.json))
  let pk ← mkArrayLit result (plain.map ctorValue).toList
  let part? (c : Name) (i : Nat) : MetaM (Option Name) := do
    if !cut || i = 0 || i % partSize != 0 then return none
    resolved? (← partName fn c i)
  -- the rest of the reader from the index, after `variant`, as `mkReader` has it
  let rest ← withLocalDeclD `i nat fun i => withLocalDecl `d .implicit (Lean.mkConst ``Doc) fun d => do
    let node := mkApp (Lean.mkConst ``Doc.Node) d
    withLocalDeclD `m node fun m => do
      let last ← readCtor d m result strict all.back! part?
      let body ← (Array.range (all.size - 1)).foldrM (init := last) fun j e => do
        mkAppM ``ite #[← mkEq i (mkNatLit j), ← readCtor d m result strict all[j]! part?, e]
      mkLambdaFVars #[i, d, m] body
  -- the readers of the constructors with arguments, and their laws
  let mut readers := #[]
  let mut laws : Array (Option Expr) := #[]
  let mut locals : Array Expr := #[]
  let plainSize ← mkAppM ``Array.size #[plainNames]
  for c in tagged do
    if let some fs := c.fields? then
      let p ← mkCtorPlan fn cut result c fs
      readers := readers.push (← p.objectReader)
      laws := laws.push (some (← p.objectLaw))
      locals := locals.push (← p.objectLocal)
    else if h : c.types.size = 1 then
      let t := c.types[0]
      let inst ← synthInstance (← mkAppM ``FromJson #[t])
      let g ← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (mkApp (ctorValue c) x)
      let r ← mkAppOptM ``Internal.FromText.text #[some t, none, some (mkAppN (Lean.mkConst ``FromJson.fromText [Level.zero]) #[t, inst])]
      readers := readers.push (← mkAppOptM ``Internal.TextReader.map #[t, result, g, r])
      laws := laws.push (some (← mkAppOptM ``Internal.argLaw #[t, result, inst, g]))
      let hr ← mkAppOptM ``Internal.FromText.loc #[some t, none, some (mkAppN (Lean.mkConst ``FromJson.fromText
          [Level.zero]) #[t, inst])]
      locals := locals.push (← mkAppOptM ``Internal.map_local #[t, result, r, hr, g])
    else
      readers := readers.push (← mkAppOptM ``Internal.giveUp #[result])
      laws := laws.push none
      locals := locals.push (← mkAppOptM ``Internal.giveUp_local #[result])
  let read ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (mkApp rest (← mkAppM ``HAdd.hAdd #[plainSize, k]))
  let n ← mkAppM ``Array.size #[taggedNames]
  let mut hb ← mkAppOptM ``Internal.noCaseLaw #[result, n, read]
  let mut bodyE ← mkAppOptM ``Internal.noCase #[result]
  let mut hl ← mkAppOptM ``Internal.noCase_local #[result]
  for j' in (Array.range tagged.size).reverse do
    let f := readers[j']!
    hl ← mkAppOptM ``Internal.caseText_local #[result, mkNatLit j', f, bodyE, locals[j']!, hl]
    let hf ← match laws[j']! with
      | some l => pure l
      | none => mkAppOptM ``Internal.giveUpLaw #[result, (read.beta #[mkNatLit j'])]
    hb ← mkAppOptM ``Internal.caseLaw #[result, n, read, mkNatLit j', f, bodyE, hf, hb]
    bodyE ← mkAppOptM ``Internal.caseText #[result, mkNatLit j', f, bodyE]
  let text ← mkAppOptM ``Internal.variantText #[result, plainNames, taggedNames, pk, bodyE]
  let loc ← mkAppOptM ``Internal.variantText_local #[result, plainNames, taggedNames, pk, bodyE, hl]
  -- the constructors without arguments, one by one
  let P ← withLocalDeclD `k nat fun k => do
    let lt ← mkAppM ``LT.lt #[k, ← mkAppM ``Array.size #[pk]]
    withLocalDeclD `hk lt fun hk => withLocalDecl `d .implicit (Lean.mkConst ``Doc) fun d =>
      withLocalDeclD `m (mkApp (Lean.mkConst ``Doc.Node) d) fun m => do
        let lhs := mkAppN rest #[k, d, m]
        let rhs := mkAppN (Lean.mkConst ``Doc.Decode.done) #[d, result, ← mkAppM ``Array.getInternal #[pk, k, hk]]
        mkLambdaFVars #[k] (← mkForallFVars #[hk, d, m] (← mkEq lhs rhs))
  let mut hp ← mkAppOptM ``Internal.below_zero #[P]
  for j in [0:plain.size] do
    let step ← withLocalDeclD `hk (← mkAppM ``LT.lt #[mkNatLit j, ← mkAppM ``Array.size #[pk]]) fun hk =>
      withLocalDecl `d .implicit (Lean.mkConst ``Doc) fun d => withLocalDeclD `m (mkApp (Lean.mkConst ``Doc.Node) d) fun m => do
        mkLambdaFVars #[hk, d, m] (← mkEqRefl (mkAppN rest #[mkNatLit j, d, m]))
    hp ← mkAppOptM ``Internal.below_succ #[P, mkNatLit j, hp, step]
  let hp' ← withLocalDeclD `k nat fun k => do
    withLocalDeclD `hk (← mkAppM ``LT.lt #[k, ← mkAppM ``Array.size #[pk]]) fun hk =>
      mkLambdaFVars #[k, hk] (mkAppN hp #[k, hk, hk])
  let hps ← mkEqRefl (mkNatLit plain.size)
  let law ← mkAppOptM ``Internal.variantLaw #[result, plainNames, taggedNames, pk, bodyE, rest, hps, hp', hb]
  return (text, law, loc)

/-- The reader from the text, see `JsonLib.Internal.FromFields`, for the structure of the reader `f` from the index. `cut`: in parts,
as `f` is. `from c i o a`: the part that reads the fields of the constructor `c` from `i` on, of the type
`jsonRest% (Internal.Cont _) c i`. -/
syntax (name := jsonText) "jsonText% " ident (&" cut")? (" from " ident num ident ident)? : term

@[term_elab jsonText] def elabJsonText : TermElab := fun stx expected? => do
  let some expected := expected? | throwError "the type must be known"
  let expected ← instantiateMVars expected
  let fn := stx[1].getId
  let cut := !stx[2].isNone
  let start := stx[3]
  if start.isNone then
    let_expr Internal.TextReader α := expected | throwError "not the type of a reader from the text{indentExpr expected}"
    let α ← whnfR α
    let .const T _ := α.getAppFn | throwError "not an inductive type{indentExpr α}"
    if isStructure (← getEnv) T then return ← (← mkPlan fn cut α).objectReader
    return (← variantParts fn cut α).1
  let i := start[2].isNatLit?.get!
  let o ← elabTerm start[3] (mkConst ``ReadOptions)
  let a ← elabTerm start[4] (mkConst ``ByteArray)
  forallBoundedTelescope expected i fun xs e => do
    let_expr Internal.Cont α := e | throwError "not the type of a part of a reader from the text{indentExpr e}"
    let p ← mkPlanOf fn true (← whnfR α) start[1].getId
    mkLambdaFVars xs (← p.textFrom o a i i xs)

/-- The proof of the law of the reader from the text against the reader `f` from the index. `cut`: in parts, as `f` is. -/
syntax (name := jsonTextLaw) "jsonTextLaw% " ident (&" cut")? : term

@[term_elab jsonTextLaw] def elabJsonTextLaw : TermElab := fun stx expected? => do
  let some expected := expected? | throwError "the type must be known"
  let expected ← instantiateMVars expected
  let_expr Internal.TextLaw α _ _ := expected | throwError "not a law of a reader from the text{indentExpr expected}"
  let α ← whnfR α
  let .const T _ := α.getAppFn | throwError "not an inductive type{indentExpr α}"
  if isStructure (← getEnv) T then return ← (← mkPlan stx[1].getId (!stx[2].isNone) α).objectLaw
  return (← variantParts stx[1].getId (!stx[2].isNone) α).2.1

/-- The proof that the reader from the text of `f` reads in a window as in the text. `cut`: in parts, as `f` is. -/
syntax (name := jsonTextLocal) "jsonTextLocal% " ident (&" cut")? : term

@[term_elab jsonTextLocal] def elabJsonTextLocal : TermElab := fun stx expected? => do
  let some expected := expected? | throwError "the type must be known"
  let expected ← instantiateMVars expected
  let_expr Internal.Local α _ := expected | throwError "not the locality of a reader from the text{indentExpr expected}"
  let α ← whnfR α
  let .const T _ := α.getAppFn | throwError "not an inductive type{indentExpr α}"
  if isStructure (← getEnv) T then return ← (← mkPlan stx[1].getId (!stx[2].isNone) α).objectLocal
  return (← variantParts stx[1].getId (!stx[2].isNone) α).2.2


/-! ## The handler -/

def checkInductive (T : Name) : MetaM InductiveVal := do
  let info ← getConstInfoInduct T
  if info.all.length > 1 then throwError "cannot derive for `{T}`: it is defined by mutual recursion"
  if info.numIndices > 0 then throwError "cannot derive for `{T}`: it is a family of types"
  return info

/-- A definition or theorem about the parts of such a type has to be private too. -/
def hasPrivatePart (env : Environment) (info : InductiveVal) : Bool :=
  let T := info.name
  info.ctors.any isPrivateName || (isStructure env T &&
    (getStructureFieldsFlattened env T (includeSubobjectFields := false)).any fun f =>
      (findField? env T f).any fun S => ((getProjFnForField? env S f).any isPrivateName))

/-- The definitions and the instance: the reader from the index; the reader from the text and its law; the instance with both, and
the instance with the first only. `cut`: with separate functions for the parts of a reader of many fields. -/
def mkFromJson (T : Name) (cut : Bool) : TermElabM (Array Command × Array Command × Command × Command) := do
  let info ← checkInductive T
  forallTelescope info.type fun ps _ =>
    checkOptionDefaults (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)
  let ctx ← mkContext ``FromJson "read" T
  let header ← mkHeader ``FromJson 0 info
  let fn := mkIdent ctx.auxFunNames[0]!
  let recursive ← isRecursive T
  let hidden := hasPrivatePart (← getEnv) info
  let sizes ← if !cut then pure #[] else forallTelescope info.type fun ps _ =>
    return (← fieldTypes (mkAppN (Lean.mkConst T (info.levelParams.map mkLevelParam)) ps)).map fun (c, types) => (c, types.size)
  let self ← if recursive then pure #[← `(bracketedBinder| [FromJson $header.targetType])] else pure #[]
  let parts ← sizes.flatMapM fun (c, size) =>
    -- the last part first, as each calls the next one
    (Array.range ((size - 1) / partSize)).reverse.mapM fun j => do
      let i := (j + 1) * partSize
      let name := mkIdent (← partName fn.getId c i)
      let bs := header.binders ++ self ++ #[← `(bracketedBinder| {d : Doc}), ← `(bracketedBinder| (n : Doc.Node d)),
        ← `(bracketedBinder| (s : Array Nat))]
      let type ← `(jsonRest% (Doc.Decode d $header.targetType) $(mkIdent c) $(quote i))
      let body ← `(jsonReader% n in $fn from $(mkIdent c) $(quote i) s)
      if hidden then `(private def $name:ident $bs:bracketedBinder* : $type := $body)
      else `(def $name:ident $bs:bracketedBinder* : $type := $body)
  let textOk := !recursive
  let textFn := mkIdent (fn.getId ++ `text)
  let lawFn := mkIdent (fn.getId ++ `text_law)
  let localFn := mkIdent (fn.getId ++ `text_local)
  let textParts ← if !textOk then pure #[] else sizes.flatMapM fun (c, size) =>
    (Array.range ((size - 1) / partSize)).reverse.mapM fun j => do
      let i := (j + 1) * partSize
      let name := mkIdent (← textPartName fn.getId c i)
      let bs := header.binders ++ #[← `(bracketedBinder| (o : ReadOptions)), ← `(bracketedBinder| (a : ByteArray))]
      let type ← `(jsonRest% (Internal.Cont $header.targetType) $(mkIdent c) $(quote i))
      let body ← `(jsonText% $fn cut from $(mkIdent c) $(quote i) o a)
      if hidden then `(private def $name:ident $bs:bracketedBinder* : $type := $body)
      else `(def $name:ident $bs:bracketedBinder* : $type := $body)
  let textDefs ← if !textOk then pure #[] else do
    -- Public, as the reader from the index is, even for a type with private parts: the instance, whose value is exposed, names
    -- them. Their bodies are not exposed, so they may use the private parts.
    let lawType ← `(Internal.TextLaw (α := $header.targetType) (fun {d : Doc} (n : Doc.Node d) => $fn:ident n) $textFn:ident)
    let (text, law, loc) ← if cut then pure (← `(jsonText% $fn cut), ← `(jsonTextLaw% $fn cut), ← `(jsonTextLocal% $fn cut))
      else pure (← `(jsonText% $fn), ← `(jsonTextLaw% $fn), ← `(jsonTextLocal% $fn))
    pure #[← `(def $textFn:ident $header.binders:bracketedBinder* : Internal.TextReader $header.targetType := $text),
      ← `(theorem $lawFn:ident $header.binders:bracketedBinder* : $lawType := $law),
      ← `(theorem $localFn:ident $header.binders:bracketedBinder* : Internal.Local (α := $header.targetType)
          $textFn:ident := $loc)]
  let body ← if cut then `(jsonReader% n in $fn) else `(jsonReader% n)
  let def_ ← if recursive then
    `(def $fn:ident $header.binders:bracketedBinder* {d : Doc} (n : Doc.Node d) : Doc.Decode d $header.targetType :=
        letI : FromJson $header.targetType := Doc.Decode.inside n fun m h => $fn:ident m
        $body
      termination_by Internal.Doc.Node.rest n
      decreasing_by all_goals exact h)
  else
    `(def $fn:ident $header.binders:bracketedBinder* {d : Doc} (n : Doc.Node d) : Doc.Decode d $header.targetType :=
        $body)
  let plain ← `(instance $(mkIdent ctx.instName):ident $header.binders:bracketedBinder* : FromJson $header.targetType where
      read := $fn:ident)
  let inst ← if textOk then
      `(instance $(mkIdent ctx.instName):ident $header.binders:bracketedBinder* : FromJson $header.targetType where
        read := $fn:ident
        fromText := ⟨$textFn:ident, $lawFn:ident, $localFn:ident⟩)
    else pure plain
  return (parts ++ #[def_], textParts ++ textDefs, inst, plain)

/-- The number of errors in this command so far. -/
def errorCount : CommandElabM Nat :=
  return (← get).messages.reportedPlusUnreported.foldl (fun n m => if m.severity matches .error then n + 1 else n) 0

/-- Report an exception, so that the other types and classes of the command are still derived. -/
def reporting (act : CommandElabM Unit) : CommandElabM Unit := do
  try act catch e => if e.isInterrupt then throw e else logException e

def fromJsonHandler (names : Array Name) : CommandElabM Bool := do
  unless ← names.allM isInductive do return false
  withoutExposeFromCtorsAll names do
    for T in names do
      -- The reader from the text only where the reader from the index has no error, which it would repeat.
      let define (cut : Bool) : CommandElabM Unit := do
        let (read, text, inst, plain) ← liftTermElabM (withoutExporting (mkFromJson T cut))
        let errors ← errorCount
        read.forM elabCommand
        if (← errorCount) == errors then
          text.forM elabCommand
          elabCommand inst
        else elabCommand plain
      let start ← get
      let errors ← errorCount
      -- Not `async`, since errors of the compiler would come after they are counted.
      let done ← try
          withScope (fun s => { s with opts := Elab.async.set s.opts false }) (define true)
          pure ((← errorCount) == errors)
        catch e => if e.isInterrupt then throw e else pure false
      -- With an error it is done again in one function, which gives the messages of that function only.
      unless done do
        set start
        reporting (withScope (fun s => { s with opts := Elab.async.set s.opts false }) (define false))
  return true

initialize registerDerivingHandler ``FromJson fromJsonHandler

end JsonLib.Deriving
