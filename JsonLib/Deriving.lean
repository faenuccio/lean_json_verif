/-
Copyright (c) 2020 Sebastian Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Dany Fabian
-/
module

public import JsonLib.FromToJson
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util

/-!
# Deriving handlers for `JsonLib.ToJson` and `JsonLib.FromJson`

Adapted from Lean core's `Lean/Elab/Deriving/FromToJson.lean`. Deriving handlers dispatch on the
full name of the class, so these handlers coexist with core's: `deriving ToJson` inside
`open JsonLib` derives `JsonLib.ToJson`; with both `Lean` and `JsonLib` open, write
`deriving JsonLib.ToJson`. Every name used in the generated code is fully qualified, so that the
derived instances do not depend on what the user has opened.
-/

public meta section

namespace JsonLib.Elab.Deriving.FromToJson
open Lean Lean.Elab Lean.Elab.Command Lean.Elab.Deriving
open Lean.Parser.Term
open Lean.Meta

def mkToJsonHeader (indVal : InductiveVal) : TermElabM Header := do
  mkHeader ``JsonLib.ToJson 1 indVal

def mkFromJsonHeader (indVal : InductiveVal) : TermElabM Header := do
  let header ← mkHeader ``JsonLib.FromJson 0 indVal
  let jsonArg ← `(bracketedBinderF|(json : JsonLib.Json))
  return {header with
    binders := header.binders.push jsonArg}

def mkJsonField (n : Name) : CoreM (Bool × Term) := do
  let .str .anonymous s := n | throwError "invalid json field name {n}"
  let s₁ := s.dropEndWhile (· == '?') |>.copy
  return (s != s₁, Syntax.mkStrLit s₁)

def mkToJsonBodyForStruct (header : Header) (indName : Name) : TermElabM Term := do
  let fields := getStructureFieldsFlattened (← getEnv) indName (includeSubobjectFields := false)
  let fields ← fields.mapM fun field => do
    let (isOptField, nm) ← mkJsonField field
    let target := mkIdent header.targetNames[0]!
    if isOptField then ``(JsonLib.Json.opt $nm $target.$(mkIdent field))
    else ``([($nm, JsonLib.toJson ($target).$(mkIdent field))])
  `(JsonLib.Json.mkObj <| List.flatten [$fields,*])

def mkToJsonBodyForInduct (ctx : Deriving.Context) (header : Header) (indName : Name) : TermElabM Term := do
  let indVal ← getConstInfoInduct indName
  let toJsonFuncId := mkIdent ctx.auxFunNames[0]!
  -- Return syntax to JSONify `id`, either via `ToJson` or recursively
  -- if `id`'s type is the type we're deriving for.
  let mkToJson (id : Ident) (type : Expr) : TermElabM Term := do
        if type.isAppOf indVal.name then `($toJsonFuncId:ident $id:ident)
        else ``(JsonLib.toJson $id:ident)
  let discrs ← mkDiscrs header indVal
  let alts ← mkAlts indVal fun ctor args userNames => do
    let ctorStr := ctor.name.eraseMacroScopes.getString!
    match args, userNames with
    | #[], _ => ``(JsonLib.toJson $(quote ctorStr))
    | #[(x, t)], none => ``(JsonLib.Json.mkObj [($(quote ctorStr), $(← mkToJson x t))])
    | xs, none =>
      let xs ← xs.mapM fun (x, t) => mkToJson x t
      ``(JsonLib.Json.mkObj [($(quote ctorStr), JsonLib.Json.arr #[$[$xs:term],*])])
    | xs, some userNames =>
      let xs ← xs.mapIdxM fun idx (x, t) => do
        `(($(quote userNames[idx]!.eraseMacroScopes.getString!), $(← mkToJson x t)))
      ``(JsonLib.Json.mkObj [($(quote ctorStr), JsonLib.Json.mkObj [$[$xs:term],*])])
  `(match $[$discrs],* with $alts:matchAlt*)

where
  mkAlts
    (indVal : InductiveVal)
    (rhs : ConstructorVal → Array (Ident × Expr) → Option (Array Name) → TermElabM Term): TermElabM (Array (TSyntax ``matchAlt)) := do
      let mut alts := #[]
      for ctorName in indVal.ctors do
        let ctorInfo ← getConstInfoCtor ctorName
        let alt ← forallTelescopeReducing ctorInfo.type fun xs _ => do
          let mut patterns := #[]
          -- add `_` pattern for indices
          for _ in *...indVal.numIndices do
            patterns := patterns.push (← `(_))
          let mut ctorArgs := #[]
          -- add `_` for inductive parameters, they are inaccessible
          for _ in *...indVal.numParams do
            ctorArgs := ctorArgs.push (← `(_))
          -- bound constructor arguments and their types
          let mut binders := #[]
          let mut userNames := #[]
          for i in *...ctorInfo.numFields do
            let x := xs[indVal.numParams + i]!
            let localDecl ← x.fvarId!.getDecl
            if !localDecl.userName.hasMacroScopes then
              userNames := userNames.push localDecl.userName
            let a := mkIdent (← mkFreshUserName `a)
            binders := binders.push (a, localDecl.type)
            ctorArgs := ctorArgs.push a
          patterns := patterns.push (← `(@$(mkIdent ctorInfo.name):ident $ctorArgs:term*))
          let rhs ← rhs ctorInfo binders (if userNames.size == binders.size then some userNames else none)
          `(matchAltExpr| | $[$patterns:term],* => $rhs:term)
        alts := alts.push alt
      return alts

def mkFromJsonBodyForStruct (indName : Name) : TermElabM Term := do
  let fields := getStructureFieldsFlattened (← getEnv) indName (includeSubobjectFields := false)
  let getters ← fields.mapM (fun field => do
    let getter ← `(JsonLib.Json.getObjValAs? json _ $(Prod.snd <| ← mkJsonField field))
    let getter ← `(doElem| Except.mapError (fun s => (toString $(quote (privateToUserName indName))) ++ "." ++ (toString $(quote field)) ++ ": " ++ s) <| $getter)
    return getter
  )
  let fields := fields.map mkIdent
  `(do
    $[let $fields:ident ← $getters]*
    return { $[$fields:ident := $(id fields)],* })

def mkFromJsonBodyForInduct (ctx : Deriving.Context) (indName : Name) : TermElabM Term := do
  let indVal ← getConstInfoInduct indName
  let (ctors, alts) := (← mkAlts indVal).unzip
  `(match JsonLib.Json.getTag? json with
    | some tag => match tag with
      $[| $(ctors.map Syntax.mkStrLit) => $(alts)]*
      | _ => Except.error "no inductive constructor matched"
    | none => Except.error "no inductive tag found")
where
  mkAlts (indVal : InductiveVal) : TermElabM (Array (String × Term)) := do
  let mut alts := #[]
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let ctorStr := ctorName.eraseMacroScopes.getString!
    let alt ← do forallTelescopeReducing ctorInfo.type fun xs _ => do
        let mut binders   := #[]
        let mut userNames := #[]
        for i in *...ctorInfo.numFields do
          let x := xs[indVal.numParams + i]!
          let localDecl ← x.fvarId!.getDecl
          if !localDecl.userName.hasMacroScopes then
            userNames := userNames.push localDecl.userName
          let a := mkIdent (← mkFreshUserName `a)
          binders := binders.push (a, localDecl.type)
        let fromJsonFuncId := mkIdent ctx.auxFunNames[0]!
        -- Return syntax to parse `id`, either via `FromJson` or recursively
        -- if `id`'s type is the type we're deriving for.
        let mkFromJson (idx : Nat) (type : Expr) : TermElabM (TSyntax ``doExpr) :=
          if type.isAppOf indVal.name then `(Lean.Parser.Term.doExpr| $fromJsonFuncId:ident jsons[$(quote idx)]!)
          else `(Lean.Parser.Term.doExpr| JsonLib.fromJson? jsons[$(quote idx)]!)
        let identNames := binders.map Prod.fst
        let fromJsons ← binders.mapIdxM fun idx (_, type) => mkFromJson idx type
        let userNamesOpt ← if binders.size == userNames.size then
          ``(some #[$[$(userNames.map quote)],*])
        else
          ``(none)
        let stx ←
          if ctorInfo.numFields == 0 then
            `(return $(mkIdent ctorName):ident $identNames*)
          else
            `((JsonLib.Json.parseCtorFields json $(quote ctorStr) $(quote ctorInfo.numFields) $(quote userNamesOpt)).bind
              (fun jsons => do
                $[let $identNames:ident ← $fromJsons:doExpr]*
                return $(mkIdent ctorName):ident $identNames*))
        pure ((ctorStr, stx), ctorInfo.numFields)
      alts := alts.push alt
  -- the smaller cases, especially the ones without fields are likely faster
  let alts' := alts.qsort (fun (_, x) (_, y) => x < y)
  return alts'.map Prod.fst

def mkToJsonBody (ctx : Deriving.Context) (header : Header) (e : Expr): TermElabM Term := do
  let indName := e.getAppFn.constName!
  if isStructure (← getEnv) indName then
    mkToJsonBodyForStruct header indName
  else
    mkToJsonBodyForInduct ctx header indName

def mkToJsonAuxFunction (ctx : Deriving.Context) (i : Nat) : TermElabM Command := do
  let auxFunName := ctx.auxFunNames[i]!
  let header     ←  mkToJsonHeader ctx.typeInfos[i]!
  let binders    := header.binders
  Term.elabBinders binders fun _ => do
  let type       ← Term.elabTerm header.targetType none
  let mut body   ← mkToJsonBody ctx header type
  if ctx.usePartial then
    let letDecls ← mkLocalInstanceLetDecls ctx ``JsonLib.ToJson header.argNames
    body ← mkLet letDecls body
    `(partial def $(mkIdent auxFunName):ident $binders:bracketedBinder* : JsonLib.Json := $body:term)
  else
    `(def $(mkIdent auxFunName):ident $binders:bracketedBinder* : JsonLib.Json := $body:term)

def mkFromJsonBody (ctx : Deriving.Context) (e : Expr) : TermElabM Term := do
  let indName := e.getAppFn.constName!
  if isStructure (← getEnv) indName then
    mkFromJsonBodyForStruct indName
  else
    mkFromJsonBodyForInduct ctx indName

def mkFromJsonAuxFunction (ctx : Deriving.Context) (i : Nat) : TermElabM Command := do
  let auxFunName := ctx.auxFunNames[i]!
  let indval     := ctx.typeInfos[i]!
  let header     ←  mkFromJsonHeader indval --TODO fix header info
  let binders    := header.binders
  Term.elabBinders binders fun _ => do
  let type ← Term.elabTerm header.targetType none
  let mut body ← mkFromJsonBody ctx type
  if ctx.usePartial || indval.isRec then
    let letDecls ← mkLocalInstanceLetDecls ctx ``JsonLib.FromJson header.argNames
    body ← mkLet letDecls body
    `(partial def $(mkIdent auxFunName):ident $binders:bracketedBinder* : Except String $(← mkInductiveApp ctx.typeInfos[i]! header.argNames) := $body:term)
  else
    `(def $(mkIdent auxFunName):ident $binders:bracketedBinder* : Except String $(← mkInductiveApp ctx.typeInfos[i]! header.argNames) := $body:term)


def mkToJsonMutualBlock (ctx : Deriving.Context) : TermElabM Command := do
  let mut auxDefs := #[]
  for i in *...ctx.typeInfos.size do
    auxDefs := auxDefs.push (← mkToJsonAuxFunction ctx i)
  `(mutual
     $auxDefs:command*
    end)

def mkFromJsonMutualBlock (ctx : Deriving.Context) : TermElabM Command := do
  let mut auxDefs := #[]
  for i in *...ctx.typeInfos.size do
    auxDefs := auxDefs.push (← mkFromJsonAuxFunction ctx i)
  `(mutual
     $auxDefs:command*
    end)

private def mkToJsonInstance (declName : Name) : TermElabM (Array Command) := do
  let ctx ← mkContext ``JsonLib.ToJson "toJson" declName
  let cmds := #[← mkToJsonMutualBlock ctx] ++ (← mkInstanceCmds ctx ``JsonLib.ToJson #[declName])
  trace[Elab.Deriving.jsonLibToJson] "\n{cmds}"
  return cmds

private def mkFromJsonInstance (declName : Name) : TermElabM (Array Command) := do
  let ctx ← mkContext ``JsonLib.FromJson "fromJson" declName
  let cmds := #[← mkFromJsonMutualBlock ctx] ++ (← mkInstanceCmds ctx ``JsonLib.FromJson #[declName])
  trace[Elab.Deriving.jsonLibFromJson] "\n{cmds}"
  return cmds

def mkToJsonInstanceHandler (declNames : Array Name) : CommandElabM Bool := do
  if (← declNames.allM isInductive) && declNames.size > 0 then
    for declName in declNames do
      let cmds ← liftTermElabM <| mkToJsonInstance declName
      cmds.forM elabCommand
    return true
  else
    return false

def mkFromJsonInstanceHandler (declNames : Array Name) : CommandElabM Bool := do
  if (← declNames.allM isInductive) && declNames.size > 0 then
    for declName in declNames do
      let cmds ← liftTermElabM <| mkFromJsonInstance declName
      cmds.forM elabCommand
    return true
  else
    return false

initialize
  registerDerivingHandler ``JsonLib.ToJson mkToJsonInstanceHandler
  registerDerivingHandler ``JsonLib.FromJson mkFromJsonInstanceHandler

  registerTraceClass `Elab.Deriving.jsonLibToJson
  registerTraceClass `Elab.Deriving.jsonLibFromJson

end JsonLib.Elab.Deriving.FromToJson
