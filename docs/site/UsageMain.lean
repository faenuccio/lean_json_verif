import UsageGuide

open Lean Verso Doc Verso.Genre Manual

partial def guideTheorems : Block Manual → Array Name
  | .para _ | .code _ => #[]
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap guideTheorems)
  | .dl items => items.flatMap (·.desc.flatMap guideTheorems)
  | .blockquote blocks | .concat blocks => blocks.flatMap guideTheorems
  | .other block children =>
    let names := if block.name == ``GuaranteesBlocks.guaranteeEntry then
        match fromJson? (α := Name) block.data with
        | .ok name => #[name]
        | .error _ => #[`«unreadable guide theorem entry»]
      else #[]
    names ++ children.flatMap guideTheorems

partial def guideTheoremsIn (part : Part Manual) : Array Name :=
  part.content.flatMap guideTheorems ++ part.subParts.flatMap guideTheoremsIn

def apiLinks (path : System.FilePath) : IO (Std.HashMap String String) := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let .ok (.obj decls) := data.getObjVal? "declarations"
    | throw (IO.userError s!"{path}: no declarations")
  return decls.foldl (init := {}) fun links name entry =>
    match entry.getObjValAs? String "docLink" with
    | .ok link => links.insert name ("../api/" ++ ((link.dropPrefix? "./").map (·.toString)).getD link)
    | .error _ => links

def main (args : List String) : IO UInt32 := do
  let (api, options) ← match args with
    | "--api-data" :: path :: options => pure (← apiLinks path, options)
    | _ => pure ({}, args)
  let page := %doc UsageGuide
  let comparator ← IO.FS.readFile "../../json_lib_verif/comparator.json"
  let expected ← IO.ofExcept do
    return (← (← Json.parse comparator).getObjValAs? (Array String) "theorem_names").map (·.toName)
  let placed := guideTheoremsIn page
  let missing := expected.filter (!placed.contains ·)
  let unexpected := placed.filter (!expected.contains ·)
  let repeated := placed.toList.eraseDups.filter (fun name => placed.toList.count name > 1)
  unless missing.isEmpty && unexpected.isEmpty && repeated.isEmpty do
    throw (IO.userError s!"Guide theorem coverage: missing {missing.toList}, unexpected {unexpected.toList}, repeated {repeated}")
  IO.println s!"The guide shows all {placed.size} comparator theorems, each once."
  manualMain page (options := options) (config := {
    htmlDepth := 1
    emitTeX := false
    linkTargets := fun state remotes =>
      let localTargets := state.localTargets
      -- Hover cards resolve these links against the guide's HTML base URL.
      let relative (links : Array Verso.Code.CodeLink) := links.map fun link =>
        { link with href := (link.href.dropPrefix? "/").map (·.toString) |>.getD link.href }
      let guideTargets := { localTargets with
        const := fun name ctxt => relative (localTargets.const name ctxt)
        option := fun name ctxt => relative (localTargets.option name ctxt)
        keyword := fun name ctxt => relative (localTargets.keyword name ctxt) }
      guideTargets ++ remotes.remoteTargets ++ {
        const := fun name _ => match api[name.toString]? with
          | some href => #[{ shortDescription := "API", description := s!"{name} in the API reference", href }]
          | none => #[]
      }
  })
