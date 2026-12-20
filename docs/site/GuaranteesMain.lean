/-
`lake exe guarantees-page COMPARATOR.json DECLARATION-DATA STYLE.css --output DIRECTORY`: writes the page of the guarantees
(`GuaranteesPage.lean`) into `DIRECTORY/html-multi`, as one page.

1. It fails, and writes nothing, if the page does not show exactly the theorems that `COMPARATOR.json` lists, each once.
2. Each name in the code is linked to its entry in the API reference of doc-gen4 (`../api/`), as `DECLARATION-DATA` (its
   search data, `declarations/declaration-data.bmp`) gives it. The name of a guarantee is linked first to its box on the
   page; its entry in the API reference, with the proof, is the second link.
3. `STYLE.css` is added to the page.
-/
import VersoManual
import GuaranteesPage

open Lean Verso Doc Verso.Genre Manual

/-- The names that the `{docstring}` blocks show, in order. -/
partial def shown : Block Manual → Array Name
  | .para _ | .code _ => #[]
  | .ul items | .ol _ items => items.flatMap (·.contents.flatMap shown)
  | .dl items => items.flatMap (·.desc.flatMap shown)
  | .blockquote bs | .concat bs => bs.flatMap shown
  | .other b bs =>
    let here := if b.name == ``Verso.Genre.Manual.Block.docstring then
        match fromJson? (α := Name × Block.Docstring.DeclType × Signature × Option String × Array Name) b.data with
        | .ok (name, _) => #[name]
        | .error _ => #[`«the data of a docstring block cannot be read»]
      else #[]
    here ++ bs.flatMap shown

partial def shownIn (p : Part Manual) : Array Name := p.content.flatMap shown ++ p.subParts.flatMap shownIn

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

/-- The link of each name in the search data of doc-gen4: `{"declarations":{"NAME":{"docLink":"./PAGE#NAME",...},...},...}`. -/
def apiLinks (path : System.FilePath) : IO (Std.HashMap String String) := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let some (.obj decls) := (data.getObjVal? "declarations").toOption | fail s!"{path}: no declarations"
  return decls.foldl (init := {}) fun m name entry =>
    match entry.getObjValAs? String "docLink" with
    | .ok link => m.insert name ("../api/" ++ ((link.dropPrefix? "./").map (·.toString) |>.getD link))
    | .error _ => m

def main (args : List String) : IO UInt32 := do
  let comparator :: declarationData :: style :: options := args
    | fail "Usage: guarantees-page COMPARATOR.json DECLARATION-DATA STYLE.css --output DIRECTORY"
  let page := %doc GuaranteesPage
  let text ← IO.FS.readFile comparator
  let listed ← IO.ofExcept do
    return (← (← Json.parse text).getObjValAs? (Array String) "theorem_names").map (·.toName)
  let names := shownIn page
  let sort (a : Array Name) := a.qsort (·.toString < ·.toString)
  if sort names != sort listed then
    let differing := (names.filter (!listed.contains ·)) ++ (listed.filter (!names.contains ·))
    let repeated := names.filter fun n => (names.filter (· == n)).size > 1
    fail s!"GuaranteesPage.lean shows {names.size} theorems; {comparator} lists {listed.size}; differing: {differing.toList}; shown more than once: {repeated.toList.eraseDups}"
  let links ← apiLinks declarationData
  let api : Code.LinkTargets Manual.TraverseContext := {
    const := fun name _ => match links[name.toString]? with
      | some href => #[{ shortDescription := "API", description := s!"{name} in the API reference", href }]
      | none => #[]
  }
  let css ← IO.FS.readFile style
  IO.println s!"{names.size} guarantees, as {comparator} lists them"
  manualMain page (options := options) (config := {
    htmlDepth := 0
    emitTeX := false
    extraCss := {⟨css⟩}
    linkTargets := fun state remotes =>
      let targets := state.localTargets ++ remotes.remoteTargets ++ api
      -- Verso writes a link on the page as `/#ID`, from the root of the site; the page is not there, so `#ID`.
      { targets with const := fun name ctxt => (targets.const name ctxt).map fun l =>
          { l with href := (l.href.dropPrefix? "/").map (·.toString) |>.getD l.href } }
  })
