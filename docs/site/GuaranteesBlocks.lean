/-
Verso block commands for the guide. They quote
`json_lib_verif/ChallengeLib.lean`, so its text is kept in one place:

* `{challengeProse "TITLE"}` shows the module doc of `ChallengeLib.lean` whose heading is `TITLE`, without the heading.
* The `guarantees` and `guaranteesFor` directives group `{guaranteeDetails NAME}` entries in the usage guide.
  The statement is read from the SubVerso highlight data, with `:= sorry` and its warning removed.

The build fails if the quoted material is missing or does not have the expected form.
Each comparator theorem has one entry in the guide. Use `{guaranteeRef NAME}[link text]` from other locations.
-/
import VersoManual
import SubVerso.Module

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre Manual
open SubVerso.Highlighting SubVerso.Module

namespace GuaranteesBlocks

/-- The module that the commands quote. -/
def challenge : Name := `ChallengeLib

/-- The highlighted source of `ChallengeLib.lean`, read once. -/
initialize highlightedItems : IO.Ref (Option (Array ModuleItem)) ← IO.mkRef none

def items : DocElabM (Array ModuleItem) := do
  if let some its ← highlightedItems.get then return its
  let path : System.FilePath := ".lake/build/highlighted/ChallengeLib.json"
  unless ← path.pathExists do throwError "{path} is missing: `lake build +ChallengeLib:highlighted` makes it"
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let its := (← IO.ofExcept (Module.fromJson? json)).items
  highlightedItems.set (some its)
  return its

/-- Whether a message is Lean's warning about `sorry`. -/
def aboutSorry (m : Highlighted.MessageContents Highlighted) : Bool :=
  let s := (toJson m).compress
  (s.splitOn "declaration uses").length > 1 && (s.splitOn "sorry").length > 1

/-- The tokens and texts of highlighted code, in order; the warnings about `sorry` are left out, and anything else fails. -/
partial def leaves : Highlighted → Except String (Array Highlighted)
  | .seq hs => hs.foldlM (fun acc h => return acc ++ (← leaves h)) #[]
  | .span info content =>
    if info.all fun (k, m) => k == .warning && aboutSorry m then leaves content
    else throw "a message other than the warning about `sorry`"
  | h@(.token _) | h@(.text _) => pure #[h]
  | .unparsed s => pure #[.text s]
  | .tactics .. => throw "a proof state"
  | .point .. => throw "a message"

def content : Highlighted → String
  | .token t => t.content
  | .text s | .unparsed s => s
  | _ => ""

/-- The last place in `a` where `p` holds. -/
def findLast? (a : Array Highlighted) (p : Highlighted → Bool) : Option Nat :=
  (List.range a.size).reverse.find? fun i => p a[i]!

def isSpace (h : Highlighted) : Bool := match h with
  | .text s => s.all Char.isWhitespace
  | _ => false

/-- The statement of the theorem `name` as written: the leaves after its docstring and before `:= sorry`. -/
def statement (name : Name) (code : Highlighted) : Except String Highlighted := do
  let ls ← leaves code
  let some d := ls.findIdx? fun h => match h with | .token ⟨.docComment, _⟩ => true | _ => false
    | throw "no docstring"
  let ls := (ls.extract (d + 1) ls.size).toList.dropWhile isSpace |>.toArray
  let some s := findLast? ls fun h => content h == "sorry" | throw "no `sorry`"
  let some e := findLast? (ls.extract 0 s) (!isSpace ·) | throw "nothing before `sorry`"
  unless content ls[e]! == ":=" && (ls.extract (s + 1) ls.size).all isSpace do throw "it does not end in `:= sorry`"
  let ls := ((ls.extract 0 e).toList.reverse.dropWhile isSpace).reverse.toArray
  unless content ls[0]! == "theorem" do throw "it does not begin with `theorem`"
  let short := name.componentsRev.head!.toString
  let mut renamed := 0
  let mut out := #[]
  for h in ls do
    match h with
    | .token ⟨k@(.const n ..), c⟩ =>
      if n == name && c == name.toString then
        renamed := renamed + 1
        out := out.push (Highlighted.token ⟨k, short⟩)
      else out := out.push h
    | _ => out := out.push h
  unless renamed == 1 do throw s!"its name stands {renamed} times"
  return .seq out

structure GuaranteeConfig where
  name : Ident × Name

instance : FromArgs GuaranteeConfig DocElabM := ⟨GuaranteeConfig.mk <$> .positional `name .documentableName⟩

structure ProseConfig where
  title : String

instance : FromArgs ProseConfig DocElabM := ⟨ProseConfig.mk <$> .positional `title .string⟩

def theoremProse (ref : Ident) (name : Name) : DocElabM (Array Term) := do
  let some docs ← findDocString? (← getEnv) name
    | throwErrorAt ref "{name} has no docstring"
  let some md := MD4Lean.parse docs
    | throwErrorAt ref "the docstring of {name} is not Markdown"
  md.blocks.mapM (blockFromMarkdownWithLean [name])

def theoremStatement (ref : Ident) (name : Name) : DocElabM Highlighted := do
  let some item := (← items).find? (·.defines.contains name)
    | throwErrorAt ref "{name} is not defined in {challenge}"
  match statement name item.code with
  | .ok hl => pure hl
  | .error e => throwErrorAt ref "the statement of {name} in {challenge}: {e}"

block_extension guaranteeDisclosure (label : String) (method : Bool) where
  data := toJson (label, method)
  traverse _ _ _ := pure none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ render _ data content => do
      let .ok (label, method) := fromJson? (α := String × Bool) data
        | reportError "Expected a guarantee disclosure label" *> pure .empty
      let title := if method then html%{Guarantees for <code>{Lean.Html.ofString true label}</code>}
        else Lean.Html.ofString true label
      pure html%{
        <details class="guide-guarantees">
          <summary>{title}</summary>
          {← content.mapM render}
        </details>
      }
  toTeX := none
  extraCss := ["
    .guide-guarantees > article + article {
      border-block-start: 1px solid currentColor;
      margin-block-start: 1.25rem;
    }
  "]

@[directive]
meta def guarantees : DirectiveExpanderOf ProseConfig
  | ⟨title⟩, content => do
    let blocks ← content.mapM elabBlock
    ``(Verso.Doc.Block.other (guaranteeDisclosure $(quote title) false) #[$blocks,*])

@[directive]
meta def guaranteesFor : DirectiveExpanderOf GuaranteeConfig
  | ⟨(_, name)⟩, content => do
    let title := (name.toString.dropPrefix? "JsonLib.").map (·.toString) |>.getD name.toString
    let blocks ← content.mapM elabBlock
    ``(Verso.Doc.Block.other (guaranteeDisclosure $(quote title) true) #[$blocks,*])

block_extension guaranteeEntry (name : Name) where
  data := toJson name
  traverse id data _ := do
    let .ok name := fromJson? (α := Name) data
      | reportError "Expected a guarantee theorem name" *> pure none
    let path ← (·.path) <$> read
    let _ ← externalTag id path name.toString
    modify (·.saveDomainObject docstringDomain name.toString id)
    pure none
  toHtml :=
    open Verso.Doc.Html in
    open Verso.Output.Html in
    some <| fun _ render id _ content => do
      let attrs := (← HtmlT.state).htmlId id
      pure html%{
        <article {...attrs}>
          {← content.mapM render}
        </article>
      }
  toTeX := none

def highlightedStatement (hl : Highlighted) : Verso.Genre.Manual.Block :=
  { Verso.Genre.Manual.InlineLean.Block.signature with data := toJson hl }

@[block_command]
def guaranteeDetails : BlockCommandOf GuaranteeConfig
  | ⟨(ref, name)⟩ => do
    let blocks ← theoremProse ref name
    let hl ← theoremStatement ref name
    let signature ← ``(Verso.Doc.Block.other (highlightedStatement $(quote hl)) #[])
    ``(Verso.Doc.Block.other (guaranteeEntry $(quote name)) #[$[$blocks],*, $signature])

@[role]
meta def guaranteeRef : RoleExpanderOf GuaranteeConfig
  | ⟨(_, name)⟩, content => do
    let inlines ← content.mapM elabInline
    ``(Verso.Doc.Inline.other (Inline.ref $(quote name.toString) (some $(quote docstringDomain)) none) #[$inlines,*])

@[block_command]
def challengeProse : BlockCommandOf ProseConfig
  | ⟨title⟩ => do
    let docs := (getModuleDoc? (← getEnv) challenge).getD #[]
    let heading (d : ModuleDoc) : String :=
      ((d.doc.trimAscii.toString.splitOn "\n").head!.dropWhile (· == '#')).trimAscii.toString
    let some d := docs.find? (heading · == title)
      | throwError "{challenge} has no module doc with the heading \"{title}\""
    let body := "\n".intercalate (d.doc.trimAscii.toString.splitOn "\n").tail
    let some md := MD4Lean.parse body | throwError "the module doc \"{title}\" is not Markdown"
    let blocks ← md.blocks.mapM (Markdown.blockFromMarkdown · (handleHeaders := Markdown.strongEmphHeaders))
    ``(Verso.Doc.Block.concat #[$blocks,*])

end GuaranteesBlocks
