module

public import Lean
public meta import Lean
public meta import Mathlib.Tactic.CrossRefAttribute
public meta import PiBase.Meta

/-!
# `lake exe pibase`

Command-line tool connecting the π-Base data (`spaces/`, `properties/`, `theorems/`)
to the Lean formalization.

* `lake exe pibase export [FILE]` writes the links (default: `lean-links.json`).
* `lake exe pibase check [FILE]` validates the links and fails if `FILE`
  (default: `lean-links.json`) is out of date.
* `lake exe pibase unformalized [FILE]` writes a Markdown report of all spaces, properties,
  theorems and asserted traits without a Lean counterpart (default: `UNFORMALIZED.md`).

All commands must be run from the repository root, after `lake build`.

The links are read from Mathlib's `@[pibase topology ...]` attribute (in Mathlib and in this
project) and from the `pibase_link` command; see `PiBase/Meta.lean`.
-/

public meta section

open Lean

namespace PiBase.Cli

/-! ### Reading the π-Base data -/

/-- Kind of a π-Base record. -/
inductive Kind where
  | space | property | theorem
  deriving BEq, Inhabited

/-- The kind of a π-Base uid, judging by its first letter. -/
def Kind.ofUid? (uid : String) : Option Kind :=
  match uid.toList.head? with
  | some 'S' => some .space
  | some 'P' => some .property
  | some 'T' => some .theorem
  | _ => none

/-- Plural name, also used as the directory name and as the JSON key. -/
def Kind.plural : Kind → String
  | .space => "spaces"
  | .property => "properties"
  | .theorem => "theorems"

/-- An atomic formula `P = value`. -/
structure Atom where
  /-- Property uid. -/
  property : String
  /-- Truth value. -/
  value : Bool

/-- A π-Base record (only the fields we need). -/
structure Record where
  /-- The uid, e.g. `S000001`. -/
  uid : String
  /-- The name (spaces and properties only). -/
  name : String := ""
  /-- Hypotheses of a theorem (a conjunction). -/
  hyps : Array Atom := #[]
  /-- Conclusions of a theorem (a conjunction). -/
  concls : Array Atom := #[]

/-- Strip a trailing YAML comment and surrounding whitespace. -/
def stripComment (s : String) : String :=
  ((s.splitOn " #").headD s).trimAscii.toString

/-- Unquote a scalar YAML value (double or single quoted, or plain). -/
def unquote (s : String) : String :=
  let s := s.trimAscii.toString
  if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then
    ((s.drop 1).dropEnd 1).toString.replace "\\\\" "\\" |>.replace "\\\"" "\""
  else if s.length ≥ 2 && s.startsWith "'" && s.endsWith "'" then
    ((s.drop 1).dropEnd 1).toString.replace "''" "'"
  else s

/-- Parse `P000001: true` (possibly preceded by `- `). -/
def parseAtom? (line : String) : Option Atom := do
  let line := stripComment line
  let line := if line.startsWith "- " then (line.drop 2).trimAscii.toString else line
  let [k, v] := line.splitOn ":" | none
  let k := k.trimAscii.toString
  guard (k.startsWith "P" && k.length == 7)
  match v.trimAscii.toString with
  | "true" => pure ⟨k, true⟩
  | "false" => pure ⟨k, false⟩
  | _ => none

/-- Parse the YAML front matter of a π-Base Markdown file. Only the fields we need are read:
`uid`, `name`, and the formulas `if`/`then` (which, in the current data, are atoms or
conjunctions of atoms). -/
def parseRecord (path : System.FilePath) : IO Record := do
  let lines := (← IO.FS.lines path).toList
  let front := (lines.drop 1).takeWhile (· != "---")
  let mut r : Record := { uid := "" }
  let mut block := ""
  for line in front do
    if line.trimAscii.toString.startsWith "#" then continue
    if !line.startsWith " " && !line.startsWith "-" then
      let key := (line.splitOn ":").headD ""
      let val := (line.drop (key.length + 1)).toString
      block := key
      match key with
      | "uid" => r := { r with uid := unquote (stripComment val) }
      | "name" => r := { r with name := unquote val }
      | _ => pure ()
      if let some a := parseAtom? (stripComment val) then
        if key == "if" then r := { r with hyps := r.hyps.push a }
        if key == "then" then r := { r with concls := r.concls.push a }
    else if let some a := parseAtom? line.trimAscii.toString then
      if block == "if" then r := { r with hyps := r.hyps.push a }
      if block == "then" then r := { r with concls := r.concls.push a }
  if r.uid.isEmpty then throw <| .userError s!"{path}: no uid in front matter"
  if (Kind.ofUid? r.uid == some .theorem) && (r.hyps.isEmpty || r.concls.isEmpty) then
    throw <| .userError s!"{path}: could not parse the theorem's `if`/`then`"
  return r

/-- All records of a given kind, sorted by uid. -/
def loadRecords (kind : Kind) : IO (Array Record) := do
  let dir : System.FilePath := kind.plural
  let mut out := #[]
  for entry in ← dir.readDir do
    let path ← match kind with
      | .space => pure (entry.path / "README.md")
      | _ => pure entry.path
    unless entry.fileName.startsWith (match kind with
      | .space => "S" | .property => "P" | .theorem => "T") do continue
    unless ← path.pathExists do continue
    if kind != .space && path.extension != some "md" then continue
    out := out.push (← parseRecord path)
  return out.qsort (·.uid < ·.uid)

/-- An asserted trait: `spaces/<space>/properties/<property>.md`. -/
structure Trait where
  /-- Space uid. -/
  space : String
  /-- Property uid. -/
  property : String
  /-- Truth value. -/
  value : Bool

/-- All asserted traits, sorted by space and property. -/
def loadTraits : IO (Array Trait) := do
  let mut out := #[]
  for sp in ← System.FilePath.readDir "spaces" do
    let dir := sp.path / "properties"
    unless ← dir.isDir do continue
    for entry in ← dir.readDir do
      unless entry.fileName.startsWith "P" && entry.path.extension == some "md" do continue
      let lines := (← IO.FS.lines entry.path).toList
      let front := (lines.drop 1).takeWhile (· != "---")
      let get (k : String) : Option String := front.findSome? fun l =>
        if l.startsWith (k ++ ":") then some (stripComment (l.drop (k.length + 1)).toString)
        else none
      let some space := get "space" | throw <| .userError s!"{entry.path}: no `space`"
      let some property := get "property" | throw <| .userError s!"{entry.path}: no `property`"
      let value ← match get "value" with
        | some "true" => pure true
        | some "false" => pure false
        | _ => throw <| .userError s!"{entry.path}: no boolean `value`"
      out := out.push { space, property, value }
  return out.qsort fun a b => a.space < b.space || (a.space == b.space && a.property < b.property)

/-! ### Reading the Lean environment -/

/-- A Lean declaration linked to a π-Base record. -/
structure Link where
  /-- The π-Base uid. -/
  uid : String
  /-- The declaration. -/
  decl : Name
  /-- The module the declaration lives in. -/
  module : Name
  /-- Optional comment from the attribute. -/
  comment : String

/-- Import `PiBase` (and, transitively, Mathlib). -/
unsafe def loadEnv : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules #[{ module := `PiBase }] {} (loadExts := true)

/-- All `pibase topology` links in the environment, sorted by uid and declaration name. -/
def links (env : Environment) : Array Link := Id.run do
  let mut out := #[]
  for i in [:env.header.moduleNames.size] do
    for t in Mathlib.CrossRef.tagExt.getModuleEntries env i do
      if t.database == .pibase .topology then
        let module := (env.getModuleIdxFor? t.declName).map
          (env.header.moduleNames[·]!) |>.getD env.header.moduleNames[i]!
        out := out.push { uid := t.tag, decl := t.declName, module, comment := t.comment }
  return out.qsort fun a b => a.uid < b.uid || (a.uid == b.uid && a.decl.toString < b.decl.toString)

/-- All `pibase_unformalized` notes in the environment. -/
def notes (env : Environment) : Std.HashMap String String := Id.run do
  let mut out := {}
  for i in [:env.header.moduleNames.size] do
    for n in PiBase.Meta.unformalizedExt.getModuleEntries env i do
      out := out.insert n.uid n.reason
  return out

/-- All declarations tagged `@[pibase_trait]`. -/
def traitDecls (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for i in [:env.header.moduleNames.size] do
    out := out ++ PiBase.Meta.traitExt.getModuleEntries env i
  return out

/-- The module of a declaration. -/
def moduleOf (env : Environment) (decl : Name) : Name :=
  (env.getModuleIdxFor? decl).map (env.header.moduleNames[·]!) |>.getD env.mainModule

/-- A literal `P s` or `¬P s`, where `P` is a declaration linked to a π-Base property:
returns the property uid, the value, and `s` (the first argument that is a type). -/
def literal? (propOf : Std.HashMap Name String) (e : Expr) :
    MetaM (Option (String × Bool × Expr)) := do
  let (e, value) := match e.not? with
    | some e => (e, false)
    | none => match e.arrow? with
      | some (e, .const ``False _) => (e, false)
      | _ => (e, true)
  let some c := e.getAppFn.constName? | return none
  let some uid := propOf[c]? | return none
  for a in e.getAppArgs do
    if (← Meta.whnfD (← Meta.inferType a)).isSort then return some (uid, value, a)
  return none

/-- Split a conjunction. -/
partial def conjuncts (e : Expr) : Array Expr :=
  match e.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => #[e]

/-- `P = true` as a string, for error messages and comparisons. -/
def showAtom (uid : String) (value : Bool) : String := s!"{uid}: {value}"

/-- Check that the statement of a theorem linked to `r` is
`∀ (X : Type*) [TopologicalSpace X], hyps → concls`, with the hypotheses and conclusions of `r`
(as sets of literals about `X`). -/
def checkTheorem (propOf : Std.HashMap Name String) (r : Record) (type : Expr) :
    MetaM (Option String) := do
  Meta.forallTelescopeReducing type fun xs body => do
    let some X := xs[0]? | return some "expected `∀ X : Type*, ...`"
    unless (← Meta.inferType X).isSort do return some "expected `∀ X : Type*, ...`"
    let lits (es : Array Expr) : MetaM (Option (Array String)) := do
      let mut out := #[]
      for e in es do
        let some (uid, v, a) ← literal? propOf e | return none
        unless a == X do return none
        out := out.push (showAtom uid v)
      return some out
    let mut hyps := #[]
    for x in xs[1:] do
      let t ← Meta.inferType x
      if t.isAppOfArity `TopologicalSpace 1 && t.appArg! == X then continue
      hyps := hyps.push t
    let some hs ← lits hyps | return some "hypotheses are not all π-Base properties of `X`"
    let some cs ← lits (conjuncts body) | return some "conclusion is not a π-Base property of `X`"
    let expH := r.hyps.map fun a => showAtom a.property a.value
    let expC := r.concls.map fun a => showAtom a.property a.value
    let sameSet (a b : Array String) := a.all b.contains && b.all a.contains
    unless sameSet hs expH && sameSet cs expC do
      return some s!"statement is {", ".intercalate hs.toList} ⇒ {", ".intercalate cs.toList}, \
        but π-Base says {", ".intercalate expH.toList} ⇒ {", ".intercalate expC.toList}"
    return none

/-- A Lean proof of a trait. -/
structure TraitLink where
  /-- The trait. -/
  trait : Trait
  /-- The declaration. -/
  decl : Name
  /-- Its module. -/
  module : Name

/-- Read off the space and the property from the type of each `@[pibase_trait]` declaration,
and check them against the asserted traits. Returns the links and a list of errors. -/
def traitLinks (env : Environment) (links : Array Link) (asserted : Array Trait) :
    MetaM (Array TraitLink × Array String) := do
  let propOf : Std.HashMap Name String := links.foldl (init := {}) fun m l =>
    if Kind.ofUid? l.uid == some .property then m.insert l.decl l.uid else m
  let spaceOf : Std.HashMap Name String := links.foldl (init := {}) fun m l =>
    if Kind.ofUid? l.uid == some .space then m.insert l.decl l.uid else m
  let mut out := #[]
  let mut errs := #[]
  for decl in traitDecls env do
    let some info := env.find? decl | errs := errs.push s!"{decl}: unknown declaration"; continue
    let some (property, value, s) ← literal? propOf info.type
      | errs := errs.push s!"{decl}: `pibase_trait` expects `P S` or `¬P S` for a π-Base \
          property `P`"; continue
    let some space := s.getAppFn.constName?.bind (spaceOf[·]?)
      | errs := errs.push s!"{decl}: {s} is not a π-Base space"; continue
    if let some t := asserted.find? fun t => t.space == space && t.property == property then
      if t.value != value then
        errs := errs.push s!"{decl}: proves {space} {showAtom property value}, \
          but π-Base asserts {showAtom property t.value}"
    out := out.push { trait := { space, property, value }, decl, module := moduleOf env decl }
  let sorted := out.qsort fun a b => a.trait.space < b.trait.space ||
    (a.trait.space == b.trait.space && (a.trait.property < b.trait.property ||
      (a.trait.property == b.trait.property && a.decl.toString < b.decl.toString)))
  return (sorted, errs)

/-- Sanity checks: every linked uid exists, has a declaration of the right shape,
and is not also marked as unformalized. Returns a list of errors. -/
def validate (env : Environment) (links : Array Link) (notes : Std.HashMap String String)
    (uids : Std.HashSet String) (thms : Array Record) : MetaM (Array String) := do
  let mut errs := #[]
  let propOf : Std.HashMap Name String := links.foldl (init := {}) fun m l =>
    if Kind.ofUid? l.uid == some .property then m.insert l.decl l.uid else m
  for l in links do
    unless uids.contains l.uid do
      errs := errs.push s!"{l.decl}: π-Base entry {l.uid} does not exist"
    if notes.contains l.uid then
      errs := errs.push s!"{l.decl}: {l.uid} is linked, but also marked `pibase_unformalized`"
    let some info := env.find? l.decl
      | errs := errs.push s!"{l.decl}: unknown declaration"; continue
    let ok ← match Kind.ofUid? l.uid with
      | some .space => Meta.forallTelescope info.type fun _ b => return b.isSort
      | some .property => Meta.forallTelescope info.type fun _ b => return b.isProp
      | some .theorem => Meta.isProp info.type
      | none => pure false
    unless ok do
      errs := errs.push s!"{l.decl}: does not look like a formalization of {l.uid} \
        (spaces must be types, properties must be predicates, theorems must be theorems)"
    if Kind.ofUid? l.uid == some .theorem then
      if let some r := thms.find? (·.uid == l.uid) then
        if let some err ← checkTheorem propOf r info.type then
          errs := errs.push s!"{l.decl} ({l.uid}): {err}"
  for (uid, _) in notes do
    unless uids.contains uid do
      errs := errs.push s!"pibase_unformalized {uid}: π-Base entry does not exist"
  return errs

/-! ### Output -/

/-- The JSON file consumed by the website:
```
{
  "spaces": {
    "S000001": [{"name": "PiBase.DiscreteTwoPoint", "module": "PiBase.Spaces.DiscreteTwoPoint"}],
    ...
  },
  "properties": {...},
  "theorems": {...}
}
```
We render it by hand (one line per uid, sorted) to keep diffs small. -/
def linksJson (links : Array Link) (traits : Array TraitLink) : String := Id.run do
  let mut sections := #[]
  for kind in [Kind.space, .property, .theorem] do
    let ls := links.filter (Kind.ofUid? ·.uid == some kind)
    let uids := ls.map (·.uid) |>.toList.eraseDups
    let entries := uids.map fun uid =>
      let decls := Json.arr <| ls.filter (·.uid == uid) |>.map fun l =>
        Json.mkObj <| [("name", toJson l.decl.toString), ("module", toJson l.module.toString)] ++
          if l.comment.isEmpty then [] else [("comment", toJson l.comment)]
      s!"    {(toJson uid).compress}: {decls.compress}"
    let body := if entries.isEmpty then "{}" else "{\n" ++ ",\n".intercalate entries ++ "\n  }"
    sections := sections.push s!"  {(toJson kind.plural).compress}: {body}"
  let spaces := traits.map (·.trait.space) |>.toList.eraseDups
  let entries := spaces.map fun sp =>
    let ts := traits.filter (·.trait.space == sp)
    let props := ts.map (·.trait.property) |>.toList.eraseDups
    let lines := props.map fun p =>
      let decls := Json.arr <| ts.filter (·.trait.property == p) |>.map fun t =>
        Json.mkObj [("value", toJson t.trait.value), ("name", toJson t.decl.toString),
          ("module", toJson t.module.toString)]
      s!"      {(toJson p).compress}: {decls.compress}"
    s!"    {(toJson sp).compress}: \{\n" ++ ",\n".intercalate lines ++ "\n    }"
  let body := if entries.isEmpty then "{}" else "{\n" ++ ",\n".intercalate entries ++ "\n  }"
  sections := sections.push s!"  \"traits\": {body}"
  return "{\n" ++ ",\n".intercalate sections.toList ++ "\n}\n"

/-- `[S000001](https://topology.pi-base.org/spaces/S000001)` -/
def mdLink (uid : String) : String :=
  let kind := (Kind.ofUid? uid).getD .space
  s!"[{uid}](https://topology.pi-base.org/{kind.plural}/{uid})"

/-- Escape `|` for use in a Markdown table cell. -/
def cell (s : String) : String := s.replace "|" "\\|"

/-- Render a conjunction of atoms using property names. -/
def renderAtoms (names : Std.HashMap String String) (as : Array Atom) : String :=
  " ∧ ".intercalate <| as.toList.map fun a =>
    let n := names.getD a.property a.property
    if a.value then n else s!"¬({n})"

/-- The Markdown report of unformalized records. -/
def unformalizedMd (spaces props thms : Array Record) (linked : Std.HashSet String)
    (notes : Std.HashMap String String) (asserted : Array Trait) (traits : Array TraitLink) :
    String := Id.run do
  let names : Std.HashMap String String :=
    props.foldl (fun m p => m.insert p.uid p.name) {}
  let missing (rs : Array Record) := rs.filter (!linked.contains ·.uid)
  let (ms, mp, mt) := (missing spaces, missing props, missing thms)
  let summary (k : String) (rs ms : Array Record) :=
    s!"| {k} | {rs.size - ms.size} | {rs.size} |"
  let mut out := "<!-- Generated by `lake exe pibase unformalized`. Do not edit by hand. -->\n\n\
    # π-Base entries without a Lean formalization\n\n\
    To formalize an entry, tag the Lean declaration with `@[pibase topology <uid>]`\n\
    (or use `pibase_link <uid> <decl>` for an existing Mathlib declaration),\n\
    then rerun `lake exe pibase unformalized`.\n\n\
    | kind | formalized | total |\n|---|---|---|\n"
  let proved (t : Trait) := traits.any fun l =>
    l.trait.space == t.space && l.trait.property == t.property
  let mtr := asserted.filter (!proved ·)
  out := out ++ "\n".intercalate [summary "spaces" spaces ms, summary "properties" props mp,
    summary "theorems" thms mt,
    s!"| traits (asserted) | {asserted.size - mtr.size} | {asserted.size} |"] ++ "\n"
  out := out ++ s!"\n## Spaces ({ms.size})\n\n| uid | name | notes |\n|---|---|---|\n"
  for r in ms do
    out := out ++ s!"| {mdLink r.uid} | {cell r.name} | {cell (notes.getD r.uid "")} |\n"
  out := out ++ s!"\n## Properties ({mp.size})\n\n| uid | name | notes |\n|---|---|---|\n"
  for r in mp do
    out := out ++ s!"| {mdLink r.uid} | {cell r.name} | {cell (notes.getD r.uid "")} |\n"
  out := out ++ s!"\n## Theorems ({mt.size})\n\n| uid | statement | notes |\n|---|---|---|\n"
  for r in mt do
    let stmt := s!"{renderAtoms names r.hyps} ⇒ {renderAtoms names r.concls}"
    out := out ++ s!"| {mdLink r.uid} | {cell stmt} | {cell (notes.getD r.uid "")} |\n"
  out := out ++ s!"\n## Asserted traits ({mtr.size})\n\n\
    Traits asserted in `spaces/S…/properties/` without a `@[pibase_trait]` proof.\n\n\
    | space | name | properties (value) |\n|---|---|---|\n"
  for sp in spaces do
    let ts := mtr.filter (·.space == sp.uid)
    if ts.isEmpty then continue
    let ps := ", ".intercalate <| ts.toList.map fun t =>
      s!"{t.property}{if t.value then "" else " (false)"}"
    out := out ++ s!"| {mdLink sp.uid} | {cell sp.name} | {ps} |\n"
  return out

/-! ### Main -/

/-- Shared setup for all subcommands. -/
unsafe def withData (k : Environment → Array Link → Std.HashMap String String →
    Array Record → Array Record → Array Record → Array Trait → Array TraitLink → IO UInt32) :
    IO UInt32 := do
  let env ← loadEnv
  let spaces ← loadRecords .space
  let props ← loadRecords .property
  let thms ← loadRecords .theorem
  let ls := links env
  let ns := notes env
  let uids : Std.HashSet String := Std.HashSet.ofList <|
    (spaces ++ props ++ thms).toList.map (·.uid)
  let asserted ← loadTraits
  let ((errs, trs, terrs), _) ← (do
      let errs ← validate env ls ns uids thms
      let (trs, terrs) ← traitLinks env ls asserted
      return (errs, trs, terrs)).run'.toIO
    { fileName := "<pibase>", fileMap := default } { env }
  let errs := errs ++ terrs
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"error: {e}"
    return 1
  k env ls ns spaces props thms asserted trs

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["export"] | ["export", _] =>
    let file := args.getD 1 "lean-links.json"
    withData fun _ ls _ _ _ _ _ trs => do
      IO.FS.writeFile file (linksJson ls trs)
      IO.println s!"Wrote {ls.size} links and {trs.size} traits to {file}"
      return 0
  | ["check"] | ["check", _] =>
    let file := args.getD 1 "lean-links.json"
    withData fun _ ls _ _ _ _ _ trs => do
      let expected := linksJson ls trs
      let actual ← try IO.FS.readFile file catch _ => pure ""
      if expected != actual then
        IO.eprintln s!"error: {file} is out of date; run `lake exe pibase export`"
        return 1
      IO.println s!"{file} is up to date ({ls.size} links, {trs.size} traits)"
      return 0
  | ["unformalized"] | ["unformalized", _] =>
    let file := args.getD 1 "UNFORMALIZED.md"
    withData fun _ ls ns spaces props thms asserted trs => do
      let linked := Std.HashSet.ofList (ls.toList.map (·.uid))
      IO.FS.writeFile file (unformalizedMd spaces props thms linked ns asserted trs)
      IO.println s!"Wrote {file}"
      return 0
  | _ =>
    IO.eprintln "usage: lake exe pibase (export | check | unformalized) [FILE]"
    return 2

end PiBase.Cli

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := PiBase.Cli.main args
