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
* `lake exe pibase unformalized [FILE]` writes a Markdown report of all spaces, properties
  and theorems without a Lean counterpart (default: `UNFORMALIZED.md`).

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

/-- Sanity checks: every linked uid exists, has a declaration of the right shape,
and is not also marked as unformalized. Returns a list of errors. -/
def validate (env : Environment) (links : Array Link) (notes : Std.HashMap String String)
    (uids : Std.HashSet String) : MetaM (Array String) := do
  let mut errs := #[]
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
def linksJson (links : Array Link) : String := Id.run do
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
    (notes : Std.HashMap String String) : String := Id.run do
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
  out := out ++ "\n".intercalate [summary "spaces" spaces ms, summary "properties" props mp,
    summary "theorems" thms mt] ++ "\n"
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
  return out

/-! ### Main -/

/-- Shared setup for all subcommands. -/
unsafe def withData (k : Environment → Array Link → Std.HashMap String String →
    Array Record → Array Record → Array Record → IO UInt32) : IO UInt32 := do
  let env ← loadEnv
  let spaces ← loadRecords .space
  let props ← loadRecords .property
  let thms ← loadRecords .theorem
  let ls := links env
  let ns := notes env
  let uids : Std.HashSet String := Std.HashSet.ofList <|
    (spaces ++ props ++ thms).toList.map (·.uid)
  let (errs, _) ← (validate env ls ns uids).run'.toIO
    { fileName := "<pibase>", fileMap := default } { env }
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"error: {e}"
    return 1
  k env ls ns spaces props thms

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["export"] | ["export", _] =>
    let file := args.getD 1 "lean-links.json"
    withData fun _ ls _ _ _ _ => do
      IO.FS.writeFile file (linksJson ls)
      IO.println s!"Wrote {ls.size} links to {file}"
      return 0
  | ["check"] | ["check", _] =>
    let file := args.getD 1 "lean-links.json"
    withData fun _ ls _ _ _ _ => do
      let expected := linksJson ls
      let actual ← try IO.FS.readFile file catch _ => pure ""
      if expected != actual then
        IO.eprintln s!"error: {file} is out of date; run `lake exe pibase export`"
        return 1
      IO.println s!"{file} is up to date ({ls.size} links)"
      return 0
  | ["unformalized"] | ["unformalized", _] =>
    let file := args.getD 1 "UNFORMALIZED.md"
    withData fun _ ls ns spaces props thms => do
      let linked := Std.HashSet.ofList (ls.toList.map (·.uid))
      IO.FS.writeFile file (unformalizedMd spaces props thms linked ns)
      IO.println s!"Wrote {file}"
      return 0
  | _ =>
    IO.eprintln "usage: lake exe pibase (export | check | unformalized) [FILE]"
    return 2

end PiBase.Cli

/-- Entry point. -/
unsafe def main (args : List String) : IO UInt32 := PiBase.Cli.main args
