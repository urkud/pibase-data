module

public meta import Lean.Elab.Command
public meta import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Init

/-!
# Linking π-Base entries to Lean declarations

The single source of truth for "which Lean declaration formalizes which π-Base entry" is
Mathlib's cross-reference attribute (see `Mathlib.Tactic.CrossRefAttribute`):

```
@[pibase topology S000043]
def SorgenfreyLine := ...
```

It works both in this project and in Mathlib itself, and it appends a link to the website to
the declaration's docstring. `lake exe pibase export` collects all such tags (from Mathlib and
from this project) into `lean-links.json`.

This file adds two companion commands:

* `pibase_link P000003 T2Space` links an *already existing* declaration (typically from
  Mathlib) to a π-Base entry. Mathlib's attribute can't be applied to imported declarations
  because it modifies their docstrings. Prefer upstreaming `@[pibase topology P000003]` to
  Mathlib; once it lands, delete the `pibase_link` line.
* `pibase_unformalized S000057 "reason"` records why an entry is not formalized (yet).
  These notes are picked up by `lake exe pibase unformalized`.
* `@[pibase_trait]` marks a proof that a space has (or does not have) a property, i.e., a
  declaration of type `P S` or `¬P S`, where `S` is linked to a π-Base space and `P` to a
  π-Base property. `lake exe pibase` reads the space and the property off the type and
  checks the value against `spaces/S…/properties/P….md`.
-/

public meta section

open Lean Elab Command

namespace PiBase.Meta

/-- `pibase_link P000003 T2Space "optional comment"` records that the existing declaration
`T2Space` formalizes the π-Base (topology) entry `P000003`, without modifying its docstring. -/
syntax (name := pibaseLink)
  "pibase_link " Mathlib.CrossRef.pibaseIdParser ppSpace ident (ppSpace str)? : command

elab_rules : command
  | `(pibase_link $id $decl $[$comment]?) => do
    let uid ← liftCoreM id.getPibaseId
    let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
    Mathlib.CrossRef.addTagEntry declName (.pibase .topology) uid
      ((comment.map (·.getString)).getD "")

/-- A note explaining why a π-Base entry is not formalized. -/
structure UnformalizedNote where
  /-- The π-Base identifier, e.g. `S000057`. -/
  uid : String
  /-- A human-readable reason. -/
  reason : String
  deriving Inhabited

/-- Environment extension storing all `pibase_unformalized` notes. -/
initialize unformalizedExt :
    SimplePersistentEnvExtension UnformalizedNote (Array UnformalizedNote) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.flatten
  }

/-- `pibase_unformalized S000057 "reason"` records that the π-Base entry `S000057`
is not formalized (yet), and why. -/
syntax (name := pibaseUnformalized)
  "pibase_unformalized " Mathlib.CrossRef.pibaseIdParser ppSpace str : command

elab_rules : command
  | `(pibase_unformalized $id $reason) => do
    let uid ← liftCoreM id.getPibaseId
    modifyEnv (unformalizedExt.addEntry · { uid, reason := reason.getString })

/-- Environment extension storing all declarations tagged `@[pibase_trait]`. -/
initialize traitExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.flatten
  }

/-- `@[pibase_trait]` marks a declaration of type `P S` or `¬P S` as the formalization of the
π-Base trait "space `S` has (does not have) property `P`". -/
initialize registerBuiltinAttribute {
  name := `pibase_trait
  descr := "proof that a π-Base space has (or does not have) a π-Base property"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do throwError "`pibase_trait` must be global"
    let some info := (← getEnv).find? decl | throwError "unknown declaration {decl}"
    unless ← Meta.MetaM.run' (Meta.isProp info.type) do
      throwError "`pibase_trait`: {decl} is not a proof"
    modifyEnv (traitExt.addEntry · decl)
}

end PiBase.Meta
