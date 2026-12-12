# Lean formalization

The `PiBase/` directory contains a [Lean 4](https://lean-lang.org) / [Mathlib](https://github.com/leanprover-community/mathlib4)
formalization of the π-Base data.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

- `PiBase/Spaces/<SpaceName>.lean`: one file per space.
- `PiBase/Spaces/Common/<Name>.lean`: auxiliary constructions used by several spaces.
- `PiBase/Theorems/Txxxxxx.lean`: one file per theorem.
- `PiBase/Traits/<SpaceName>.lean`: proofs that a space has (or does not have) a property.
- `PiBase/Properties/<Name>.lean`: one file per property that has no Mathlib counterpart.
- `PiBase/Properties/Common.lean`: covers, networks, selection games, … used to state properties.
- `PiBase/Lemmas/<Topic>.lean`: general lemmas shared by several theorem or trait proofs (public,
  in `namespace PiBase`). Put a helper here instead of copying it into a second file.
- `PiBase/Properties/MathlibLinks.lean`: links π-Base properties to existing Mathlib predicates.
- `PiBase/Constructors.lean`: topologies shared by several spaces (particular point, Fort, …).
- `PiBase/Unformalized.lean`: notes on why some entries are not formalized (yet).
- `PiBase/Meta.lean`: the `pibase_link` and `pibase_unformalized` commands.
- `scripts/PiBaseCli.lean`: the `lake exe pibase` tool.

## Linking Lean declarations to π-Base entries

The **Lean side is the source of truth**. A declaration is linked to a π-Base entry with
Mathlib's cross-reference attribute:

```lean
/-- Sorgenfrey line: `ℝ` with basis the half-open intervals `[a, b)`. -/
@[pibase topology S000043]
def SorgenfreyLine := ...
```

The attribute also adds a link to the website to the declaration's docstring, so it shows up in
hovers and in the API docs. Mathlib itself uses the same attribute (e.g. `BaireSpace` is tagged
with `P000064`), and those tags are picked up too. To link an existing Mathlib declaration
without changing Mathlib, use `pibase_link P000003 T2Space` (see `PiBase/Properties/MathlibLinks.lean`).
Upstream the attribute to Mathlib when possible.

What a linked declaration should be:

| entry | Lean declaration |
|---|---|
| space `Sxxxxxx` | a type with a `TopologicalSpace` instance |
| property `Pxxxxxx` | a predicate `(X : Type*) → [TopologicalSpace X] → Prop`, usually a class |
| theorem `Txxxxxx` | a theorem stating the implication for all topological spaces |
| trait (`spaces/Sxxxxxx/properties/Pyyyyyy.md`) | a proof of `P S` or `¬P S`, tagged `@[pibase_trait]` |

Theorems and traits are checked against the data: the statement of a theorem tagged
`@[pibase topology Txxxxxx]` must be `∀ (X : Type*) [TopologicalSpace X], hyps → concl`, where
the hypotheses and the conclusion are the (linked) properties from the theorem's `if`/`then`. For
`@[pibase_trait]`, the space and the property are read off the type, and the value must agree
with the asserted trait, if any.

`lake exe pibase export` writes all links to `lean-links.json`:

```json
{
  "spaces": {
    "S000043": [{"module":"PiBase.Spaces.SorgenfreyLine","name":"PiBase.SorgenfreyLine"}],
    ...
  },
  "properties": {...},
  "theorems": {...}
}
```

The website can turn `name`/`module` into links to the API docs or to the source. The commands
fail if a link points to a nonexistent π-Base entry, if a declaration has the wrong shape (e.g. a
"space" that is not a type), or if an entry is both linked and marked as unformalized.
`lake exe pibase check` (run in CI) also fails if `lean-links.json` is out of date.

### Why not add `lean:` fields to the Markdown front matter?

- The pi-base compiler (`pi-base/web`, `packages/compile/src/validations.ts`) rejects unknown
  front-matter keys, so new fields would break the website build until the compiler is updated.
- Names in front matter go stale silently when Lean declarations are renamed or moved. An
  attribute on the declaration moves with it, and the Lean build checks it.
- Mathlib declarations can carry the link in Mathlib itself.

Once the website supports Lean links, the compiler can read `lean-links.json` (or a script can
copy its contents into the front matter, if that's preferred).

## What is not formalized yet

`lake exe pibase unformalized` regenerates [`UNFORMALIZED.md`](UNFORMALIZED.md), which lists every
space, property and theorem without a linked Lean declaration, together with the notes from
`PiBase/Unformalized.lean`.

See also [`MISSING_DEPENDENCIES.md`](MISSING_DEPENDENCIES.md) (hand-maintained) for the larger
missing results that block already-attempted theorems and traits.

## Starting a new theorem or trait

```sh
lake exe pibase stub T000004              # writes PiBase/Theorems/T000004.lean
lake exe pibase stub S000007 P000045      # adds a trait to PiBase/Traits/ParticularPointThree.lean
lake exe pibase stub S000007 P000045 true # same, for a trait that π-Base does not assert
```

The stub has the statement checked by `lake exe pibase check`, the imports it needs, and a `sorry`
proof; new files are added to `PiBase/Theorems.lean` or `PiBase/Traits.lean`. All properties
involved must already be formalized. After replacing the `sorry`, run `lake build` and
`lake exe pibase export`.

## Ported proofs

Some theorem proofs are ported or adapted from
[pibase-lean](https://github.com/felixpernegger/pibase-lean) by Felix Pernegger and
contributors, licensed under Apache-2.0. Each such theorem says so in its docstring, with a
link to the original file at the commit it was ported from.
