module

public import Mathlib

/-!
# Arens space (S000156)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000156** — Arens space `S₂`: the set `(((ω+1) × ω) ∪ {∞'})` (modeled by
`Option (OnePoint ℕ × ℕ)`, `none = ∞'`), where the points `(n,m)` with `n ∈ ω` are isolated,
the points `(∞,m)` have neighborhoods cofinite in their column, and `∞'` has the
neighborhoods `{∞'} ∪ ⋃_{m ≥ M} ({(∞,m)} ∪ {(n,m) : n ≥ f(m)})`. -/
@[pibase topology S000156]
structure ArensSpace where
  /-- a point of `((ω+1) × ω) ⊕ {∞'}` -/
  val : Option (OnePoint ℕ × ℕ)

instance : TopologicalSpace ArensSpace :=
  generateFrom
    ({S | ∃ n m : ℕ, S = {x : ArensSpace | x.val = some ((n : OnePoint ℕ), m)}} ∪
      {S | ∃ m N : ℕ, S = {x : ArensSpace |
        x.val = some (OnePoint.infty, m) ∨ ∃ n : ℕ, N ≤ n ∧ x.val = some ((n : OnePoint ℕ), m)}} ∪
      {S | ∃ (M : ℕ) (f : ℕ → ℕ), S = {x : ArensSpace | x.val = none ∨
        ∃ m : ℕ, M ≤ m ∧ (x.val = some (OnePoint.infty, m) ∨
          ∃ n : ℕ, f m ≤ n ∧ x.val = some ((n : OnePoint ℕ), m))}})

end PiBase
