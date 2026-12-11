module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Spaces.Ordinals

/-!
# pi-base spaces: Batch 10

Concentric circles, the Arens space, and Cohen's modification of `ω₁ × (ω₁+1)`.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000095** — Concentric circles: `X = C₁ ∪ C₂` (the circles of radii `1` and `2`) where
every point of `C₂` is isolated, and a basic neighborhood of an arc on `C₁` is the arc
together with the radial projection onto `C₂` of all its points except the midpoint. -/
@[pibase topology S000095]
structure ConcentricCircles where
  /-- a point of `C₁ ∪ C₂ ⊆ ℝ²` -/
  val : ℝ × ℝ
  /-- proof the point lies on the circle of radius `1` or `2` -/
  mem : val.1 ^ 2 + val.2 ^ 2 = 1 ∨ val.1 ^ 2 + val.2 ^ 2 = 4

instance : TopologicalSpace ConcentricCircles :=
  generateFrom
    ({S | ∃ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 4 ∧ S = {x : ConcentricCircles | x.val = p}} ∪
      {S | ∃ (c1 c2 δ : ℝ), c1 ^ 2 + c2 ^ 2 = 1 ∧
        S = {x : ConcentricCircles |
          (x.val.1 ^ 2 + x.val.2 ^ 2 = 1 ∧ δ < x.val.1 * c1 + x.val.2 * c2) ∨
          (x.val.1 ^ 2 + x.val.2 ^ 2 = 4 ∧ δ < (x.val.1 / 2) * c1 + (x.val.2 / 2) * c2 ∧
            x.val ≠ (2 * c1, 2 * c2))}})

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

/-- **S000207** — Cohen's modification of `ω₁ × (ω₁+1)`: the product `ω₁ × (ω₁+1)` modified
by declaring the points of `ω₁ × ω₁` isolated; the point `⟨α, ω₁⟩` with `α > 0` has the local
base `(β, α] × (γ, ω₁]`, and `⟨0, ω₁⟩` has the local base `{0} × (γ, ω₁]`. -/
@[pibase topology S000207]
structure CohenModification where
  /-- a point of `ω₁ × (ω₁ + 1)` -/
  val : OrdinalOmega1 × OrdinalOmega1Plus1

instance : TopologicalSpace CohenModification :=
  generateFrom
    ({S | ∃ (a : OrdinalOmega1) (b : OrdinalOmega1Plus1), b.val < ω₁ ∧
        S = {x : CohenModification | x.val = (a, b)}} ∪
      {S | ∃ (α : OrdinalOmega1) (β γ : Ordinal.{0}), 0 < α.val ∧
        S = {x : CohenModification | β < x.val.1.val ∧ x.val.1.val ≤ α.val ∧
          γ < x.val.2.val ∧ x.val.2.val ≤ ω₁}} ∪
      {S | ∃ γ : Ordinal.{0}, S = {x : CohenModification | x.val.1.val = 0 ∧
        γ < x.val.2.val ∧ x.val.2.val ≤ ω₁}})

end PiBase
