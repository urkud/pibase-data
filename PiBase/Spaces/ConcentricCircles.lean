module

public import Mathlib

/-!
# Concentric circles (S000095)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The underlying set of `ConcentricCircles`. -/
abbrev ConcentricCircles.Carrier := {x : ℝ × ℝ //
  x.1 ^ 2 + x.2 ^ 2 = 1 ∨ x.1 ^ 2 + x.2 ^ 2 = 4}

/-- **S000095** — Concentric circles: `X = C₁ ∪ C₂` (the circles of radii `1` and `2`) where
every point of `C₂` is isolated, and a basic neighborhood of an arc on `C₁` is the arc
together with the radial projection onto `C₂` of all its points except the midpoint. -/
@[pibase topology S000095]
abbrev ConcentricCircles := WithTopology ConcentricCircles.Carrier <|
  generateFrom
    ({S | ∃ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 4 ∧ S = {x : ConcentricCircles.Carrier | x.val = p}} ∪
      {S | ∃ (c1 c2 δ : ℝ), c1 ^ 2 + c2 ^ 2 = 1 ∧
        S = {x : ConcentricCircles.Carrier |
          (x.val.1 ^ 2 + x.val.2 ^ 2 = 1 ∧ δ < x.val.1 * c1 + x.val.2 * c2) ∨
          (x.val.1 ^ 2 + x.val.2 ^ 2 = 4 ∧ δ < (x.val.1 / 2) * c1 + (x.val.2 / 2) * c2 ∧
            x.val ≠ (2 * c1, 2 * c2))}})

end PiBase
