module

public import Mathlib

/-!
# Niemytzki plane (S000074)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `NiemytzkiPlane`. -/
abbrev NiemytzkiPlane.Carrier := {x : ℝ × ℝ // 0 ≤ x.2}

/-- **S000074** — Niemytzki plane (tangent disc topology) on the closed upper half-plane:
points with `y > 0` have their usual neighborhoods and a point `(a,0)` on the axis has
neighborhoods `{(a,0)} ∪ D` where `D` is an open disc tangent to the axis at `(a,0)`. -/
@[pibase topology S000074]
abbrev NiemytzkiPlane := WithTopology NiemytzkiPlane.Carrier <|
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : NiemytzkiPlane.Carrier | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (a ρ : ℝ), 0 < ρ ∧
        S = {p : NiemytzkiPlane.Carrier | p.val = (a, 0) ∨
          (p.val.1 - a) ^ 2 + (p.val.2 - ρ) ^ 2 < ρ ^ 2}})

end PiBase
