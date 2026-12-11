module

public import Mathlib

/-!
# Niemytzki plane (S000074)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000074** — Niemytzki plane (tangent disc topology) on the closed upper half-plane:
points with `y > 0` have their usual neighborhoods and a point `(a,0)` on the axis has
neighborhoods `{(a,0)} ∪ D` where `D` is an open disc tangent to the axis at `(a,0)`. -/
@[pibase topology S000074]
structure NiemytzkiPlane where
  /-- a point of the closed upper half-plane (`y ≥ 0`) -/
  val : ℝ × ℝ
  /-- proof the point has nonnegative second coordinate -/
  mem : 0 ≤ val.2

instance : TopologicalSpace NiemytzkiPlane :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : NiemytzkiPlane | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (a ρ : ℝ), 0 < ρ ∧
        S = {p : NiemytzkiPlane | p.val = (a, 0) ∨
          (p.val.1 - a) ^ 2 + (p.val.2 - ρ) ^ 2 < ρ ^ 2}})

end PiBase
