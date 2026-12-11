module

public import Mathlib

/-!
# Half-disc topology (S000070)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000070** — Half-disc topology on the closed upper half-plane `H ∪ L` (`y ≥ 0`):
points with `y > 0` have their usual neighborhoods, and points on the `x`-axis have
neighborhoods `{x} ∪ (H ∩ U)`. -/
@[pibase topology S000070]
structure HalfDisc where
  /-- a point of the closed upper half-plane (`y ≥ 0`) -/
  val : ℝ × ℝ
  /-- proof the point has nonnegative second coordinate -/
  mem : 0 ≤ val.2

instance : TopologicalSpace HalfDisc :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : HalfDisc | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (x : ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ x.2 = 0 ∧ x ∈ V ∧
        S = {p : HalfDisc | p.val = x ∨ (0 < p.val.2 ∧ p.val ∈ V)}})

end PiBase
