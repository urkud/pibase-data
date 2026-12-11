module

public import Mathlib

/-!
# Half-disc topology (S000070)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `HalfDisc`. -/
abbrev HalfDisc.Carrier := {x : ℝ × ℝ // 0 ≤ x.2}

/-- **S000070** — Half-disc topology on the closed upper half-plane `H ∪ L` (`y ≥ 0`):
points with `y > 0` have their usual neighborhoods, and points on the `x`-axis have
neighborhoods `{x} ∪ (H ∩ U)`. -/
@[pibase topology S000070]
abbrev HalfDisc := WithTopology HalfDisc.Carrier <|
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : HalfDisc.Carrier | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (x : ℝ × ℝ) (V : Set (ℝ × ℝ)), IsOpen V ∧ x.2 = 0 ∧ x ∈ V ∧
        S = {p : HalfDisc.Carrier | p.val = x ∨ (0 < p.val.2 ∧ p.val ∈ V)}})

end PiBase
