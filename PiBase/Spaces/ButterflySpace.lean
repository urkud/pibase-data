module

public import Mathlib

/-!
# Butterfly space (S000143)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000143** — Butterfly space: the closed upper half-plane `ℝ × [0, ∞)` where points
above the axis have their usual neighborhoods and a point `p = (p_x, 0)` on the axis has the
"butterfly neighborhoods"
`N_ε(p) = {p} ∪ {q : ‖q - p‖ < ε ∧ q_y < ε·|q_x - p_x|}`. -/
@[pibase topology S000143]
structure ButterflySpace where
  /-- a point of the closed upper half-plane (`y ≥ 0`) -/
  val : ℝ × ℝ
  /-- proof the point has nonnegative second coordinate -/
  mem : 0 ≤ val.2

instance : TopologicalSpace ButterflySpace :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {p : ButterflySpace | 0 < p.val.2 ∧ p.val ∈ V}} ∪
      {S | ∃ (px ε : ℝ), 0 < ε ∧
        S = {p : ButterflySpace | p.val = (px, 0) ∨
          ((p.val.1 - px) ^ 2 + p.val.2 ^ 2 < ε ^ 2 ∧ p.val.2 < ε * |p.val.1 - px|)}})

end PiBase
