module

public import Mathlib

/-!
# Irrational slope topology (S000067)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- **S000067** — Irrational slope topology on `{(x,y) : x,y ∈ ℚ, y ≥ 0}` with the fixed
irrational slope `θ = √3`: a local base at `(x,y)` is given by the sets
`N_ε(x,y) = {(x,y)} ∪ B(x - y/θ, ε) ∪ B(x + y/θ, ε)`, where
`B(a, ε) = ((a-ε, a+ε) ∩ ℚ) × {0}`. -/
@[pibase topology S000067]
structure IrrationalSlope where
  /-- a point of `ℚ²` with nonnegative second coordinate -/
  val : ℚ × ℚ
  /-- proof the second coordinate is nonnegative -/
  mem : 0 ≤ val.2

instance : TopologicalSpace IrrationalSlope :=
  generateFrom
    {S | ∃ (px py : ℚ) (ε : ℝ), 0 ≤ py ∧ 0 < ε ∧
      S = {q : IrrationalSlope | q.val = (px, py) ∨
        (q.val.2 = 0 ∧
          (|(q.val.1 : ℝ) - ((px : ℝ) - (py : ℝ) / Real.sqrt 3)| < ε ∨
           |(q.val.1 : ℝ) - ((px : ℝ) + (py : ℝ) / Real.sqrt 3)| < ε))}}

end PiBase
