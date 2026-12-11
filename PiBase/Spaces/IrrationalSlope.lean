module

public import Mathlib

/-!
# Irrational slope topology (S000067)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- The underlying set of `IrrationalSlope`. -/
abbrev IrrationalSlope.Carrier := {x : ℚ × ℚ // 0 ≤ x.2}

/-- **S000067** — Irrational slope topology on `{(x,y) : x,y ∈ ℚ, y ≥ 0}` with the fixed
irrational slope `θ = √3`: a local base at `(x,y)` is given by the sets
`N_ε(x,y) = {(x,y)} ∪ B(x - y/θ, ε) ∪ B(x + y/θ, ε)`, where
`B(a, ε) = ((a-ε, a+ε) ∩ ℚ) × {0}`. -/
@[pibase topology S000067]
abbrev IrrationalSlope := WithTopology IrrationalSlope.Carrier <|
  generateFrom
    {S | ∃ (px py : ℚ) (ε : ℝ), 0 ≤ py ∧ 0 < ε ∧
      S = {q : IrrationalSlope.Carrier | q.val = (px, py) ∨
        (q.val.2 = 0 ∧
          (|(q.val.1 : ℝ) - ((px : ℝ) - (py : ℝ) / Real.sqrt 3)| < ε ∨
           |(q.val.1 : ℝ) - ((px : ℝ) + (py : ℝ) / Real.sqrt 3)| < ε))}}

end PiBase
