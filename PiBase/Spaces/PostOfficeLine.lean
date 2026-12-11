module

public import Mathlib

/-!
# Real line with post office metric (S000133)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000133** — Real line with the post office metric: `ℝ` where every point `x ≠ 0` is
isolated and `0` has its usual Euclidean neighborhoods (the topology induced by the metric
`d(x,y) = |x| + |y|` for `x ≠ y`). -/
@[pibase topology S000133]
abbrev PostOfficeLine := WithTopology ℝ <|
  generateFrom
    ({S | ∃ x : ℝ, x ≠ 0 ∧ S = {y : ℝ | y = x}} ∪
      {S | ∃ ε : ℝ, 0 < ε ∧ S = {y : ℝ | -ε < y ∧ y < ε}})

end PiBase
