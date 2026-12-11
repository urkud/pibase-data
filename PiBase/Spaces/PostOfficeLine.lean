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
structure PostOfficeLine where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace PostOfficeLine :=
  generateFrom
    ({S | ∃ x : ℝ, x ≠ 0 ∧ S = {y : PostOfficeLine | y.val = x}} ∪
      {S | ∃ ε : ℝ, 0 < ε ∧ S = {y : PostOfficeLine | -ε < y.val ∧ y.val < ε}})

end PiBase
