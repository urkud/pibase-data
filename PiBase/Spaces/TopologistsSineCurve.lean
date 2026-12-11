module

public import Mathlib

/-!
# Topologist's sine curve (S000113)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000113** — Topologist's sine curve:
`{(x, sin(1/x)) : x ∈ (0,1]} ∪ {(0,0)}` with the subspace topology from `ℝ²`. -/
@[pibase topology S000113]
abbrev TopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ p = (0, 0)}

end PiBase
