module

public import Mathlib

/-!
# Closed Topologist's Sine Curve (S000114)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000114** — Closed topologist's sine curve:
`{(x, sin(1/x)) : x ∈ (0,1]} ∪ {(0,y) : y ∈ [-1,1]}`. -/
@[pibase topology S000114]
abbrev ClosedTopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

end PiBase
