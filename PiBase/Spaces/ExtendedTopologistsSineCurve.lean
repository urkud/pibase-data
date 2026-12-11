module

public import Mathlib

/-!
# Extended topologist's sine curve (S000115)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000115** — Extended topologist's sine curve:
the closed topologist's sine curve together with the segment `{(x,1) : x ∈ [0,1]}`. -/
@[pibase topology S000115]
abbrev ExtendedTopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨ (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1)}

end PiBase
