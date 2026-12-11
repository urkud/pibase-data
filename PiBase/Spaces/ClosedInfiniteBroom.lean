module

public import Mathlib

/-!
# Closed infinite broom (S000117)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000117** — Closed infinite broom: the union of the segments `L_n` from `(0,0)` to
`(1, 1/(n+1))` together with the full segment `[0,1] × {0}`. -/
@[pibase topology S000117]
abbrev ClosedInfiniteBroom :=
  {p : ℝ × ℝ // (∃ (n : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (t, t / (n + 1))) ∨
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0)}

end PiBase
