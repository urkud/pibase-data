module

public import Mathlib

/-!
# Infinite broom (S000116)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000116** — Infinite broom: the union of the segments `L_n` from `(0,0)` to
`(1, 1/(n+1))` together with `(1/2, 1] × {0}`, as a subspace of `ℝ²`. -/
@[pibase topology S000116]
abbrev InfiniteBroom :=
  {p : ℝ × ℝ // (∃ (n : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (t, t / (n + 1))) ∨
    (1 / 2 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0)}

end PiBase
