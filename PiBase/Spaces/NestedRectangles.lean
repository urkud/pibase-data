module

public import Mathlib

/-!
# Nested rectangles in the real plane (S000112)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000112** — Nested rectangles in the real plane: the lines `x = 1` and `x = -1`
together with the boundaries `R_n` of the rectangles centered at the origin with height
`2n` and width `2n/(n+1)`, as a subspace of `ℝ²`. -/
@[pibase topology S000112]
abbrev NestedRectangles :=
  {p : ℝ × ℝ // p.1 = 1 ∨ p.1 = -1 ∨
    ∃ n : ℕ, 1 ≤ n ∧
      ((|p.1| = (n : ℝ) / (n + 1) ∧ |p.2| ≤ n) ∨ (|p.2| = (n : ℝ) ∧ |p.1| ≤ (n : ℝ) / (n + 1)))}

end PiBase
