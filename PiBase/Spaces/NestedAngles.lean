module

public import Mathlib

/-!
# Nested angles in the real plane (S000119)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- **S000119** — Nested angles in the real plane: the union of the segments joining `(0,1)`
to `(n, 1/(n+1))`, the half-lines `y = 1/(n+1)` with `x ≤ n`, and the line `y = 0`, as a
subspace of `ℝ²`. -/
@[pibase topology S000119]
abbrev NestedAngles :=
  {p : ℝ × ℝ //
    (∃ (n : ℕ) (s : ℝ), 1 ≤ n ∧ 0 ≤ s ∧ s ≤ 1 ∧
      p = (s * n, 1 - s * ((n : ℝ) / (n + 1)))) ∨
    (∃ n : ℕ, 1 ≤ n ∧ p.2 = 1 / ((n : ℝ) + 1) ∧ p.1 ≤ n) ∨
    p.2 = 0}

end PiBase
