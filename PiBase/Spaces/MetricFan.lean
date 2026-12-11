module

public import Mathlib

/-!
# Metric fan with $\omega$-many spines (S000202)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000202** — Metric fan with `ω`-many spines:
`{(0,0)} ∪ {(1/m, 1/(mn)) : m, n ∈ ℤ⁺}`, as a subspace of `ℝ²`. -/
@[pibase topology S000202]
abbrev MetricFan :=
  {p : ℝ × ℝ // p = (0, 0) ∨ ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ p = ((1 : ℝ) / m, 1 / ((m : ℝ) * n))}

end PiBase
