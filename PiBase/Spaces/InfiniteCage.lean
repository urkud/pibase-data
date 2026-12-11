module

public import Mathlib

/-!
# Infinite cage (S000120)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000120** — Infinite cage: a subspace of `ℝ³` built from the segments `A_n`, `B_n` and
the parabolic arcs `C_n` for `n ≥ 1`. -/
@[pibase topology S000120]
abbrev InfiniteCage :=
  {p : ℝ × ℝ × ℝ // ∃ n : ℕ, 1 ≤ n ∧
    ((p.1 = 1 / (n : ℝ) ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 3 * n ∧ p.2.2 = 0) ∨
     (p.1 = 0 ∧ 2 * (n : ℝ) - 1 / 2 ≤ p.2.1 ∧ p.2.1 ≤ 2 * n + 1 / 2 ∧ p.2.2 = 0) ∨
     (0 ≤ p.1 ∧ p.1 ≤ 1 / (n : ℝ) ∧ p.2.1 = 2 * n ∧ p.2.2 = p.1 * (1 / (n : ℝ) - p.1)))}

end PiBase
