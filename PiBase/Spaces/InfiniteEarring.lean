module

public import Mathlib

/-!
# Infinite earring (S000201)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000201** — Infinite earring (Hawaiian earring): the union of the circles of radius
`1/n` centered at `(1/n, 0)` for `n ≥ 1`, as a subspace of `ℝ²`. -/
@[pibase topology S000201]
abbrev InfiniteEarring :=
  {p : ℝ × ℝ // ∃ n : ℕ, 1 ≤ n ∧ (p.1 - 1 / n) ^ 2 + p.2 ^ 2 = (1 / n) ^ 2}

end PiBase
