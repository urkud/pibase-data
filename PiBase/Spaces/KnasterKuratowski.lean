module

public import Mathlib
public import PiBase.Spaces.Common.IsRatReal

/-!
# Knaster-Kuratowski fan (S000125)
-/

@[expose] public section

namespace PiBase

open Set

/-- The endpoints of the intervals removed in the middle-thirds construction of the Cantor
set: the points of the Cantor set of the form `k / 3^n`. -/
noncomputable def cantorEndpoints : Set ℝ := {x | x ∈ cantorSet ∧ ∃ (k : ℤ) (n : ℕ), x = (k : ℝ) / 3 ^ n}

/-- The non-endpoint points of the Cantor set. -/
noncomputable def cantorNonEndpoints : Set ℝ := cantorSet \ cantorEndpoints

/-- **S000125** — Knaster–Kuratowski fan (Cantor's leaky tent): with apex `p = (1/2, 1/2)`,
the union over `a ∈ [0,1]` of the segments `L(a)` from `(a,0)` to `p`, keeping the points
with rational height over Cantor endpoints (`A`) and the points with irrational height over
Cantor non-endpoints (`B`), as a subspace of `ℝ²`. -/
@[pibase topology S000125]
abbrev KnasterKuratowski :=
  {p : ℝ × ℝ // ∃ (c t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (c + t * (1 / 2 - c), t / 2) ∧
    ((c ∈ cantorEndpoints ∧ IsRatReal p.2) ∨ (c ∈ cantorNonEndpoints ∧ Irrational p.2))}

end PiBase
