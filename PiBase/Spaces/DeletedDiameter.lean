module

public import Mathlib

/-!
# Deleted diameter topology (S000068)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000068** — Deleted diameter topology on `ℝ²`: the topology with basis all open discs
with their horizontal diameters (except the center) deleted. -/
@[pibase topology S000068]
abbrev DeletedDiameter := WithTopology (ℝ × ℝ) <|
  generateFrom
    {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ p.1 ≠ a)}}

end PiBase
