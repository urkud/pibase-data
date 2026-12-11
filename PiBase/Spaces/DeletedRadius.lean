module

public import Mathlib

/-!
# Deleted radius topology (S000069)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000069** — Deleted radius topology on `ℝ²`: the topology with subbasis all open discs
with their right horizontal radii (except the center) deleted. -/
@[pibase topology S000069]
abbrev DeletedRadius := WithTopology (ℝ × ℝ) <|
  generateFrom
    {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : (ℝ × ℝ) | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.2 = b ∧ a < p.1)}}

end PiBase
