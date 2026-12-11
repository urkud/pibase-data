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
structure DeletedRadius where
  /-- a point of `ℝ²` -/
  val : ℝ × ℝ

instance : TopologicalSpace DeletedRadius :=
  generateFrom
    {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : DeletedRadius | (p.val.1 - a) ^ 2 + (p.val.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.val.2 = b ∧ a < p.val.1)}}

end PiBase
