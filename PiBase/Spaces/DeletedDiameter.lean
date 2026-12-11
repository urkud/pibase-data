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
structure DeletedDiameter where
  /-- a point of `ℝ²` -/
  val : ℝ × ℝ

instance : TopologicalSpace DeletedDiameter :=
  generateFrom
    {S | ∃ (a b ρ : ℝ), 0 < ρ ∧
      S = {p : DeletedDiameter | (p.val.1 - a) ^ 2 + (p.val.2 - b) ^ 2 < ρ ^ 2 ∧
        ¬ (p.val.2 = b ∧ p.val.1 ≠ a)}}

end PiBase
