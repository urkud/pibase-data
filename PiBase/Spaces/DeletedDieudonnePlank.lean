module

public import Mathlib
public import PiBase.Spaces.DieudonnePlank

/-!
# Deleted Dieudonné plank (S000087)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000087** — Deleted Dieudonné plank: the Dieudonné plank (S000191) with the corner
point `(ω₁, ω)` removed, with the subspace topology. -/
@[pibase topology S000087]
abbrev DeletedDieudonnePlank :=
  {p : DieudonnePlank // ¬ (p.1 = .toTopology _ none ∧ p.2 = OnePoint.infty)}

end PiBase
