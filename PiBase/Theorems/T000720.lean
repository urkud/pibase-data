module

public import Mathlib
public import PiBase.Properties.HasGDeltaDiagonal
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000720: Has a $G_\delta$-diagonal ⇒ Has points $G_\delta$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $G_\delta$-diagonal ⇒ Has points $G_\delta$ -/
@[pibase topology T000720]
theorem hasGDeltaPoints_of_hasGDeltaDiagonal (X : Type*) [TopologicalSpace X]
    [HasGDeltaDiagonal X] :
    HasGDeltaPoints X := by
  refine ⟨fun x => ?_⟩
  have := (HasGDeltaDiagonal.isGδ_diagonal (X := X)).preimage (f := fun y : X => (x, y))
    (by fun_prop)
  convert this using 1
  ext y
  simp [eq_comm]

end PiBase
