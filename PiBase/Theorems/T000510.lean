module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.PSpace

/-!
# T000510: P-space ∧ Has points $G_\delta$ ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ∧ Has points $G_\delta$ ⇒ Discrete -/
@[pibase topology T000510]
theorem discreteTopology_of_pSpace_of_hasGDeltaPoints (X : Type*) [TopologicalSpace X] [PSpace X]
    [HasGDeltaPoints X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨T, hTo, hTc, hT⟩ := HasGDeltaPoints.isGδ_singleton x
  rw [hT]
  exact PSpace.isOpen_sInter hTc hTo

end PiBase
