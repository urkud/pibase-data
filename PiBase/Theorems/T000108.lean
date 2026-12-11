module

public import Mathlib
public import PiBase.Properties.HasOpenConnectedComponents

/-!
# T000108: Has open connected components ∧ Totally disconnected ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has open connected components ∧ Totally disconnected ⇒ Discrete -/
@[pibase topology T000108]
theorem discreteTopology_of_hasOpenConnectedComponents_of_totallyDisconnectedSpace (X : Type*)
    [TopologicalSpace X] [HasOpenConnectedComponents X] [TotallyDisconnectedSpace X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  simpa using HasOpenConnectedComponents.isOpen_connectedComponent x


end PiBase
