module

public import Mathlib
public import PiBase.Properties.HasOpenPathComponents
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000089: Has open path components ∧ Totally path disconnected ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has open path components ∧ Totally path disconnected ⇒ Discrete -/
@[pibase topology T000089]
theorem discreteTopology_of_hasOpenPathComponents_of_totallyPathDisconnectedSpace (X : Type*)
    [TopologicalSpace X] [HasOpenPathComponents X] [TotallyPathDisconnectedSpace X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  convert HasOpenPathComponents.isOpen_pathComponent x using 1
  ext y
  refine ⟨fun hy ↦ hy ▸ mem_pathComponent_self x, fun ⟨γ⟩ ↦ ?_⟩
  simpa using (TotallyPathDisconnectedSpace.eq γ.toContinuousMap 0 1).symm

end PiBase
