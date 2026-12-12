module

public import Mathlib
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000320: Ultraconnected ⇒ $\sigma$-connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ⇒ $\sigma$-connected -/
@[pibase topology T000320]
theorem sigmaConnectedSpace_of_ultraconnectedSpace (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] :
    SigmaConnectedSpace X := by
  refine ⟨fun F hF hd _ i hi j hj ↦ ?_⟩
  by_contra hij
  obtain ⟨x, hx⟩ := UltraconnectedSpace.inter_nonempty _ _ (hF i) (hF j) hi hj
  exact (hd hij).le_bot hx

end PiBase
