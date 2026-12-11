module

public import Mathlib
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000047: Totally disconnected ⇒ Totally path disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally disconnected ⇒ Totally path disconnected -/
@[pibase topology T000047]
theorem totallyPathDisconnectedSpace_of_totallyDisconnectedSpace (X : Type*) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    TotallyPathDisconnectedSpace X :=
  ⟨fun γ s t ↦ (isPreconnected_range γ.continuous).subsingleton (mem_range_self s)
    (mem_range_self t)⟩

end PiBase
