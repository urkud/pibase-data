module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000256: Perfectly normal ⇒ $G_\delta$ space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Perfectly normal ⇒ $G_\delta$ space -/
@[pibase topology T000256]
theorem gDeltaSpace_of_perfectlyNormalSpace (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] :
    GDeltaSpace X := by
  exact ⟨fun _ hF => PerfectlyNormalSpace.closed_gdelta hF⟩

end PiBase
