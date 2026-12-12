module

public import Mathlib
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000502: $G_\delta$ space ∧ $T_1$ ⇒ Has points $G_\delta$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $G_\delta$ space ∧ $T_1$ ⇒ Has points $G_\delta$ -/
@[pibase topology T000502]
theorem hasGDeltaPoints_of_gDeltaSpace_of_t1Space (X : Type*) [TopologicalSpace X] [GDeltaSpace X]
    [T1Space X] :
    HasGDeltaPoints X := by
  exact ⟨fun x ↦ GDeltaSpace.isGδ _ isClosed_singleton⟩

end PiBase
