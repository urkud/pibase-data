module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000257: Normal ∧ $G_\delta$ space ⇒ Perfectly normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Normal ∧ $G_\delta$ space ⇒ Perfectly normal -/
@[pibase topology T000257]
theorem perfectlyNormalSpace_of_normalSpace_of_gDeltaSpace (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [GDeltaSpace X] :
    PerfectlyNormalSpace X := by
  exact { closed_gdelta := fun F hF => GDeltaSpace.isGδ F hF }

end PiBase
