module

public import PiBase.Properties.Common

/-!
# Has points $G_\delta$ (P000191)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every singleton is a $G_δ$ set. -/
@[pibase topology P000191]
class HasGDeltaPoints (X : Type*) [TopologicalSpace X] : Prop where
  isGδ_singleton : ∀ x : X, IsGδ {x}

end PiBase
