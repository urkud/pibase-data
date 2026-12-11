module

public import PiBase.Properties.Common

/-!
# $G_\delta$ space (P000132)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every closed set is a $G_δ$ set. -/
@[pibase topology P000132]
class GDeltaSpace (X : Type*) [TopologicalSpace X] : Prop where
  isGδ : ∀ F : Set X, IsClosed F → IsGδ F

end PiBase
