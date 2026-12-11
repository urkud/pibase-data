module

public import PiBase.Properties.Common

/-!
# Homogeneous (P000086)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The homeomorphism group acts transitively. -/
@[pibase topology P000086]
class HomogeneousSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_homeomorph : ∀ a b : X, ∃ φ : X ≃ₜ X, φ a = b

end PiBase
