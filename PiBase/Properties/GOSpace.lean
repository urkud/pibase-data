module

public import PiBase.Properties.Common

/-!
# GO-space (P000154)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A Hausdorff space with a linear order such that every point has a local base of
order-convex neighborhoods. -/
@[pibase topology P000154]
class GOSpace (X : Type*) [TopologicalSpace X] : Prop extends T2Space X where
  exists_order : ∃ _ : LinearOrder X,
    ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id

end PiBase
