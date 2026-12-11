module

public import PiBase.Properties.Common

/-!
# Strongly collectionwise normal (P000207)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- For each neighborhood `U` of the diagonal there is a neighborhood `V` of the diagonal with
`V ∘ V ⊆ U`. -/
@[pibase topology P000207]
class StronglyCollectionwiseNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_comp : ∀ U ∈ 𝓝ˢ (diagonal X), ∃ V ∈ 𝓝ˢ (diagonal X),
    {p : X × X | ∃ z, (p.1, z) ∈ V ∧ (z, p.2) ∈ V} ⊆ U

end PiBase
