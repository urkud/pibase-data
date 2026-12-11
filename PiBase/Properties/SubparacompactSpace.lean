module

public import PiBase.Properties.Common

/-!
# Subparacompact (P000115)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a σ-discrete closed refinement. -/
@[pibase topology P000115]
class SubparacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱 : Set (Set X), ⋃₀ 𝒱 = univ ∧ (∀ V ∈ 𝒱, IsClosed V) ∧ Refines 𝒱 𝒰 ∧ IsSigma IsDiscreteSetFamily 𝒱

end PiBase
