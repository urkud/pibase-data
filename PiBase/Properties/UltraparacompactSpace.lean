module

public import PiBase.Properties.Common

/-!
# Ultraparacompact (P000146)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a refinement that is an open partition of `X`. -/
@[pibase topology P000146]
class UltraparacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ 𝒱.PairwiseDisjoint id

end PiBase
