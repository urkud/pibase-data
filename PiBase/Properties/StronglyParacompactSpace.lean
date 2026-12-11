module

public import PiBase.Properties.Common

/-!
# Strongly paracompact (P000145)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a star-finite open refinement. -/
@[pibase topology P000145]
class StronglyParacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsStarFinite 𝒱

end PiBase
