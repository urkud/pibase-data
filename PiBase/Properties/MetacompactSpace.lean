module

public import PiBase.Properties.Common

/-!
# Metacompact (P000031)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a point-finite open refinement. -/
@[pibase topology P000031]
class MetacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsPointFinite 𝒱

end PiBase
