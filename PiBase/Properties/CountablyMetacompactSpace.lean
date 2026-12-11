module

public import PiBase.Properties.Common

/-!
# Countably metacompact (P000033)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countable open cover has a point-finite open refinement. -/
@[pibase topology P000033]
class CountablyMetacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 → 𝒰.Countable →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsPointFinite 𝒱

end PiBase
