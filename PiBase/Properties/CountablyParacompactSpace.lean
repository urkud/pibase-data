module

public import PiBase.Properties.Common

/-!
# Countably paracompact (P000032)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countable open cover has a locally finite open refinement. -/
@[pibase topology P000032]
class CountablyParacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 → 𝒰.Countable →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsLocallyFiniteFamily 𝒱

end PiBase
