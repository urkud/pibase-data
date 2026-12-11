module

public import PiBase.Properties.Common

/-!
# Meta-Lindelöf (P000083)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a point-countable open refinement. -/
@[pibase topology P000083]
class MetaLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsPointCountable 𝒱

end PiBase
