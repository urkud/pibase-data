module

public import PiBase.Properties.Common

/-!
# Para-Lindelöf (P000105)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a locally countable open refinement. -/
@[pibase topology P000105]
class ParaLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_refinement : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱, IsOpenSetCover 𝒱 ∧ Refines 𝒱 𝒰 ∧ IsLocallyCountableFamily 𝒱

end PiBase
