module

public import PiBase.Properties.Common

/-!
# $\omega$-Lindelöf (P000149)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every $ω$-cover has a countable $ω$-subcover. -/
@[pibase topology P000149]
class OmegaLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_countable : ∀ 𝒰 : Set (Set X), IsOmegaCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ IsOmegaCover 𝒱

end PiBase
