module

public import PiBase.Properties.Common

/-!
# Weakly Lindelöf (P000062)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover has a countable subfamily with dense union. -/
@[pibase topology P000062]
class WeaklyLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_countable : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 → ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ Dense (⋃₀ 𝒱)

end PiBase
