module

public import PiBase.Properties.Common

/-!
# Countable chain condition (P000029)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every collection of pairwise disjoint nonempty open sets is countable. -/
@[pibase topology P000029]
class CountableChainCondition (X : Type*) [TopologicalSpace X] : Prop where
  countable : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id →
    𝒰.Countable

end PiBase
