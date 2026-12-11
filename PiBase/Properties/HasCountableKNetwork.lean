module

public import PiBase.Properties.Common

/-!
# Has a countable $k$-network (P000183)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a countable $k$-network. -/
@[pibase topology P000183]
class HasCountableKNetwork (X : Type*) [TopologicalSpace X] : Prop where
  exists_kNetwork : ∃ 𝒩 : Set (Set X), IsKNetwork 𝒩 ∧ 𝒩.Countable

end PiBase
