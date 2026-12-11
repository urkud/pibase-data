module

public import PiBase.Properties.Common

/-!
# Has a countable network (P000182)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a countable network. -/
@[pibase topology P000182]
class HasCountableNetwork (X : Type*) [TopologicalSpace X] : Prop where
  exists_network : ∃ 𝒩 : Set (Set X), IsNetwork 𝒩 ∧ 𝒩.Countable

end PiBase
