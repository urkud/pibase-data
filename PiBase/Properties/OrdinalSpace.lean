module

public import PiBase.Properties.Common

/-!
# Ordinal space (P000190)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is the order topology of some well-order. -/
@[pibase topology P000190]
class OrdinalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_order : ∃ _ : LinearOrder X, WellFoundedLT X ∧ OrderTopology X

end PiBase
