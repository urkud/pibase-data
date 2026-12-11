module

public import PiBase.Properties.Common

/-!
# Zero dimensional (P000050)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of clopen sets. -/
@[pibase topology P000050]
class ZeroDimensionalSpace (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsClopen U}

end PiBase
