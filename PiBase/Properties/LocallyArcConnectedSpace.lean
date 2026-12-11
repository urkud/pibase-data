module

public import PiBase.Properties.Common
public import PiBase.Properties.ArcConnectedSpace

/-!
# Locally arc connected (P000096)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of arc connected open sets. -/
@[pibase topology P000096]
class LocallyArcConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsOpen U ∧ ArcConnectedSpace U}

end PiBase
