module

public import PiBase.Properties.Common
public import PiBase.Properties.PresimplyConnectedSpace

/-!
# Locally simply connected (P000230)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of simply connected open sets. -/
@[pibase topology P000230]
class LocallySimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsOpen U ∧ PresimplyConnectedSpace U}

end PiBase
