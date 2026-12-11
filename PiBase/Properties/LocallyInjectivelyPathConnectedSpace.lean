module

public import PiBase.Properties.Common
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# Locally injectively path connected (P000043)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of injectively path connected open sets. -/
@[pibase topology P000043]
class LocallyInjectivelyPathConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis :
    IsTopologicalBasis {U : Set X | IsOpen U ∧ InjectivelyPathConnectedSpace U}

end PiBase
