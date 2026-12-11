module

public import PiBase.Properties.Common

/-!
# $k_3$-space (P000142)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is coherent with the compact Hausdorff subspaces. -/
@[pibase topology P000142]
class K3Space (X : Type*) [TopologicalSpace X] : Prop where
  isCoherentWith : IsCoherentWith {K : Set X | IsCompact K ∧ T2Space K}

end PiBase
