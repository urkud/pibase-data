module

public import PiBase.Properties.Common

/-!
# $k$-Rothberger (P000156)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_1(\mathcal K, \mathcal K)$. -/
@[pibase topology P000156]
class KRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰}
    Set.Subsingleton

end PiBase
