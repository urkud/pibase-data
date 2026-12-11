module

public import PiBase.Properties.Common

/-!
# Rothberger (P000068)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_1(\mathcal O, \mathcal O)$. -/
@[pibase topology P000068]
class RothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsOpenSetCover 𝒰} {𝒰 | IsOpenSetCover 𝒰}
    Set.Subsingleton

end PiBase
