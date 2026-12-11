module

public import PiBase.Properties.Common

/-!
# Menger (P000066)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_{fin}(\mathcal O, \mathcal O)$. -/
@[pibase topology P000066]
class MengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsOpenSetCover 𝒰} {𝒰 | IsOpenSetCover 𝒰}
    Set.Finite

end PiBase
