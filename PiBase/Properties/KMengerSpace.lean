module

public import PiBase.Properties.Common

/-!
# $k$-Menger (P000159)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_{fin}(\mathcal K, \mathcal K)$. -/
@[pibase topology P000159]
class KMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰} Set.Finite

end PiBase
