module

public import PiBase.Properties.Common

/-!
# $\omega$-Rothberger (P000150)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_1(Ω, Ω)$. -/
@[pibase topology P000150]
class OmegaRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsOmegaCover 𝒰} {𝒰 | IsOmegaCover 𝒰}
    Set.Subsingleton

end PiBase
