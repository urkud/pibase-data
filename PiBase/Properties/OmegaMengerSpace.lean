module

public import PiBase.Properties.Common

/-!
# $\omega$-Menger (P000153)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The selection principle $S_{fin}(Ω, Ω)$. -/
@[pibase topology P000153]
class OmegaMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  selection : SelectionPrinciple {𝒰 : Set (Set X) | IsOmegaCover 𝒰} {𝒰 | IsOmegaCover 𝒰}
    Set.Finite

end PiBase
